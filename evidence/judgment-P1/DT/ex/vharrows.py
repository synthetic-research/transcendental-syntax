"""VH: arrow helpers (compose, branchwise, evaluate, random determinate arrows), copied verbatim
from t2_exec.py so that later scripts can import them without rerunning t2's checks."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, hat, ZERO, suc, num, ray, cstr, wired_cut, relabel, canon_ps, canon_E, mgu, \
    scoped, resolve, unifiable, typed, in_T, CASE, gvals, fresh, tvars  # noqa: E402

# An arrow: (ins, outs, stars); ins/outs: lists of types; sites p0.. (inputs, +), q0.. (outputs, -)


def TYof(ins, outs, pre_in='p', pre_out='q'):
    d = {'%s%d' % (pre_in, j): t for j, t in enumerate(ins)}
    d.update({'%s%d' % (pre_out, k): t for k, t in enumerate(outs)})
    return d


def compose(g, f, count_all=False):
    """g o f, f: (ins, mid, stars), g: (mid, outs, stars)."""
    fins, fmid, fst = f
    gmid, gouts, gst = g
    assert fmid == gmid
    f2 = relabel(fst, {'q%d' % k: 'c%d' % k for k in range(len(fmid))})
    g2 = relabel(gst, {'p%d' % k: 'd%d' % k for k in range(len(fmid))})
    TY = {'c%d' % k: t for k, t in enumerate(fmid)}
    comp, ncorr, nall, frozen = wired_cut(f2, g2, [('c%d' % k, 'd%d' % k, -1) for k in range(len(fmid))],
                                          count_all=count_all, TY=TY)
    return (fins, gouts, comp), ncorr, nall, frozen


def guard(st):
    gs = [(r[2], r[3]) for r in st if r[0] == 'ray' and r[1] == +1]
    assert len(gs) == 1, st
    return gs[0]


def branchwise(g, f):
    """Independent formula: for each f-star and each choice of g-stars at its outputs, mgu."""
    fins, fmid, fst = f
    _, gouts, gst = g
    out = []
    for si, s in enumerate(fst):
        (pj, pi) = guard(s)
        outs = [(int(r[2][1:]), r[3]) for r in s if r[0] == 'ray' and r[1] == -1]
        choices = [[(bi, b) for bi, b in enumerate(gst) if guard(b)[0] == 'p%d' % k] for k, _ in outs]
        for ch in itertools.product(*choices):
            eqs = [(scoped(t, 's'), scoped(guard(b)[1], ('g', bi))) for (k, t), (bi, b) in zip(outs, ch)]
            m = mgu(eqs)
            if m is None:
                continue
            st = [ray(+1, pj, resolve(scoped(pi, 's'), m))]
            for bi, b in ch:
                for r in b:
                    if r[0] == 'ray' and r[1] == -1:
                        st.append(ray(-1, r[2], resolve(scoped(r[3], ('g', bi)), m)))
            out.append(st)
    return fresh(out)


def disjoint(stars):
    by = {}
    for st in stars:
        s, t = guard(st)
        by.setdefault(s, []).append(t)
    return all(not unifiable(a, b) for ts in by.values() for a, b in itertools.combinations(ts, 2))


def evaluate(arrow, j, v):
    """Outputs of the unique star at input j matching ground v: dict q -> ground term, or None."""
    _, _, st = arrow
    hits = []
    for s in st:
        site, t = guard(s)
        if site != 'p%d' % j:
            continue
        m = mgu([(scoped(t, 0), v)])
        if m is not None:
            hits.append({r[2]: resolve(scoped(r[3], 0), m) for r in s if r[0] == 'ray' and r[1] == -1})
    if len(hits) != 1:
        return ('bad', len(hits))
    return hits[0]


def exhaustive(arrow, depth=6):
    ins = arrow[0]
    return all(evaluate(arrow, j, v)[0] != 'bad' if isinstance(evaluate(arrow, j, v), tuple) else True
               for j, t in enumerate(ins) for v in gvals(t, depth))


B, E, N = 'B', 'E', 'N'

def rand_unary(rng, tin, tout, ground_only=False):
    """a determinate, typed, exhaustive arrow tin -> tout, as (guard, output) pairs."""
    def out_term(var):
        if tout in CASE:
            if var is not None and tin == tout and rng.random() < 0.3:
                return var
            return hat(rng.choice(CASE[tout]))
        if var is not None and var[2] == N and rng.random() < 0.6:
            return num(rng.randint(0, 2), var)
        return num(rng.randint(0, 3))
    if tin in CASE:
        if not ground_only and rng.random() < 0.4:
            v = Var('x', tin)
            return [(v, out_term(v))]
        return [(hat(c), out_term(None)) for c in CASE[tin]]
    k = rng.randint(0, 2)
    v = Var('x', N)
    pairs = [(num(i), out_term(None)) for i in range(k)]
    pairs.append((num(k, v), out_term(v)))
    return pairs


def rand_arrow(rng, ins, outs):
    """attachment phi: outputs -> inputs; per input, a joint split for all attached outputs."""
    phi = [rng.randrange(len(ins)) for _ in outs]
    stars = []
    for j, tj in enumerate(ins):
        ks = [k for k in range(len(outs)) if phi[k] == j]
        # choose one guard family for the block, then outputs per alternative
        fam = rand_unary(rng, tj, tj)
        guards = [g for g, _ in fam]
        for g in guards:
            st = [ray(+1, 'p%d' % j, g)]
            var = None
            vs = tvars(g)
            if vs:
                n = list(vs)[0]
                var = Var(n, vs[n])
            for k in ks:
                tk = outs[k]
                if tk in CASE:
                    if var is not None and tk == tj and rng.random() < 0.4:
                        t = var
                    else:
                        t = hat(rng.choice(CASE[tk]))
                else:
                    if var is not None and tj == N and rng.random() < 0.6:
                        t = num(rng.randint(0, 2), var)
                    else:
                        t = num(rng.randint(0, 3))
                st.append(ray(-1, 'q%d' % k, t))
            stars.append(st)
    return (list(ins), list(outs), stars)
