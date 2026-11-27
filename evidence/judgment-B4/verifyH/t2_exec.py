"""VH t2: T3, the execution gate (H section 1.5 = J's J1.1). My wired cut (ES2022 execution with
branching rays, static saturation over all diagrams) against: the calibrations; the count of
saturated diagrams; nothing frozen; an independent branchwise-substitution formula; disjointness
and exhaustiveness of composites; ground semantics g(f(v)); associativity; delta-naturality.
Evidence only; bounds printed."""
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
xN = Var('x', N)
uB = Var('u', B)
eE = Var('e', E)


def A1(ty_in, ty_out, *stars):
    return ([ty_in], [ty_out], [[ray(+1, 'p0', g), ray(-1, 'q0', o)] for g, o in stars])


pred = A1(N, N, (ZERO, ZERO), (suc(xN), xN))
succ = A1(N, N, (xN, suc(xN)))
idN = A1(N, N, (xN, xN))
etaN = A1(N, N, (ZERO, ZERO), (suc(xN), suc(xN)))
p = A1(E, B, (hat('x'), hat('a')), (hat('y'), hat('a')), (hat('z'), hat('b')))
idE = A1(E, E, (eE, eE))
swap = A1(E, E, (hat('x'), hat('y')), (hat('y'), hat('x')), (hat('z'), hat('z')))
sig1 = A1(B, E, (hat('a'), hat('x')), (hat('b'), hat('z')))
sig2 = A1(B, E, (hat('a'), hat('y')), (hat('b'), hat('z')))
constX = A1(B, E, (uB, hat('x')))
idB = A1(B, B, (uB, uB))
fz = A1(N, N, (xN, Var('w', N)))
print('== calibrations ==')
for nm, g, f in [('pred o pred', pred, pred), ('pred o s', pred, succ), ('s o pred', succ, pred),
                 ('pred o id', pred, idN), ('id o pred', idN, pred), ('pred o etaN', pred, etaN),
                 ('p o id_E', p, idE), ('p o swap', p, swap), ('p o sigma1', p, sig1), ('p o sigma2', p, sig2),
                 ('p o const x', p, constX), ('sigma1 o id_B', sig1, idB), ('pred o fz', pred, fz)]:
    c, ncorr, nall, frozen = compose(g, f, count_all=True)
    bw = branchwise(g, f)
    TY = TYof(c[0], c[1])
    print('  %-14s %-58s saturated %d, correct %d, frozen %d; = branchwise: %s; disjoint %s; exhaustive %s; typed %s'
          % (nm, cstr(c[2]), nall, ncorr, frozen, canon_ps(c[2]) == canon_ps(bw), disjoint(c[2]),
             exhaustive(c), typed(c[2], TY)))
# the absolute generic point fed to pred
gp = ([], [N], [[ray(-1, 'q0', Var('z', N))]])
c, ncorr, nall, frozen = compose(pred, gp, count_all=True)
print('  pred o [-o(z)]  %s  (correct %d)' % (cstr(c[2]), ncorr))

# ------------------------------------------------------------ random determinate arrows ------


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


rng = random.Random(7)
objs = [[B], [E], [N], [B, B], [B, E], [N, B], [E, N]]
cnt = dict(pairs=0, count_ok=0, frozen=0, bw_ok=0, disj=0, exh=0, sem=0, typed=0)
for _ in range(250):
    G, D, T = rng.choice(objs), rng.choice(objs), rng.choice(objs)
    f, g = rand_arrow(rng, G, D), rand_arrow(rng, D, T)
    c, ncorr, nall, frozen = compose(g, f, count_all=True)
    cnt['pairs'] += 1
    pred_count = sum(
        __import__('math').prod(len([b for b in g[2] if guard(b)[0] == 'p%d' % int(r[2][1:])])
                                for r in s if r[0] == 'ray' and r[1] == -1) for s in f[2])
    cnt['count_ok'] += (nall == pred_count)
    cnt['frozen'] += frozen
    cnt['bw_ok'] += canon_ps(c[2]) == canon_ps(branchwise(g, f))
    cnt['disj'] += disjoint(c[2])
    cnt['exh'] += exhaustive(c)
    cnt['typed'] += typed(c[2], TYof(c[0], c[1]))
    ok = True
    for j, tj in enumerate(G):
        for v in gvals(tj, 5):
            fo = evaluate(f, j, v)
            co = evaluate(c, j, v)
            # g applied to each output of f's block j
            exp = {}
            for qk, t in fo.items():
                go = evaluate(g, int(qk[1:]), t)
                exp.update(go)
            if co != exp:
                ok = False
    cnt['sem'] += ok
print('== random composable pairs (objects of 1-2 leaves over B, E, N; N patterns of depth <= 2) ==')
print('  ', cnt, '(count_ok: #saturated = sum over f-stars of the product of g-alternatives faced)')

# associativity, up to ~ps
bad = 0
nt = 0
for _ in range(150):
    G, D, T, U = (rng.choice(objs) for _ in range(4))
    f, g, h = rand_arrow(rng, G, D), rand_arrow(rng, D, T), rand_arrow(rng, T, U)
    l = compose(h, compose(g, f)[0])[0]
    r = compose(compose(h, g)[0], f)[0]
    nt += 1
    if canon_ps(l[2]) != canon_ps(r[2]):
        bad += 1
        print('  ASSOC MISMATCH', cstr(f[2]), '|', cstr(g[2]), '|', cstr(h[2]))
print('== associativity: %d random triples, %d mismatches up to ~ps ==' % (nt, bad))

# delta-naturality: (f par f) o delta_G = delta_D o f, single-leaf objects, disjoint pad-free f
bad = 0
nt = 0
for _ in range(120):
    tin, tout = rng.choice([B, E, N]), rng.choice([B, E, N])
    f = rand_arrow(rng, [tin], [tout])
    vin = Var('d', tin)
    delta_in = ([tin], [tin, tin], [[ray(+1, 'p0', vin), ray(-1, 'q0', vin), ray(-1, 'q1', vin)]])
    vout = Var('d', tout)
    delta_out = ([tout], [tout, tout], [[ray(+1, 'p0', vout), ray(-1, 'q0', vout), ray(-1, 'q1', vout)]])
    fpf = ([tin, tin], [tout, tout], relabel(f[2], {}) + relabel(f[2], {'p0': 'p1', 'q0': 'q1'}))
    l = compose(fpf, delta_in)[0]
    r = compose(delta_out, f)[0]
    nt += 1
    if canon_ps(l[2]) != canon_ps(r[2]):
        bad += 1
        print('  DELTA MISMATCH', cstr(f[2]), '|', cstr(l[2]), '|', cstr(r[2]))
print('== delta-naturality: %d random disjoint determinate arrows, %d mismatches up to ~ps ==' % (nt, bad))
# the mixed diagrams of (pred par pred) o delta, explicitly
fpf = ([N, N], [N, N], pred[2] + relabel(pred[2], {'p0': 'p1', 'q0': 'q1'}))
dN = ([N], [N, N], [[ray(+1, 'p0', xN), ray(-1, 'q0', xN), ray(-1, 'q1', xN)]])
c, ncorr, nall, frozen = compose(fpf, dN, count_all=True)
print('  (pred par pred) o delta: %d saturated, %d correct: %s' % (nall, ncorr, cstr(c[2])))
print('  delta o pred           :', cstr(compose(dN, pred)[0][2]))
eps = ([N], [], [[ray(+1, 'p0', xN)]])
print('  eps o pred             :', cstr(compose(eps, pred)[0][2]))
