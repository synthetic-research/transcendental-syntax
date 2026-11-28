"""TFb: arrow helpers for generated types (imports gvh.py). Evidence only.

An arrow is (ins, outs, stars): ins/outs are lists of types; input sites p0, p1, ... (member sign
+), output sites q0, q1, ... (member sign -). compose() is VH's wired cut (vharrows.compose,
re-written against gvh). The constructions below are the case-defined arrows of M_c^gen:
identities, projections, injections, the terminal map, joint refinement (pairing), copairing,
canonical ground splits of a function table."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
from gvh import Var, ray, relabel, wired_cut, mgu, scoped, resolve, unifiable, fresh, cstr, \
    gen_closed, STAR, INL, INR, PAIR, ONE, TWO, SUM, PROD, sstr, tstr, canon_ps, canon_E  # noqa: E402


def TYof(ins, outs, pre_in='p', pre_out='q'):
    d = {'%s%d' % (pre_in, j): t for j, t in enumerate(ins)}
    d.update({'%s%d' % (pre_out, k): t for k, t in enumerate(outs)})
    return d


def compose(g, f, count_all=False, VB=12):
    """g o f by VH's wired cut: f's outputs q_k become c_k, g's inputs p_k become d_k."""
    fins, fmid, fst = f
    gmid, gouts, gst = g
    assert list(fmid) == list(gmid), (fmid, gmid)
    f2 = relabel(fst, {'q%d' % k: 'c%d' % k for k in range(len(fmid))})
    g2 = relabel(gst, {'p%d' % k: 'd%d' % k for k in range(len(fmid))})
    TY = {'c%d' % k: t for k, t in enumerate(fmid)}
    comp, ncorr, nall, frozen = wired_cut(f2, g2, [('c%d' % k, 'd%d' % k, -1) for k in range(len(fmid))],
                                          VB=VB, count_all=count_all, TY=TY)
    return (list(fins), list(gouts), comp), ncorr, nall, frozen


def comp(g, f):
    return compose(g, f)[0]


def guard(st):
    gs = [(r[2], r[3]) for r in st if r[0] == 'ray' and r[1] == +1]
    assert len(gs) == 1, st
    return gs[0]


# ---------------------------------------------------------------- basic arrows -----------------

def ident(A):
    x = Var('x', A)
    return ([A], [A], [[ray(+1, 'p0', x), ray(-1, 'q0', x)]])


def proj(A, B, i):
    x, y = Var('x', A), Var('y', B)
    return ([PROD(A, B)], [A if i == 1 else B], [[ray(+1, 'p0', PAIR(x, y)), ray(-1, 'q0', x if i == 1 else y)]])


def inj(A, B, i):
    x = Var('x', A if i == 1 else B)
    return ([A if i == 1 else B], [SUM(A, B)], [[ray(+1, 'p0', x), ray(-1, 'q0', INL(x) if i == 1 else INR(x))]])


def bang(A):
    """the terminal map A -> 1: one star with a generic guard."""
    return ([A], [ONE], [[ray(+1, 'p0', Var('x', A)), ray(-1, 'q0', STAR)]])


def const(A, B, c):
    return ([A], [B], [[ray(+1, 'p0', Var('x', A)), ray(-1, 'q0', c)]])


def from_table(A, B, table):
    """canonical ground split of a function given as dict closed value of A -> closed value of B
    (keys may be missing: a partial arrow)."""
    return ([A], [B], [[ray(+1, 'p0', a), ray(-1, 'q0', table[a])] for a in gen_closed(A) if a in table])


def pairing(f, g):
    """<f, g>: C -> A x B, the JOINT REFINEMENT of f: C -> A and g: C -> B (single-leaf, one output)."""
    (C1,), (A,), fs = f
    (C2,), (B,), gs = g
    assert C1 == C2
    out = []
    for s in fs:
        (_, phi), t = guard(s), [r[3] for r in s if r[0] == 'ray' and r[1] == -1][0]
        for r_ in gs:
            (_, gam), u = guard(r_), [r[3] for r in r_ if r[0] == 'ray' and r[1] == -1][0]
            m = mgu([(scoped(phi, 'F'), scoped(gam, 'G'))])
            if m is None:
                continue
            out.append([ray(+1, 'p0', resolve(scoped(phi, 'F'), m)),
                        ray(-1, 'q0', PAIR(resolve(scoped(t, 'F'), m), resolve(scoped(u, 'G'), m)))])
    return ([C1], [PROD(A, B)], fresh(out))


def copair(f, g):
    """[f, g]: A + B -> C, the copairing split: inl-guards from f, inr-guards from g."""
    (A,), (C1,), fs = f
    (B,), (C2,), gs = g
    assert C1 == C2
    out = []
    for s in fs:
        out.append([ray(+1, 'p0', INL(r[3])) if r[0] == 'ray' and r[1] == +1 else r for r in s])
    for s in gs:
        out.append([ray(+1, 'p0', INR(r[3])) if r[0] == 'ray' and r[1] == +1 else r for r in s])
    return ([SUM(A, B)], [C1], fresh(out))


# ---------------------------------------------------------------- semantics on closed points ----

def evaluate(arrow, j, v):
    """outputs of the stars at input j matching the closed value v: dict q -> term, or ('bad', n)."""
    hits = []
    for s in arrow[2]:
        site, t = guard(s)
        if site != 'p%d' % j:
            continue
        m = mgu([(scoped(t, 0), v)])
        if m is not None:
            hits.append({r[2]: resolve(scoped(r[3], 0), m) for r in s if r[0] == 'ray' and r[1] == -1})
    if len(hits) != 1:
        return ('bad', len(hits))
    return hits[0]


def table(arrow):
    """function on closed points of a single-input arrow: tuple of (input, outputs) or None where
    undefined; raises on a conflict (two matching stars)."""
    (A,) = arrow[0]
    out = []
    for v in gen_closed(A):
        e = evaluate(arrow, 0, v)
        if isinstance(e, tuple):
            if e[1] > 1:
                raise ValueError('conflict at %s' % tstr(v))
            out.append((v, None))
        else:
            out.append((v, tuple(e[k] for k in sorted(e))))
    return tuple(out)


def disjoint(stars):
    by = {}
    for st in stars:
        s, t = guard(st)
        by.setdefault(s, []).append(t)
    return all(not unifiable(a, b) for ts in by.values() for a, b in itertools.combinations(ts, 2))


def determinate(stars):
    for st in stars:
        _, g_ = guard(st)
        gv = set(G.tvars(g_))
        for r in st:
            if r[0] == 'ray' and r[1] == -1 and not set(G.tvars(r[3])) <= gv:
                return False
    return True


# ---------------------------------------------------------------- term pools and tests ----------

def var_names(ty, k=2):
    return ['u%d_%s' % (i, sstr(ty).replace('(', '').replace(')', '')) for i in range(k)]


def rand_term(ty, rng, depth=2, pvar=0.35, names=None):
    """a random term of T_ty; variables drawn from a small pool per sort, so sharing occurs."""
    if rng.random() < pvar or depth <= 0:
        if depth <= 0 and rng.random() < 0.5:
            return rng.choice(gen_closed(ty))
        return Var(rng.choice((names or var_names)(ty)), ty)
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        return INL(rand_term(ty[1], rng, depth - 1, pvar, names)) if rng.random() < 0.5 else \
            INR(rand_term(ty[2], rng, depth - 1, pvar, names))
    return PAIR(rand_term(ty[1], rng, depth - 1, pvar, names), rand_term(ty[2], rng, depth - 1, pvar, names))


_cnt = [0]


def fresh_var(ty):
    _cnt[0] += 1
    return Var('r%d' % _cnt[0], ty)


def refine_once(pat, rng):
    """refine one variable of the pattern by the constructors of its sort (exhaustive, disjoint)."""
    vs = [(n, s) for n, s in G.tvar_occ(pat) if s is not None]
    if not vs:
        return None
    n, s = rng.choice(vs)
    if s == ONE:
        ims = [STAR]
    elif s[0] == '+':
        ims = [INL(fresh_var(s[1])), INR(fresh_var(s[2]))]
    else:
        ims = [PAIR(fresh_var(s[1]), fresh_var(s[2]))]
    return [G.substitute(pat, {n: im}) for im in ims]


def rand_split_patterns(ty, rng, steps=None, partial=0.0):
    """an exhaustive disjoint family of linear patterns of T_ty (random refinement tree);
    with probability `partial` one pattern is dropped."""
    pats = [fresh_var(ty)]
    steps = rng.randint(1, 3) if steps is None else steps
    for _ in range(steps):
        cands = [i for i, p in enumerate(pats) if any(s is not None for _, s in G.tvar_occ(p))]
        if not cands:
            break
        i = rng.choice(cands)
        r = refine_once(pats[i], rng)
        pats = pats[:i] + r + pats[i + 1:]
    if len(pats) > 1 and rng.random() < partial:
        pats.pop(rng.randrange(len(pats)))
    return pats


def diagonal_split(A):
    """a NON-LINEAR exhaustive split of A x A: pair(x, x) and the closed off-diagonal pairs."""
    x = fresh_var(A)
    return [PAIR(x, x)] + [PAIR(c, d) for c in gen_closed(A) for d in gen_closed(A) if c != d]


def consumers(site, ty, rng):
    """a random interface consumer at an output site (test sign +): empty, eps, single, split."""
    r = rng.random()
    if r < 0.15:
        return []
    if r < 0.35:
        return [[ray(+1, site, fresh_var(ty))]]
    if r < 0.5:
        return [[ray(+1, site, rand_term(ty, rng))]]
    if r < 0.6 and ty[0] == 'x' and ty[1] == ty[2]:
        return [[ray(+1, site, p)] for p in diagonal_split(ty[1])]
    pats = rand_split_patterns(ty, rng, partial=0.15)
    return [[ray(+1, site, p)] for p in pats]


def struct_test(sites, rng, gen_point=0.3):
    """an interface-located typed test: rays only at the given sites, each with the TEST sign
    (opposite to the member's), so there are no internal links. sites: site -> (member sign, type).
    Shapes: a hub over a random subset of sites, pendants, consumer splits at output sites, a
    double-link star, a blank star."""
    names = sorted(sites)
    T = []
    hub = [s for s in names if rng.random() < 0.45]
    covered = set()
    if hub:
        T.append([ray(-sites[s][0], s, rand_term(sites[s][1], rng)) for s in hub])
        covered |= set(hub)
    for s in names:
        if s in covered or rng.random() < 0.15:
            continue
        ms, ty = sites[s]
        if ms < 0:
            T += consumers(s, ty, rng)
        else:
            T.append([ray(-1, s, fresh_var(ty) if rng.random() < gen_point else rand_term(ty, rng))])
    if rng.random() < 0.1:
        ins = [s for s in names if sites[s][0] > 0]
        outs = [s for s in names if sites[s][0] < 0]
        if ins and outs:
            si, so = rng.choice(ins), rng.choice(outs)
            T.append([ray(-1, si, rand_term(sites[si][1], rng)), ray(+1, so, rand_term(sites[so][1], rng))])
    if rng.random() < 0.08:
        T.append([])
    return T


def sequent_tests(A, B, point_terms, n_cons=None, rng=None):
    """H's sequent tests S for a single-leaf arrow A -> B: a point [-p0(s)] with s in point_terms,
    together with a consumer at q0: empty, eps, and every listed exhaustive split."""
    cons = [[], [[ray(+1, 'q0', Var('w', B))]], [[ray(+1, 'q0', c)] for c in gen_closed(B)]]
    rng = rng or random.Random(0)
    for _ in range(n_cons or 0):
        cons.append([[ray(+1, 'q0', p)] for p in rand_split_patterns(B, rng)])
    return [[[ray(-1, 'p0', s)]] + c for s in point_terms for c in cons]


def point_pool(A, rng, n=6):
    """closed values, the generic point, and a few partial/correlated points of A."""
    pts = list(gen_closed(A)) + [Var('v', A)]
    for _ in range(n):
        pts.append(rand_term(A, rng, depth=2, pvar=0.4))
    out, seen = [], set()
    for t in pts:
        k = repr(canon_ps([[ray(-1, 'p0', t)]]))
        if k not in seen:
            seen.add(k)
            out.append(t)
    return out


def probe(A, B, a, fa):
    """the closed probe at input a with the consumer [+q0(fa)] (fa closed)."""
    return [[ray(-1, 'p0', a)], [ray(+1, 'q0', fa)]]


# ---------------------------------------------------------------- random admissible arrows -------

def out_term(D, rng, vs, depth=2, pv=0.4):
    """a random term of T_D whose variables are drawn from vs (sort -> names of the guard)."""
    if D in vs and rng.random() < pv:
        return Var(rng.choice(vs[D]), D)
    if depth <= 0:
        return rng.choice(gen_closed(D))
    if D == ONE:
        return STAR
    if D[0] == '+':
        return INL(out_term(D[1], rng, vs, depth - 1, pv)) if rng.random() < 0.5 else \
            INR(out_term(D[2], rng, vs, depth - 1, pv))
    return PAIR(out_term(D[1], rng, vs, depth - 1, pv), out_term(D[2], rng, vs, depth - 1, pv))


def rand_arrow(C, D, rng, steps=None, fresh_out=0.0, partial=0.0):
    """a random admissible arrow C -> D: a random exhaustive linear split of C (one pattern dropped
    with probability `partial`); outputs random terms of T_D over the guard's variables
    (determinate), except that with probability `fresh_out` an output is a FRESH variable of sort D
    (not determinate)."""
    pats = rand_split_patterns(C, rng, steps=rng.randint(0, 3) if steps is None else steps, partial=partial)
    stars = []
    for p in pats:
        vs = {}
        for n, s in G.tvar_occ(p):
            vs.setdefault(s, []).append(n)
        out = Var('fresh_o', D) if rng.random() < fresh_out else out_term(D, rng, vs)
        stars.append([ray(+1, 'p0', p), ray(-1, 'q0', out)])
    return ([C], [D], stars)


def ex_alone(X, VB=10):
    """ES2022 execution of a constellation on its own (duality D): actualisations of its correct
    saturated diagrams."""
    P = G.partners(X, {}, 'D')
    ds, ov = G.diagrams(X, P, VB)
    assert not ov
    return fresh([G.actualise(X, v, l) for v, l in ds])


def point_exec(a_term, f, VB=10):
    """Ex(a + K + f) for the absolute point [-c(a_term)] wired to f's input p0."""
    pt = [[ray(-1, 'cpt', a_term)]]
    comp_, n, _, frozen = wired_cut(pt, f[2], [('cpt', 'p0', -1)], VB=VB, TY={'cpt': f[0][0]})
    return comp_
