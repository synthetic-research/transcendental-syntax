"""VH t3: the D2 analogue (H section 1.10) and congruence. Part 1: the T1 clause on NON-exhaustive
(partial) arrows, which are R_c-admissible by H's section 1.2 (exhaustiveness is not part of
admissibility): exhaustive enumeration of small tests. Part 2: total arrows between par-products
of B and E: same key => not separated by random tests; different keys => my own hub / double-link
/ probe tests separate both ways. Part 3: congruence of ~c for o and par on sampled tests.
Evidence only; bounds printed."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, refine, CASE, canon_E, relabel  # noqa: E402
import vharrows as X2  # noqa: E402

a_, b_ = hat('a'), hat('b')
TY = {'i': 'B', 'o': 'B'}
print('== part 1: T1 on partial arrows at B -> B ==')
etaB = [[ray(+1, 'i', a_), ray(-1, 'o', a_)], [ray(+1, 'i', b_), ray(-1, 'o', b_)]]
idB = [[ray(+1, 'i', Var('x', 'B')), ray(-1, 'o', Var('x', 'B'))]]
part = [[ray(+1, 'i', a_), ray(-1, 'o', a_)]]
partb = [[ray(+1, 'i', b_), ray(-1, 'o', b_)]]
pool = []
for s in ('i', 'o'):
    for sg in (+1, -1):
        for t in (a_, b_, Var('v', 'B'), Var('w', 'B')):
            pool.append(ray(sg, s, t))
stars = [[r] for r in pool] + [list(c) for c in itertools.combinations(pool, 2)]
tests = [[]] + [[s] for s in stars] + [list(c) for c in itertools.combinations(stars, 2)]
rng = random.Random(5)
tests += [rng.sample(stars, 3) for _ in range(6000)]
print('  %d tests (all tests of <= 2 stars of <= 2 rays over i, o with both signs, payloads a, b, v, w;'
      ' plus 6000 random 3-star tests)' % len(tests))
for nm1, f, nm2, g in [('eta_B', etaB, 'partial [a->a]', part), ('id_B', idB, 'partial [a->a]', part),
                       ('partial [a->a]', part, 'partial [b->b]', partb)]:
    fg = gf = 0
    ex_fg = ex_gf = None
    for T in tests:
        rf, rg = verdict(f, T, TY), verdict(g, T, TY)
        if rf and not rg:
            fg += 1
            ex_fg = ex_fg or T
        if rg and not rf:
            gf += 1
            ex_gf = ex_gf or T
    print('  %-15s vs %-15s: passed by the first only %5d (e.g. %s); by the second only %5d (e.g. %s)'
          % (nm1, nm2, fg, cstr(ex_fg) if ex_fg else '-', gf, cstr(ex_gf) if ex_gf else '-'))
# with two blocks the separate-points trick gives the missing direction
TY2 = {'i1': 'B', 'o1': 'B', 'i2': 'B', 'o2': 'B'}
f2 = etaB + relabel(etaB, {'i': 'i2', 'o': 'o2'})
f2 = relabel(etaB, {'i': 'i1', 'o': 'o1'}) + relabel(etaB, {'i': 'i2', 'o': 'o2'})
g2 = relabel(part, {'i': 'i1', 'o': 'o1'}) + relabel(etaB, {'i': 'i2', 'o': 'o2'})
Tsep = [[ray(-1, 'i1', b_)], [ray(-1, 'i2', Var('v', 'B'))]]
print('  two blocks: separate points %s: eta par eta %s, partial par eta %s'
      % (cstr(Tsep), verdict(f2, Tsep, TY2), verdict(g2, Tsep, TY2)))

print()
print('== part 2: total arrows between par-products of B and E ==')
VALS = {'B': ['a', 'b'], 'E': ['x', 'y', 'z']}


def keys(G, D):
    for phi in itertools.product(range(len(G)), repeat=len(D)):
        fss = [list(itertools.product(VALS[D[k]], repeat=len(VALS[G[phi[k]]]))) for k in range(len(D))]
        for fs in itertools.product(*fss):
            yield (phi, tuple(tuple(zip(VALS[G[phi[k]]], fs[k])) for k in range(len(D))))


def present(G, D, key, gen):
    """input j presented by one generic star when gen[j] and every attached output is the
    identity or a constant; else the full ground split."""
    phi, fs = key
    out = []
    for j, tj in enumerate(G):
        ks = [k for k in range(len(D)) if phi[k] == j]
        var = Var('x%d' % j, tj)
        terms = []
        for k in ks:
            f = dict(fs[k])
            vals = set(f.values())
            if len(vals) == 1:
                terms.append(hat(vals.pop()))
            elif tj == D[k] and all(f[c] == c for c in f):
                terms.append(var)
            else:
                terms.append(None)
        if gen[j] and all(t is not None for t in terms):
            out.append([ray(+1, 'p%d' % j, var)] + [ray(-1, 'q%d' % k, t) for k, t in zip(ks, terms)])
        else:
            for c in VALS[tj]:
                out.append([ray(+1, 'p%d' % j, hat(c))] + [ray(-1, 'q%d' % k, hat(dict(fs[k])[c])) for k in ks])
    return out


def probe(G, D, key, j0, c0):
    phi, fs = key
    T = [[ray(-1, 'p%d' % j, hat(c0) if j == j0 else Var('h%d' % j, t)) for j, t in enumerate(G)]]
    for k, tk in enumerate(D):
        T.append([ray(+1, 'q%d' % k, hat(dict(fs[k])[c0]) if phi[k] == j0 else Var('w%d' % k, tk))])
    return T


def dlink(G, D, k, j, j1):
    """passes the arrow with q_k in block j1, fails the one with q_k in block j."""
    hub = [ray(-1, 'p%d' % jj, Var('h%d' % jj, t)) for jj, t in enumerate(G) if jj != j1]
    hub.append(ray(+1, 'q%d' % k, Var('w%d' % k, D[k])))
    T = [hub] + [[ray(+1, 'q%d' % kk, Var('v%d' % kk, t))] for kk, t in enumerate(D) if kk != k]
    return T + [[ray(-1, 'p%d' % j1, Var('g%d' % j1, G[j1]))]]


def sep_tests(G, D, k1, k2):
    out = []
    for k in range(len(D)):
        if k1[0][k] != k2[0][k]:
            out.append(dlink(G, D, k, k2[0][k], k1[0][k]))
    for j, tj in enumerate(G):
        for c in VALS[tj]:
            out.append(probe(G, D, k1, j, c))
    return out


def TYof(G, D):
    d = {'p%d' % j: t for j, t in enumerate(G)}
    d.update({'q%d' % k: t for k, t in enumerate(D)})
    return d


shapes = [(('B',), ('B',)), (('E',), ('B',)), (('B', 'B'), ('B',)), (('B',), ('B', 'B')),
          (('B', 'E'), ('E', 'B')), (('E', 'B'), ('B', 'B'))]
rng = random.Random(11)
st = dict(same=0, same_sep=0, diff=0, t0=0, t1=0)
for G, D in shapes:
    TYd = TYof(G, D)
    ks = list(keys(G, D))
    sample = ks if len(ks) <= 30 else rng.sample(ks, 30)
    rays_ = [ray(-1, 'p%d' % j, t) for j, tj in enumerate(G) for t in [hat(c) for c in VALS[tj]] + [Var('u' + tj, tj)]] + \
            [ray(+1, 'q%d' % k, t) for k, tk in enumerate(D) for t in [hat(c) for c in VALS[tk]] + [Var('w' + tk, tk)]]
    rtests = [[rng.sample(rays_, rng.randint(1, 3)) for _ in range(rng.randint(1, 3))] for _ in range(80)]
    for key in sample:
        pres = [present(G, D, key, gen) for gen in itertools.product([True, False], repeat=len(G))]
        pres = list({repr(canon_E(p)): p for p in pres}.values())
        for P1, P2 in itertools.combinations(pres, 2):
            st['same'] += 1
            for T in rtests + sep_tests(G, D, key, key):
                if verdict(P1, T, TYd) != verdict(P2, T, TYd):
                    st['same_sep'] += 1
                    print('  SAME KEY SEPARATED', cstr(P1), '|', cstr(P2), '|', cstr(T))
    for k1, k2 in itertools.combinations(sample, 2):
        if rng.random() > 0.3:
            continue
        st['diff'] += 1
        A = present(G, D, k1, [False] * len(G))
        Bp = present(G, D, k2, [False] * len(G))
        fwd = any(verdict(A, T, TYd) and not verdict(Bp, T, TYd) for T in sep_tests(G, D, k1, k2))
        bwd = any(verdict(Bp, T, TYd) and not verdict(A, T, TYd) for T in sep_tests(G, D, k2, k1))
        if not (fwd or bwd):
            st['t0'] += 1
        elif not (fwd and bwd):
            st['t1'] += 1
            print('  ONE DIRECTION', G, D, k1, k2)
print('  same key: %d presentation pairs, %d separations; different keys: %d pairs, %d unseparated,'
      ' %d separated one way only' % (st['same'], st['same_sep'], st['diff'], st['t0'], st['t1']))

print()
print('== part 3: congruence of ~c for o and par, sampled ==')
B, E = 'B', 'E'
# f ~c f' (eta-refinements), g arbitrary total: compare g o f and g o f' on random tests
rng = random.Random(13)
bad = tot = 0
for _ in range(40):
    G, D, T_ = rng.choice([[B], [E], [B, B]]), rng.choice([[B], [E], [B, E]]), rng.choice([[B], [E]])
    f = X2.rand_arrow(rng, G, D)
    g = X2.rand_arrow(rng, D, T_)
    # refine one generic star of f, if any
    gens = [i for i, s in enumerate(f[2]) if s[0][3][0] == 'v']
    if not gens:
        continue
    i = gens[0]
    vname, vs = f[2][i][0][3][1], f[2][i][0][3][2]
    f2 = (f[0], f[1], f[2][:i] + refine(f[2][i], vname, [hat(c) for c in CASE[vs]]) + f[2][i + 1:])
    c1 = X2.compose(g, f)[0]
    c2 = X2.compose(g, f2)[0]
    TYd = TYof(c1[0], c1[1])
    rays_ = [ray(-1, 'p%d' % j, t) for j, tj in enumerate(c1[0]) for t in [hat(c) for c in VALS[tj]] + [Var('u' + tj, tj)]] + \
            [ray(+1, 'q%d' % k, t) for k, tk in enumerate(c1[1]) for t in [hat(c) for c in VALS[tk]] + [Var('w' + tk, tk)]]
    for _ in range(40):
        T = [rng.sample(rays_, rng.randint(1, min(3, len(rays_)))) for _ in range(rng.randint(1, 3))]
        tot += 1
        if verdict(c1[2], T, TYd) != verdict(c2[2], T, TYd):
            bad += 1
            print('  CONGRUENCE (o) FAILS', cstr(c1[2]), '|', cstr(c2[2]), '|', cstr(T))
print('  g o f versus g o f\' (f\' an eta-refinement of f): %d tests, %d separate' % (tot, bad))
