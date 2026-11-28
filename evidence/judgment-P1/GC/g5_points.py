"""GC g5 (gate C3(c)): points in U_c^nd.
(1) At {l}, points and labelled bundles of points are ~ iff the unions of their instance sets are
    equal (Theorem C): random pairs with equal unions (0 separations expected), and different
    unions (separated by a closed consumer [+l(c)] expected).
(2) Correlated versus decorrelated forms: for random terms s with a repeated variable, s and its
    decorrelation (occurrences renamed apart) are separated iff their instance sets differ; and
    pair(v,v) / pair(v,w) explicitly.  Also at the ⅋-location {p0, p1}.
(3) Internal completeness in U_c^nd at {l} for tau = 2 and 2x2, over an enumerated candidate
    family: the tests passed by all closed points are exactly the empty test and the covers (no
    blank stars); the members are exactly the single typed points and the labelled bundles of
    typed points; up to ~ they are the nonempty subsets of CP(tau).
(4) The biorthogonal of a set X of points (Theorem 2's analogue): b in X^⊥⊥ iff some inst(x) is
    contained in U(b), and U(b) is contained in the union of the inst(x).
Every verdict on gcx and vtbnd.  Evidence only."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import bridge as BR
from gcx import V, pair, inl, inr, STAR, A_, B_, ONE, TWO, THREE, T22, SUM

dis = [0]


def verd(M, T, TY):
    g = G.verdict(M, T, TY)
    w, wi = BR.wverdict(M, T, TY)
    if g != w:
        dis[0] += 1
        print('EXECUTOR DISAGREEMENT', G.cstr(M), '|', G.cstr(T), g, w, wi)
    return g


def U(a):
    return G.point_set(a)


def tests_l(ty, rng, n):
    return [R.rand_test_q(ty, rng) for _ in range(n)]


def relabel_l(T):
    return G.relabel_sites(T, {'q': 'l'})


rng = random.Random(5)
s1 = dict(eq_pairs=0, eq_tests=0, eq_sep=0, diff_pairs=0, diff_sep_by_closed=0)
for k in range(150):
    ty = rng.choice([TWO, THREE, T22, SUM(ONE, TWO)])
    TY = {'l': ty}
    a = R.rand_point(ty, rng, site='l', bundle=0.5)
    Ua = U(a)
    gb = [(((-1, 'l', c),), 'g%d' % k) for c in sorted(Ua, key=repr)]
    if len(gb) == 1:
        gb = [(gb[0][0], None)]
    s1['eq_pairs'] += 1
    for T in tests_l(ty, rng, 20):
        T = relabel_l(T)
        s1['eq_tests'] += 1
        s1['eq_sep'] += (verd(a, T, TY) != verd(gb, T, TY))
    b = R.rand_point(ty, rng, site='l', bundle=0.5)
    if U(b) != Ua:
        s1['diff_pairs'] += 1
        sep = False
        for c in sorted(Ua ^ U(b), key=repr):
            T = [(((+1, 'l', c),), None)]
            if verd(a, T, TY) != verd(b, T, TY):
                sep = True
                break
        s1['diff_sep_by_closed'] += sep
print('(1) points at {l} (random single and bundle points over 2, 3, 2x2, 1+2):')
for k, v in s1.items():
    print('   %-20s %s' % (k, v))

# ---------------------------------------------------------------- (2) correlation ------------
v, w = V('v', TWO), V('w', TWO)
TY = {'l': T22}
pvv, pvw = [(((-1, 'l', pair(v, v)),), None)], [(((-1, 'l', pair(v, w)),), None)]
bund = [(((-1, 'l', pair(A_, A_)),), 'd'), (((-1, 'l', pair(B_, B_)),), 'd')]
T = [(((+1, 'l', pair(A_, B_)),), None)]
print('(2) [+l(pair(a,b))]: pair(v,v) %s, pair(v,w) %s, bundle {pair(a,a), pair(b,b)} %s' % (
    verd(pvv, T, TY), verd(pvw, T, TY), verd(bund, T, TY)))
sep_tab = {}
rng = random.Random(55)


def decorrelate(t, cnt):
    if t[0] == 'v':
        return V('%s_%d' % (t[1], next(cnt)), t[2])
    return ('c', t[1], tuple(decorrelate(x, cnt) for x in t[2]))


for k in range(3000):
    ty = rng.choice([T22, G.PRD(T22, TWO), G.PRD(TWO, G.PRD(TWO, TWO)), G.PRD(SUM(ONE, TWO), SUM(ONE, TWO)),
                     G.PRD(ONE, ONE), G.PRD(SUM(ONE, ONE), ONE)])
    pool = {}
    s = R.rand_term(ty, rng, pool, pvar=0.55, fresh_tag='s')
    occ = G.occs(s)
    if len(occ) == len(set(occ)):
        continue
    d = decorrelate(s, itertools.count())
    differ = G.inst(s) != G.inst(d)
    a, b = [(((-1, 'l', s),), None)], [(((-1, 'l', d),), None)]
    TYl = {'l': ty}
    sep = any(verd(a, [(((+1, 'l', c),), None)], TYl) != verd(b, [(((+1, 'l', c),), None)], TYl)
              for c in sorted(G.inst(d) - G.inst(s), key=repr))
    # repeated variable of a sort with >= 2 values?
    rep2 = any(occ.count(o) > 1 and len(G.values(o[1])) >= 2 for o in set(occ))
    key = ('instance sets differ' if differ else 'instance sets equal', 'some repeated var has >=2 values' if rep2 else 'repeated vars one-valued', 'separated' if sep else 'not separated')
    sep_tab[key] = sep_tab.get(key, 0) + 1
u1 = V('u', ONE)
for s in [pair(inl(u1), inl(u1)), pair(u1, u1)]:
    d = decorrelate(s, itertools.count())
    tyd = {'l': G.PRD(SUM(ONE, TWO), SUM(ONE, TWO)) if s[2][0][0] == 'c' else G.PRD(ONE, ONE)}
    a, b = [(((-1, 'l', s),), None)], [(((-1, 'l', d),), None)]
    probes = [[(((+1, 'l', c),), None)] for c in G.values(tyd['l'])] + [[], [(((+1, 'l', V('e', tyd['l'])),), None)]]
    sep = any(verd(a, t, tyd) != verd(b, t, tyd) for t in probes)
    print('    one-valued repeated variable: %s vs %s: instance sets equal %s, separated by closed '
          'consumers/empty/eps: %s' % (G.tstr(s), G.tstr(d), G.inst(s) == G.inst(d), sep))
print('    random correlated terms s vs their decorrelations:')
for key in sorted(sep_tab):
    print('      %-90s %d' % (key, sep_tab[key]))
# ⅋-points
TYp = {'p0': TWO, 'p1': TWO}
cor = [(((-1, 'p0', v), (-1, 'p1', v)), None)]
dec = [(((-1, 'p0', v), (-1, 'p1', w)), None)]
Tp = [(((+1, 'p0', A_),), None), (((+1, 'p1', B_),), None)]
print('    ⅋-points against [+p0(a)] + [+p1(b)]: correlated %s, decorrelated %s' % (verd(cor, Tp, TYp), verd(dec, Tp, TYp)))

# ---------------------------------------------------------------- (3) internal completeness --
print('(3) internal completeness at {l} in U_c^nd (enumerated candidate families):')
for ty in (TWO, T22):
    TYl = {'l': ty}
    vals = G.values(ty)
    pats = sorted(set([V('x', ty)] + vals + ([pair(V('y', TWO), V('y', TWO)), pair(A_, V('y', TWO)),
                                              pair(V('y', TWO), B_)] if ty == T22 else [])), key=repr)
    # consumer parts: empty, single, inferred split, labelled bundle (sizes 2, 3), +0/1 blank star
    cparts = [[]]
    for p in pats:
        cparts.append([(((+1, 'l', p),), None)])
    for n in (2, 3):
        for ps in itertools.combinations(pats, n):
            if all(not G.unifiable(a_, b_) for a_, b_ in itertools.combinations(ps, 2)):
                cparts.append([(((+1, 'l', p),), None) for p in ps])
            cparts.append([(((+1, 'l', p),), 'c') for p in ps])
    tests = []
    for cp in cparts:
        tests.append(cp)
        tests.append(cp + [((), None)])
    closed = [[(((-1, 'l', c),), None)] for c in vals]
    copoints = [t for t in tests if all(verd(c, t, TYl) for c in closed)]
    def is_cover(t):
        if any(len(st) == 0 for st, _ in t):
            return False
        if not t:
            return True
        cov = set()
        for st, _ in t:
            cov |= G.inst(st[0][2])
        U_c = G.Union([(t, 'T')], TYl)
        return cov == set(vals) and U_c.build()
    ok_shape = all(is_cover(t) for t in copoints)
    n_covers = sum(1 for t in tests if is_cover(t))
    # candidate points: single typed points, labelled bundles of 2-3 points, unlabelled pairs,
    # two-ray stars, point + blank star
    cands = []
    for p in pats:
        cands.append(('single', [(((-1, 'l', p),), None)]))
    for ps in itertools.combinations(pats, 2):
        cands.append(('bundle', [(((-1, 'l', p),), 'b') for p in ps]))
        cands.append(('two unlabelled', [(((-1, 'l', p),), None) for p in ps]))
        cands.append(('two-ray star', [(((-1, 'l', ps[0]), (-1, 'l', ps[1])), None)]))
    for ps in itertools.combinations(pats, 3):
        cands.append(('bundle', [(((-1, 'l', p),), 'b') for p in ps]))
    cands.append(('point + blank', [(((-1, 'l', vals[0]),), None), ((), None)]))
    mem = {}
    for kind, c in cands:
        m = all(verd(c, t, TYl) for t in copoints)
        mem.setdefault(kind, [0, 0])
        mem[kind][0] += 1
        mem[kind][1] += m
    classes = {U(c) for kind, c in cands if kind in ('single', 'bundle')}
    print('   tau=%s: %d tests; co-points %d, all of them the empty test or a cover without blank '
          'stars: %s (covers in the family: %d)' % (G.tname(ty), len(tests), len(copoints), ok_shape, n_covers))
    print('      members among candidates [candidates, members]: %s' % mem)
    print('      distinct unions among members: %d (nonempty subsets of CP: %d)' % (len(classes), 2 ** len(vals) - 1))

# ---------------------------------------------------------------- (4) biorthogonals ----------
print('(4) biorthogonal X^⊥⊥ against the formula, tau = 2x2:')
ty = T22
TYl = {'l': ty}
vals = G.values(ty)
pats = [V('x', ty)] + vals + [pair(V('y', TWO), V('y', TWO)), pair(A_, V('y', TWO)), pair(V('y', TWO), B_)]
# tests: labelled bundles of closed consumers (all nonempty subsets), patterns, +blank
tests = [[]]
for r_ in range(1, len(vals) + 1):
    for cs in itertools.combinations(vals, r_):
        tests.append([(((+1, 'l', c),), 'c' if r_ > 1 else None) for c in cs])
for p in pats:
    tests.append([(((+1, 'l', p),), None)])
tests = tests + [t + [((), None)] for t in tests if t]
pts = []
for r_ in range(1, len(vals) + 1):
    for cs in itertools.combinations(vals, r_):
        pts.append([(((-1, 'l', c),), 'b' if r_ > 1 else None) for c in cs])
for p in pats:
    pts.append([(((-1, 'l', p),), None)])
rng = random.Random(9)
agree = total = 0
for k in range(40):
    X = [[(((-1, 'l', rng.choice(pats)),), None)] for _ in range(rng.randint(1, 2))]
    Xperp = [t for t in tests if all(verd(x, t, TYl) for x in X)]
    W_ = set().union(*[U(x) for x in X])
    for b in pts:
        inside = all(verd(b, t, TYl) for t in Xperp)
        formula = any(U(x) <= U(b) for x in X) and U(b) <= W_
        total += 1
        agree += (inside == formula)
print('   %d of %d (X, b) pairs agree with the formula' % (agree, total))
print('executor disagreements:', dis[0])
