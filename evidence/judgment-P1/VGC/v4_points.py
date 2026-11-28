"""VGC v4: R9 (Theorem C), points and correlation, on my executor.
(1) a ~ b iff U(a) = U(b) at {l}; (2) inst(s) vs inst(decorrelation); (3) U(Ex_sl(a+K+f)) = R_f[U(a)];
(4) co-points and points of tau = 2 and 2x2 in U_c^nd over enumerated families (my own families);
(5) the biorthogonal formula on random X against a complete family of tests (by my classification)."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, a, b, pr, UNIT, ONE, TWO, THREE, T22, S, inl, inr
rng = random.Random(1717)
TYS = [TWO, THREE, T22, S(ONE, TWO)]


def tests_l(tau, rng, n):
    out = []
    for _ in range(n):
        T = VG.consumer(tau, rng, 'l')
        if rng.random() < 0.3:
            T.append(((), None))
        if rng.random() < 0.1:
            T.append((((-1, 'l', VG.rterm(tau, rng, {}, prefix='m')),), None))
        out.append(T)
    return out


def pt(t, lab=None):
    return [(((-1, 'l', t),), lab)]


def bundle_of(ts):
    lab = VG.fresh('B')
    return [(((-1, 'l', t),), lab) for t in ts]


# (1)
st = dict(eq_pairs=0, eq_tests=0, eq_sep=0, unknown=0, diff_pairs=0, diff_sep=0)
for it in range(120):
    tau = rng.choice(TYS)
    t = VG.rterm(tau, rng, {}, pvar=0.5, prefix='s')
    A1 = pt(t)
    U1 = X.instset(t)
    # equal-U partner: the labelled bundle of closed instances (or the single closed point)
    cl = sorted(U1, key=repr)
    A2 = bundle_of(cl) if len(cl) >= 2 else pt(cl[0])
    st['eq_pairs'] += 1
    for T in tests_l(tau, rng, 12):
        v1 = X.verdict(A1, T, {'l': tau}, method='shadow')
        v2 = X.verdict(A2, T, {'l': tau}, method='shadow')
        st['eq_tests'] += 1
        if 'unknown' in (v1, v2):
            st['unknown'] += 1
        else:
            st['eq_sep'] += (v1 != v2)
    # different-U partner
    t2 = VG.rterm(tau, rng, {}, pvar=0.5, prefix='s')
    if X.instset(t2) != U1:
        st['diff_pairs'] += 1
        c = next(iter(X.instset(t2) ^ U1))
        T = [(((+1, 'l', c),), None)]
        st['diff_sep'] += (X.verdict(A1, T, {'l': tau}) != X.verdict(pt(t2), T, {'l': tau}))
print('(1) points at {l}:', st)

# (2) correlated vs decorrelated


def decorrelate(t, seen):
    if t[0] == 'var':
        if t[1] in seen:
            return var(VG.fresh(t[1] + '_'), t[2])
        seen.add(t[1])
        return t
    return ('fn', t[1], tuple(decorrelate(x, seen) for x in t[2]))


tab = {}
for it in range(400):
    tau = rng.choice([T22, P2 := X.P(TWO, THREE), X.P(S(ONE, ONE), ONE), X.P(X.P(TWO, ONE), TWO), X.P(X.P(ONE, ONE), X.P(ONE, ONE))])
    sc = {}
    t = VG.rterm(tau, rng, sc, pvar=0.55, prefix='r')
    occ = X.var_occ(t, [])
    names = [n for n, _ in occ]
    rep = {n for n in names if names.count(n) > 1}
    if not rep:
        continue
    d = decorrelate(t, set())
    big = any(len(X.vals(s)) >= 2 for n, s in occ if n in rep)
    same = X.instset(t) == X.instset(d)
    sub = X.instset(t) <= X.instset(d)
    sep = None
    if not same:
        c = next(iter(X.instset(d) - X.instset(t)))
        sep = X.verdict(pt(t), [(((+1, 'l', c),), None)], {'l': tau}) != X.verdict(pt(d), [(((+1, 'l', c),), None)], {'l': tau})
    else:
        sep = any(X.verdict(pt(t), T, {'l': tau}, method='shadow') != X.verdict(pt(d), T, {'l': tau}, method='shadow')
                  for T in tests_l(tau, rng, 10))
    key = ('subset' if sub else 'NOT SUBSET', 'equal' if same else 'differ', 'repeated var >=2 values' if big else 'one-valued repeats',
           'separated' if sep else 'not separated')
    tab[key] = tab.get(key, 0) + 1
print('(2) correlated terms and their decorrelations:')
for k in sorted(tab):
    print('    ', k, tab[k])
v, w = var('v', TWO), var('w', TWO)
print('    par-points: [-p0(v), -p1(v)] vs [-p0(v), -p1(w)] against [+p0(a)] + [+p1(b)]:',
      X.verdict([(((-1, 'p0', v), (-1, 'p1', v)), None)], [(((+1, 'p0', a),), None), (((+1, 'p1', b),), None)], {'p0': TWO, 'p1': TWO}),
      X.verdict([(((-1, 'p0', v), (-1, 'p1', w)), None)], [(((+1, 'p0', a),), None), (((+1, 'p1', b),), None)], {'p0': TWO, 'p1': TWO}))

# (3) U(Ex_sl(a+K+f)) = R_f[U(a)]
ok = n = 0
for it in range(150):
    A, B = rng.choice(TYS + [ONE]), rng.choice(TYS + [ONE])
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc', 'lab']), exhaustive=rng.random() < 0.8)
    p_ = VG.point(A, rng, 'pt', bundle=0.35)
    sl, _ = X.apply(f, p_, A, B)
    Ua = set()
    for s_, _ in p_:
        Ua |= X.instset(s_[0][2])
    img = frozenset(d for (c, d) in X.rel(f) if c in Ua)
    got = X.pointset(sl) if sl else frozenset()
    n += 1
    ok += (got == img)
print('(3) U(Ex_sl(a+K+f)) = R_f[U(a)]: %d / %d' % (ok, n))

# (4) co-points and points at tau = 2 and 2x2


def all_subsets(V):
    out = []
    for r in range(1, len(V) + 1):
        out += list(itertools.combinations(V, r))
    return out


for tau in (TWO, T22):
    V = X.vals(tau)
    # points: single stars of every term to depth 2 with variables, and labelled bundles of closed values
    terms = set()
    pool = {TWO: ['x', 'y'], ONE: ['u'], T22: ['z']}

    def terms_of(ty, dep):
        out = [var(n_, ty) for n_ in pool.get(ty, [])]
        if dep == 0:
            return out
        if ty == ONE:
            return out + [UNIT]
        if ty[0] == 'S':
            return out + [inl(t_) for t_ in terms_of(ty[1], dep - 1)] + [inr(t_) for t_ in terms_of(ty[2], dep - 1)]
        return out + [pr(s_, t_) for s_ in terms_of(ty[1], dep - 1) for t_ in terms_of(ty[2], dep - 1)]
    pts = [pt(t_) for t_ in terms_of(tau, 3)] + [bundle_of(list(s_)) for s_ in all_subsets(V) if len(s_) >= 2]
    # tests: my family
    fam = [[]]
    gterms = terms_of(tau, 3)
    for g in gterms:
        fam.append([(((+1, 'l', g),), None)])
        fam.append([(((+1, 'l', g),), None), ((), None)])
    for s_ in all_subsets(V):
        fam.append([(((+1, 'l', c),), 'C') for c in s_])
        fam.append([(((+1, 'l', c),), 'C') for c in s_] + [((), None)])
        if len(s_) >= 2:
            fam.append([(((+1, 'l', c),), None) for c in s_])        # inferred split of closed guards
    fam.append([((), None)])
    fam.append([(((-1, 'l', V[0]),), None)])
    fam.append([(((+1, 'l', V[0]), (+1, 'l', V[-1])), None)])
    fam.append([(((+1, 'l', V[0]),), 'C'), (((+1, 'l', var('e', tau)),), 'C')])
    copts = []
    for T in fam:
        if all(X.verdict(P_, T, {'l': tau}, method='shadow') is True for P_ in pts):
            copts.append(T)

    def is_cover(T):
        if not T:
            return True
        if any(len(s_) != 1 or s_[0][0] != +1 for s_, _ in T):
            return False
        Ug = set()
        for s_, _ in T:
            Ug |= X.instset(s_[0][2])
        return Ug == set(V)
    print('(4) tau = %s: %d points, %d tests; co-points %d; all are the empty test or a cover without blank stars: %s'
          % (X.tyname(tau), len(pts), len(fam), len(copts), all(is_cover(T) for T in copts)))
    # members among candidate point-like constellations
    cands = {'single': [pt(t_) for t_ in terms_of(tau, 2)],
             'bundle': [bundle_of(list(s_)) for s_ in all_subsets(V) if len(s_) >= 2],
             'two unlabelled': [[(((-1, 'l', V[i]),), None), (((-1, 'l', V[j]),), None)] for i, j in itertools.combinations(range(len(V)), 2)],
             'two-ray star': [[(((-1, 'l', V[i]), (-1, 'l', V[j])), None)] for i, j in itertools.combinations(range(len(V)), 2)],
             'point + blank': [pt(V[0]) + [((), None)]],
             'producer + consumer': [[(((-1, 'l', V[0]),), None), (((+1, 'l', V[-1]),), None)]]}
    res = {}
    classes = set()
    for k, cs in cands.items():
        m = 0
        for C in cs:
            if all(X.verdict(C, T, {'l': tau}, method='shadow') is True for T in copts):
                m += 1
                classes.add(X.pointset(C))
        res[k] = [len(cs), m]
    print('      members among candidates [candidates, members]:', res, '; distinct U among members:', len(classes),
          '(2^|V| - 1 = %d)' % (2 ** len(V) - 1))

# (5) biorthogonal formula, tau = 2x2, against the complete test family {empty} + {G, G + []}, G any nonempty subset
tau = T22
V = X.vals(tau)
fam = [[]]
for s_ in all_subsets(V):
    fam.append([(((+1, 'l', c),), 'C') for c in s_])
    fam.append([(((+1, 'l', c),), 'C') for c in s_] + [((), None)])
ok = n = 0
for it in range(60):
    Xs = [pt(VG.rterm(tau, rng, {}, pvar=0.5, prefix='x')) for _ in range(rng.randint(1, 3))]
    Xperp = [T for T in fam if all(X.verdict(x_, T, {'l': tau}) is True for x_ in Xs)]
    UX = [X.pointset(x_) for x_ in Xs]
    for _ in range(6):
        bpt = pt(VG.rterm(tau, rng, {}, pvar=0.5, prefix='y')) if rng.random() < 0.6 else bundle_of(rng.sample(V, rng.randint(2, 4)))
        Ub = X.pointset(bpt)
        member = all(X.verdict(bpt, T, {'l': tau}) is True for T in Xperp)
        formula = any(u <= Ub for u in UX) and Ub <= frozenset().union(*UX)
        n += 1
        ok += (member == formula)
print('(5) biorthogonal formula: %d / %d (X, b) pairs agree' % (ok, n))
