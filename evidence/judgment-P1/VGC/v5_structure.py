"""VGC v5: R11 (Theorem E) and R14, on my executor.
(1) hom-sets: every total relation realised by a ground labelled bundle; pairwise separated by
    closed probes; counts against (2^|B| - 1)^|A|;
(2) functoriality on random composable ground bundles; terminal object; coproduct beta/eta;
(3) x is not a product: Hom(1, 2x2) and the projections of pair(v,v), pair(v,w);
(4) comonoid laws: Diag, !, and C_c's delta, against 'R_f is a function', members labelled or R_c;
(5) R14 in R_c+ with plain Ex: delta o f and (f par f) o delta in U_c; copy iff fibres <= 1;
    eps o f ~c eps iff exhaustive (R_c-shaped candidates, members and non-members)."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, a, b, pr, UNIT, ONE, TWO, THREE, T22, S, P, inl, inr
rng = random.Random(5150)


def total_rels(A, B):
    VA, VB = X.vals(A), X.vals(B)
    pairs = [(c, d) for c in VA for d in VB]
    out = []
    for bits in itertools.product([0, 1], repeat=len(pairs)):
        R = frozenset(p_ for p_, bt in zip(pairs, bits) if bt)
        if all(any(c == x for x, _ in R) for c in VA):
            out.append(R)
    return out


def probe(c, d):
    return [(((-1, 'p', c),), None), (((+1, 'q', d),), None)]


# (1)
for A, B in [(TWO, TWO), (ONE, T22), (TWO, THREE), (THREE, TWO), (ONE, THREE)]:
    rels = total_rels(A, B)
    sigs = set()
    for R in rels:
        f = VG.ground_bundle(R)
        sig = tuple(X.verdict(f, probe(c, d), {'p': A, 'q': B}) for c in X.vals(A) for d in X.vals(B))
        sigs.add(sig)
    print('(1) %s -> %s: total relations %d, (2^|B|-1)^|A| = %d, distinct closed-probe signatures of their ground bundles %d'
          % (X.tyname(A), X.tyname(B), len(rels), (2 ** len(X.vals(B)) - 1) ** len(X.vals(A)), len(sigs)))

# (2) functoriality, terminal, coproduct
ok = n = 0
R23 = total_rels(TWO, THREE)
R32 = total_rels(THREE, TWO)
for _ in range(200):
    R1, R2 = rng.choice(R23), rng.choice(R32)
    c_, _ = X.compose(VG.ground_bundle(R2), VG.ground_bundle(R1), TWO, THREE, TWO)
    n += 1
    ok += (X.rel(c_) == X.rcomp(R2, R1))
print('(2) functoriality, 200 random composable ground bundles 2 -> 3 -> 2: %d agree with Rel' % ok)
ok = 0
for _ in range(40):
    A = rng.choice([TWO, THREE, T22, S(ONE, TWO)])
    f = VG.candidate(A, ONE, rng, rng.choice(['free', 'rc', 'lab']))
    ok += (X.rel(f) == frozenset((c, UNIT) for c in X.vals(A)))
print('    terminal: members A -> 1 with relation A x 1: %d / 40' % ok)
cop = dict(n=0, beta_l=0, beta_r=0, eta=0)
for _ in range(40):
    A, B, C = rng.choice([TWO, ONE, THREE]), rng.choice([TWO, ONE]), rng.choice([TWO, THREE, T22])
    f = VG.candidate(A, C, rng, rng.choice(['free', 'rc', 'lab']))
    g = VG.candidate(B, C, rng, rng.choice(['free', 'rc', 'lab']))
    # copairing [f, g] : A+B -> C, one bundle (labelled if either side has >= 2 alternatives)
    lab = VG.fresh('CP')
    alts = [(((+1, 'p', inl(next(r[2] for r in s_ if r[1] == 'p'))), next(r for r in s_ if r[1] == 'q')), lab) for s_, _ in f]
    alts += [(((+1, 'p', inr(next(r[2] for r in s_ if r[1] == 'p'))), next(r for r in s_ if r[1] == 'q')), lab) for s_, _ in g]
    if len(alts) == 1:
        alts = [(alts[0][0], None)]
    x1, x2 = var(VG.fresh('j'), A), var(VG.fresh('j'), B)
    inl_ = [(((+1, 'p', x1), (-1, 'q', inl(x1))), None)]
    inr_ = [(((+1, 'p', x2), (-1, 'q', inr(x2))), None)]
    bl, _ = X.compose(alts, inl_, A, S(A, B), C)
    br, _ = X.compose(alts, inr_, B, S(A, B), C)
    cop['n'] += 1
    cop['beta_l'] += (X.rel(bl) == X.rel(f))
    cop['beta_r'] += (X.rel(br) == X.rel(g))
    # eta: any member h : A+B -> C equals [h o inl, h o inr] (relations)
    h = VG.candidate(S(A, B), C, rng, rng.choice(['free', 'rc', 'lab']))
    hl, _ = X.compose(h, inl_, A, S(A, B), C)
    hr, _ = X.compose(h, inr_, B, S(A, B), C)
    rec = frozenset((inl(c), d) for c, d in X.rel(hl)) | frozenset((inr(c), d) for c, d in X.rel(hr))
    cop['eta'] += (rec == X.rel(h))
print('    coproduct:', cop)

# (3) Hom(1, 2x2) and projections
print('(3) |Hom(1, 2x2)| = %d; |Hom(1, 2)|^2 = %d; values of 2^n - 1 for n = 1..5: %s' % (
    len(total_rels(ONE, T22)), len(total_rels(ONE, TWO)) ** 2, [2 ** k - 1 for k in range(1, 6)]))
v, w, u = var('v', TWO), var('w', TWO), var('u', ONE)
pvv = [(((+1, 'p', u), (-1, 'q', pr(v, v))), None)]
pvw = [(((+1, 'p', u), (-1, 'q', pr(v, w))), None)]
x_, y_ = var('x', TWO), var('y', TWO)
pi1 = [(((+1, 'p', pr(x_, y_)), (-1, 'q', x_)), None)]
pi2 = [(((+1, 'p', pr(x_, y_)), (-1, 'q', y_)), None)]
for nm, pp in [('pi1', pi1), ('pi2', pi2)]:
    r1, _ = X.compose(pp, pvv, ONE, T22, TWO)
    r2, _ = X.compose(pp, pvw, ONE, T22, TWO)
    print('    %s o pair(v,v) and %s o pair(v,w): relations equal %s' % (nm, nm, X.rel(r1) == X.rel(r2)))
print('    [-p(*)] + [+q(pair(a,b))]: pair(v,v) %s, pair(v,w) %s' % (
    X.verdict(pvv, probe(UNIT, pr(a, b)), {'p': ONE, 'q': T22}), X.verdict(pvw, probe(UNIT, pr(a, b)), {'p': ONE, 'q': T22})))

# (4) comonoid laws


def fxf(f, A, B):
    """joint refinement f x f at {p: AxA, q: BxB}; labelled iff f has a labelled bundle."""
    alts = []
    labelled = any(l is not None for _, l in f)
    for (s1, _), (s2, _) in itertools.product(f, f):
        m2 = {}
        def ren(t):
            if t[0] == 'var':
                return var(('R', t[1]), t[2])
            return ('fn', t[1], tuple(ren(z) for z in t[2]))
        g1 = next(r[2] for r in s1 if r[1] == 'p')
        o1 = next(r[2] for r in s1 if r[1] == 'q')
        g2 = ren(next(r[2] for r in s2 if r[1] == 'p'))
        o2 = ren(next(r[2] for r in s2 if r[1] == 'q'))
        alts.append(((+1, 'p', pr(g1, g2)), (-1, 'q', pr(o1, o2))))
    lab = VG.fresh('FF') if (labelled and len(alts) >= 2) else None
    return [(s_, lab) for s_ in alts]


def is_function(R, A):
    return all(sum(1 for c2, _ in R if c2 == c) == 1 for c in X.vals(A))


def par_compose_delta(f, A, B):
    """(f par f) o delta_A at {p, q0, q1}, and delta_B o f, by my generic execution."""
    xa = var(VG.fresh('dx'), A)
    dA = [(((+1, 'p', xa), (-1, 'c0', xa), (-1, 'c1', xa)), None)]
    z0, z1 = var(VG.fresh('z'), A), var(VG.fresh('z'), A)
    K = [(((+1, 'c0', z0), (-1, 'd0', z0)), None), (((+1, 'c1', z1), (-1, 'd1', z1)), None)]
    f0 = X.rename_sites(X.relabel(f, 'f0'), {'p': 'd0', 'q': 'q0'})
    f1 = X.rename_sites(X.relabel(f, 'f1'), {'p': 'd1', 'q': 'q1'})
    TY = {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B}
    left, _ = X.execute([(dA, 'D'), (K, 'K'), (f0, 'f0'), (f1, 'f1')], TY, cut_sites=('c0', 'c1', 'd0', 'd1'))
    xb = var(VG.fresh('dy'), B)
    dB = [(((+1, 'd', xb), (-1, 'q0', xb), (-1, 'q1', xb)), None)]
    z = var(VG.fresh('z'), B)
    K2 = [(((+1, 'c', z), (-1, 'd', z)), None)]
    fr = X.rename_sites(X.relabel(f, 'f'), {'q': 'c'})
    right, _ = X.execute([(fr, 'f'), (K2, 'K'), (dB, 'D')], {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B}, cut_sites=('c', 'd'))
    return left, right


def joint(C):
    out = set()
    for s_, _ in C:
        ip = next(k for k, r in enumerate(s_) if r[1] == 'p')
        i0 = next(k for k, r in enumerate(s_) if r[1] == 'q0')
        i1 = next(k for k, r in enumerate(s_) if r[1] == 'q1')
        for tup in X.ground(s_):
            out.add((tup[ip], tup[i0], tup[i1]))
    return frozenset(out)


tab = {}
for it in range(120):
    A, B = rng.choice([TWO, ONE, THREE, S(ONE, TWO)]), rng.choice([TWO, ONE, THREE])
    mode = rng.choice(['free', 'rc', 'lab'])
    f = VG.candidate(A, B, rng, mode)
    R = X.rel(f)
    fn = is_function(R, A)
    xa = var(VG.fresh('g'), A)
    DiagA = [(((+1, 'p', xa), (-1, 'q', pr(xa, xa))), None)]
    xb = var(VG.fresh('g'), B)
    DiagB = [(((+1, 'p', xb), (-1, 'q', pr(xb, xb))), None)]
    l1, _ = X.compose(DiagB, f, A, B, P(B, B))
    l2, _ = X.compose(fxf(f, A, B), DiagA, A, P(A, A), P(B, B))
    diag_nat = X.rel(l1) == X.rel(l2)
    bangB = [(((+1, 'p', var(VG.fresh('g'), B)), (-1, 'q', UNIT)), None)]
    bangA = [(((+1, 'p', var(VG.fresh('g'), A)), (-1, 'q', UNIT)), None)]
    bb, _ = X.compose(bangB, f, A, B, ONE)
    bang_nat = X.rel(bb) == X.rel(bangA)
    left, right = par_compose_delta(f, A, B)
    delta_nat = joint(left) == joint(right)
    sep = None
    if not diag_nat:
        diff = X.rel(l1) ^ X.rel(l2)
        c, d = next(iter(diff))
        sep = X.verdict(l1, probe(c, d), {'p': A, 'q': P(B, B)}) != X.verdict(l2, probe(c, d), {'p': A, 'q': P(B, B)})
    key = ('function' if fn else 'not a function', 'labelled' if any(l is not None for _, l in f) else 'R_c+')
    row = tab.setdefault(key, [0, 0, 0, 0, 0])
    row[0] += 1
    row[1] += diag_nat
    row[2] += bang_nat
    row[3] += delta_nat
    row[4] += bool(sep) if sep is not None else 0
print('(4) comonoid laws: key -> [members, Diag-natural, !-natural, delta-natural (C_c), Diag failures separated by a closed probe]')
for k in sorted(tab):
    print('    ', k, tab[k])

# (5) R14 in R_c+ with plain Ex, R_c-shaped candidates (members and non-members)
st = dict(cands=0, both_in_Uc=0, copy_iff_fibres=0, copy_tests=0, copy_sep_when_equal=0, eps_iff_exh=0,
          eps_tests=0, eps_sep_when_exh=0, members=0)


def candidates_rc(A, B, rng):
    """unlabelled R_c-shaped candidates, partial ones and fresh outputs included."""
    return VG.candidate(A, B, rng, rng.choice(['free', 'rc']), exhaustive=rng.random() < 0.6)


for it in range(100):
    A, B = rng.choice([TWO, ONE, THREE, S(ONE, TWO)]), rng.choice([TWO, ONE, THREE])
    f = candidates_rc(A, B, rng)
    R = X.rel(f)
    exh = all(any(c == x for x, _ in R) for c in X.vals(A))
    fib1 = all(sum(1 for x, _ in R if x == c) <= 1 for c in X.vals(A))
    st['cands'] += 1
    xa = var(VG.fresh('dx'), A)
    # plain execution (sliced=False): in R_c+ the results must be in U_c
    dA = [(((+1, 'p', xa), (-1, 'c0', xa), (-1, 'c1', xa)), None)]
    z0, z1 = var(VG.fresh('z'), A), var(VG.fresh('z'), A)
    K = [(((+1, 'c0', z0), (-1, 'd0', z0)), None), (((+1, 'c1', z1), (-1, 'd1', z1)), None)]
    f0 = X.rename_sites(f, {'p': 'd0', 'q': 'q0'})
    f1 = X.rename_sites(f, {'p': 'd1', 'q': 'q1'})
    TY = {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B}
    left, _ = X.execute([(dA, 'D'), (K, 'K'), (f0, 'f0'), (f1, 'f1')], TY, cut_sites=('c0', 'c1', 'd0', 'd1'), sliced=False)
    xb = var(VG.fresh('dy'), B)
    dB = [(((+1, 'd', xb), (-1, 'q0', xb), (-1, 'q1', xb)), None)]
    z = var(VG.fresh('z'), B)
    K2 = [(((+1, 'c', z), (-1, 'd', z)), None)]
    right, _ = X.execute([(X.rename_sites(f, {'q': 'c'}), 'f'), (K2, 'K'), (dB, 'D')],
                         {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B}, cut_sites=('c', 'd'), sliced=False)
    TYo = {'p': A, 'q0': B, 'q1': B}
    inU = X.Union([(left, 'M')], TYo).check() and X.Union([(right, 'M')], TYo).check()
    st['both_in_Uc'] += inU
    eqrel = joint(left) == joint(right)
    st['copy_iff_fibres'] += (eqrel == fib1)
    # unlabelled tests at {p, q0, q1}
    for _ in range(5):
        T = VG.point(A, rng, 'p', bundle=0.0)
        for q in ('q0', 'q1'):
            k = rng.random()
            if k < 0.5:
                T.append((((+1, q, VG.rterm(B, rng, {}, prefix='c')),), None))
        if rng.random() < 0.3:
            T.append(((), None))
        v1 = X.verdict(left, T, TYo, method='shadow')
        v2 = X.verdict(right, T, TYo, method='shadow')
        st['copy_tests'] += 1
        if eqrel and v1 != v2:
            st['copy_sep_when_equal'] += 1
    # eps o f against eps_A at {p}
    epsB = [(((+1, 'd', var(VG.fresh('e'), B)),), None)]
    z = var(VG.fresh('z'), B)
    ef, _ = X.execute([(X.rename_sites(f, {'q': 'c'}), 'f'), ([(((+1, 'c', z), (-1, 'd', z)), None)], 'K'), (epsB, 'E')],
                      {'p': A, 'c': B, 'd': B}, cut_sites=('c', 'd'), sliced=False)
    epsA = [(((+1, 'p', var(VG.fresh('e'), A)),), None)]
    dom = frozenset(x for x, _ in R)
    seps = 0
    for c in X.vals(A):
        for extra in ([], [((), None)]):
            T = [(((-1, 'p', c),), None)] + extra
            seps += (X.verdict(ef, T, {'p': A}) != X.verdict(epsA, T, {'p': A}))
    for _ in range(4):
        T = VG.point(A, rng, 'p', bundle=0.0) + ([((), None)] if rng.random() < 0.4 else [])
        seps += (X.verdict(ef, T, {'p': A}, method='shadow') != X.verdict(epsA, T, {'p': A}, method='shadow'))
    st['eps_iff_exh'] += ((seps == 0) == exh)
    st['members'] += exh
print('(5) R14, plain Ex, R_c-shaped candidates:', st)
