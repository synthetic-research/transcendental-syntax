"""VGC v3: R8 (Theorem B), the closure principle, on my executor (Ex_sl by diagram enumeration,
verdicts by my shadow-first counter, cross-checked by my brute counter on small unions).
(B1) absolute points; (B2) arrows with cyclic tests; (B*) two probes of the general form:
  (i)  a union whose components are realisable trees, where Ex_sl's singleton classes are
       re-inferred by R_c into a split that the unexecuted union does not have;
  (ii) a test linked to an unrealisable component whose class counts still agree."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, a, b, pr, UNIT, ONE, TWO, THREE, T22, S
G = BR.G
rng = random.Random(2811)
TYS = [ONE, TWO, THREE, T22, S(ONE, TWO)]


def guards_met(pt, f):
    n = 0
    for (s1, _) in pt:
        for (s2, _) in f:
            gp = next(r[2] for r in s2 if r[1] == 'p' and r[0] > 0)
            n += X.unifiable(s1[0][2], gp)
    return n


def kind(pt):
    if len(pt) > 1:
        return 'bundle'
    t = pt[0][0][0][2]
    occ = X.var_occ(t, [])
    if not occ:
        return 'closed'
    names = [n for n, _ in occ]
    return 'correlated' if len(set(names)) < len(names) else 'generic/partial'


# ---------------------------------------------------------------- (B1)
tab = {}
for it in range(700):
    A, B = rng.choice(TYS), rng.choice(TYS)
    exh = rng.random() < 0.7
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc', 'lab']), exhaustive=exh)
    pt = VG.point(A, rng, 'pt', bundle=0.35)
    sl, _ = X.apply(f, pt, A, B, sliced=True)
    pl, _ = X.apply(f, pt, A, B, sliced=False)
    gm = guards_met(pt, f)
    key = ('exh' if exh else 'partial', '0' if gm == 0 else ('1' if gm == 1 else '>=2'), kind(pt))
    row = tab.setdefault(key, [0, 0, 0, 0])
    for _ in range(4):
        T = VG.test_q(B, rng)
        z = var(VG.fresh('kz'), A)
        K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
        lhs = X.verdict(f, X.relabel(pt, 'a') + K + T, {'pt': A, 'p': A, 'q': B}, method='shadow')
        rs = X.verdict(sl, T, {'q': B}, method='shadow')
        rp = X.verdict(pl, T, {'q': B}, method='shadow')
        if 'unknown' in (lhs, rs, rp):
            row[3] += 1
            continue
        row[0] += 1
        row[1] += (lhs != rs)
        row[2] += (lhs != rp)
print('(B1) key -> [decided tests, disagreements under Ex_sl, under plain Ex, unknown]')
tot = [0, 0, 0, 0]
for k in sorted(tab):
    print('   %-40s %s' % (k, tab[k]))
    tot = [x + y for x, y in zip(tot, tab[k])]
print('   total', tot)

# ---------------------------------------------------------------- (B2)
st = dict(pairs=0, tests=0, cyclic=0, dis_fg=0, dis_comp=0, dis_plain=0, plain_outside=0, unknown=0, brute_checked=0, brute_dis=0)
for it in range(160):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc', 'lab']))
    g = VG.candidate(B, C, rng, rng.choice(['free', 'rc', 'lab']))
    gf, _ = X.compose(g, f, A, B, C)
    gfp, _ = X.compose(g, f, A, B, C, sliced=False)
    st['pairs'] += 1
    fr = X.rename_sites(X.relabel(f, 'f'), {'q': 'c'})
    gr = X.rename_sites(X.relabel(g, 'g'), {'p': 'd'})
    z = var(VG.fresh('kz'), B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TYc = {'p': A, 'c': B, 'd': B, 'q': C}
    for _ in range(6):
        T = VG.test_pq(A, C, rng, relay=0.3)
        st['tests'] += 1
        st['cyclic'] += any(len(s_) == 2 for s_, _ in T)
        v1 = X.verdict(fr, K + gr + T, TYc, method='shadow')
        v2 = X.verdict(gr, fr + K + T, TYc, method='shadow')
        v3 = X.verdict(gf, T, {'p': A, 'q': C}, method='shadow')
        v4 = X.verdict(gfp, T, {'p': A, 'q': C}, method='shadow')
        if 'unknown' in (v1, v2, v3, v4):
            st['unknown'] += 1
            continue
        st['dis_fg'] += (v1 != v2)
        st['dis_comp'] += (v1 != v3)
        st['dis_plain'] += (v1 != v4)
        if len(gf) <= 6 and len(f) * len(g) <= 12:
            b1 = X.verdict(gr, fr + K + T, TYc, VB=8)
            b3 = X.verdict(gf, T, {'p': A, 'q': C}, VB=8)
            if 'unknown' not in (b1, b3):
                st['brute_checked'] += 1
                st['brute_dis'] += (b1 != v2) + (b3 != v3)
print('(B2) members f, g; tests at {p, q}:', st)

# ---------------------------------------------------------------- (B*) (i)
u, w, x_, y_ = var('u', TWO), var('w', TWO), var('x', TWO), var('y', TWO)
L = [(((+1, 'd', u), (-1, 'e', a), (-1, 'g', a)), 'L1'), (((+1, 'd', u), (-1, 'e', b), (-1, 'g', b)), 'L1')]
N = [(((+1, 'g', a),), None)]
sig = [(((+1, 'd', w), (-1, 'f', w)), None)]
Phi = L + N + sig
T = [(((+1, 'e', x_), (+1, 'f', y_)), None)]
TY = {'d': TWO, 'e': TWO, 'g': TWO, 'f': TWO}
print('(B*)(i) Phi =', X.show_c(Phi))
U = X.Union([(Phi, 'M')], TY)
print('   Phi in U_c^nd:', U.check(), U.why, '; its vertices:', sorted(set(map(repr, U.vertex))))
print('   Phi + T, T =', X.show_c(T), ':', X.verdict(Phi, T, TY, detail=True), '(brute)',
      X.verdict(Phi, T, TY, detail=True, method='shadow'), '(shadow)')
ex, info = X.execute([(Phi, 'M')], TY, sliced=True)
print('   Ex_sl(Phi) =', X.show_c(ex), info)
print('   Ex_sl(Phi) + T:', X.verdict(ex, T, TY, detail=True))
gex, ginfo = G.ex_sl([(BR.c_to_g(Phi), 'M')], BR.TY_to_g(TY))
print('   gcx: Ex_sl(Phi) =', G.cstr(gex), ginfo, '; gcx verdicts: Phi+T', G.verdict(BR.c_to_g(Phi), BR.c_to_g(T), BR.TY_to_g(TY), detail=True),
      '; Ex_sl(Phi)+T', G.verdict(gex, BR.c_to_g(T), BR.TY_to_g(TY), detail=True))
# repaired: label every class, singletons included
exr = [(st_, 'R%d' % i) for i, (st_, lab) in enumerate(ex)] if all(l is None for _, l in ex) else ex
print('   repair (every class labelled): Ex_sl\'(Phi) =', X.show_c(exr), '; + T:', X.verdict(exr, T, TY, detail=True))

# ---------------------------------------------------------------- (B*) (ii)
# component C: point a against f = [+p(b), -q1(x)] (meets no guard: unrealisable), free port (q1, -)
# component C2: point a against f2 = [+p2(y), -q3(b)] (realisable), free port (q3, -)
Cc = [(((-1, 'pt', a),), None), (((+1, 'pt', var('z1', TWO)), (-1, 'p', var('z1', TWO))), None),
      (((+1, 'p', b), (-1, 'q1', var('o1', TWO))), None)]
C2 = [(((-1, 'pt2', a),), None), (((+1, 'pt2', var('z2', TWO)), (-1, 'p2', var('z2', TWO))), None),
      (((+1, 'p2', var('o2', TWO)), (-1, 'q3', b)), None)]
TY2 = {'pt': TWO, 'p': TWO, 'q1': TWO, 'pt2': TWO, 'p2': TWO, 'q3': TWO}
Phi2 = Cc + C2
T2 = [(((+1, 'q1', var('t1', TWO)), (+1, 'q3', a)), None), ((), None)]
ex2, _ = X.execute([(Phi2, 'M')], TY2, sliced=True)
print('(B*)(ii) Phi2 =', X.show_c(Phi2))
print('   T2 =', X.show_c(T2), '; Phi2 + T2:', X.verdict(Phi2, T2, TY2, detail=True), '; Ex_sl(Phi2) =', X.show_c(ex2),
      '; Ex_sl(Phi2) + T2:', X.verdict(ex2, T2, TY2, detail=True))
T3 = [(((+1, 'q1', var('t1', TWO)),), None)]
print('   but T3 =', X.show_c(T3), ': Phi2 + T3:', X.verdict(Phi2, T3, TY2, detail=True), '; Ex_sl(Phi2) + T3:',
      X.verdict(ex2, T3, TY2, detail=True))
