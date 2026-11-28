"""GC g4 (gate C3(b)): the closure principle under Ex_sl, against plain Ex.
(B1) absolute points: f |- (a + K + T)  <=>  Ex(a + K + f) |- T, for random single-leaf
     candidates f, random typed points a at 'pt' (closed, generic, partial, correlated; single
     stars or labelled bundles of points), and random typed interface tests T at {q}.  Tabulated by
     the number of guards of f the point meets (0, 1, >= 2).
(B2) arrows: f |- (K + g + T)  <=>  (g o f) |- T for random members f, g and random typed interface
     tests T at {p, q} (including relay stars, i.e. cyclic components).
Every verdict on gcx and on vtbnd (cover counter); disagreements between executors are counted.
Evidence only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import gchelp as H
import bridge as BR
from gcx import TWO, THREE, T22, ONE, SUM

TYS = [TWO, THREE, T22, SUM(ONE, TWO)]
exec_dis = [0]
nonexact = [0]


def verd(M, T, TY):
    g = G.verdict(M, T, TY)
    w, wi = BR.wverdict(M, T, TY, method='cover', K=4)
    if not wi.get('exact', True):
        nonexact[0] += 1
    if g == 'unknown':
        return None
    if g != w:
        exec_dis[0] += 1
        print('EXECUTOR DISAGREEMENT', G.cstr(M), '|', G.cstr(T), g, w, wi)
    return g


def guards_met(f, a):
    n = 0
    for st, lab in f:
        pi = [r[2] for r in st if r[1] == 'p'][0]
        if any(G.unifiable(pi, s[0][2]) for s, _ in a):
            n += 1
    return n


def point_kind(a):
    if len(a) > 1:
        return 'bundle'
    t = a[0][0][0][2]
    vs = G.occs(t)
    if not vs:
        return 'closed'
    if len(vs) != len(set(vs)):
        return 'correlated'
    return 'generic/partial'


rng = random.Random(281128)
tab = {}
for k in range(220):
    A, B = rng.choice(TYS), rng.choice(TYS)
    exh = rng.random() < 0.8
    f = R.rand_candidate(A, B, rng, mode='mixed', exhaustive=exh)
    for _ in range(4):
        a = R.rand_point(A, rng, site='pt', bundle=0.3)
        m = guards_met(f, a)
        mk = '0' if m == 0 else ('1' if m == 1 else '>=2')
        z = G.V('zz%d' % k, A)
        K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
        sl, _ = G.apply_point(f, a, A, B, slice_=True)
        pl, _ = G.apply_point(f, a, A, B, slice_=False)
        wsl, wi = H.wapply(f, a, A, B)
        assert G.canon_ps(wsl) == G.canon_ps(sl)
        # image instance set = relational image (Theorem C)
        if sl:
            img = G.point_set(sl)
            Rf = G.arrow_rel(f, A, B)
            U = G.point_set(a)
            assert img == frozenset(d for (c, d) in Rf if c in U), 'image mismatch'
        for _ in range(5):
            T = R.rand_test_q(B, rng)
            left = verd(f, a + K + T, {'pt': A, 'p': A, 'q': B})
            rs = verd(sl, T, {'q': B})
            rp = verd(pl, T, {'q': B})
            if None in (left, rs, rp):
                continue
            key = (('exh' if exh else 'partial'), mk, point_kind(a))
            c = tab.setdefault(key, [0, 0, 0])
            c[0] += 1
            c[1] += (left != rs)
            c[2] += (left != rp)
print('(B1) absolute points.  key: (f exhaustive?, guards met, point kind) -> '
      '[decided tests, disagreements under Ex_sl, disagreements under plain Ex]')
tot = [0, 0, 0]
for key in sorted(tab):
    print('   %-40s %s' % (key, tab[key]))
    for i in range(3):
        tot[i] += tab[key][i]
print('   total', tot)

# ---------------------------------------------------------------- (B2) arrows ----------------
rng = random.Random(11281128)
b2 = dict(pairs=0, tests=0, dis_sl=0, dis_plain=0, cyclic_tests=0, dis_sl_cyclic=0, middle_dis=0)
for k in range(150):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = R.rand_candidate(A, B, rng, mode='mixed')
    g = R.rand_candidate(B, C, rng, mode='mixed')
    b2['pairs'] += 1
    gf, _ = G.compose(g, f, A, B, C)
    gfp, _ = G.compose(g, f, A, B, C, slice_=False)
    fr = G.relabel_sites(f, {'q': 'c'})
    gr = G.relabel_sites(g, {'p': 'd'})
    z = G.V('zk%d' % k, B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TYall = {'p': A, 'c': B, 'd': B, 'q': C}
    for _ in range(6):
        T = R.rand_test_pq(A, C, rng)
        left = verd(fr, K + gr + T, TYall)
        mid = verd(gr, fr + K + T, TYall)
        right = verd(gf, T, {'p': A, 'q': C})
        rp = verd(gfp, T, {'p': A, 'q': C})
        if None in (left, right, rp, mid):
            continue
        b2['tests'] += 1
        b2['middle_dis'] += (left != mid)
        cyc = any(len(st) == 2 for st, _ in T)
        b2['cyclic_tests'] += cyc
        b2['dis_sl'] += (left != right)
        b2['dis_sl_cyclic'] += (cyc and left != right)
        b2['dis_plain'] += (left != rp)
print('(B2) arrows (members f, g; tests at {p, q}):')
for k, v in b2.items():
    print('   %-16s %s' % (k, v))
print('executor disagreements:', exec_dis[0], '; VTb cover verdicts bounded (non-exact):', nonexact[0])
