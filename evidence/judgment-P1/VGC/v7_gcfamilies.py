"""VGC v7: GC's own g4 test families (GC's generator gcgen.py, GC's seeds, from my copy gc_copy/)
run through MY executor: my Ex_sl and plain Ex (diagram enumeration), my verdicts (shadow-first
counter, brute counter where the union is small), against gcx's verdicts and Ex_sl."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
G = BR.G
import gcgen as R
from gcx import TWO, THREE, T22, ONE, SUM

TYS = [TWO, THREE, T22, SUM(ONE, TWO)]
cmp_ = dict(verdicts=0, mine_vs_gcx_dis=0, mine_unknown=0, gcx_unknown=0, brute_checked=0, brute_dis=0,
            exsl_ps_dis=0, exsl_n=0)


def mine(M, T, TY):
    Mm, Tm, TYm = BR.c_from_g(M), BR.c_from_g(T), BR.TY_from_g(TY)
    v = X.verdict(Mm, Tm, TYm, VB=8, method='shadow')
    g = G.verdict(M, T, TY)
    cmp_['verdicts'] += 1
    if v == 'unknown':
        cmp_['mine_unknown'] += 1
        return None
    if g == 'unknown':
        cmp_['gcx_unknown'] += 1
    elif g != v:
        cmp_['mine_vs_gcx_dis'] += 1
        print('DISAGREEMENT', G.cstr(M), '|', G.cstr(T), v, g)
    if sum(len(C) for C in (Mm, Tm)) <= 9 and cmp_['brute_checked'] < 3000:
        vb = X.verdict(Mm, Tm, TYm, VB=8)
        if vb != 'unknown':
            cmp_['brute_checked'] += 1
            cmp_['brute_dis'] += (vb != v)
    return v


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
        Am, Bm = BR.ty_from_g(A), BR.ty_from_g(B)
        slm, _ = X.apply(BR.c_from_g(f), BR.c_from_g(a), Am, Bm, sliced=True)
        plm, _ = X.apply(BR.c_from_g(f), BR.c_from_g(a), Am, Bm, sliced=False)
        slg, _ = G.apply_point(f, a, A, B, slice_=True)
        cmp_['exsl_n'] += 1
        cmp_['exsl_ps_dis'] += (X.ps(slm) != X.ps(BR.c_from_g(slg)))
        sl, pl = BR.c_to_g(slm), BR.c_to_g(plm)
        for _ in range(5):
            T = R.rand_test_q(B, rng)
            left = mine(f, a + K + T, {'pt': A, 'p': A, 'q': B})
            rs = mine(sl, T, {'q': B})
            rp = mine(pl, T, {'q': B})
            if None in (left, rs, rp):
                continue
            key = (('exh' if exh else 'partial'), mk, point_kind(a))
            c = tab.setdefault(key, [0, 0, 0])
            c[0] += 1
            c[1] += (left != rs)
            c[2] += (left != rp)
print('(B1) on GC families, my executor.  key -> [decided, disagreements under my Ex_sl, under my plain Ex]')
tot = [0, 0, 0]
for key in sorted(tab):
    print('   %-40s %s' % (key, tab[key]))
    tot = [x + y for x, y in zip(tot, tab[key])]
print('   total', tot)

rng = random.Random(11281128)
b2 = dict(pairs=0, tests=0, dis_sl=0, dis_plain=0, cyclic_tests=0, dis_sl_cyclic=0, middle_dis=0, exsl_ps_dis=0)
for k in range(150):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = R.rand_candidate(A, B, rng, mode='mixed')
    g = R.rand_candidate(B, C, rng, mode='mixed')
    b2['pairs'] += 1
    Am, Bm, Cm = BR.ty_from_g(A), BR.ty_from_g(B), BR.ty_from_g(C)
    gfm, _ = X.compose(BR.c_from_g(g), BR.c_from_g(f), Am, Bm, Cm)
    gfpm, _ = X.compose(BR.c_from_g(g), BR.c_from_g(f), Am, Bm, Cm, sliced=False)
    gfg, _ = G.compose(g, f, A, B, C)
    b2['exsl_ps_dis'] += (X.ps(gfm) != X.ps(BR.c_from_g(gfg)))
    gf, gfp = BR.c_to_g(gfm), BR.c_to_g(gfpm)
    fr = G.relabel_sites(f, {'q': 'c'})
    gr = G.relabel_sites(g, {'p': 'd'})
    z = G.V('zk%d' % k, B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TYall = {'p': A, 'c': B, 'd': B, 'q': C}
    for _ in range(6):
        T = R.rand_test_pq(A, C, rng)
        left = mine(fr, K + gr + T, TYall)
        mid = mine(gr, fr + K + T, TYall)
        right = mine(gf, T, {'p': A, 'q': C})
        rp = mine(gfp, T, {'p': A, 'q': C})
        if None in (left, right, rp, mid):
            continue
        b2['tests'] += 1
        b2['middle_dis'] += (left != mid)
        cyc = any(len(st) == 2 for st, _ in T)
        b2['cyclic_tests'] += cyc
        b2['dis_sl'] += (left != right)
        b2['dis_sl_cyclic'] += (cyc and left != right)
        b2['dis_plain'] += (left != rp)
print('(B2) on GC families, my executor:', b2)
print('comparison with gcx:', cmp_)
