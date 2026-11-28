"""VGC v0b: my two counters against each other (brute diagram enumeration vs shadow-first
enumeration) and against gcx, on random small candidates and tests at {p, q}, cyclic ones included."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import ONE, TWO, THREE, T22, S
G = BR.G
rng = random.Random(99)
TYS = [ONE, TWO, THREE, T22, S(ONE, TWO)]
st = dict(n=0, brute_eq_shadow=0, brute_unknown=0, shadow_unknown=0, gcx_eq=0, gcx_cmp=0, count_eq=0, count_cmp=0,
          cyclic=0, passes=0)
bad = []
t0 = time.time()
for i in range(500):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc', 'lab']), exhaustive=rng.random() < 0.8)
    T = VG.test_pq(A, B, rng)
    TY = {'p': A, 'q': B}
    vb, ib = X.verdict(f, T, TY, VB=8, detail=True)
    vs, is_ = X.verdict(f, T, TY, VB=8, detail=True, method='shadow')
    g = G.verdict(BR.c_to_g(f), BR.c_to_g(T), BR.TY_to_g(TY))
    st['n'] += 1
    st['cyclic'] += any(len(s_) == 2 for s_, _ in T)
    st['brute_unknown'] += (vb == 'unknown')
    st['shadow_unknown'] += (vs == 'unknown')
    st['brute_eq_shadow'] += (vb == vs)
    if vb != vs:
        bad.append(('b/s', X.show_c(f), X.show_c(T), ib, is_))
    if 'classes' in ib and 'classes' in is_ and not ib['overflow'] and not is_['overflow']:
        st['count_cmp'] += 1
        st['count_eq'] += (ib['classes'] == is_['classes'])
    if vs != 'unknown':
        st['gcx_cmp'] += 1
        st['gcx_eq'] += (vs == g)
        if vs != g:
            bad.append(('gcx', X.show_c(f), X.show_c(T), is_, g))
    st['passes'] += (vs is True)
print(st, 'time %.1fs' % (time.time() - t0))
print('problems:', len(bad))
for x in bad[:10]:
    print('  ', x)
