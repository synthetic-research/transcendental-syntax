"""VDT, claim 4: in the cut delta_A (+) K0 (+) K1 (+) (f par f), the saturated diagrams are the K^2 choices
(k, l) of alternatives, and exactly the K pure ones (k = l) are correct; in f (+) K (+) delta_B the
saturated diagrams are the K chains, all correct. Counted with incorrect diagrams kept."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
from vx import V, ray, ONE, TWO, THREE, Prod  # noqa: E402

rng = random.Random(606)
st = dict(cands=0, bad_par=0, bad_delta=0)
for A, B in [(TWO, TWO), (THREE, TWO), (TWO, THREE), (Prod(TWO, TWO), TWO)]:
    for _ in range(25):
        f = nf.rcand(A, [B], rng, partial=0.3, p_fresh=0.5)
        K = len(f)
        st['cands'] += 1
        # (f par f) o delta_A
        mf = {'i0': '#d0', 'i1': '#d1'}
        X = vx.relabel(vx.delta(A, 'i', '#c0', '#c1'), {}) + \
            [[ray(+1, '#c0', V('z', A)), ray(-1, '#d0', V('z', A))], [ray(+1, '#c1', V('z', A)), ray(-1, '#d1', V('z', A))]] + \
            vx.relabel(vx.par2(f), mf)
        sat, _ = vx.diagrams(X, vx.dualD, VB=12, keep_incorrect=True)
        cor, _ = vx.diagrams(X, vx.dualD, VB=12)
        # keep only the saturated diagrams that contain delta_A (index 0)
        sat = [d for d in sat if 0 in d[0]]
        cor = [d for d in cor if 0 in d[0]]
        if len(sat) != K * K or len(cor) != K:
            st['bad_par'] += 1
            print('  PAR SIDE:', K, len(sat), len(cor), vx.cstr(f))
        # delta_B o f
        Y = vx.relabel(f, {'o': '#c'}) + [[ray(+1, '#c', V('z', B)), ray(-1, '#d', V('z', B))]] + vx.relabel(vx.delta(B), {'i': '#d'})
        sat2, _ = vx.diagrams(Y, vx.dualD, VB=12, keep_incorrect=True)
        cor2, _ = vx.diagrams(Y, vx.dualD, VB=12)
        if len(sat2) != K or len(cor2) != K:
            st['bad_delta'] += 1
            print('  DELTA SIDE:', K, len(sat2), len(cor2), vx.cstr(f))
print(st)
