"""VTb c11: which hypotheses of R9 are used? (a) f partial, g exhaustive; (b) g partial, split by
whether g o f is empty; (c) f with fresh outputs but g a single star. Cover counter, K = 2."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, ONE, TWO, SUM, PRD  # noqa: E402

THREE = SUM(ONE, TWO)


def run(M, T, TY):
    r, info = V.verdict(M, T, TY, method='cover', K=2, detail=True)
    return r, info.get('exact') is False and info.get('classes') != 'inf'


def family(label, mk, n=50, k=20, seed=1):
    rng = random.Random(seed)
    st = {}
    for _ in range(n):
        A = rng.choice([TWO, THREE, PRD(TWO, TWO)])
        B = rng.choice([TWO, THREE, PRD(TWO, ONE)])
        C = rng.choice([TWO, THREE])
        f, g = mk(A, B, C, rng)
        gf = R.compose(g, f)[0]
        key = 'composite empty' if not gf[2] else 'composite non-empty'
        f2 = R.relabel(f[2], {'q': 'c'})
        g2 = R.relabel(g[2], {'p': 'd'})
        z = R.fv(B, 'zk')
        K = [[ray(+1, 'c', z), ray(-1, 'd', z)]]
        for _ in range(k):
            T = R.rand_test({'p': (+1, A), 'q': (-1, C)}, rng)
            la = run(f2, K + g2 + T, {'p': A, 'c': B, 'd': B, 'q': C})
            rr = run(gf[2], T, {'p': A, 'q': C})
            if la[1] or rr[1]:
                continue
            s = st.setdefault(key, [0, 0])
            s[0] += 1
            s[1] += la[0] != rr[0]
    print('  %-42s %s' % (label, '; '.join('%s: %d decided, %d disagree' % (kk, *v) for kk, v in sorted(st.items()))))


family('(a) f partial, g exhaustive', lambda A, B, C, rng: (R.rand_arrow(A, B, rng, partial=0.7), R.rand_arrow(B, C, rng)))
family('(b) f exhaustive, g partial', lambda A, B, C, rng: (R.rand_arrow(A, B, rng), R.rand_arrow(B, C, rng, partial=0.7)))
family('(c) f fresh outputs, g one star', lambda A, B, C, rng: (R.rand_arrow(A, B, rng, fresh_out=1.0),
                                                                R.rand_arrow(B, C, rng, steps=0)))
family('(d) f fresh outputs, g a split', lambda A, B, C, rng: (R.rand_arrow(A, B, rng, fresh_out=1.0),
                                                               R.rand_arrow(B, C, rng, steps=2)))
