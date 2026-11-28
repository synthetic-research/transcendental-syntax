"""k1: TFa's Theorem 1 (instance-set semantics at a type's own site) at compound types with N
components, on both executors.  This is what the extension of SC's C1-C2 from N to the types of
M_c^N rests on (with TFa's Lemmas A-C).  Evidence only.

Points [-l(t)]: closed values (numerals <= 2), the generic point, partial points, correlated points
(a variable shared across positions, e.g. pair(v, v) at N x N, pair(v, s(v))).
Tests (G, k): G a set of <= 3 pairwise non-unifiable typed guards (random patterns and random
exhaustive splits), k in {0, 1, 2} blank stars.
Prediction: pass iff (G empty and k = 0) or (G non-empty, k = 0 and t unifies with a guard) or
(G non-empty, k = 1 and t unifies with no guard).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib_vik import *  # noqa: F401,F403

T0 = time.time()
rng = random.Random(77)
N = NAT
v, w = var('v', N), var('w', N)
TYPES = {
    'Nx2': (PROD(N, TWO), [PAIR(v, var('b', TWO)), PAIR(S(v), A_), PAIR(num(2), var('b', TWO))]),
    'N+N': (SUM(N, N), [INL(v), INR(S(v)), INL(num(1))]),
    '1+N': (SUM(ONE, N), [INL(STAR), INR(v), INR(S(v, 2))]),
    'NxN': (PROD(N, N), [PAIR(v, v), PAIR(v, S(v)), PAIR(v, w), PAIR(S(v), num(0)), PAIR(num(1), S(w))]),
    'Nx(NxN)': (PROD(N, PROD(N, N)), [PAIR(v, PAIR(v, v)), PAIR(v, PAIR(w, v)), PAIR(S(v), PAIR(Z, w))]),
}
tot = mism = ovf = inexact = 0
for nm, (s, extra) in TYPES.items():
    pts = values(s, 2) + [var('g', s)] + extra
    TY = {'o': s}
    tests = []
    for _ in range(40):
        if rng.random() < 0.5:
            G = random_split(s, rng, rng.randint(1, 3), Fresh('c'))
        else:
            G = []
            fr = Fresh('h')
            for _ in range(rng.randint(1, 3)):
                vb = {srt: [fr(srt)] for srt in [N, ONE, TWO, s]}
                g = random_term(s, vb, rng, 2)
                if all(not unifiable(g, h) for h in G):
                    G.append(g)
        for k in range(3):
            tests.append((G, k))
    tests.append(([], 0))
    tests.append(([], 1))
    for t in pts:
        for G, k in tests:
            M = [[ray(-1, 'o', t)]]
            T = consumers(G, k, 'o')
            a = v1(M, T, TY, 8)
            b = v2(M, T, TY, 3)
            meets = any(unifiable(t, g) for g in G)
            pred = (not G and k == 0) or (G and k == 0 and meets) or (G and k == 1 and not meets)
            tot += 1
            ovf += a == 'ovf'
            inexact += b.startswith('inexact')
            for r in (a, b):
                if r in ('pass', 'fail') and (r == 'pass') != bool(pred):
                    mism += 1
                    print('  MISMATCH', nm, ts(t), [ts(g) for g in G], k, a, b, pred)
                    break
print('Theorem 1 at Nx2, N+N, 1+N, NxN, Nx(NxN): %d point-test pairs, %d mismatches on either '
      'executor, %d E1 overflow, %d E2 inexact' % (tot, mism, ovf, inexact))
print('time %.1fs' % (time.time() - T0))
