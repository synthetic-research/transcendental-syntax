"""Coordinator check: the same R8 counterexample, run on TFa's nested-sort layer (tfsorts.py over
VH's vh.py) instead of TFb's gvh.py. Evidence only."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for _d in ('checks-TFa', 'TFa'):          # the scratchpad layout, or the evidence layout
    if os.path.isfile(os.path.join(os.path.dirname(HERE), _d, 'tfsorts.py')):
        sys.path.insert(0, os.path.join(os.path.dirname(HERE), _d))
        break
import tfsorts as S  # noqa: E402
from tfsorts import Var, ray, verdict, inl, inr, pair, STAR, TWO, Prod  # noqa: E402

a, b = inl(STAR), inr(STAR)
T22 = Prod(TWO, TWO)
TY = {'p0': TWO, 'p1': TWO, 'q0': T22, 'k': Prod(T22, T22)}
x, y, u, v = (Var(n, TWO) for n in 'xyuv')
w = Var('w', T22)
Y = [ray(+1, 'p0', x), ray(+1, 'p1', y), ray(-1, 'q0', pair(u, v)),
     ray(-1, 'k', pair(pair(x, u), pair(y, v)))]
guards = [pair(pair(a, b), w), pair(pair(b, a), w),
          pair(pair(a, a), pair(a, b)), pair(pair(a, a), pair(b, a)),
          pair(pair(b, b), pair(a, b)), pair(pair(b, b), pair(b, a))]
P = [Y] + [[ray(+1, 'k', g)] for g in guards] + [[]]
print('P =', S.cs(P))
print('typed:', S.typed(P, TY))
vals = [a, b]
CP22 = [pair(s, t) for s in vals for t in vals]
for VB in (6, 8, 10):
    ok = True
    for s in vals:
        for t in vals:
            for d in CP22:
                r, info = verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], [ray(+1, 'q0', d)]], TY,
                                  VB=VB, detail=True)
                if r != (d == pair(s, t)):
                    ok = False
                    print('  mismatch', S.ts(s), S.ts(t), S.ts(d), info)
    print('VB=%d: passes exactly at d = pair(s, t): %s' % (VB, ok))
eps = [ray(+1, 'q0', Var('e', T22))]
for s in vals:
    for t in vals:
        r1, i1 = verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)], eps], TY, VB=8, detail=True)
        r0, i0 = verdict(P, [[ray(-1, 'p0', s), ray(-1, 'p1', t)]], TY, VB=8, detail=True)
        print('s=%s t=%s: eps %s %s; empty %s %s' % (S.ts(s), S.ts(t), r1, i1, r0, i0))
