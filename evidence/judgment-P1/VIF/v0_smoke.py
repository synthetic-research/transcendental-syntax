"""VIF v0: smoke tests of vif.py against hand-derived verdicts."""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif
from vif import num, V, point, test, verdict, A, B, pair, TWO

T0 = time.time()
TY = {'l': 'N'}
y, v = V('y', 'N'), V('v', 'N')
cases = [
    ('0 vs empty test', point(num(0)), test([]), 'pass'),
    ('0 vs blank', point(num(0)), test([], 1), 'fail'),
    ('0 vs eps', point(num(0)), test([y]), 'pass'),
    ('v vs eps', point(v), test([y]), 'pass'),
    ('v vs ({0},1)', point(v), test([num(0)], 1), 'fail'),
    ('3 vs ({0},1)', point(num(3)), test([num(0)], 1), 'pass'),
    ('s2v vs ({0,1},0)', point(num(2, v)), test([num(0), num(1)]), 'fail'),
    ('s2v vs D_2', point(num(2, v)), test([num(0), num(1), num(2, y)]), 'pass'),
    ('v vs D_2 + blank', point(v), test([num(0), num(1), num(2, y)], 1), 'fail'),
    ('unifiable guards', point(num(0)), test([num(0), y]), 'h3c'),
    ('- ray in test', point(num(0)), [[(-1, 'l', y)]], 'fail'),
    ('two + rays one star', point(num(0)), [[(+1, 'l', y), (+1, 'l', num(0))]], 'h3c'),
    ('ill-typed', point(num(0)), [[(+1, 'l', A)]], 'untyped'),
]
TYc = {'l': 'N', 'q': TWO, 'q2': TWO}
x = V('x', TWO)


def Tm(m, blank=True):
    t = [[(+1, 'l', num(m)), (-1, 'q', A), (-1, 'q2', B)],
         [(+1, 'l', num(m + 1, y)), (-1, 'q', B), (-1, 'q2', A)],
         [(+1, 'q', x), (+1, 'q2', x)]]
    return t + ([[]] if blank else [])


for m in range(3):
    for n in range(5):
        cases.append(('%d vs T_%d' % (n, m), point(num(n)), Tm(m), 'pass'))
    for j in range(5):
        cases.append(('s^%d(v) vs T_%d' % (j, m), point(num(j, v)), Tm(m), 'inf' if j <= m else 'pass'))
bad = 0
for name, M, T, exp in cases:
    TYu = TYc if any(r[1] == 'q' for st in T for r in st) else TY
    got, info = verdict(M, T, TYu, VB=10, detail=True)
    ok = got == exp
    bad += not ok
    print('%-24s expected %-8s got %-8s %s %s' % (name, exp, got, info, '' if ok else '<-- MISMATCH'))
# TFa's cyclic test at sort 2 (G0 table): closed a, b pass; the generic point fails
TY2 = {'l': TWO, 'q': TWO, 'q2': TWO}
T2 = [[(+1, 'l', A), (-1, 'q', A), (-1, 'q2', B)], [(+1, 'l', B), (-1, 'q', B), (-1, 'q2', A)],
      [(+1, 'q', x), (+1, 'q2', x)], []]
for t, exp in [(A, 'pass'), (B, 'pass'), (V('w', TWO), 'inf'), (vif.inl(V('u1', '1')), 'pass')]:
    got = verdict(point(t), T2, TY2)
    bad += got != exp
    print('TFa cyclic at 2: %-6s expected %-5s got %s' % (vif.show(t), exp, got))
print('mismatches: %d; elapsed %.1f s' % (bad, time.time() - T0))
