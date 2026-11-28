"""v0: calibrate VIK's two pole engines (cover counter and brute-force diagrams) on hand-known
verdicts, and cross-check them against each other on random typed interface tests."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from vikx import *
from vikgen import *

t0 = time.time()
TYN = {'i': NAT, 'o': NAT}
x = V('x', NAT)
y = V('y', NAT)
idN = [(x, x)]
etaN = [(ZERO, ZERO), (S(y), S(y))]
succ = [(x, S(x))]
pred = [(ZERO, ZERO), (S(y), y)]
const3 = [(x, num(3))]
swap01 = [(ZERO, num(1)), (num(1), ZERO), (S(y, 2), S(y, 2))]
Tfix = [((-1, 'i', V('u', NAT)), (+1, 'o', V('u', NAT))), tuple()]


def both(f, T, TY, K=3, VB=8):
    return verdict_cover(arrow(f), T, TY, K=K), verdict_brute(arrow(f), T, TY, VB=VB)


print('== calibration (hand verdicts)')
cal = [
    ('point s(0) vs eps (at {l:N})', [((-1, 'l', num(1)),)], [((+1, 'l', V('w', NAT)),)], {'l': NAT}, 'pass'),
    ('point s(v) vs empty', [((-1, 'l', S(V('v', NAT))),)], [], {'l': NAT}, 'pass'),
    ('point 1 vs blank', [((-1, 'l', num(1)),)], [tuple()], {'l': NAT}, 'fail'),
    ('point 1 vs split_2', [((-1, 'l', num(1)),)], [((+1, 'l', ZERO),), ((+1, 'l', num(1)),), ((+1, 'l', S(V('w', NAT), 2)),)], {'l': NAT}, 'pass'),
    ('point v vs [+l(0)] + blank', [((-1, 'l', V('v', NAT)),)], [((+1, 'l', ZERO),), tuple()], {'l': NAT}, 'fail'),
    ('point 3 vs [+l(0)] + blank', [((-1, 'l', num(3)),)], [((+1, 'l', ZERO),), tuple()], {'l': NAT}, 'pass'),
    ('two-ray point fails eps', [((-1, 'l', ZERO), (-1, 'l', ZERO))], [((+1, 'l', V('w', NAT)),)], {'l': NAT}, 'fail'),
]
for name, M, T, TY, exp in cal:
    a, b = verdict_cover(M, T, TY), verdict_brute(M, T, TY)
    print('  %-34s cover=%-6s brute=%-6s expected=%s %s' % (name, a, b, exp, 'OK' if a == b == exp else 'MISMATCH'))

print('== T_fix = [-i(u), +o(u)] + [] at {i:N, o:N}')
for name, f in [('id', idN), ('eta_N', etaN), ('pred', pred), ('const 3', const3), ('swap01', swap01), ('succ', succ),
                ('n+2', [(x, S(x, 2))]), ('succ refined', [(ZERO, num(1)), (S(y), S(y, 2))])]:
    a, b = both(f, Tfix, TYN, K=4, VB=10)
    print('  %-14s cover(K=4)=%-6s brute(VB=10)=%s' % (name, a, b))

print('== probes for pred: [-i(c)] + [+o(d)]')
for c in range(3):
    row = []
    for d in range(3):
        T = [((-1, 'i', num(c)),), ((+1, 'o', num(d)),)]
        a, b = both(pred, T, TYN)
        row.append('%d:%s/%s' % (d, a, b))
    print('  c=%d  %s' % (c, '  '.join(row)))

print('== random cross-check, cover (K=3) vs brute (VB=8)')
rng = random.Random(20261128)
types = [(NAT, NAT), (NAT, TWO), (TWO, NAT), (Sum(ONE, NAT), NAT), (NAT, Prod(NAT, TWO)), (Prod(NAT, NAT), NAT), (Sum(NAT, NAT), NAT)]
stats = {}
for trial in range(1500):
    A, B = rng.choice(types)
    f = random_arrow(A, B, rng, steps=rng.randint(0, 3), nat_depth=2)
    T = random_test(A, B, rng, max_stars=3)
    TY = {'i': A, 'o': B}
    a, info = verdict_cover(arrow(f), T, TY, K=3, detail=True)
    try:
        b = verdict_brute(arrow(f), T, TY, VB=8)
    except RuntimeError:
        b = 'budget'
    key = (a, b)
    stats[key] = stats.get(key, 0) + 1
for k in sorted(stats):
    print('  cover=%-6s brute=%-7s : %d' % (k[0], k[1], stats[k]))
bad = sum(v for (a, b), v in stats.items() if (a in ('pass', 'fail') and b in ('pass', 'fail') and a != b)
          or (a == 'pass?' and b == 'fail') or (a == 'fail' and b == 'pass'))
print('  contradictions between exact verdicts: %d' % bad)
print('time %.1fs' % (time.time() - t0))
