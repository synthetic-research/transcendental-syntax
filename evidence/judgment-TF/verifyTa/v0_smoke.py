"""VTa v0: smoke tests of vta.py on hand-computed cases (H's calibrations, VH's counterexamples,
TFa's examples). Evidence only."""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import *  # noqa: F401,F403,E402

t0 = time.time()
for s in [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Sum(TWO, TWO),
          Prod(TWO, TWO), Prod(TWO, Prod(ONE, TWO))]:
    T = terms(s)
    print('%-10s |V|=%d |T|=%d  e.g. %s' % (sname(s), len(values(s)), len(T),
                                            [tstr(t) for t in T[:6]]))

TY = {'l': TWO}
v = Vr('v', TWO)
w = Vr('w', TWO)
cases = [
    ('generic v vs empty', point(v), [], 'pass'),
    ('generic v vs eps', point(v), consumers([w]), 'pass'),
    ('generic v vs blank', point(v), [[]], 'fail'),
    ('a vs [+a]', point(A_), consumers([A_]), 'pass'),
    ('a vs [+b]', point(A_), consumers([B_]), 'fail'),
    ('a vs [+b]+[]', point(A_), consumers([B_], 1), 'pass'),
    ('v vs [+a]+[]', point(v), consumers([A_], 1), 'fail'),
    ('v vs split a,b', point(v), consumers([A_, B_]), 'pass'),
    ('a vs - ray', point(A_), [[ray(-1, 'l', A_)]], 'fail'),
    ('a vs two + rays', point(A_), [[ray(+1, 'l', A_), ray(+1, 'l', B_)]], 'h3c'),
    ('a vs unifiable guards', point(A_), consumers([A_, w]), 'h3c'),
    ('a vs pad in alt', point(A_), [[ray(+1, 'l', A_), pad(LCON)], [ray(+1, 'l', B_)]], 'pass'),
    ('a vs pad-only', point(A_), [[pad(LCON)]], 'fail'),
]
for name, M, T, exp in cases:
    r, info = verdict(M, T, TY, detail=True)
    print('%-26s %-8s expected %-6s %s' % (name, r, exp, 'OK' if r == exp else '<<< MISMATCH'))

# VH's A1: sigma=[+d1(u),+d2(u)] passes T=[-d1(a)]+[-d2(a)]; refinement fails (B=2 here)
TY2 = {'d1': TWO, 'd2': TWO}
u = Vr('u', TWO)
sig = [[ray(+1, 'd1', u), ray(+1, 'd2', u)]]
ref = [[ray(+1, 'd1', A_), ray(+1, 'd2', A_)], [ray(+1, 'd1', B_), ray(+1, 'd2', B_)]]
T1 = [[ray(-1, 'd1', A_)], [ray(-1, 'd2', A_)]]
print('VH A1: sigma', verdict(sig, T1, TY2), ' refinement', verdict(ref, T1, TY2), '(expected pass, h3c)')

# a solvable double link: generic par-point against a two-site star -> inf
TY3 = {'o1': TWO, 'o2': TWO}
gp = [[ray(-1, 'o1', Vr('x', TWO)), ray(-1, 'o2', Vr('y', TWO))]]
print('generic par-point vs [+o1(a),+o2(b)]:', verdict(gp, [[ray(+1, 'o1', A_), ray(+1, 'o2', B_)]], TY3),
      '(expected inf)')

# TFa's cyclic test with case-typed extra sites q, q' of sort 2
TYc = {'l': TWO, 'q': TWO, 'qq': TWO}
x = Vr('x', TWO)
Tc = [[ray(+1, 'l', A_), ray(-1, 'q', A_), ray(-1, 'qq', B_)],
      [ray(+1, 'l', B_), ray(-1, 'q', B_), ray(-1, 'qq', A_)],
      [ray(+1, 'q', x), ray(+1, 'qq', x)], []]
for nm, t in [('a', A_), ('b', B_), ('v', v), ('inl(x:1)', inl(Vr('z', ONE)))]:
    for VB in (6, 8, 12):
        r, info = verdict(point(t), Tc, TYc, VB=VB, detail=True)
        print('cyclic test, point %-8s VB=%2d: %s %s' % (nm, VB, r, info))
print('time %.1f s' % (time.time() - t0))
