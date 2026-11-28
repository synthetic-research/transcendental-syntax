"""VDT smoke tests of vx.py on hand-known cases."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vx import *  # noqa

x2, y2, v2, w2 = V('x', TWO), V('y', TWO), V('v', TWO), V('w', TWO)
x1, v1 = V('x', ONE), V('v', ONE)
TY = {'i': TWO, 'o': TWO}
idB = rc([(x2, x2)])
etaB = rc([(A_, A_), (B_, B_)])
gen = rc([(x2, v2)])
cases = [
    ('id vs [-i(a)]+[+o(w)]', idB, [[ray(-1, 'i', A_)], [ray(+1, 'o', w2)]], 'pass'),
    ('id vs probe (a,b)', idB, [[ray(-1, 'i', A_)], [ray(+1, 'o', B_)]], 'fail'),
    ('id vs probe (a,b) + []', idB, [[ray(-1, 'i', A_)], [ray(+1, 'o', B_)], []], 'pass'),
    ('eta vs [-i(v)]+[+o(w)]', etaB, [[ray(-1, 'i', v2)], [ray(+1, 'o', w2)]], 'pass'),
    ('gen vs probe (a,b)', gen, [[ray(-1, 'i', A_)], [ray(+1, 'o', B_)]], 'pass'),
    ('gen vs probe (a,a)', gen, [[ray(-1, 'i', A_)], [ray(+1, 'o', A_)]], 'pass'),
    ('id vs cyclic [-i(u), +o(a)]', idB, [[ray(-1, 'i', v2), ray(+1, 'o', A_)]], 'fail'),
    ('id vs cyclic [-i(u), +o(a)] + []', idB, [[ray(-1, 'i', v2), ray(+1, 'o', A_)], []], 'fail'),
    ('swap vs cyclic [-i(b), +o(a)] + []', rc([(A_, B_), (B_, A_)]), [[ray(-1, 'i', B_), ray(+1, 'o', A_)], []], 'fail'),
    ('const a vs cyclic [-i(b), +o(a)] + [] (walk b-a-b)', rc([(x2, A_)]), [[ray(-1, 'i', B_), ray(+1, 'o', A_)], []], 'fail'),
    ('const b vs cyclic [-i(b), +o(a)] + [] (no walk)', rc([(x2, B_)]), [[ray(-1, 'i', B_), ray(+1, 'o', A_)], []], 'pass'),
    ('id vs [-i(a)] + eps + eps (two consumers)', idB, [[ray(-1, 'i', A_)], [ray(+1, 'o', w2)], [ray(+1, 'o', w2)]], 'fail'),
    ('P=[+i(x),-o(*),-o(*)] vs [-i(*)]+eps', [[ray(+1, 'i', x1), ray(-1, 'o', UNIT), ray(-1, 'o', UNIT)]],
     [[ray(-1, 'i', UNIT)], [ray(+1, 'o', V('w', ONE))]], 'fail'),
    ('empty vs [-i(a)]', [], [[ray(-1, 'i', A_)]], 'pass'),
    ('empty vs [-i(a)]+eps', [], [[ray(-1, 'i', A_)], [ray(+1, 'o', w2)]], 'fail'),
    ('untyped junk test', idB, [[ray(-1, 'i', A_)], [ray(+1, 'o', LJ)]], 'fail'),
]
bad = 0
for name, M, T, exp in cases:
    v, info = verdict(M, T, TY if 'P=' not in name else {'i': ONE, 'o': ONE}, VB=10, detail=True)
    flag = '' if v == exp else '   <-- MISMATCH'
    bad += (v != exp)
    print('%-45s %-8s %s%s' % (name, v, info, flag))
# composites
f = rc([(A_, v2), (B_, A_)])
L, R = copy_par(f, TWO, TWO)
print('delta o f        :', cstr(L['stars']), {k: L[k] for k in ('overflow', 'infinite', 'ndiag', 'frozen')})
print('(f par f) o delta:', cstr(R['stars']), {k: R[k] for k in ('overflow', 'infinite', 'ndiag', 'frozen')})
Lx, Rx = copy_times(f, TWO, TWO)
print('Diag o f         :', cstr(Lx['stars']))
print('(f x f) o Diag   :', cstr(Rx['stars']))
E = discard(f, TWO)
print('eps o f          :', cstr(E['stars']), E['frozen'])
E0 = discard([], TWO)
print('eps o empty      :', cstr(E0['stars']), E0['frozen'], 'typed:', typed(E0['stars'], {'i': TWO}))
L0, R0 = copy_par([], TWO, TWO)
print('delta o empty    :', cstr(L0['stars']), '| (0 par 0) o delta:', cstr(R0['stars']))
print('mismatches:', bad)
