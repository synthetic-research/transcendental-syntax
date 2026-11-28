"""Cross-check: VR's two counterexample families run through RE's own engine and pole
(unchanged copies in exRE/, sha256 a58e0794b0dc / a64bf87e5330)."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exRE'))
from rec_engine import *
from rec_pole import verdict, universe_rec

y, x, v, w = V('y', NAT), V('x', NAT), V('v', NAT), V('w', NAT)
NN = Prod(NAT, NAT)
TY = {'i': NAT, 'o': NAT, 'k': NN}
D1 = [((+1, 'i', y), (-1, 'k', PAIR(y, ZERO))),
      ((+1, 'k', PAIR(ZERO, x)), (-1, 'o', x)),
      ((+1, 'k', PAIR(S(y), x)), (-1, 'k', PAIR(y, S(x, 2))))]
D3 = [((+1, 'i', ZERO), (-1, 'o', ZERO)),
      ((+1, 'i', num(1)), (-1, 'o', num(2))),
      ((+1, 'i', S(y, 2)), (-1, 'k', PAIR(y, num(4)))),
      ((+1, 'k', PAIR(ZERO, x)), (-1, 'o', x)),
      ((+1, 'k', PAIR(S(y), x)), (-1, 'k', PAIR(y, S(x, 2))))]
print('== doubling presentations on RE\'s engine')
for nm, M in (('D1', D1), ('D3', D3)):
    print(' ', nm, 'shape', shape_check(M, TY) or 'B_rec', 'det', determinate(M), 'disj', disjoint(M),
          'sct', sct(M)[0], 'f(0..9)', [nat_of(fbar(M, num(n))) for n in range(10)])
T = [((-1, 'i', v),), ((+1, 'o', ZERO),), ((+1, 'o', num(2)),)]
print('  T = [-i(v)] + [+o(0)] + [+o(2)]; universe_rec:', universe_rec(D1, T, TY), universe_rec(D3, T, TY))
for VB in (8, 10):
    for nm, M in (('D1', D1), ('D3', D3)):
        print('  VB=%d %s  (i): %s   (ii): %s' % (VB, nm, verdict(M, T, TY, mode='i', VB=VB), verdict(M, T, TY, mode='ii', VB=VB)))

print('== partial execution of g o f, g = RE\'s Phi\' (N -> 2), f = const 0 (N -> N)')
TY2 = {'i': NAT, 'o': TWO, 'k': NAT}
G = [((+1, 'i', ZERO), (-1, 'o', A_)), ((+1, 'i', num(1)), (-1, 'k', ZERO)),
     ((+1, 'i', S(y, 2)), (-1, 'o', B_)), ((+1, 'k', ZERO), (-1, 'o', B_))]
Fz = [((+1, 'i', x), (-1, 'o', ZERO))]
TYf = {'i': NAT, 'o': NAT}
print('  g shape', shape_check(G, TY2) or 'B_rec', 'sct', sct(G)[0])
PE, TYpe = partial_exec(Fz, G, TYf, TY2)
CU, TYcu = cut_union(Fz, G, TYf, TY2, NAT)
print('  partial_exec(f, g) =', cstr(PE))
print('    shape_check:', shape_check(PE, TYpe))
print('  cut_union(f, g) shape_check:', shape_check(CU, TYcu) or 'B_rec')
ww = V('w2', TWO)
for c in range(3):
    for nm, Tc in (('[-i(c)]+[+o(w)]', [((-1, 'i', num(c)),), ((+1, 'o', ww),)]),
                   ('[-i(c)]', [((-1, 'i', num(c)),)])):
        print('  c=%d %-18s cut-union (i) %s (ii) %s | partial-exec (i) %s (ii) %s' % (
            c, nm, verdict(CU, Tc, TYcu, mode='i', VB=10)[0], verdict(CU, Tc, TYcu, mode='ii', VB=10)[0],
            verdict(PE, Tc, TYpe, mode='i', VB=10), verdict(PE, Tc, TYpe, mode='ii', VB=10)))
