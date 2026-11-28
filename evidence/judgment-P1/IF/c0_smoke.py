"""IF c0: smoke test of the adapter nx.py on the three executors (A = vh+tfsorts, B = vta, C = vtb).
Points of N, N x N, N + N and L2 against a few hand-predicted tests at L = {l}. Evidence only."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx  # noqa: E402
from nx import num, var, s, z, point, test, nil, cons, A_, B_  # noqa: E402

N = 'N'
NN = ('x', 'N', 'N')
NpN = ('+', 'N', 'N')
cases = []
v = var('v', N)
y = var('y', N)
# (sort, point term, G, k, expected)
cases += [(N, num(3), [num(3)], 0, 'pass'), (N, num(3), [y], 0, 'pass'),
          (N, num(3), [num(3)], 1, 'fail'), (N, num(3), [num(2)], 1, 'pass'),
          (N, v, [num(0)], 0, 'pass'), (N, v, [num(0)], 1, 'fail'), (N, v, [], 0, 'pass'),
          (N, v, [], 1, 'fail'), (N, num(2, v), [num(1)], 1, 'pass'),
          (N, num(2, v), [num(1), num(2, y)], 0, 'pass'), (N, num(2, v), [num(0), num(1)], 0, 'fail')]
x1, x2 = var('x1', N), var('x2', N)
cases += [(NN, ('P', v, v), [('P', num(0), num(1))], 1, 'pass'),
          (NN, ('P', v, v), [('P', num(1), num(1))], 1, 'fail'),
          (NN, ('P', v, var('w', N)), [('P', num(0), num(1))], 1, 'fail'),
          (NN, ('P', v, num(1, v)), [('P', x1, x1)], 1, 'pass'),
          (NN, ('P', v, num(1, v)), [('P', x1, num(1, x1))], 0, 'pass')]
cases += [(NpN, ('L', v), [('R', y)], 1, 'pass'), (NpN, var('w', NpN), [('R', y)], 1, 'fail'),
          (NpN, var('w', NpN), [('R', y), ('L', num(0))], 0, 'pass')]
L2 = 'L2'
wl = var('wl', L2)
xa = var('xa', ('+', '1', '1'))
cases += [(L2, cons(A_, wl), [nil()], 1, 'pass'), (L2, cons(A_, wl), [cons(xa, nil())], 0, 'pass'),
          (L2, cons(xa, cons(xa, nil())), [cons(A_, cons(B_, nil()))], 1, 'pass'),
          (L2, cons(xa, cons(xa, nil())), [cons(A_, cons(A_, nil()))], 1, 'fail')]
bad = 0
for so, t, G, k, exp in cases:
    TY = {'l': so}
    va, _ = nx.verdictA(point(t), test(G, k), TY)
    vb, _ = nx.verdictB(point(t), test(G, k), TY)
    vc, _ = nx.verdictC(point(t), test(G, k), TY)
    ok = (va == exp) and (vb == exp) and (vc == exp)
    bad += not ok
    print('%-5s %-14s vs G=%-28s k=%d  A=%-8s B=%-8s C=%-8s expected %s%s' % (
        'N' if so == N else str(so), nx.show(t), [nx.show(g) for g in G], k, va, vb, vc, exp,
        '' if ok else '   <-- MISMATCH'))
print('mismatches: %d of %d' % (bad, len(cases)))
