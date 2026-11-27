"""VH t5b: in the untyped universe, T_k = [+l(s^k(l))] + [] is orthogonal to every basis point
s^n(0) (n <= 8) and rejects s^k(v), for k <= 4; and the junk term s^k(l) is rejected by
split_{k+1}. Evidence only."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, ray, verdict, L, num  # noqa: E402

TY = {'l': 'N'}
v = Var('v', 'N')
for k in range(5):
    Tk = [[ray(+1, 'l', num(k, L))], []]
    basis_ok = all(verdict([[ray(-1, 'l', num(n))]], Tk, TY, typing='none') for n in range(9))
    gen = verdict([[ray(-1, 'l', num(k, v))]], Tk, TY, typing='none', detail=True)
    split = [[ray(+1, 'l', num(i))] for i in range(k + 1)] + [[ray(+1, 'l', num(k + 1, Var('y', 'N')))]]
    junk = verdict([[ray(-1, 'l', num(k, L))]], split, TY, typing='none', detail=True)
    split_ok = all(verdict([[ray(-1, 'l', num(n))]], split, TY, typing='none') for n in range(9))
    print('k=%d: T_k passes all basis points s^n 0 (n<=8): %s; s^k(v) against T_k: %s; '
          'split_%d passes the basis: %s, and s^k(l) against it: %s' % (k, basis_ok, gen, k + 1, split_ok, junk))
