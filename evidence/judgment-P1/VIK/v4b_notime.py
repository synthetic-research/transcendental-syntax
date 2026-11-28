"""v4b: the role of the time counter in VIK's reduction.  Without it (tau = Q x (N x N)), the test
T_M also closes a walk on a periodic configuration of a non-halting machine, so the verdict no
longer tracks halting."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vikx import *

Q = Sum(ONE, Sum(ONE, ONE))
q0, q1, h = INL(STAR), INR(INL(STAR)), INR(INR(STAR))
x1, x2 = V('x1', NAT), V('x2', NAT)
tau = Prod(Q, Prod(NAT, NAT))
# q0: inc c1 -> q1 ; q1: if c1 = 0 goto q0 else dec c1, goto q0  (never halts; (q0,0,0) is periodic)
f = [(PAIR(q0, PAIR(x1, x2)), PAIR(q1, PAIR(S(x1), x2))),
     (PAIR(q1, PAIR(ZERO, x2)), PAIR(q0, PAIR(ZERO, x2))),
     (PAIR(q1, PAIR(S(x1), x2)), PAIR(q0, PAIR(x1, x2))),
     (PAIR(h, PAIR(x1, x2)), PAIR(h, PAIR(x1, x2)))]
W, W2 = V('w', Prod(NAT, NAT)), V('w2', Prod(NAT, NAT))
T = [((+1, 'o', PAIR(q0, W)), (-1, 'i', PAIR(q0, W))), ((+1, 'o', PAIR(q1, W)), (-1, 'i', PAIR(q1, W))),
     ((+1, 'o', PAIR(h, W2)), (-1, 'i', PAIR(q0, PAIR(ZERO, ZERO)))), tuple()]
print('f admissible+exhaustive:', exhaustive(f, tau) and disjoint(f) and determinate(f),
      ' universe:', analyse(arrow(f), T, {'i': tau, 'o': tau})[1])
print('verdict without the time counter (K=3):', verdict_cover(arrow(f), T, {'i': tau, 'o': tau}, K=3),
      '(the machine never halts, but (q0,0,0) -> (q1,1,0) -> (q0,0,0) closes a walk)')
