"""E1: membership of is-even in |- N^perp, 2.
Judgment (b): closed sequent tests [-i(c)] + C, C a co-point of 2 (none, eps, the split a|b).
The interface convention with generic test points: points v, s v, s s v as well.
Readings (i) trace shadows and (ii) interface shadows.  VB = 12.  Inexact verdicts are marked '?':
their exact value follows from Theorem C (report E3.2), not from the search.
Also RJ's output-free alternative f0 = [+i(a), -o(a)] + [+i(b)] and an internal variant with a
tail at a site that has no head: both are outside B_rec ((S2), (S7))."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zoo import *
from rec_pole import verdict, universe_rec

w = V('w', TWO)
v = V('v', NAT)
cops = [('none', []), ('eps', [((+1, 'o', w),)]), ('a|b', [((+1, 'o', A_),), ((+1, 'o', B_),)])]
for mode in ('i', 'ii'):
    for label, pts in [('closed points 0..6 (judgment (b))', [num(n) for n in range(7)]),
                       ('generic and partial points v, s v, ss v', [v, S(v), S(v, 2)])]:
        res = {}
        for pt in pts:
            for cn, C in cops:
                r, info = verdict(ISEVEN, [((-1, 'i', pt),)] + C, TY_ISEVEN, mode=mode, VB=12)
                res[r] = res.get(r, 0) + 1
        print('is-even, reading (%s), %-40s verdicts: %s' % (mode, label, res))
print()
f0 = [((+1, 'i', A_), (-1, 'o', A_)), ((+1, 'i', B_),)]
f0k = [((+1, 'i', A_), (-1, 'o', A_)), ((+1, 'i', B_), (-1, 'k', B_))]
TY2 = {'i': TWO, 'o': TWO, 'k': TWO}
for name, F in [('f0 (RJ)', f0), ('f0 with a tail at a head-less site k', f0k)]:
    print('%-38s shape violations: %s; universe: %s' % (name, shape_check(F, TY2), universe_rec(F, [], TY2)))
