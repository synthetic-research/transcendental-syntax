"""Question A: #290's triple as the base witness for (Inst), and its two separations.

Phi_f = [-c(X), +e(X)], Phi_a = [+c(a)], R = [-e(b)] + [d].  Bracketing: Psi = Phi_f + Phi_a
executed first, Psi' = R.  Variants: add [+e(b)] to Psi (only L1 fails) or [-e(a)] to Psi'
(only L2 fails).  Bound: 6 vertices; all executions here are finite (paths of <= 3 stars).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_A_examples import compare  # noqa

X = V('X')
a_, b_ = Fn('a'), Fn('b')
d = neutral(Fn('d'))
phif = (ray(-1, 'c', X), ray(+1, 'e', X))
phia = (ray(+1, 'c', a_),)
compare('#290 left bracketing: Sep and H2\' hold, L1 and L2 fail (Inst fails)',
        [phif, phia], [(ray(-1, 'e', b_),), (d,)])
compare('#290 right bracketing (Psi = Phi_a + R first): identity holds',
        [phia, (ray(-1, 'e', b_),), (d,)], [phif])
compare('#290 + [+e(b)] in Psi: only L1 fails',
        [phif, phia, (ray(+1, 'e', b_),)], [(ray(-1, 'e', b_),), (d,)])
compare('#290 + [-e(a)] in Psi\': only L2 fails',
        [phif, phia], [(ray(-1, 'e', b_),), (ray(-1, 'e', a_),), (d,)])
compare('#290 with the instantiation removed ([+e(Y)] instead of [+e(X)]): Inst holds',
        [(ray(-1, 'c', X), ray(+1, 'e', V('Y'))), phia], [(ray(-1, 'e', b_),), (d,)])
