"""Agent P: G-nets from atomic stages into X par X^perp, and into the two-formula context X, X^perp."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from gnets import Sequent, gnets
X, Xd = ('a', 0, 1), ('a', 0, -1)
P_ = lambda a, b: ('p', a, b)
for fs, name in [([Xd, X, P_(X, Xd)], '|- X^perp, X, X par X^perp   (stage X, X^perp -> X par X^perp)'),
                 ([P_(X, Xd)], '|- X par X^perp   (global points)'),
                 ([Xd, X, X, Xd], '|- X^perp, X, X, X^perp   (stage X, X^perp -> X, X^perp)')]:
    s = Sequent(fs)
    ns = gnets(s)
    print(name, ': G-nets', len(ns), [(sorted(sorted(b) for b in P), sorted(sorted(c) for c in C)) for P, C in ns][:6])
