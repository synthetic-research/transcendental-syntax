"""Does a star sharing one variable between two positive leaves pass the sign test (agent M's model)?
|- X^, X, X : leaves 0 (-), 1 (+), 2 (+).  B = [-0(x), +1(x), +2(x)]."""
import os
import sys, itertools
M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
sys.path.insert(0, M)
from stellar import orthogonal, BLANK, evaluate
from gnets import Sequent, gnets, net_constellation, colour_stars, colour_tree
seq = Sequent([('a', 0, -1), ('a', 0, 1), ('a', 0, 1)])
L = set(range(seq.n)); x = ('v', 'x')
B = [[('s', -1, 0, x), ('s', 1, 1, x), ('s', 1, 2, x)]]
sc = tuple(0 if s == 1 else 1 for s in seq.sign)
print('sign colouring', sc, '| passes signTest:', orthogonal(L, [BLANK] + colour_stars(seq, sc), B)[0])
print('G-nets on this sequent:', gnets(seq))
for c in itertools.product((0, 1), repeat=3):
    print(c, 'placedTest', orthogonal(L, [BLANK] + colour_stars(seq, c), B)[0],
          '| tree tests', [orthogonal(L, colour_tree(seq, W, c), B)[0] for W in seq.WG])
