"""Pass check for the mirror of D1 found by h3_designs.py on |- X (x) Y, X^perp, Y^perp. Evidence only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *
G = [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)]
x, y, xb, yb = (0, ('l',)), (0, ('r',)), (1, ()), (2, ())
D1m = [[('s', +1, y, V('v'))], [('s', +1, x, V('w')), ('s', -1, y, V('w')), ('s', -1, xb, V('w')), ('s', -1, yb, V('w'))]]
for vv in all_v(G):
    print('mirror of D1, pass at v=%s (untyped, strict): %s' % (vname(vv), pass_v(G, D1m, vv, False, succ_once, extra=4)))
