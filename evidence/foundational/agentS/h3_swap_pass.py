"""Pass check for the two non-B4 members of Des (strict, no H3) found on |- X(x)Y, Y^p par X^p. Evidence only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *
G = [('t', ('at', 0, True), ('at', 1, True)), ('p', ('at', 1, False), ('at', 0, False))]
x, y, yb, xb = (0, ('l',)), (0, ('r',)), (1, ('l',)), (1, ('r',))
A = [[('s', +1, x, V('a'))], [('s', -1, x, V('b')), ('s', +1, y, V('b')), ('s', -1, yb, V('b')), ('s', -1, xb, V('b'))]]
B = [[('s', +1, y, V('a'))], [('s', +1, x, V('b')), ('s', -1, y, V('b')), ('s', -1, yb, V('b')), ('s', -1, xb, V('b'))]]
for name, phi in (('first', A), ('second', B)):
    print(name, [(vname(vv), pass_v(G, phi, vv, False, succ_once, extra=4)) for vv in all_v(G)])
