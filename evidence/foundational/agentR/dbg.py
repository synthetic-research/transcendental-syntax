import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *
x, y, z, U = V('x'), V('y'), V('z'), V('U')
l, r = C('l'), C('r')
Ld = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, y)], False)]
Nd = [([(True, 0, x), (False, 1, x), (True, 2, y), (False, 3, z)], False)]
G = [([(False, 0, U), (True, 1, U), (False, 2, l), (True, 3, r)], True)]
for role in (True, False):
    for nm, D in (('L', Ld), ('N', Nd)):
        e = evaluate(D, G, role)
        print(role, nm, {k: v for k, v in e.items() if k in ('universe', 'classes', 'reason')}, anchored(D, G, role))
        print('  links', e.get('links'))
