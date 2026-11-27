"""A design with an internal link in Des without H3 (agent S, #58 D2, review 25). Evidence only.
|- X (x) Y, X^perp, Y^perp  (leaves x=(0,l), y=(0,r), xb=(1,), yb=(2,)).
D1 = {alpha = [+x(v)], tau = [-x(w), +y(w), -xb(w), -yb(w)]}        (one variable per star)
D2 = {alpha = [+x(v)], tau = [-x(w), +y(u), -xb(w), -yb(u)]}        (typable variables)
tau's ray -x(w) carries the TEST sign at the positive leaf x: an internal link to alpha.
Checks Des (strict, no H3; generic and typed tests) and Pass at every all-compound v."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

G = [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)]
x, y, xb, yb = (0, ('l',)), (0, ('r',)), (1, ()), (2, ())
v, w, u = V('v'), V('w'), V('u')
D1 = [[('s', +1, x, v)], [('s', -1, x, w), ('s', +1, y, w), ('s', -1, xb, w), ('s', -1, yb, w)]]
D2 = [[('s', +1, x, v)], [('s', -1, x, w), ('s', +1, y, u), ('s', -1, xb, w), ('s', -1, yb, u)]]

def des_noh3(phi, typed, succ, extra=3):
    und = False
    for blocks, root in seq_structs(G):
        for pl in payloads(G, typed):
            T = build_test(G, blocks, root, pl)
            K = Const(phi + T)
            r = succ(K, 2 * (len(phi) + len(T)) + extra)
            if r is False:
                return False, (blocks, root)
            if r is None:
                und = True
    return (None if und else True), None

for name, phi in (('D1', D1), ('D2', D2)):
    for typed in (False, True):
        for rname, succ in READINGS:
            d, w_ = des_noh3(phi, typed, succ)
            print('%s %-7s %-11s Des without H3: %s' % (name, 'typed' if typed else 'untyped', rname, d))
    U = Const(phi + build_test(G, *seq_structs(G)[0], payload_generic(G)))
    print('%s union with a generic test satisfies H3: %s' % (name, at_most_one_partner(U)))
    for vv in all_v(G):
        r = pass_v(G, phi, vv, False, succ_once, extra=4)
        print('   %s pass at v=%s (untyped, strict): %s' % (name, vname(vv), r))
