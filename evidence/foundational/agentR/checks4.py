"""Check 9-10: R10 atom basis and the empty-test/free-ray obstruction (finite payload universe)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *
X_ = V('X'); a, b = C('a'), C('b')
PAY = [X_, a, b, F(X_), F(a), F(b)]
def perp(fam, space):
    return [Z for Z in space if all(one_class(G, Z, True) for G in fam)]
for sites in (['p'], ['p', 'q']):
    space = constellations(sites, PAY, [True], 2, 2, allow_empty_star=True)
    gens = [[([(True, 'p', X_)], False)], [([(True, 'p', F(V('Y')))], False)]]
    tests = perp(gens, space)
    members = perp(tests, space)
    tk = set(show(t) for t in tests); mk = set(show(m) for m in members)
    print('9. R10 L=%s |space|=%d members=%s' % (sites, len(space), sorted(mk)))
    print('   tests=%s' % sorted(tk))
    print('   members subset of tests:', mk <= tk, ' tests minus members:', sorted(tk - mk))
    # A_g for g = a: wires with payload in Gen(a) within PAY = {X, a}
    A = [[([(True, 'p', t)], False)] for t in (X_, a)]
    P = perp(A, space)
    print('10. R10 L=%s A_{X,a}^perp = %s' % (sites, sorted(show(z) for z in P)))
