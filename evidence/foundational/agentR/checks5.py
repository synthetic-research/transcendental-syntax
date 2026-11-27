"""Check 11: R11 guardian-level atom basis (typed f(Y)) and a ground-typed atom."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *
X_ = V('X'); a, b = C('a'), C('b')
PAY = [X_, a, b, F(X_), F(a), F(b)]
def gg(G, J):
    return anchored(prune(G), J, True) and anchored(prune(J), G, True)
def perp(fam, space):
    return [J for J in space if all(gg(G, J) for G in fam)]
space = [G for G in guardians(['p'], PAY, [True], 2, 2) if is_regular_guardian(G)]
for name, base in (('typed f(Y)', [X_, F(V('Y'))]), ('ground f(a)', [X_, F(a)])):
    gens = [[([(True, 'p', t)], True)] for t in base]
    env = perp(gens, space)
    beh = perp(env, space)
    print('11. R11 %s: |space|=%d behaviour=%s envers=%s equal=%s' % (
        name, len(space), sorted(show(g) for g in beh), sorted(show(g) for g in env),
        sorted(show(g) for g in beh) == sorted(show(g) for g in env)))
