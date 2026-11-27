"""Agent Q: check agent N's example R2: the (non-full) subcategory {X, P2} with arrows
id_X, id_P2, D, pi, pi', tau, D pi, D pi'.  Closure under composition, the product bijection for
Z = X and Z = P2, and pi != pi'.  Also the full hom-sets for comparison."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
P = tensor(X, tensor(par(Xd, X), par(Xd, X)))
(D,) = hom(X, P); pis = hom(P, X); assert len(pis) == 2
p1, p2 = pis
iP = identity(P)
# tau: the endomorphism with (p1 tau, p2 tau) = (p2, p1)
taus = [h for h in hom(P, P) if compose(P, P, X, h, p1) == p2 and compose(P, P, X, h, p2) == p1]
assert len(taus) == 1; tau = taus[0]
E = {'id': iP, 'tau': tau, 'Dp1': compose(P, X, P, p1, D), 'Dp2': compose(P, X, P, p2, D)}
endo = set(E.values()); assert len(endo) == 4
# closure
for a in E.values():
    for b in E.values():
        assert compose(P, P, P, a, b) in endo
    assert compose(P, P, X, a, p1) in (p1, p2) and compose(P, P, X, a, p2) in (p1, p2)
    assert compose(X, P, P, D, a) == D
for q in (p1, p2): assert compose(X, P, X, D, q) == identity(X)
# product bijection for Z = P2 inside R2
img = {(compose(P, P, X, h, p1), compose(P, P, X, h, p2)) for h in endo}
print('R2 closed under composition; Phi_P2 restricted to R2 is a bijection onto S(P2,X)^2:', len(img) == 4,
      '; Phi_X: |{D}| = 1 = |S(X,X)|^2; pi != pi\':', p1 != p2)
print('full hom-sets: |S(X,P2)| =', len(hom(X, P)), '|S(P2,X)| =', len(pis), '|S(P2,P2)| =', len(hom(P, P)),
      '-> in the FULL subcategory {X, P2}, Phi_P2 is not injective (12 > 4).')
