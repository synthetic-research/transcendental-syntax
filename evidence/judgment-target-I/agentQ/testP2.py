"""Agent Q: agent N's P2 = X (x) ((X^perp | X) (x) (X^perp | X)) tested against several Gamma:
|S(Gamma, P2)| versus |S(Gamma, X)|^2.  Degree-0 hom-sets with qlib (correct linkings); the
degree-1 ones (Gamma = P2 (x) X) with agent M's general G-net enumerator gnets.py."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
import gnets as M
P2 = tensor(X, tensor(par(Xd, X), par(Xd, X)))
assert d(P2) == 0
def Gam(N, A):
    return tensor(tensor(*([X] * N)), lolli(tensor(*([X] * N)), A))
rows = [('X', X), ('X (x) (X -o X)', tensor(X, lolli(X, X))), ('P2', P2),
        ('Gamma_2 = X(x)X(x)((X(x)X) -o X)', Gam(2, X)), ('Gamma_3', Gam(3, X)), ('Gamma_4', Gam(4, X)),
        ('(X -o X) -o X', lolli(lolli(X, X), X))]
for nm, G in rows:
    a, b = len(hom(G, P2)), len(hom(G, X))
    print('%-34s |S(G,P2)| = %4d   |S(G,X)|^2 = %4d   %s' % (nm, a, b * b, 'ok' if a == b * b else 'MISMATCH'), flush=True)
t0 = time.time()
G = tensor(P2, X)          # degree 1: positive-degree G-nets, groupings included
sX = M.Sequent([dual(G), X]); sP = M.Sequent([dual(G), P2])
nX = len(M.gnets(sX)); print('Gamma = P2 (x) X (degree 1): |S(G,X)| =', nX, '(agent M enumerator)', '%.0fs' % (time.time() - t0), flush=True)
nP = len(M.gnets(sP)); print('Gamma = P2 (x) X (degree 1): |S(G,P2)| =', nP, ' vs |S(G,X)|^2 =', nX * nX, '%.0fs' % (time.time() - t0), flush=True)
