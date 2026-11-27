import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
F1 = tensor(par(tensor(par(Xd, X), Xd), X), par(tensor(par(Xd, X), X), tensor(Xd, X)))
P = F1; nP = nleaves(P)
print(show(P)); print('leaves of P:', [('+' if s == 1 else '-') for (_, s) in lits(P)])
for D in hom(X, P):
    print('Delta (a=0, P leaves 1..):', sorted(D))
for t in hom(P, X):
    print('t (P^perp 0..%d, out=%d):' % (nP - 1, nP), sorted(t))
