import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import normal, show as ashow, binary
# ((((X~ | X) * X~) | X) * (((X~ | X) * X) | (X~ * X)))
F1 = tensor(par(tensor(par(Xd, X), Xd), X), par(tensor(par(Xd, X), X), tensor(Xd, X)))
F2 = par(tensor(par(tensor(Xd, X), Xd), X), tensor(par(tensor(Xd, X), X), par(Xd, X)))
for F in (F1, F2):
    print(ashow(normal(F)), 'd', d(F), '|S(X,P)|', len(hom(X, F)), '|S(P,X)|', len(hom(F, X)), '|End|', len(hom(F, F)))
