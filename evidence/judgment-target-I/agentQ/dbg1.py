import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
L, T, Pn = gen_all(5, (0,))
for F in L[5] + T[5] + Pn[5]:
    t, p, b = stats(F)
    if t - p != 0 or b != {0: 1}: continue
    P = binary(F)
    hAP = hom(X, P); hPA = hom(P, X)
    if len(hAP) != 1 or len(hPA) < 2: continue
    print(ashow(F), show(P), 'Delta', sorted(hAP[0]), 'pis', [sorted(q) for q in hPA])
    print('  Seq signs [X~, P]:', Seq([Xd, P]).sign, ' [P~, X]:', Seq([dual(P), X]).sign)
    for q in hPA:
        print('  pi.Delta =', sorted(compose(X, P, X, hAP[0], q)), ' id =', sorted(identity(X)), hom(X, X))
