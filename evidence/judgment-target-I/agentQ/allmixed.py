"""Agent Q: for P (d=0, b=1, one atom, n >= 3) with S(X,P) and S(P,X) non-empty, and Delta all-mixed:
is x0 a top-level tensor factor of P (P = X (x) R)?  Split by |S(X,P)|."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from linktypes import classify
nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))
summ = Counter(); ex = {}
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP or not hPX: continue
        sD = Seq([Xd, P])
        # top-level literal X factors of the AC form
        top_lit = F[0] == 'T' and ('a', 0, 1) in F[1]
        for D in hXP:
            kinds = set(classify(sD, list(D), 0).values())
            allmixed = kinds <= {'mixed'}
            key = ('|S(X,P)|=1' if len(hXP) == 1 else '|S(X,P)|>1', 'Delta all-mixed', allmixed, 'P = X (x) R', top_lit)
            summ[key] += 1; ex.setdefault(key, ashow(F))
for kk in sorted(summ, key=str): print(summ[kk], kk, ex[kk])
