"""Agent Q: which Delta in S(X,P) have a good link (OUT), which t in S(P,X) have one (IN)?
Tally against |S(X,P)| and whether every t has IN at its first link (x0*)."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from dbg5 import good_links_t, good_links_D
nmax = int(sys.argv[1])
L, T, Pn = gen_all(nmax, (0,))
summ = Counter(); ex = {}
for n in range(3, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP: continue
        gD = [bool(good_links_D(P, D)) for D in hXP]
        gT = [bool(good_links_t(P, t)) for t in hPX]
        key = ('|S(X,P)|=1' if len(hXP) == 1 else '|S(X,P)|>1', 'T empty' if not hPX else 'T nonempty',
               'some Delta good' if any(gD) else 'no Delta good', 'all Delta good' if all(gD) else 'not all Delta good',
               'some t good' if any(gT) else 'no t good', 'all t good' if (gT and all(gT)) else 'not all t good')
        summ[key] += 1; ex.setdefault(key, ashow(F))
for kk in sorted(summ): print(summ[kk], kk, ex[kk])
