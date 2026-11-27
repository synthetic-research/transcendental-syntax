"""Agent Q: two-object products X x X in {X, P}, P up to nmax leaves over one atom.
Necessary conditions (proved): d(P) = 0, b_X(P) = 1, |S(X,P)| = 1, |S(P,X)| = m >= 2.
Filter 1 (proved per instance): if Delta has a good link, or some t in S(P,X) has a good link, the
3-rotation r of Delta t is a correct endomorphism with pi_1 r = pi_2 r = t and r != Delta t, so
Phi_P is not injective for any choice of projections.
Otherwise: full check of |End P| = m^2 and the bijection, as in search2.py."""
import os, sys, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from linktypes import classify
from search2 import check_pair
nmax = int(sys.argv[1])
L, T, Pn = gen_all(nmax, (0,))
t0 = time.time(); summ = Counter(); left = []
for n in range(1, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        summ['d=0,b=1'] += 1
        P = binary(F)
        hXP = hom(X, P)
        if len(hXP) != 1: continue
        summ['|S(X,P)|=1'] += 1
        hPX = hom(P, X); m = len(hPX)
        if m < 2: continue
        summ['m>=2'] += 1
        D = hXP[0]
        sD = Seq([Xd, P]); sT = Seq([dual(P), X])
        if 'good' in classify(sD, list(D), 0).values():
            summ['excluded: Delta has a good link'] += 1; continue
        if any('good' in classify(sT, list(t), n).values() for t in hPX):
            summ['excluded: some t has a good link'] += 1; continue
        summ['no good link: full check'] += 1
        hPP = correct_linkings(Seq([dual(P), P]), limit=m * m + 1)
        if len(hPP) != m * m:
            summ['full check: |End P| != m^2'] += 1; continue
        good = [(i, j) for i in range(m) for j in range(m) if i != j and
                check_pair(X, P, hom(X, X), hXP, hPX, hPP, hPX[i], hPX[j])]
        if good: left.append(ashow(F)); summ['PRODUCT'] += 1
        else: summ['full check: no bijective pair'] += 1
    print('n=%d %.0fs %s' % (n, time.time() - t0, dict(summ)), flush=True)
print('products found:', left)
