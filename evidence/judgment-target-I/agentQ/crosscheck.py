"""Agent Q: cross-check of the 3-rotation criterion.  For every P (one atom, 3..nmax leaves,
d = 0, b = 1) with S(X,P), S(P,X) non-empty, every Delta, t, every internal link L of t and N of
Delta:  r(L, N) correct  <=>  L good in t  or  N good in Delta  (classify: switching-based), and
L good  <=>  t opened at L is a correct arrow P -> X (x) (X -o X)  (IN),
N good  <=>  Delta opened at N is a correct arrow (X -o X) -o X -> P  (OUT)."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from linktypes import classify
nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))
Q = tensor(X, lolli(X, X)); Qp = par(X, tensor(X, Xd))
summ = Counter()
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP or not hPX: continue
        nP = n; sq = Seq([dual(P), P]); sg = sq.sign
        sD = Seq([Xd, P]); sT = Seq([dual(P), X]); sPQ = Seq([dual(P), Q]); sQpP = Seq([dual(Qp), P])
        for D in hXP:
            cD = classify(sD, list(D), 0)
            Dmap = {}
            for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
            x0 = Dmap[0] - 1
            for t in hPX:
                cT = classify(sT, list(t), nP)
                tmap = {}
                for a_, c_ in t: tmap[a_] = c_; tmap[c_] = a_
                y = tmap[nP]
                e = compose(P, X, P, t, D)
                for (w, u) in t:            # (positive, negative) in [P^perp, X]
                    if nP in (w, u): continue
                    links = [l for l in t if not (set(l) & {u, w, nP})] + [(nP, u), (w, nP + 1), (nP + 2, y)]
                    inL = is_correct(sPQ, links)
                    summ[('IN(L) == good(L)', inL == (cT[(w, u)] == 'good'))] += 1
                    for (rho1, nu1) in D:
                        if 0 in (rho1, nu1): continue
                        rho, nu = rho1 - 1, nu1 - 1
                        lk = [(a_ + 2, c_ + 2) for (a_, c_) in D if not (set((a_ - 1, c_ - 1)) & {nu, rho, -1})]
                        lk += [(rho + 3, 0), (x0 + 3, 1), (2, nu + 3)]
                        outN = is_correct(sQpP, lk)
                        summ[('OUT(N) == good(N)', outN == (cD[(rho1, nu1)] == 'good'))] += 1
                        # the rotation in [P^perp, P]: input leaves 0..nP-1, output nP..2nP-1
                        def o(a_, c_): return (a_, c_) if sg[a_] == 1 else (c_, a_)
                        bridge = o(y, nP + x0)
                        r = [l for l in e if l not in (bridge, (w, u), (nP + rho, nP + nu))]
                        assert len(r) == len(e) - 3
                        r += [o(y, nP + rho), o(u, nP + x0), o(w, nP + nu)]
                        rc = is_correct(sq, frozenset(r))
                        summ[('r correct == (IN or OUT)', rc == (inL or outN))] += 1
print(dict(summ))
