"""Agent Q: test, for every P (d=0, b=1, one atom, 3 <= n <= nmax) and every Delta in S(X,P)
(optionally only when S(P,X) is non-empty), and every internal link N = (nu, rho) of Delta:
 Claim 1: lca(nu, rho) an ancestor of x0  =>  N good (and nu on x0's side).
 Claim 3: lca not an ancestor of x0  =>  N mixed.
 Claim 2: if x0 has a par ancestor, some link has lca = the nearest par ancestor of x0.
Binary formula trees (qlib encoding)."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from linktypes import classify
from goodwhere import paths
nmax = int(sys.argv[1]); needT = sys.argv[2] == 'T'
Lf, Tf, Pf = gen_all(nmax, (0,))
summ = Counter(); ex = {}
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP = hom(X, P)
        if not hXP: continue
        if needT and not hom(P, X): continue
        sD = Seq([Xd, P]); pth = paths(P)
        for D in hXP:
            cl = classify(sD, list(D), 0)
            Dmap = {}
            for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
            x0 = Dmap[0] - 1; px = pth[x0]
            par_anc = [i for i in range(len(px)) if px[i][0] == 'p']
            nearest = max(par_anc) if par_anc else None
            at_nearest = False
            for (rho1, nu1), kind in cl.items():
                rho, nu = rho1 - 1, nu1 - 1
                pr, pn = pth[rho], pth[nu]
                k = 0
                while k < min(len(pr), len(pn)) and pr[k] == pn[k]: k += 1
                anc = len(px) > k and px[:k] == pr[:k]
                if anc:
                    side = 'nu' if pn[k][1] == px[k][1] else 'rho'
                    summ[('Claim1: lca ancestor of x0', side, kind)] += 1
                    ex.setdefault(('Claim1: lca ancestor of x0', side, kind), ashow(F))
                    if k == nearest: at_nearest = True
                else:
                    summ[('Claim3: lca not ancestor', kind)] += 1
                    ex.setdefault(('Claim3: lca not ancestor', kind), ashow(F))
            if nearest is not None:
                summ[('Claim2: link at nearest par ancestor', at_nearest, '|S(X,P)|=1' if len(hXP) == 1 else '>1')] += 1
                ex.setdefault(('Claim2: link at nearest par ancestor', at_nearest, '|S(X,P)|=1' if len(hXP) == 1 else '>1'), ashow(F))
for kk in sorted(summ, key=str): print(summ[kk], kk, ex.get(kk, ''))
