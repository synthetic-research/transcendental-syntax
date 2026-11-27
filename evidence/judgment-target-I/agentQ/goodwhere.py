"""Agent Q: for |S(X,P)| = 1, P not X (x) R: where are the good links of Delta?
Binary formula tree positions: for leaf j, its root path.  For a link (nu, rho): lca node, and
whether lca is an ancestor of x0; whether nu or rho lies in the subtree of x0's parent T_x;
whether lca is the nearest par ancestor of x0."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from linktypes import classify

def paths(A, pre=()):
    """list of (leaf index -> tuple of (kind, branch) from root)"""
    out = []
    def go(B, p):
        if B[0] == 'a':
            out.append(p); return
        go(B[1], p + ((B[0], 0),)); go(B[2], p + ((B[0], 1),))
    go(A, pre)
    return out

nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))
summ = Counter(); ex = {}
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        top_lit = F[0] == 'T' and ('a', 0, 1) in F[1]
        if top_lit: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if len(hXP) != 1 or not hPX: continue
        D = hXP[0]; sD = Seq([Xd, P])
        cl = classify(sD, list(D), 0)
        Dmap = {}
        for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
        x0 = Dmap[0] - 1
        pth = paths(P)
        px = pth[x0]
        # nearest par ancestor of x0 (in binary tree): deepest prefix whose next node kind is 'p'
        par_anc = [i for i in range(len(px)) if px[i][0] == 'p']
        nearest_par = max(par_anc) if par_anc else None
        feats = []
        for (rho1, nu1), kind in cl.items():
            rho, nu = rho1 - 1, nu1 - 1
            pr, pn = pth[rho], pth[nu]
            k = 0
            while k < min(len(pr), len(pn)) and pr[k] == pn[k]: k += 1
            lca_depth = k  # lca node is at depth k (prefix pr[:k]), its kind = pr[k][0]
            lca_kind = pr[k][0]
            anc_of_x0 = px[:k] == pr[:k] and len(px) > k
            # which side of the lca is x0 on, and which end is on that side
            if anc_of_x0:
                side_x0 = px[k][1]
                same_side = 'nu' if pn[k][1] == side_x0 else 'rho'
            else:
                same_side = '-'
            is_nearest = anc_of_x0 and nearest_par is not None and lca_depth == nearest_par
            feats.append((kind, lca_kind, anc_of_x0, same_side, is_nearest))
        has_good = any(f[0] == 'good' for f in feats)
        summ[('has good', has_good)] += 1
        for f in feats:
            summ[('link', f)] += 1
        # is there a good link whose lca is the nearest par ancestor of x0 and with nu on x0's side?
        summ[('good link at nearest par ancestor', any(f[0] == 'good' and f[4] for f in feats))] += 1
        summ[('good link with lca ancestor of x0, nu on x0 side', any(f[0] == 'good' and f[2] and f[3] == 'nu' for f in feats))] += 1
for kk in sorted(summ, key=str): print(summ[kk], kk)
