import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
Q = tensor(X, lolli(X, X)); Qp = par(X, tensor(X, Xd))
F1 = tensor(par(tensor(par(Xd, X), Xd), X), par(tensor(par(Xd, X), X), tensor(Xd, X)))
F2 = par(tensor(par(tensor(Xd, X), Xd), X), tensor(par(tensor(Xd, X), X), par(Xd, X)))
def good_links_t(P, pi):
    nP = nleaves(P); sPQ = Seq([dual(P), Q]); out = []
    pmap = {}
    for a_, c_ in pi: pmap[a_] = c_; pmap[c_] = a_
    y = pmap[nP]
    for (w, u) in pi:
        if nP in (w, u): continue
        links = [l for l in pi if not (set(l) & {u, w, nP})] + [(nP, u), (w, nP + 1), (nP + 2, y)]
        if is_correct(sPQ, links): out.append((w, u))
    return out
def good_links_D(P, D):
    nP = nleaves(P); sQpP = Seq([dual(Qp), P]); out = []
    Dmap = {}
    for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
    x0 = Dmap[0] - 1
    for (rho1, nu1) in D:
        if 0 in (rho1, nu1): continue
        rho, nu = rho1 - 1, nu1 - 1
        links = [(a_ + 2, c_ + 2) for (a_, c_) in D if not (set((a_ - 1, c_ - 1)) & {nu, rho, -1})]
        links += [(rho + 3, 0), (x0 + 3, 1), (2, nu + 3)]
        if is_correct(sQpP, links): out.append((rho, nu))
    return out
for P in (F1, F2):
    print(show(P))
    for D in hom(X, P): print('  Delta', sorted(D), 'good links', good_links_D(P, D))
    for t in hom(P, X): print('  t', sorted(t), 'good links', good_links_t(P, t))
