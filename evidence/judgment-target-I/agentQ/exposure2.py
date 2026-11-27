"""Agent Q: does the simple OUT-exposure (a par ancestor of x0 with a non-spine child from which a
positive literal is reachable through pars only) hold for every P with |S(X,P)| = 1 and
P != X (x) R, with or without S(P,X) non-empty?  One atom, 3..nmax leaves, d = 0, b = 1."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from exposure import leaves_ac, par_reachable_pos
nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))
summ = Counter(); bad = []
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        topX = F[0] == 'T' and ('a', 0, 1) in F[1]
        P = binary(F)
        hXP = correct_linkings(Seq([Xd, P]), limit=2)
        if len(hXP) != 1: continue
        D = hXP[0]
        Dmap = {}
        for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
        x0 = Dmap[0] - 1
        lit, path = list(leaves_ac(F))[x0]
        exposed = any(node[0] == 'P' and any(j != idx and par_reachable_pos(c) > 0 for j, c in enumerate(node[1]))
                      for (node, idx) in path)
        T = bool(correct_linkings(Seq([dual(P), X]), limit=1))
        key = ('P = X (x) R' if topX else 'P != X (x) R', 'T nonempty' if T else 'T empty', 'OUT-exposure', exposed)
        summ[key] += 1
        if not topX and not exposed: bad.append((ashow(F), T))
for k in sorted(summ, key=str): print(summ[k], k)
print('P != X(x)R without exposure (first 10):', bad[:10])
