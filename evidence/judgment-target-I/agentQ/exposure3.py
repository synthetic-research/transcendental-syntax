"""Agent Q: formulas P (d=0, b=1, one atom, <= nmax leaves) with S(X,P) non-empty, P != X (x) R, and
some Delta whose x0 has no par ancestor with a literal X child: list a few, with |S(X,P)| and
whether the input positions of the diagonals differ."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
from exposure import leaves_ac, par_reachable_pos
nmax = int(sys.argv[1])
Lf, Tf, Pf = gen_all(nmax, (0,))
summ = Counter(); shown = 0
for n in range(3, nmax + 1):
    for F in Lf[n] + Tf[n] + Pf[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        if F[0] == 'T' and ('a', 0, 1) in F[1]: continue
        P = binary(F)
        hXP = hom(X, P)
        if not hXP: continue
        lv = list(leaves_ac(F))
        res = []
        for D in hXP:
            Dmap = {}
            for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
            x0 = Dmap[0] - 1
            lit, path = lv[x0]
            exposed = any(node[0] == 'P' and any(j != idx and c == ('a', 0, 1) for j, c in enumerate(node[1])) for (node, idx) in path)
            negexp = any(node[0] == 'P' and any(j != idx and c == ('a', 0, -1) for j, c in enumerate(node[1])) for (node, idx) in path)
            res.append((exposed, negexp, x0))
        for (e, ne, x0) in res:
            summ[('|S(X,P)|', min(len(hXP), 3), 'pos exposure', e, 'neg literal at a spine par', ne)] += 1
        if any(not e for (e, ne, x0) in res) and shown < 8:
            shown += 1
            print(ashow(F), '|S(X,P)| =', len(hXP), 'per Delta (pos exposure, neg exposure, x0):', res)
for k in sorted(summ, key=str): print(summ[k], k)
