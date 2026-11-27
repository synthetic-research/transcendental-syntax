"""Agent Q: the 3-rotation of e = Delta pi (A = X).  e has the bridge y*-x0, an internal link
(u*, w*) of pi (input side; u* negative, w* positive in [P^perp, P]) and an internal link (nu, rho)
of Delta (output side; nu negative, rho positive).  r = e - {y*x0, u*w*, nu rho} + {y*-rho, u*-x0,
w*-nu}.  For every candidate P: does some (Delta, pi, input link, output link) give a correct r?
And for every correct r: is pi_i r = pi for every pi_i in S(P,X)?  (The argument predicts yes.)"""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
L, T, Pn = gen_all(nmax, atoms)
summ = Counter(); bad = []
for n in range(3, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t, p, b = stats(F)
        if t - p != 0 or b.get(0, 0) != 1 or any(v for a, v in b.items() if a != 0): continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP or not hPX: continue
        nP = n
        sq = Seq([dual(P), P])
        sgn = sq.sign
        found = 0; pred_ok = True; allrot = 0
        for D in hXP:
            for pi in hPX:
                e = compose(P, X, P, pi, D)
                ins = [l for l in e if l[0] < nP and l[1] < nP]
                outs = [l for l in e if l[0] >= nP and l[1] >= nP]
                cross = [l for l in e if (l[0] < nP) != (l[1] < nP)]
                (c1, c2), = cross
                ystar, x0 = (c1, c2) if c1 < nP else (c2, c1)
                for (wst, ust) in ins:          # pairs are (positive, negative)
                    for (rho, nu) in outs:
                        allrot += 1
                        r = [l for l in e if l not in (cross[0], (wst, ust), (rho, nu))]
                        # new crossing links, oriented (positive, negative)
                        def o(a, c): return (a, c) if sgn[a] == 1 else (c, a)
                        r += [o(ystar, rho), o(ust, x0), o(wst, nu)]
                        r = frozenset(r)
                        if is_correct(sq, r):
                            found += 1
                            for q in hPX:
                                if compose(P, P, X, r, q) != pi:
                                    pred_ok = False
        summ[('correct 3-rotation exists', found > 0)] += 1
        summ[('prediction pi_i r = pi holds', pred_ok)] += 1
        if found == 0: bad.append(ashow(F))
print(dict(summ)); print('without:', bad[:30], len(bad))
