"""Agent Q: for A = X, P with S(X,P) = {Delta} (or any Delta), pi in S(P,X), e = Delta pi:
the 2-swaps of e (an internal link (u*, w*) of pi on the input side and an internal link (nu, rho)
of Delta on the output side replaced by u*-rho, w*-nu) that are correct linkings of [P^perp, P].
Report, for every candidate P (d(P)=0, b_X(P)=1, n_P >= 3, S(X,P) and S(P,X) non-empty), whether
some (Delta, pi) has a correct 2-swap."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
L, T, Pn = gen_all(nmax, atoms)
summ = Counter()
bad = []
for n in range(3, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t, p, b = stats(F)
        if t - p != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP or not hPX: continue
        nP = n
        sq = Seq([dual(P), P])
        found = 0; total = 0; allpairs_equal = True
        for D in hXP:
            for pi in hPX:
                e = compose(P, X, P, pi, D)   # Delta . pi : P -> P
                # input side leaves 0..nP-1 (P^perp), output nP..2nP-1
                ins = [(a, c) for (a, c) in e if a < nP and c < nP]
                outs = [(a, c) for (a, c) in e if a >= nP and c >= nP]
                cross = [(a, c) for (a, c) in e if (a < nP) != (c < nP)]
                assert len(cross) == 1
                for (pa, ng) in ins:          # pa positive, ng negative (in [P^perp, P])
                    for (pa2, ng2) in outs:
                        new = [l for l in e if l not in ((pa, ng), (pa2, ng2))] + [(pa, ng2), (pa2, ng)]
                        total += 1
                        if is_correct(sq, new):
                            found += 1
        summ[('has correct 2-swap', found > 0)] += 1
        if found == 0: bad.append(ashow(F))
print(dict(summ))
print('without:', bad[:20], len(bad))
