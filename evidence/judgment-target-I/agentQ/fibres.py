"""Agent Q: for A = X candidates P, and every ordered pair (pi_i, pi_j), i != j, the sizes of the
fibres of Phi_P over (pi_i, pi_j) [identity fibre], (pi_i, pi_i) and (pi_j, pi_j) [diagonal fibres]."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
L, T, Pn = gen_all(nmax, atoms)
summ = Counter()
for n in range(1, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t, p, b = stats(F)
        if t - p != 0 or b != {0: 1}: continue
        P = binary(F)
        if len(hom(X, P)) != 1: continue
        hPA = hom(P, X); m = len(hPA)
        if m < 2: continue
        hPP = hom(P, P)
        idx = {q: i for i, q in enumerate(hPA)}
        comp = [(idx[compose(P, P, X, h, q)]) for h in hPP for q in hPA]
        # table[h][i] = index of pi_i h
        tab = [[idx[compose(P, P, X, h, q)] for q in hPA] for h in hPP]
        for i in range(m):
            for j in range(m):
                if i == j: continue
                f_id = sum(1 for r in tab if r[i] == i and r[j] == j)
                f_ii = sum(1 for r in tab if r[i] == i and r[j] == i)
                f_jj = sum(1 for r in tab if r[i] == j and r[j] == j)
                summ[('id fibre', f_id)] += 1
                summ[('diag fibres > 1', f_ii > 1 or f_jj > 1)] += 1
                summ[('id fibre ok and diag ok', f_id == 1 and f_ii == 1 and f_jj == 1)] += 1
print(dict(summ))
