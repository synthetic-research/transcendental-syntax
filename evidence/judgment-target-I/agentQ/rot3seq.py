"""Agent Q: along H = x0 -M1- v1 -N1- v2 -M2- ... -Nk- y, the pattern of good links:
IN(j) (M-link j of t is good) and OUT(j) (N-link j of Delta is good).  Tally patterns."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
L, T, Pn = gen_all(nmax, atoms)
Q = tensor(X, lolli(X, X)); Qp = par(X, tensor(X, Xd))
pat = Counter(); ex = {}
for n in range(3, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t_, p_, b = stats(F)
        if t_ - p_ != 0 or b != {0: 1}: continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if len(hXP) != 1 or not hPX: continue
        nP = n; sPQ = Seq([dual(P), Q]); sQpP = Seq([dual(Qp), P])
        D = hXP[0]
        Dmap = {}
        for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
        x0 = Dmap[0] - 1
        for pi in hPX:
            pmap = {}
            for a_, c_ in pi: pmap[a_] = c_; pmap[c_] = a_
            y = pmap[nP]
            H = [x0]; cur = x0
            while cur != y:
                v = pmap[cur]; H.append(v); w = Dmap[v + 1] - 1; H.append(w); cur = w
            k = (nP - 1) // 2
            s = ''
            for j in range(1, k + 1):
                u, w = H[2 * j - 2], H[2 * j - 1]
                links = [l for l in pi if not (set(l) & {u, w, nP})] + [(nP, u), (w, nP + 1), (nP + 2, y)]
                i_ok = is_correct(sPQ, links)
                nu, rho = H[2 * j - 1], H[2 * j]
                links = [(a_ + 2, c_ + 2) for (a_, c_) in D if not (set((a_ - 1, c_ - 1)) & {nu, rho, -1})]
                links += [(rho + 3, 0), (x0 + 3, 1), (2, nu + 3)]
                o_ok = is_correct(sQpP, links)
                s += ('I' if i_ok else 'i') + ('O' if o_ok else 'o') + ' '
            pat[s.strip()] += 1
            ex.setdefault(s.strip(), ashow(F))
for kk in sorted(pat): print('%-30s %5d  e.g. %s' % (kk, pat[kk], ex[kk]))
