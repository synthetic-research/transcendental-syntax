"""Agent Q: positions along the Hamiltonian path H = N u M_pi (from x0 to y) of the input and output
links whose 3-rotation is correct, and which of the two criteria holds:
  IN(j):  pi opened at its j-th M-edge (v_{2j-2}*, v_{2j-1}*) is a correct arrow P -> X (x) (X -o X)
  OUT(j): Delta opened at its j-th N-edge (v_{2j-1}, v_{2j}) is a correct arrow (X -o X) -o X -> P
r(i, j) is correct iff IN(i) or OUT(j).  Tally, over all (P, Delta, pi), which j satisfy IN / OUT."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow
nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
L, T, Pn = gen_all(nmax, atoms)
Q = tensor(X, lolli(X, X))           # X (x) (X^perp par X): leaves qx(+), qc(-), qd(+)
Qp = par(X, tensor(X, Xd))           # X par (X (x) X^perp) = (X -o X) -o X: leaves q_rho(+), q_x0(+), q_nu(-)
summ = Counter(); ex = []
for n in range(3, nmax + 1):
    for F in L[n] + T[n] + Pn[n]:
        t, p, b = stats(F)
        if t - p != 0 or b.get(0, 0) != 1 or any(v for a, v in b.items() if a != 0): continue
        P = binary(F)
        hXP, hPX = hom(X, P), hom(P, X)
        if not hXP or not hPX: continue
        nP = n
        sPQ = Seq([dual(P), Q]); sQpP = Seq([dual(Qp), P])
        for D in hXP:
            Dmap = {}
            for a_, c_ in D: Dmap[a_] = c_; Dmap[c_] = a_
            # Delta on [X^perp, P]: leaf 0 = a, P leaves 1..nP
            x0 = Dmap[0] - 1
            for pi in hPX:
                pmap = {}
                for a_, c_ in pi: pmap[a_] = c_; pmap[c_] = a_
                # pi on [P^perp, X]: P^perp leaves 0..nP-1, out = nP
                y = pmap[nP]
                # Hamiltonian path: x0 -M- v1 -N- v2 ...
                H = [x0]; cur = x0
                while cur != y:
                    v = pmap[cur]; H.append(v)
                    w = Dmap[v + 1] - 1; H.append(w); cur = w
                assert len(H) == nP, (H, nP)
                k = (nP - 1) // 2
                INs, OUTs = [], []
                for j in range(1, k + 1):
                    u, w = H[2 * j - 2], H[2 * j - 1]     # M-edge (u*, w*): u* negative in P^perp
                    # pi opened: u* - qx, w* - qc, y* - qd ; Q leaves at nP, nP+1, nP+2
                    links = [l for l in pi if not (set(l) & {u, w, nP})]
                    links += [(nP, u), (w, nP + 1), (nP + 2, y)]
                    if is_correct(sPQ, links): INs.append(j)
                    nu, rho = H[2 * j - 1], H[2 * j]     # N-edge in P
                    # Delta opened: Q'^perp = q_rho* (x) (q_x0* par q_nu*): leaves 0 (q_rho*, -), 1 (q_x0*, -), 2 (q_nu*, +)
                    # P leaves at 3..3+nP-1
                    links = [(a_ + 2, c_ + 2) for (a_, c_) in D if not (set((a_ - 1, c_ - 1)) & {nu, rho, -1})]
                    links += [(rho + 3, 0), (x0 + 3, 1), (2, nu + 3)]
                    if is_correct(sQpP, links): OUTs.append(j)
                summ[("IN some", bool(INs), "OUT some", bool(OUTs))] += 1
                one = len(hXP) == 1
                summ[("|S(X,P)|=1", one, "every j: IN(j) or OUT(j)", all((j in INs) or (j in OUTs) for j in range(1, k + 1)))] += 1
                summ[("|S(X,P)|=1", one, "some j", bool(INs or OUTs))] += 1
                summ[("|S(X,P)|=1", one, "IN(1)", 1 in INs, "OUT(k)", k in OUTs)] += 1
                summ[('IN first edge', 1 in INs)] += 1
                summ[('IN last edge', k in INs)] += 1
                summ[('OUT first edge', 1 in OUTs)] += 1
                summ[('OUT last edge', k in OUTs)] += 1
                summ[('IN(1) or OUT(k)', 1 in INs or k in OUTs)] += 1
                summ[('IN(k) or OUT(1)', k in INs or 1 in OUTs)] += 1
                if not INs and not OUTs: ex.append(ashow(F))
for kk in sorted(summ, key=str): print(kk, summ[kk])
print('neither:', ex[:10], len(ex))
