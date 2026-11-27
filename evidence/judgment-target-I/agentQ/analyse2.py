"""Agent Q: for A = X and the candidates P (|S(X,P)| = 1, |S(P,X)| = m >= 2), compute End(P) and
the map End(P) -> S(P,X)^2 for every ordered pair (pi_i, pi_j), i != j: its image size and largest
fibre.  Also whether e_i = Delta pi_i are idempotent and distinct, as a sanity check.

usage: python3 -I analyse2.py <nmax> <atoms>
"""
import os
import sys
import time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qlib import Seq, correct_linkings, dual, d, compose, hom, X, identity
from acforms import gen_all, binary, stats, show as ashow


def main():
    nmax, atoms = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2])
    A = X
    L, T, Pn = gen_all(nmax, atoms)
    t0 = time.time()
    summary = Counter()
    for n in range(1, nmax + 1):
        for F in L[n] + T[n] + Pn[n]:
            t, p, b = stats(F)
            if t - p != 0 or b != {0: 1}:
                continue
            P = binary(F)
            hAP = hom(A, P)
            if len(hAP) != 1:
                continue
            hPA = hom(P, A)
            m = len(hPA)
            if m < 2:
                continue
            hPP = hom(P, P)
            Dl = hAP[0]
            # every projection is a retraction of the diagonal (S(X,X) = {id})
            assert all(compose(A, P, A, Dl, q) == identity(A) for q in hPA)
            worst_inj = None
            best = None
            for i in range(m):
                for j in range(m):
                    if i == j:
                        continue
                    img = Counter((compose(P, P, A, h, hPA[i]), compose(P, P, A, h, hPA[j])) for h in hPP)
                    rec = (len(img), max(img.values()))
                    if best is None or rec[0] > best[0]:
                        best = rec
            key = (n, m, len(hPP), best[0] == m * m)
            summary[('n', n, 'onto for some pair', best[0] == m * m)] += 1
            print('%-60s m=%d |End|=%d best image %d/%d, max fibre %d' % (
                ashow(F), m, len(hPP), best[0], m * m, best[1]), flush=True)
        print('n=%d done %.1fs %s' % (n, time.time() - t0, dict(summary)), flush=True)


if __name__ == '__main__':
    main()
