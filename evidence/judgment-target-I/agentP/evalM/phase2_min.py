"""Agent M, phase 2: minimal examples of a fibre map that is not onto / not injective, and the unit
laws for groupings (composition with the identity G-net of A, whose grouping is discrete)."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from gnets import Sequent, gnets, formulas
from run_m29 import sequents
from phase2 import dual, leaves_of, fuse, path_compose


def nets_by_pairing(fs):
    s = Sequent(fs)
    by = {}
    for P, C in gnets(s, linear_only=True):
        by.setdefault(frozenset(C), []).append((P, C))
    return s, by


def search(maxtotal):
    best = {}
    FA = formulas(3, (0, 1))
    Alist = [A for m in FA for A in FA[m]]
    ctxs = sequents((0, 1), 2, 3) + [[]]
    for A in Alist:
        nA = leaves_of(A)
        for G in ctxs:
            for D in ctxs:
                if not G and not D:
                    continue
                s1, by1 = nets_by_pairing([A] + G)
                if not by1:
                    continue
                s2, by2 = nets_by_pairing([dual(A)] + D)
                if not by2:
                    continue
                total = s1.n + s2.n
                if total > maxtotal:
                    continue
                sc, byc = nets_by_pairing(G + D)
                for pi1, f1 in by1.items():
                    for pi2, f2 in by2.items():
                        pc = path_compose(nA, s1.n, s2.n, pi1, pi2)
                        target = {frozenset(P) for P, C in byc.get(pc, [])}
                        image = Counter(fuse(nA, s1, n1, s2, n2)[0] for n1 in f1 for n2 in f2)
                        key = (total, s1.n, s2.n)
                        if set(image) != target and ('not onto' not in best or key < best['not onto'][0]):
                            best['not onto'] = (key, A, G, D, sorted(map(sorted, pi1)), sorted(map(sorted, pi2)),
                                                [sorted(map(sorted, n[0])) for n in f1],
                                                [sorted(map(sorted, n[0])) for n in f2],
                                                [sorted(map(sorted, P)) for P in image],
                                                [sorted(map(sorted, P)) for P in target])
                        if any(v > 1 for v in image.values()) and ('not injective' not in best or key < best['not injective'][0]):
                            best['not injective'] = (key, A, G, D, sorted(map(sorted, pi1)), sorted(map(sorted, pi2)),
                                                     [sorted(map(sorted, n[0])) for n in f1],
                                                     [sorted(map(sorted, n[0])) for n in f2],
                                                     {str(sorted(map(sorted, P))): v for P, v in image.items()},
                                                     [sorted(map(sorted, P)) for P in target])
    for k, v in best.items():
        print(k, v, flush=True)


def units(maxctx):
    """Compose every linear G-net on (A, Gamma) with the identity G-net on (A^perp, A): its pairing
    is position-wise and its grouping discrete (one pair per star). The composite must be the
    first net, leaf for leaf (A's leaves replaced by the identity's copy of A, at the end)."""
    st = Counter()
    FA = formulas(2, (0, 1))
    for A in [A for m in FA for A in FA[m]]:
        nA = leaves_of(A)
        s2, by2 = nets_by_pairing([dual(A), A])
        ident = frozenset(frozenset((i, nA + i)) for i in range(nA))
        if ident not in by2:
            st['FAIL identity linking has no G-net'] += 1
            continue
        if len(by2[ident]) != 1 or len(by2[ident][0][0]) != nA:
            st['FAIL identity fibre not the discrete grouping'] += 1
        idnet = by2[ident][0]
        for G in sequents((0, 1), 2, maxctx):
            s1, by1 = nets_by_pairing([A] + G)
            for pi1, f1 in by1.items():
                for n1 in f1:
                    P, C, vb, cc, cyc = fuse(nA, s1, n1, s2, idnet)
                    # renumber: the composite is on Gamma ++ A; the first net is on A ++ Gamma
                    m = s1.n - nA
                    back = lambda j: j + nA if j < m else j - m
                    P1 = frozenset(frozenset(back(j) for j in B) for B in P)
                    C1 = frozenset(frozenset(back(j) for j in D) for D in C)
                    st['composites with the identity'] += 1
                    if P1 != frozenset(n1[0]) or C1 != frozenset(n1[1]):
                        st['FAIL unit law'] += 1
    print('units:', dict(st), flush=True)


if __name__ == '__main__':
    units(3)
    search(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
