"""Agent Q: search for nondegenerate binary products A x A in two-object full subcategories {A, P}.

P = A x A in the full subcategory {A, P} iff there are pi1, pi2 in S(P, A) such that
  Phi_Z: S(Z, P) -> S(Z, A)^2, f |-> (pi1 f, pi2 f) is a bijection for Z = A and Z = P.
Nondegenerate iff pi1 != pi2 (then P has two distinct parallel arrows into A; conversely two
distinct arrows Z => A with Z in the subcategory force pi1 != pi2).
A diagonal A -> P and projections P -> A force d(P) = d(A) (defect >= 0 both ways), so every hom-set
here has degree 0: correct linkings.  They also force the atom balances of P and A to agree.

usage: python3 -I search2.py <A-name> <nmax> <atoms>     e.g.  X 9 0     or   X 7 01
"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from qlib import Seq, correct_linkings, dual, nleaves, d, compose, hom, X, Xd, Y, Yd, tensor, par, lolli
from acforms import gen_all, binary, stats, show as ashow, normal

ANAMES = {
    'X': X,
    'XtX': tensor(X, X),
    'XpX': par(X, X),
    'XlX': lolli(X, X),
    'XtXd': tensor(X, Xd),
    'XtY': tensor(X, Y),
}


def balance(A):
    t, p, b = stats(normal(A))
    return b


def check_pair(A, P, hAA, hAP, hPA, hPP, pi1, pi2):
    def ok(Z, hZP, hZA):
        img = set()
        for f in hZP:
            img.add((compose(Z, P, A, f, pi1), compose(Z, P, A, f, pi2)))
        return len(img) == len(hZP) == len(hZA) ** 2
    return ok(A, hAP, hAA) and ok(P, hPP, hPA)


def main():
    aname, nmax, atoms = sys.argv[1], int(sys.argv[2]), tuple(int(c) for c in sys.argv[3])
    A = ANAMES[aname]
    dA, bA = d(A), balance(A)
    hAA = hom(A, A)
    L, T, Pn = gen_all(nmax, atoms)
    t0 = time.time()
    tally = {'candidates': 0, '|S(A,P)| ok': 0, 'm>=2': 0, '|End P| = m^2': 0, 'products': 0}
    found = []
    for n in range(1, nmax + 1):
        for F in L[n] + T[n] + Pn[n]:
            t, p, b = stats(F)
            if t - p != dA or b != bA:
                continue
            P = binary(F)
            tally['candidates'] += 1
            hAP = hom(A, P)
            if len(hAP) != len(hAA) ** 2:
                continue
            tally['|S(A,P)| ok'] += 1
            hPA = hom(P, A)
            m = len(hPA)
            if m < 2:
                continue
            tally['m>=2'] += 1
            hPP = correct_linkings(Seq([dual(P), P]), limit=m * m + 1)
            if len(hPP) != m * m:
                print('   reject %s: |S(A,P)|=%d m=%d |End P|%s%d' % (
                    ashow(F), len(hAP), m, '>' if len(hPP) > m * m else '=', len(hPP)), flush=True)
                continue
            tally['|End P| = m^2'] += 1
            good = [(i, j) for i in range(m) for j in range(m) if i != j and
                    check_pair(A, P, hAA, hAP, hPA, hPP, hPA[i], hPA[j])]
            print('   CANDIDATE %s m=%d: bijective pairs %s' % (ashow(F), m, good), flush=True)
            if good:
                tally['products'] += 1
                found.append((ashow(F), good))
        print('n=%d done, %s, %.1fs' % (n, tally, time.time() - t0), flush=True)
    print('FOUND', found)


if __name__ == '__main__':
    main()
