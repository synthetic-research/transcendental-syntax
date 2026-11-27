"""Agent N, (a3) under formulation F1: par-comonoids with counit into the empty codomain (evidence).

delta': [A] -> [A, A] is a member of |- A^perp, A, A (defect d(A) + 2); eps: [A] -> [] a member of
|- A^perp (defect -2 - d(A)). Both sign-tested forces d(A) = -2 and both of degree 0: correct
linkings. Laws, as equations of polycategory composites (single cuts):
  counit: eps o_a delta' = id_A = eps o_b delta';
  coassociativity: delta' o_a delta' = delta' o_b delta' (outputs reordered a1 a2 b ~ a b1 b2);
  cocommutativity: the exchange of the two outputs fixes delta'.
Also: the degree-1 cocommutative, coassociative par-copy of a negative atom (a G-net, no counit).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import mll
from mll import Seq, dual, cut, permute, ident, show
from f2 import formulas_with, charge


def check(A):
    SD = Seq([dual(A), A, A])
    SE = Seq([dual(A)])
    deltas, epss = SD.nets(), SE.nets()
    idA = ident(A)
    res = Counter()
    for dl in deltas:
        cocomm = permute(SD, dl, [0, 2, 1])[1] == dl
        _, l1 = cut(SD, dl, 1, SD, dl, 0)                  # [A^, A_b, A_a1, A_a2]
        S1 = Seq([dual(A), A, A, A])
        l1 = permute(S1, l1, [0, 2, 3, 1])[1]                 # [A^, A_a1, A_a2, A_b]
        _, l2 = cut(SD, dl, 2, SD, dl, 0)                  # [A^, A_a, A_b1, A_b2]
        coassoc = (l1 == l2)
        res['delta'] += 1
        res['delta cocommutative'] += cocomm
        res['delta coassociative'] += coassoc
        for e in epss:
            _, la = cut(SD, dl, 1, SE, e, 0)
            _, lb = cut(SD, dl, 2, SE, e, 0)
            if la == idA and lb == idA:
                res['(delta, eps) counital'] += 1
                res['(delta, eps) counital + coassociative'] += coassoc
                res['(delta, eps) counital + coassociative + cocommutative'] += (coassoc and cocomm)
    return res, len(deltas), len(epss)


if __name__ == '__main__':
    tot = Counter()
    examples = []
    for n in (2, 4):
        for atoms in ([0], [0, 1]):
            for A in formulas_with(n, atoms, lambda F: mll.defect([F]) == -2 and charge(F) == {}
                                   and set(atoms) <= {i for i, s in mll.lits(F)}):
                res, nd, ne = check(A)
                tot['formulas'] += 1
                tot.update(res)
                if res['(delta, eps) counital + coassociative'] and len(examples) < 4:
                    examples.append(show(A))
    print('Formulas with defect -2 and zero charge (n = 2, 4 leaves, over one or two atoms):')
    for k, v in sorted(tot.items()):
        print('  ', k, v)
    print('  examples with a counital coassociative par-comonoid:', examples)
    # the matrix coalgebra on X (x) X^perp, explicitly
    X, Xn = ('a', 0, 1), ('a', 0, -1)
    print('A = X (x) X^perp:', dict(check(('t', X, Xn))[0]))
    # the negative atom's degree-1 par-copy, through agent M's G-net enumeration
    from gnets import Sequent, gnets
    seq = Sequent([X, Xn, Xn])      # [X^perp] -> [X^perp, X^perp]
    nets = gnets(seq)
    print('G-nets of |- X, X^perp, X^perp (delta for X^perp, degree 1):', nets)
    swap = {0: 0, 1: 2, 2: 1}
    for P, C in nets:
        sw = (tuple(sorted((frozenset(swap[x] for x in b) for b in P), key=sorted)),
              tuple(sorted((frozenset(swap[x] for x in b) for b in C), key=sorted)))
        print('   net', [sorted(b) for b in P], [sorted(c) for c in C], 'cocommutative:', sw == (P, C))
    print('G-nets of |- X^perp, X, X (delta for X, degree 1):')
    seq3 = Sequent([Xn, X, X])
    for P, C in gnets(seq3):
        sw3 = {0: 0, 1: 2, 2: 1}
        swn = (tuple(sorted((frozenset(sw3[x] for x in b) for b in P), key=sorted)),
               tuple(sorted((frozenset(sw3[x] for x in b) for b in C), key=sorted)))
        print('   net', [sorted(b) for b in P], [sorted(c) for c in C], 'cocommutative:', swn == (P, C))
