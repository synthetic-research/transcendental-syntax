"""Agent N, (a3) under formulation F2: cartesian subcategories of the degree-0 sector (MLL linkings).

1. The binary example R2 = {X, P2}, P2 = X * ((X^ | X) * (X^ | X)): a section D: X -> P2 with two
   distinct retractions p, p', the swap t, and the product property of P2 = X x X inside R2.
2. Lemma T, exhaustively on small objects: if t: P -> P is an isomorphism, D: Y -> P a section of a
   retraction q (q o D = id), t o D = D and q o t = q, then t = id.
3. The ternary configuration (three distinct retractions q1, q2, q3 of one D and an automorphism t
   with t D = D, q1 t = q2, q3 t = q3) never occurs.
Evidence only: the hand proof is in the report.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from mll import Seq, dual, nleaves, hom, comp, ident, weight, show, tensors, pars

X = ('a', 0, 1)
Xn = ('a', 0, -1)
U = ('p', Xn, X)          # X^perp par X  (= X -o X)


def part1():
    P2 = ('t', X, ('t', U, U))
    _, HXP = hom(X, P2)
    _, HPX = hom(P2, X)
    _, HPP = hom(P2, P2)
    idX, idP = ident(X), ident(P2)
    print('Part 1: P2 =', show(P2), '| weight', weight(P2), weight(X))
    print('  |Hom(X,P2)| =', len(HXP), '|Hom(P2,X)| =', len(HPX), '|Hom(P2,P2)| =', len(HPP))
    autos = [t for t in HPP if all(len([x for x in pr if x < nleaves(P2)]) == 1 for pr in t)]
    print('  automorphisms of P2 (all-crossing nets):', len(autos))
    for D in HXP:
        rets = [p for p in HPX if comp(X, P2, X, D, p) == idX]
        print('  section D with', len(rets), 'retractions')
        if len(rets) == 2:
            p, q = rets
            t = [t for t in autos if t != idP and comp(X, P2, P2, D, t) == D
                 and comp(P2, P2, X, t, p) == q and comp(P2, P2, X, t, q) == p]
            print('   swap t found:', len(t))
            t = t[0]
            # the subcategory R2: X, P2 with id_X, id_P, D, p, q, t, D p, D q
            Dp, Dq = comp(P2, X, P2, p, D), comp(P2, X, P2, q, D)
            homs = {('X', 'X'): {idX}, ('X', 'P'): {D}, ('P', 'X'): {p, q},
                    ('P', 'P'): {idP, t, Dp, Dq}}
            obj = {'X': X, 'P': P2}
            closed = True
            for (a, b), F in homs.items():
                for (b2, c), G in homs.items():
                    if b2 != b:
                        continue
                    for f in F:
                        for g in G:
                            h = comp(obj[a], obj[b], obj[c], f, g)
                            if h not in homs[(a, c)]:
                                closed = False
            print('   R2 closed under composition:', closed, '| distinct P->P arrows:',
                  len(homs[('P', 'P')]))
            # product property: Hom(Z, P) -> Hom(Z, X)^2, h -> (p h, q h), bijective for Z in R2
            for z in ('X', 'P'):
                image = {(comp(obj[z], P2, X, h, p), comp(obj[z], P2, X, h, q)) for h in homs[(z, 'P')]}
                full = {(f, g) for f in homs[(z, 'X')] for g in homs[(z, 'X')]}
                print('   Z =', z, ': pairing bijective:', image == full and
                      len(image) == len(homs[(z, 'P')]))


def formulas_with(n, atoms, want):
    """Formulas with n leaves over atoms, filtered by want(F)."""
    memo = {}

    def forms(k):
        if k in memo:
            return memo[k]
        if k == 1:
            out = [('a', i, s) for i in atoms for s in (1, -1)]
        else:
            out = [(c, A, B) for m in range(1, k) for A in forms(m) for B in forms(k - m)
                   for c in ('t', 'p')]
        memo[k] = out
        return out
    return [F for F in forms(n) if want(F)]


def charge(F):
    c = Counter()
    from mll import lits
    for i, s in lits(F):
        c[i] += s
    return {i: v for i, v in c.items() if v}


def part23(Ys, maxP):
    st = Counter()
    maxret = Counter()
    for Y in Ys:
        for n in range(1, maxP + 1):
            Ps = formulas_with(n, sorted({l[0] for l in __import__('mll').lits(Y)}),
                               lambda F: weight(F) == weight(Y) and charge(F) == charge(Y))
            for P in Ps:
                _, HYP = hom(Y, P)
                if not HYP:
                    continue
                _, HPY = hom(P, Y)
                SPP = Seq([dual(P), P])
                nP = nleaves(P)
                # automorphisms: all-crossing correct linkings
                autos = [L for L in SPP.linkings()
                         if all(len([x for x in pr if x < nP]) == 1 for pr in L) and SPP.correct(L)]
                idY, idP = ident(Y), ident(P)
                st['pairs (Y,P) with a map Y->P'] += 1
                for D in HYP:
                    rets = [q for q in HPY if comp(Y, P, Y, D, q) == idY]
                    maxret[len(rets)] += 1
                    fixD = [t for t in autos if comp(Y, P, P, D, t) == D]
                    for q in rets:
                        for t in fixD:
                            st['checked (D, q, t)'] += 1
                            if comp(P, P, Y, t, q) == q and t != idP:
                                st['LEMMA T FAILS'] += 1
                                print('LEMMA T FAILS', show(Y), show(P), D, q, t)
                    # ternary configurations
                    for q1, q2, q3 in itertools.permutations(rets, 3):
                        for t in fixD:
                            if comp(P, P, Y, t, q1) == q2 and comp(P, P, Y, t, q3) == q3:
                                st['TERNARY FOUND'] += 1
    return st, maxret


if __name__ == '__main__':
    part1()
    Ys = [X, ('t', X, Xn), ('p', X, Xn), ('t', X, X), ('p', X, X)]
    maxP = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    st, maxret = part23(Ys, maxP)
    print('Part 2/3 (Y in', [show(Y) for Y in Ys], ', P up to', maxP, 'leaves):')
    for k, v in sorted(st.items()):
        print('  ', k, v)
    print('   sections by number of retractions:', dict(sorted(maxret.items())))
    # the threading family P_m = X * (U * (U * ...)) with m cups
    for m in (2, 3):
        P = U
        for _ in range(m - 1):
            P = ('t', U, P)
        P = ('t', X, P)
        _, HXP = hom(X, P)
        _, HPX = hom(P, X)
        nP = nleaves(P)
        SPP = Seq([dual(P), P])
        autos = [L for L in SPP.linkings()
                 if all(len([x for x in pr if x < nP]) == 1 for pr in L) and SPP.correct(L)]
        idX, idP = ident(X), ident(P)
        for D in HXP:
            rets = [q for q in HPX if comp(X, P, X, D, q) == idX]
            fixD = [t for t in autos if comp(X, P, P, D, t) == D]
            bad = sum(1 for q in rets for t in fixD if t != idP and comp(P, P, X, t, q) == q)
            tern = sum(1 for q1, q2, q3 in itertools.permutations(rets, 3) for t in fixD
                       if comp(P, P, X, t, q1) == q2 and comp(P, P, X, t, q3) == q3)
            print('P_%d = %s: section with %d retractions; %d automorphisms fix D; '
                  'Lemma T failures %d; ternary configurations %d'
                  % (m, show(P), len(rets), len(fixD), bad, tern))
