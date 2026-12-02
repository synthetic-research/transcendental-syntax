"""Blind reproduction of the computations reported in H7-R17 (issue #58, comment 7339776839),
section "Checks / next verification gate".

My reading of the note's definitions (R17a, c, d; composition from R15d).

* A decorated relation R is a set of triples (x, y, U), U a subset of the finite key set K.
  Composition (R15d's disjoint join): (S * R)(x, z, U) iff there are y, U1, U2 with R(x, y, U1),
  S(y, z, U2), U1 and U2 disjoint, U = U1 + U2.
* M_n R relates a size-n multiset [x_i] to a size-n multiset [y_i] with footprint U iff, for some
  pairing of the n positions, R(x_i, y_i, U_i) with the U_i pairwise disjoint and U their union.
* "Scalar functoriality": R, S on the one-point set, so each is a family of footprints; K has two
  keys (16 families).  One comparison = one (R, S, n): M_n(S * R) against M_n(S) * M_n(R).
* "Plain binary relations on 2 values": R, S subsets of 2 x 2, no footprints; same comparison.
* Cutoff witness (R17d): T_N A = multisets of size at most N; delta relates m to every multiset
  of multisets, each layer of size at most N, whose flattening is m; T_N of a relation is the
  same-size matching lift.  The witness: input the empty multiset, target Z = N groups each of N
  empty multisets; reachable through T_N(delta) after delta, not through delta after delta.

Extra, not claimed as run: the largest nonzero grade of a scalar (R17c), the failure of the
diagonal's naturality (R17c), and the two digging routes compared on every input and target for
N = 1 and N = 2 with a one-point A.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H7-R17.py
"""
import itertools
import platform


def subsets(keys):
    keys = list(keys)
    return [frozenset(k for k, b in zip(keys, bits) if b) for bits in itertools.product((0, 1), repeat=len(keys))]


def compose(S, R):
    """(S * R): first R, then S; decorated relations as sets of (x, y, U)."""
    return {(x, z, U1 | U2) for (x, y, U1) in R for (y2, z, U2) in S if y2 == y and not (U1 & U2)}


def multisets(vals, n):
    return [tuple(c) for c in itertools.combinations_with_replacement(sorted(vals), n)]


def lift(R, n, xs, ys):
    """M_n R on the value sets xs, ys."""
    out = set()
    for X in multisets(xs, n):
        for Y in multisets(ys, n):
            for perm in set(itertools.permutations(Y)):
                # all ways to pick disjoint footprints for the pairs (X[i], perm[i])
                options = [[U for (x, y, U) in R if x == X[i] and y == perm[i]] for i in range(n)]
                for choice in itertools.product(*options):
                    ok = True
                    acc = frozenset()
                    for U in choice:
                        if acc & U:
                            ok = False
                            break
                        acc = acc | U
                    if ok:
                        out.add((X, Y, acc))
    return out


def main():
    out = [f"Python {platform.python_version()}", "", "## Scalar functoriality, two keys"]
    K2 = subsets('rs')
    families = [frozenset(F) for F in subsets(K2)]
    n_cmp = fails = 0
    for F in families:
        R = {('*', '*', U) for U in F}
        for G in families:
            S = {('*', '*', U) for U in G}
            SR = compose(S, R)
            for n in range(5):
                n_cmp += 1
                if lift(SR, n, ['*'], ['*']) != compose(lift(S, n, ['*'], ['*']), lift(R, n, ['*'], ['*'])):
                    fails += 1
    out.append(f"footprint families {len(families)}; comparisons (pairs x grades 0..4) {n_cmp}; failures {fails}")

    out.append("")
    out.append("## Plain binary relations on two values")
    pairs = [(i, j) for i in range(2) for j in range(2)]
    rels = [frozenset(p for p, b in zip(pairs, bits) if b) for bits in itertools.product((0, 1), repeat=4)]
    E = frozenset()
    n_cmp2 = fails2 = 0
    for r in rels:
        R = {(x, y, E) for (x, y) in r}
        for s in rels:
            S = {(x, y, E) for (x, y) in s}
            SR = compose(S, R)
            for n in range(4):
                n_cmp2 += 1
                if lift(SR, n, range(2), range(2)) != compose(lift(S, n, range(2), range(2)), lift(R, n, range(2), range(2))):
                    fails2 += 1
    out.append(f"relations {len(rels)}; comparisons (pairs x grades 0..3) {n_cmp2}; failures {fails2}")

    out.append("")
    out.append("## Cutoff witness for T_N")

    def msum(blocks):
        acc = []
        for b in blocks:
            acc += list(b)
        return tuple(sorted(acc, key=repr))

    witness = {}
    for N in (2, 3, 4):
        empty = ()
        block = tuple([empty] * N)                 # N empty A-multisets: an element of T_N(T_N A)
        Z = tuple([block] * N)                     # N such groups: an element of T_N^3 A
        # intermediates M1 in T_N(T_N A) with delta_A([], M1): all blocks empty, at most N of them
        inter = [tuple([empty] * k) for k in range(N + 1)]
        # route 1: T_N(delta_A) after delta_A: same size, and each block of M1 related by delta_A to a block of Z
        route1 = any(len(M1) == len(Z) and all(msum(z) == b and len(z) <= N and all(len(x) <= N for x in z)
                                               for b, z in zip(M1, Z)) for M1 in inter)
        # route 2: delta_(T_N A) after delta_A: the one-level flattening of Z must be the intermediate
        flatZ = msum(Z)
        route2 = any(flatZ == M1 for M1 in inter) and len(flatZ) <= N
        witness[N] = (route1, route2, len(flatZ))
        out.append(f"N = {N}: Z reached by T_N(delta) after delta: {route1}; by delta after delta: {route2} "
                   f"(the intermediate would need {len(flatZ)} empty blocks, more than N)")

    out.append("")
    out.append("## Extra: both digging routes on every input and target, one-point A")

    def TN(vals, N):
        res = []
        for k in range(N + 1):
            res += [tuple(c) for c in itertools.combinations_with_replacement(sorted(vals, key=repr), k)]
        return res

    full = {}
    for N in (1, 2):
        A = ['x']
        T1 = TN(A, N)
        T2 = TN(T1, N)
        T3 = TN(T2, N)
        delta_A = {(m, M) for m in T1 for M in T2 if msum(M) == m}
        delta_T = {(M, Z) for M in T2 for Z in T3 if msum(Z) == M}
        # T_N(delta_A): same-size matching lift
        lifted = set()
        for M in T2:
            for Z in T3:
                if len(M) == len(Z) and any(all((b, z) in delta_A for b, z in zip(M, perm))
                                            for perm in set(itertools.permutations(Z))):
                    lifted.add((M, Z))
        r1 = {(m, Z) for (m, M) in delta_A for (M2, Z) in lifted if M2 == M}
        r2 = {(m, Z) for (m, M) in delta_A for (M2, Z) in delta_T if M2 == M}
        full[N] = (len(T1), len(T2), len(T3), len(r1), len(r2), len(r1 - r2), len(r2 - r1))
        out.append(f"N = {N}: |T A|, |T^2 A|, |T^3 A| = {len(T1)}, {len(T2)}, {len(T3)}; pairs via T(delta).delta {len(r1)}; "
                   f"via delta.delta {len(r2)}; only the first {len(r1 - r2)}; only the second {len(r2 - r1)}; "
                   f"routes equal: {r1 == r2}")

    out.append("")
    out.append("## Extra: R17c")
    grade_ok = True
    for F in families:
        R = {('*', '*', U) for U in F}
        nonzero = [n for n in range(6) if lift(R, n, ['*'], ['*'])]
        if frozenset() in F:
            want = list(range(6))
        else:
            best = 0
            for k in range(1, len(F) + 1):
                for combo in itertools.combinations(F, k):
                    if all(not (a & b) for a, b in itertools.combinations(combo, 2)):
                        best = max(best, k)
            want = list(range(best + 1))
        if nonzero != want:
            grade_ok = False
    out.append(f"nonzero grades of a scalar = 0..(largest set of pairwise disjoint footprints), or all grades if the empty "
               f"footprint is present: holds for all 16 families: {grade_ok}")
    R = {('x', 'a', E), ('x', 'b', E)}
    d2 = lambda vals: {(v, (v, v), E) for v in vals}
    left = compose(lift(R, 2, ['x'], ['a', 'b']), d2(['x']))        # diagonal, then M_2 R
    right = compose(d2(['a', 'b']), R)                               # R, then diagonal
    out.append(f"diagonal naturality on x -> a or b: M_2 R after d_2 gives {sorted(y for _, y, _ in left)}; "
               f"d_2 after R gives {sorted(y for _, y, _ in right)}; equal: {left == right}")
    Rr = {('*', '*', frozenset('r'))}
    left = compose(lift(Rr, 2, ['*'], ['*']), d2(['*']))
    right = compose(d2(['*']), Rr)
    out.append(f"diagonal naturality on the unit with footprint {{r}}: left has {len(left)} rows, right has {len(right)}")

    out.append("")
    out.append("## Comparison with H7-R17 as posted")
    rep = [
        ("scalar functoriality comparisons", 1280, n_cmp),
        ("scalar functoriality holds", 0, fails),
        ("plain relation comparisons", 1024, n_cmp2),
        ("plain relation functoriality holds", 0, fails2),
        ("cutoff witness N = 2, 3, 4: first route reaches Z, second does not", [(True, False)] * 3,
         [witness[N][:2] for N in (2, 3, 4)]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
