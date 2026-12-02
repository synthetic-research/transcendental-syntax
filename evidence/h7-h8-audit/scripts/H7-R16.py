"""Blind reproduction of the computations reported in H7-R16 (issue #58, comment 7339669276),
section "Checks and next gate".

My reading of the note's definitions (R16a, d).

* Keys K = P + H, three public and three private; a footprint is a subset of K (64 of them);
  pi_P(U) = U meet P.
* "All 64 x 64 footprint pairs ... disjoint pairs satisfy projection/union": for every pair
  (U1, U2), if they are disjoint then pi_P(U1) and pi_P(U2) are disjoint and
  pi_P(U1 + U2) = pi_P(U1) + pi_P(U2).
* "Pairs with public-only continuation": pairs (U, C) with C inside P; the check is
  U disjoint from C iff pi_P(U) disjoint from C.
* Symmetric private-support families (R16d): for a pool H of N keys, a family of subsets of H
  invariant under all permutations = a set D of sizes.  For two such families the explicit
  composition {T1 + T2 : T1, T2 disjoint} is compared with the truncated convolution
  {d1 + d2 <= N}.  One "family pair" = one (N, D1, D2), N = 0..5.

Extra, not claimed as run (R16a's hand statements, on scalar relations with one public and two
private keys): the inclusion pi_P(C * B) inside pi_P(C) * pi_P(B); equality when C is
public-only; and the criterion "equality for all C iff every projected row of B has a witness
with no private key".

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H7-R16.py
"""
import itertools
import platform


def subsets(keys):
    keys = list(keys)
    return [frozenset(k for k, b in zip(keys, bits) if b) for bits in itertools.product((0, 1), repeat=len(keys))]


def main():
    out = [f"Python {platform.python_version()}", "", "## Footprint pairs on 3 public + 3 private keys"]
    P = frozenset(['p1', 'p2', 'p3'])
    H = frozenset(['h1', 'h2', 'h3'])
    foot = subsets(sorted(P | H))
    pairs = disjoint = bad = 0
    for U1 in foot:
        for U2 in foot:
            pairs += 1
            if not (U1 & U2):
                disjoint += 1
                if ((U1 & P) & (U2 & P)) or ((U1 | U2) & P) != ((U1 & P) | (U2 & P)):
                    bad += 1
    pub = subsets(sorted(P))
    cont = bad2 = 0
    for U in foot:
        for C in pub:
            cont += 1
            if (not (U & C)) != (not ((U & P) & C)):
                bad2 += 1
    out.append(f"footprints {len(foot)}; pairs {pairs}; disjoint pairs {disjoint} (projection/union failures {bad}); "
               f"pairs with a public-only continuation {cont} (equivalence failures {bad2})")

    out.append("")
    out.append("## Symmetric private-support families, capacities 0..5")
    fam_pairs = bad3 = 0
    per_N = []
    for N in range(6):
        pool = list(range(N))
        subs = subsets(pool)
        size_sets = subsets(range(N + 1))
        count = 0
        for D1 in size_sets:
            F1 = [T for T in subs if len(T) in D1]
            for D2 in size_sets:
                F2 = [T for T in subs if len(T) in D2]
                count += 1
                explicit = {T1 | T2 for T1 in F1 for T2 in F2 if not (T1 & T2)}
                conv = {d1 + d2 for d1 in D1 for d2 in D2 if d1 + d2 <= N}
                want = {T for T in subs if len(T) in conv}
                if explicit != want:
                    bad3 += 1
        per_N.append(count)
        fam_pairs += count
    out.append(f"family pairs by capacity {per_N}; total {fam_pairs}; failures {bad3}")

    out.append("")
    out.append("## Extra: R16a on scalar relations, 1 public + 2 private keys")
    Pk, Hk = frozenset(['p']), frozenset(['h1', 'h2'])
    foot = subsets(sorted(Pk | Hk))
    fams = [frozenset(F) for F in subsets(foot)]
    star = lambda C, B: frozenset(U1 | U2 for U1 in B for U2 in C if not (U1 & U2))
    proj = lambda F: frozenset(U & Pk for U in F)
    incl = eq_pub = True
    strict = 0
    for B in fams:
        for C in fams:
            lhs, rhs = proj(star(C, B)), star(proj(C), proj(B))
            if not lhs <= rhs:
                incl = False
            if lhs != rhs:
                strict += 1
            if all(U <= Pk for U in C) and lhs != rhs:
                eq_pub = False
    crit = True
    for B in fams:
        all_eq = all(proj(star(C, B)) == star(proj(C), proj(B)) for C in fams)
        witness = all(any(U <= Pk and U == S for U in B) for S in proj(B))
        if all_eq != witness:
            crit = False
    out.append(f"families {len(fams)}; pairs {len(fams) ** 2}; inclusion always: {incl}; strict in {strict} pairs; "
               f"equality whenever C is public-only: {eq_pub}; the universal criterion holds for every B: {crit}")
    same_h = star(frozenset([frozenset(['h1'])]), frozenset([frozenset(['h1'])]))
    out.append(f"both unit rows consuming the same private key: composite has {len(same_h)} rows; "
               f"the projected composite has {len(star(proj(frozenset([frozenset(['h1'])])), proj(frozenset([frozenset(['h1'])]))))}")

    out.append("")
    out.append("## Comparison with H7-R16 as posted")
    rep = [
        ("footprint pairs examined (64 x 64)", 4096, pairs),
        ("disjoint pairs", 729, disjoint),
        ("projection/union holds on them", 0, bad),
        ("pairs with public-only continuation", 512, cont),
        ("disjointness equivalence holds on them", 0, bad2),
        ("symmetric family pairs, capacities 0..5", 5460, fam_pairs),
        ("explicit union = truncated convolution", 0, bad3),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
