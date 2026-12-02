"""Blind reproduction of the computations reported in H7-R14 (issue #58, comment 7339405075),
end of section R14b: "Python check on 3 keys including absorbing zero: all 729 associativity
triples; 256 Boolean multiplicity families and Moebius inversion (below), 20 distinct Boolean
contextual classes; enumeration triangle d=1..4 equality raw counts 2,2,2,2 and selected
2,0,0,0; disequality raw 0,2,0,2 selected all zero."

My reading of the note's definitions (R14b, d; the triangle is R12c's).

* Monomials e_U, U a subset of three keys, and an absorbing zero (nine elements);
  e_U e_V = e_(U + V) if U and V are disjoint, else 0.  Associativity on all triples.
* A "Boolean multiplicity family" is m : P(K) -> {0, 1}.  N(S) = sum of m(U) over U disjoint from
  S.  Moebius inversion (R14d): m(U) = sum over V inside U of (-1)^|U - V| N(K - V).
* "Boolean contextual classes": two families are equivalent iff the same continuations S have a
  compatible occurrence (N(S) > 0 for the same S) (R14d's existence-only quotient).
* Triangle: three Boolean variables x, y, z with three equality (or disequality) constraints.
  Its connected d-sheet cover is the cycle of 3d variable copies with 3d constraints.  "Raw
  count" = assignments of the cover satisfying every constraint.  "Selected" (R14b): one key on
  every row of a single root slot, so the weight is x_r^d, nonzero iff d = 1.

Classes as well as counts: raw assignments modulo the deck transformations of the cover
(rotation by multiples of 3), which is the isomorphism of decorated covers of R12a.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H7-R14.py
"""
import itertools
import platform


def subsets(xs):
    xs = list(xs)
    return [frozenset(x for x, b in zip(xs, bits) if b) for bits in itertools.product((0, 1), repeat=len(xs))]


def main():
    out = [f"Python {platform.python_version()}", "", "## Square-zero monomials on three keys"]
    K = frozenset('abc')
    P = subsets(sorted(K))
    elems = P + [None]                       # None = the absorbing zero

    def mul(x, y):
        if x is None or y is None or (x & y):
            return None
        return x | y
    triples = bad = 0
    for x in elems:
        for y in elems:
            for z in elems:
                triples += 1
                if mul(mul(x, y), z) != mul(x, mul(y, z)):
                    bad += 1
    comm = all(mul(x, y) == mul(y, x) for x in elems for y in elems)
    out.append(f"elements {len(elems)}; associativity triples {triples}; failures {bad}; commutative: {comm}")

    out.append("")
    out.append("## Multiplicity families, Moebius inversion, contextual classes")
    fams = inv_bad = 0
    profiles = set()
    minimal_sets = set()
    for bits in itertools.product((0, 1), repeat=len(P)):
        fams += 1
        m = dict(zip(P, bits))
        N = {S: sum(m[U] for U in P if not (U & S)) for S in P}
        for U in P:
            rec = sum((-1) ** len(U - V) * N[K - V] for V in P if V <= U)
            if rec != m[U]:
                inv_bad += 1
        profiles.add(tuple(N[S] > 0 for S in P))
        support = [U for U in P if m[U]]
        minimal_sets.add(frozenset(U for U in support if not any(V < U for V in support)))
    out.append(f"families {fams}; Moebius inversion failures {inv_bad}; distinct existence profiles {len(profiles)}; "
               f"distinct sets of inclusion-minimal footprints (antichains) {len(minimal_sets)}")

    out.append("")
    out.append("## Triangle covers, d = 1..4")
    res = {}
    for kind, ok in (("equality", lambda u, v: u == v), ("disequality", lambda u, v: u != v)):
        raw, sel, cls = [], [], []
        for d in range(1, 5):
            n = 3 * d
            sols = [a for a in itertools.product((0, 1), repeat=n) if all(ok(a[i], a[(i + 1) % n]) for i in range(n))]
            raw.append(len(sols))
            sel.append(len(sols) if d == 1 else 0)
            orbits = {min(tuple(a[(i + 3 * s) % n] for i in range(n)) for s in range(d)) for a in sols}
            cls.append(len(orbits))
        res[kind] = (raw, sel, cls)
        out.append(f"{kind} triangle: raw assignment counts {raw}; selected (degree one only) {sel}; "
                   f"classes of raw assignments under deck transformations {cls}")

    out.append("")
    out.append("## R14c's unit-table fixture")
    e_empty, e_r = frozenset(), frozenset('a')
    out.append(f"g_r after f_empty: weight {'nonzero' if mul(e_r, e_empty) is not None else 'zero'}; "
               f"g_r after f_r: weight {'nonzero' if mul(e_r, e_r) is not None else 'zero'}")

    out.append("")
    out.append("## Comparison with H7-R14 as posted")
    rep = [
        ("associativity triples", 729, triples),
        ("associativity holds", 0, bad),
        ("Boolean multiplicity families", 256, fams),
        ("Moebius inversion holds", 0, inv_bad),
        ("distinct Boolean contextual classes", 20, len(profiles)),
        ("equality triangle raw counts d = 1..4", [2, 2, 2, 2], res['equality'][0]),
        ("equality triangle selected", [2, 0, 0, 0], res['equality'][1]),
        ("disequality triangle raw counts", [0, 2, 0, 2], res['disequality'][0]),
        ("disequality triangle selected", [0, 0, 0, 0], res['disequality'][1]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
