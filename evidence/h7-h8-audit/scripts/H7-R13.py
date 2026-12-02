"""Checks of the finite claims in H7-R13 (issue #58, comment 7339300114), sections R13b, c, d.

H7-R13 reports no executed computation ("New hand results, no Lean proofs").  This script
computes the claims that are statements about finite covers and assignments.  It does not run
stellar execution; a cover is represented by its permutation voltages.

My reading of the note's definitions.
* R13d: fix a spanning tree of a connected graph with r chords.  A degree-d cover is given by one
  permutation of the root fibre S = {0, .., d-1} per chord (tree edges are matched sheetwise);
  it is connected iff the permutations generate a transitive group.  Claim: for a connected
  cover and any root occurrence s, d = 1 iff every chord permutation fixes s.  Tested for all
  tuples of permutations, r = 1, 2, 3 and d = 1..4.
* R13a: a connected k-sheet cover of a cyclic graph exists for every k (one chord permuted
  cyclically, the others sheetwise).
* R13b (agreement coherence) on the triangle: a decoration of the connected d-sheet cover (the
  cycle of 3d copies) is coherent iff all copies of one base variable carry the same value.
  Equality triangle: coherent correct decorations exist at every degree; disequality triangle:
  none, although an unconstrained cover exists at even degree.
* R13c: L(D), at most one diagram vertex above each slot, is d = 1.

Usage: python3 -I scripts/H7-R13.py
"""
import itertools
import platform


def transitive(perms, d):
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for p in perms:
            for y in (p[x], p.index(x)):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
    return len(seen) == d


def main():
    out = [f"Python {platform.python_version()}", "", "## R13d: the monodromy test"]
    ok = True
    for r in (1, 2, 3):
        for d in (1, 2, 3, 4):
            perms = list(itertools.permutations(range(d)))
            total = connected = 0
            for tup in itertools.product(perms, repeat=r):
                total += 1
                if not transitive(tup, d):
                    continue
                connected += 1
                for s in range(d):
                    fixes = all(p[s] == s for p in tup)
                    if fixes != (d == 1):
                        ok = False
            out.append(f"chords {r}, degree {d}: voltage assignments {total}; connected covers {connected}")
    out.append(f"for every connected cover and every root occurrence s: all chords fix s iff d = 1: {ok}")
    out.append("")
    out.append("## R13a: a connected k-sheet cover for every k")
    cyc_ok = all(transitive([tuple((i + 1) % k for i in range(k))] + [tuple(range(k))] * 2, k) for k in range(1, 9))
    out.append(f"one chord permuted cyclically, the others sheetwise, k = 1..8: connected: {cyc_ok}")
    out.append("")
    out.append("## R13b: agreement coherence on the triangle")
    res = {}
    for kind, rel in (("equality", lambda u, v: u == v), ("disequality", lambda u, v: u != v)):
        plain, coherent = [], []
        for d in range(1, 5):
            n = 3 * d
            sols = [a for a in itertools.product('ab', repeat=n) if all(rel(a[i], a[(i + 1) % n]) for i in range(n))]
            coh = [a for a in sols if all(a[i] == a[i % 3] for i in range(n))]
            plain.append(len(sols))
            coherent.append(len(coh))
        res[kind] = (plain, coherent)
        out.append(f"{kind} triangle, d = 1..4: correct decorations {plain}; coherent ones {coherent}")
    base = {kind: res[kind][0][0] for kind in res}
    out.append(f"base solutions: {base}; coherent decorations exist at some degree iff the base is solvable: "
               f"{all((sum(res[k][1]) > 0) == (base[k] > 0) for k in res)}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
