"""Checks of the finite claims in H8-1 (issue #58, comment 7339933338).

H8-1 reports no executed computation ("New hand comparison theorems, not internal HoTT or Lean
proofs").  It states finite facts by hand; this script computes the ones that can be computed
from the note alone.

My reading of the note's definitions.
* H8-1a: Hom(A, B) in the core groupoid = bijections of value sets: n! if the sizes agree, none
  otherwise.
* H8-1c: based path groupoid P_A: objects (B, p : A = B); a morphism (B, p) -> (C, p') is a q
  with q p = p'.  "Exactly one q".  Computed on one size-n component.
* H8-1d: the total groupoid of El over B C2 (the swap acting on {a, b}): arrows (g, x) from x to
  g.x.  "Exactly one arrow between any pair".  Sections = fixed points.  Also B S_n on n points.
* H8-1d, K calibration: the inertia groupoid of B C2 has objects id, s and morphisms g from x to
  g x g^-1; the motive is C(id) = one point, C(s) = two points with the swap.  A section picks a
  point in each fibre, invariant under the automorphisms of that object.
* H8-1e: functors B C2 -> B C2 = endomorphisms of C2; natural isomorphism = conjugacy.  The
  constant family 2 with trivial action has two sections, El has none; no equivariant bijection.

Usage: python3 -I scripts/H8-1.py
"""
import itertools
import math
import platform


def main():
    out = [f"Python {platform.python_version()}", "", "## H8-1a: hom sets of the core"]
    for m, n in ((2, 2), (3, 3), (2, 3), (4, 4)):
        bij = sum(1 for f in itertools.product(range(n), repeat=m) if len(set(f)) == m == n)
        out.append(f"sizes {m}, {n}: bijections {bij} ({'n! = ' + str(math.factorial(n)) if m == n else 'sizes differ'})")
    out.append("")
    out.append("## H8-1b: Boolean calibration")
    perms2 = list(itertools.permutations(range(2)))
    swap = (1, 0)
    out.append(f"automorphisms of 2: {len(perms2)}; swap o swap = id: {tuple(swap[swap[i]] for i in range(2)) == (0, 1)}; "
               f"swap moves a point: {swap[0] != 0}")
    out.append("")
    out.append("## H8-1c: based path groupoid on a size-n component")
    ok_c = True
    for n in (2, 3):
        perms = list(itertools.permutations(range(n)))
        mul = lambda p, q: tuple(p[q[i]] for i in range(n))
        counts = {sum(1 for q in perms if mul(q, p) == p2) for p in perms for p2 in perms}
        ok_c = ok_c and counts == {1}
        out.append(f"n = {n}: objects {len(perms)}; morphisms between any two objects: {sorted(counts)}")
    out.append("")
    out.append("## H8-1d: El over B C2, and over B S_n")
    pts = (0, 1)
    arrows = [(g, x) for g in range(2) for x in pts]            # g = 1 is the swap
    act = lambda g, x: x if g == 0 else 1 - x
    between = {(x, y): sum(1 for (g, z) in arrows if z == x and act(g, x) == y) for x in pts for y in pts}
    fixed = [x for x in pts if act(1, x) == x]
    out.append(f"total groupoid: objects 2; arrows {len(arrows)}; arrows by (source, target): {sorted(between.items())}; "
               f"fixed points of the swap (sections): {len(fixed)}")
    for n in (2, 3, 4):
        perms = list(itertools.permutations(range(n)))
        inv_pts = [x for x in range(n) if all(p[x] == x for p in perms)]
        out.append(f"B S_{n} acting on {n} points: invariant points {len(inv_pts)}")
    out.append("")
    out.append("## H8-1d: K calibration on the inertia groupoid of B C2")
    # objects: loops 0 (id) and 1 (s); morphisms g : x -> g x g^-1 = x (abelian)
    mor = {(x, y): sum(1 for g in range(2) if x == y) for x in range(2) for y in range(2)}
    sections_id = 1                                   # one point, trivial action
    sections_s = len([x for x in pts if act(1, x) == x])   # two points, the nontrivial automorphism swaps
    out.append(f"inertia groupoid: morphisms by (source, target) {sorted(mor.items())}; coherent data over id: {sections_id}; "
               f"over s: {sections_s}; sections of the whole motive: {sections_id * sections_s}")
    out.append("")
    out.append("## H8-1e: action on paths")
    endos = [r for r in itertools.product(range(2), repeat=2) if r[0] == 0]      # homomorphisms C2 -> C2
    conj = lambda r, t: all(r[g] == t[g] for g in range(2))                      # C2 abelian: conjugate iff equal
    iso_pairs = sum(1 for r in endos for t in endos if r != t and conj(r, t))
    const_sections = len([x for x in pts])                                       # trivial action: every point fixed
    eq_bij = [b for b in itertools.permutations(pts) if all(b[x] == act(1, b[x]) for x in pts)]   # trivial -> swap
    out.append(f"functors B C2 -> B C2: {len(endos)}; naturally isomorphic distinct pairs: {iso_pairs}; "
               f"sections of the constant family 2: {const_sections}; of El: {len(fixed)}; "
               f"equivariant bijections from the trivial to the swap action: {len(eq_bij)}")
    out.append("")
    out.append(f"H8-1c holds on the cases computed: {ok_c}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
