# Study 20 — Graph-to-tree extraction: crossing-edge milestone

## Source of the mathematical claim

The original *Transcendental Syntax Research*, Study 20, §§1–2,
presents Eng's finite diagram-extension grammar under the
occurrence-wise ray-injectivity condition from Eng's thesis §49.16.
It sketches generative completeness for finite connected diagrams
by choosing a spanning tree, introducing occurrences along its edges,
then adding the remaining links. The intended scope is structural
diagram generation; global unification correctness is a **separate**
judgment. This file documents our Lean results, not an independent
verification of every claim in the thesis.

## What Lean now proves

### Boundary crossing, independent of stellar execution

`SpanningExtraction.lean` uses the separately defined undirected
`OccurrenceGraph.Walk` semantics.

For any predicate `visited : Nat → Prop`, if:
- the occurrence graph is connected;
- the root occurrence 0 is visited; and
- a valid occurrence index `j < d.instances.length` is unvisited,

there exist adjacent occurrences `i` and `k` with
`visited i` and `¬ visited k`.

The proof derives closure propagation along walks and argues that
if there were no crossing edge, an explored subset containing the
root would have to contain every root-reachable occurrence.

Given `OccurrenceBounds.ValidIndices`, the crossing endpoints are
proved to reference actual entries in the occurrence inventory.
There is no spanning-tree certificate or generation relation in
the hypotheses.

### A *locally compatible* discovery edge

`CompatibleCrossing.lean` defines
`SpanningExtraction.LocallyCompatible catalog d`:
each *individual* stored link resolves to source-template rays
whose addresses admit matching substitutions. These substitutions
may differ between different links.

Under connectedness, valid occurrence indices, local compatibility,
a visited root, and a missing occurrence, Lean proves existence of:
- a parent ray at an explored occurrence;
- a child ray at an unexplored occurrence;
- valid source-template indices for both;
- compatible source-template rays.

The edge's stored left/right orientation is immaterial: either
orientation yields a parent-to-child candidate.

This result does **not** assume `JointlyCorrect`: it remains meaningful
when the whole diagram has mutually inconsistent constraints, as
required by the research's distinction between structural saturation
and correctness. We separately prove that joint correctness implies
the local compatibility hypothesis.

### Valid star-template references

`CatalogWellFormed.lean` defines `ValidTemplates`: every generated
occurrence index points to an existing source-template star.

If the seed template exists, Lean proves validity is maintained by
both external and internal extension and thus by every reachable
diagram. For external extension, the compatible partner ray itself
certifies that its source template exists.

This is distinct from occurrence-index validity
(`OccurrenceBounds.lean`) and one-link-per-ray injectivity
(`OccurrenceLinearity.lean`), both proved previously.

## The remaining existential gap

We have **not** proved the unrestricted existence of a spanning-tree
certificate for every independent, well-formed connected diagram.
The mathematical cut lemma selects one valid candidate edge, but
a full finite construction still needs:

1. A finite representation of explored occurrences, with no duplicates.
2. A selection/iteration theorem that increases the visited set until
   all `d.instances.length` vertices have been discovered.
3. A reindexing that assigns consecutive discovered indices and
   permutes the ordered source-template inventory accordingly.
4. A proof that no tree edge reuses an endpoint ray, using the original
   diagram's ray-injectivity and the fact each edge is processed once.
5. A chord phase installing the remaining independently compatible
   non-tree links.
6. Equivalence of the reconstructed diagram with the original modulo
   indexed occurrence renaming and unordered/unoriented link incidence.
7. Independent well-formedness of every ray position and a precise
   policy for same-occurrence links (excluded by the current grammar).

The current new results establish **one-step branch availability**
and source-template existence, not termination of the exploration
procedure or reconstruction of arbitrary connected diagrams.

## Proof status

All claims explicitly listed as Lean theorems above are checked by
the pinned Lean 4 toolchain in GitHub Actions. The studies'
broader observational or logical adequacy claims are not part of
this formalization milestone.
