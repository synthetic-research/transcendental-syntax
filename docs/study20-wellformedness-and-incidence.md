# Study 20 — Diagram coherence, well-formedness, and the converse gap

## Source

This formal development responds to the original *Transcendental Syntax
Research*, Study 20, §§1–3, which re-examines Eng's thesis §§49.16 and
50.4. The source distinguishes an injective assignment of links to ray
positions from the weaker simple-ray-graph wording of the 2022 paper.
It argues that a finite connected diagram can be generated from a seed,
fresh occurrences, and internal links, up to occurrence renaming.

The repository continues to separate that mathematical claim from what
Lean has established for the chosen operational fragment.

## Newly verified statements

### Unordered and unoriented incidence

In `UndirectedSemantics.lean`, the predicate `PairLinked d p q`
means that positions `p` and `q` are joined regardless of which
endpoint was serialised as `left`. The equivalence of independently
supplied diagrams requires the *same occurrence-template inventory*
and the *same undirected pair-incidence relation*.

Lean proves this equivalence preserves:

- used/free ports;
- active structural frontiers;
- structural saturation as defined by the operational grammar;
- joint first-order correctness using a single family of
  occurrence-scoped substitutions.

Unlike the earlier uniform-flip theorem, the relation accommodates
**arbitrary individual edge reversals and arbitrary link ordering**.

This is a **set-of-links** observation: it ignores multiplicity of
identically indexed edge records. Applications to genuinely
ray-injective diagrams must establish the injectivity condition
independently. It is not a semantics of execution-witness counts.

### Occurrence index validity

In `OccurrenceBounds.lean`, every endpoint of a stored link must
reference an existing occurrence. Lean proves the property for seeds,
proves it is preserved by either structural extension, and therefore
proves it for every generated diagram.

It further proves that an old well-formed diagram has no endpoint at
the index `d.instances.length`, which is the index allocated to the
next fresh occurrence.

This is not a triviality about raw `OccurrenceDiagram` values:
they are currently allowed to contain out-of-range indices unless
the validity condition has been separately established.

### Ray injectivity

In `OccurrenceLinearity.lean`, `RayInjective d` means that:

1. The stored links are pairwise disjoint in their endpoint ports; and
2. The endpoints of each individual link are distinct.

The proof verifies preservation by external and internal extensions
when the old diagram has valid occurrence indices. Induction proves
that **every diagram reachable from a valid one-star seed is
ray-injective**.

This formalises an operational invariant corresponding to Study 20's
§49.16 discipline instead of merely mentioning it in the documentation.

## Still open

These theorems do not extract a spanning-tree certificate from an
arbitrary independently supplied finite connected diagram. The full
converse needs at least:

1. A complete well-formedness notion for all source-template and ray
   indices, not just occurrence indices.
2. A construction of a rooted finite spanning tree from the independently
   defined undirected walk-connectivity predicate.
3. A finite occurrence permutation, along with transport of the ordered
   template inventory and occurrence-local substitutions.
4. An independently certified discovery order for external links,
   and a chord list for every remaining link.
5. Equivalence of the reconstruction to the original, using the
   unordered/unoriented link incidence and semantic correspondence.
6. An explicit decision about same-occurrence links, which the current
   structural rule forbids.

Accordingly the verified claim is **soundness of generated diagrams,
and construction from a supplied tree/chord certificate**. The
unrestricted graph-to-certificate existence theorem remains open.

Canonical MGU actualization, diagram-witness multiplicities,
and exponential-cut adequacy are later independent obligations.
