# Study 20 — Spanning-tree certificates

## Source and claim boundary

Study 20 argues that a finite connected, ray-injective stellar diagram
can be constructed from a seed by introducing occurrences along a
spanning tree and then installing non-tree edges, up to renaming of
occurrence identifiers.

This repository has now formalised the **certificate-to-construction**
direction for the current fragment. The existence of a suitable
certificate for every independently presented connected diagram has
**not** been formalised.

## Independent certificate language

`TreeGeneration.lean` specifies ordered lists of branches. A branch
records a parent port and a child template/ray, not a
`StructuralStep` proof. The predicate `CertifiedTree` requires that
the parent occurrence exists, its selected port is free in the prefix,
and the child template ray is potentially compatible.

`SpanningCertificate.lean` adds `CertifiedChords`, permitting links
between two distinct existing occurrences after tree construction.
Again the constraints refer to source-template rays and unused ports,
not to the inductive structural-step relation.

The proof composes two independently certified phases into the
reflexive-transitive closure of `StructuralStep`, then derives graph
connectivity in the separate walk-based semantics.

`TreeSizes.lean` additionally establishes numerical identities
for occurrences and links in the constructed graph, once accepted
by GitHub Actions:

- Tree phase with n branches: n+1 occurrences and n links.
- Chord phase with k chords: unchanged occurrences and k extra links.
- Combined: n+1 occurrences and n+k links.

## What the existing result does not establish

The name *spanning certificate* describes a proof object supplied to
the formalisation. Its existence is not yet derived from graph
connectedness. Nor is the graph being constructed supplied independently
and then proved isomorphic: it is the `diagram` interpretation of the
certificate.

The actual full converse still requires:

1. A well-formed independent finite graph with valid source-template
   ray endpoints, a one-link-per-ray condition, and connectivity.
2. A constructive rooted spanning-tree existence lemma.
3. A permutation of occurrence indices placing each new tree child
   after its parent; a proof that this reindexing preserves semantics.
4. Normalisation of edge orientation and a proof that the remaining
   non-tree links can be installed using distinct unused rays.
5. Equivalence between the original graph and the constructed diagram,
   accounting for edge order and occurrence-name changes.
6. Examination of same-occurrence links: the current internal rule
   expressly requires distinct occurrence indices, and any source
   calculus permitting such links needs an additional rule or
   a corresponding hypothesis.
7. A separate proof that generation preserves all well-formedness
   invariants; connectedness alone is not enough.

These obligations are not consequences of the present Lean theorems.

## Separating mathematics and computation

Structural potential compatibility is defined by existential
first-order substitutions *per pair of source-template rays*.
Joint correctness uses one consistent substitution family for the
whole diagram. Therefore a step can be structurally admissible even
when the completed global constraints become inconsistent.

The separately verified one-equation MGU theorem
(`PrincipalUnifier.lean`) is only an initial ingredient for
canonical actualization; it does not yet supply a general solver.
