# Study 20: generative completeness and unification

## Source basis

Study 20 (the original Project resource) describes a finite grammar for
connected occurrence diagrams, consisting of seed, fresh-occurrence, and
internal-link extensions. It argues for completeness by choosing a spanning
tree and introducing vertices one by one, then adding non-tree edges.
It also distinguishes the 2022 ray-link graph formulation from the
occurrence-wise injectivity condition in Eng's thesis, §49.16.

## Verified in Lean

- `Connectivity.lean`: generated diagrams are connected, with adjacency
  defined independently from the generation grammar.
- `Occurrence.lean`: in the defined grammar, structural saturation is
  equivalent to the absence of a free ray with a compatible partner.
- `Generation.lean`: for **two occurrences and one oriented link**, an
  independently specified matching graph has a generating step, is
  connected, and its linked endpoint ports resolve to source rays.
- `PrincipalUnifier.lean`: for one equation `X = t` with `X` absent
  from `t`, the single assignment `X := t` is a most-general unifier
  in the explicit factorization sense. The same factorization holds when
  this equation is exposed through a shared binary address constructor.

## Not yet proved

The two-node converse is not the arbitrary-graph completeness theorem.
A full proof must:

1. Represent finite connected graphs independently, with valid occurrence,
   template, and ray indices and one-link-per-ray injectivity.
2. Choose and formally verify a rooted spanning tree.
3. Renumber vertices into tree-discovery order, and prove invariance under
   the induced occurrence renaming.
4. Normalize orientation of individual links so every new vertex is
   introduced by an existing-to-fresh edge.
5. Show that leftover non-tree edges can be added without violating
   ray injectivity or link compatibility.
6. Prove that the graph obtained is the original graph up to the
   explicit renaming and edge-order equivalence.

Similarly, the single-variable MGU is only a strict special case.
Canonical actualization requires an algorithm and factorization theorem
for **simultaneous occurrence-scoped equations**, including occurs checks
and independent namespaces for repeated templates. It also requires a
quotient/normalization policy for residual substitutions.

All theorem status should be determined from the latest GitHub Actions
build, not from the presence of source code alone.
