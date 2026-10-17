# Occurrence semantics: formal results and boundaries

Study 20 motivates reusable star templates, fresh indexed instances,
connected interaction graphs, and structural maximality.

- `Connectivity.lean` defines undirected adjacency and finite walks independently
  of the growth grammar. It verifies a seed is connected and that both types
  of structural extension preserve connectedness.
- `Occurrence.lean` proves saturation in its operational fragment equals
  absence of a free port with a source-template-compatible partner.
- `Residual.lean` enumerates surviving occurrence-indexed rays under a
  *supplied* family of substitutions. It proves that joint correctness is
  preserved by uniform post-substitution.
- `ResidualExamples.lean` checks survival of free ports and elimination of
  linked ports.

Still open: graph-generation completeness for independently given connected
ray-injective diagrams; bounds on source-template indices; proof that each
step preserves ray injectivity; most-general unifiers and their canonical
actualizations; execution witness multiplicity; saturation decidability.
The residual function is not, by itself, a proof of canonical execution.
