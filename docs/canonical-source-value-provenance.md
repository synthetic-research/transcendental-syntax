# Principal canonical source reduction: full values before erasure

> **Retired (20 October 2026, #104).** `DiagramOver.objectiveCanonicalResidualCarrier`, `ObjectiveCanonicalResidualDiagram`, `RetainedEdgeCertifiedValues`, `CanonicalRayErasedProvenance`, `CertifiedObjectivePrefixReduction` and others, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

> **Retired (20 October 2026, #89).** `CertifiedResidualTwoGates.lean` no longer exists; the traced construction, `DiagramOver.objectiveCanonicalResidualCarrier` in `ObjectiveCanonicalResidualDiagram`, replaced its interface. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 — PR #41, following merged PR #40 and tracking issue #30.

## Source-theoretic problem

A residual edge links **source ray positions**, not mathematical
values. In the 2022 objective/prefix-only source fragment, the
original two linked rays have opposite signed outer heads and
wholly plain arguments. Mathematical principal unification solves
underlying equations, but correctness only makes the remaining family
**commonly solvable**, not literally equal immediately after the
selected MGU. A source contraction must retain the correct fully
coloured ray and exact graph-occurrence position while joining the
source vertices.

PR #40's canonical router gave actual new `IndexedRay` membership
on all surviving graph edge ends, but left the exact source value
and its erased equation provenance as explicit proof gates.

## Full coloured source data is proved

- `RetainedEdgeOldRayValues.lean` constructs original-index source
  `IndexedRay` membership for each old linked edge side, each
  surviving non-loop fused-star ray and each surviving loop ray.
  Equality of old **occurrence** ports is proved to entail equality
  of their actual indexed ray values, for arbitrary substitutions.
  This is stronger than equality of erased equations.
- `RetainedEdgeCertifiedValues.lean` constructs genuine source
  `IndexedRay` membership in the **occurrence-expanded new raw
  constellation** for every retained, Fin-reindexed graph edge
  endpoint, together with a checked equality between that ray's
  FULLY COLOURED source value and the corresponding original linked
  edge-end term after the selected scoped substitution and faithful
  global reification. The same theorem covers two-star non-loop fusion,
  one-star selected self-loop fusion, surviving parallel links and
  untouched repeated template occurrences. It does not assume a
  principal unifier; any valid scoped substitution can be used.
- `CanonicalRayErasedProvenance.lean` combines this full-value identity
  with the previously verified algebra of **plain-valued selected
  principal MGUs**. The old `erasedProvenance` field can therefore
  be derived: the fully erased new ray is exactly its original
  `underlyingEquation` endpoint after the selected MGU and
  source-variable reification.

## Reduction of conditional residual source diagram

- `CertifiedResidualTwoGates.lean` reconstructs the actual residual
  source graph and quotient diagram under only (1) the prefix/plain
  syntax of its *actual* new value-certified edge rays, and (2)
  reflection of equal new edge-end ports to equal old occurrence
  ports. Unlike the PR #40 certificate, erased-value provenance is a
  THEOREM, no longer a premise. Residual source `Dual`, equation
  solvability and ray membership are derived as before.
- `CertifiedObjectivePrefixReduction.lean` defines the **old input
  restriction** `ObjectivePrefixOnly`: every original linked
  ray pair has a common colourable outer symbol with opposite signed
  heads and wholly plain arguments. This is the source's 2022
  working sublanguage restriction and is NOT inferred from the
  unrestricted nested-colour ambient `Dual` predicate.
  Principal source plainness plus the full-colour endpoint identity
  prove that all new actual value-certified rays preserve their
  opposite heads, original polarity and plain arguments.

The latter reduces conditional `PresentedDiagram` construction in
this explicitly source-restricted fragment to **one remaining
port-reflection proof**: a new duplicate PORT cannot originate from
two distinct old occurrences.

## The remaining precise obstruction

Although the new existence theorems build rays with exact *values*,
`canonicalValueCertifiedRetainedRay` currently uses
`Classical.choose` on `∃ r, r.value = ...`, which does not by itself
identify the **original source-ray position** chosen when a star
contains duplicate ray terms. An arbitrary value-equivalent position
is unacceptable for source link simplicity. Closing the last gate
requires a witness that simultaneously certifies:
(1) actual new `IndexedRay` membership,
(2) its substituted/reified full-colour source value,
(3) its exact original occurrence port and its canonical surviving
finite index. For fused vertices use the already proved
`fusedStarPortIso` / `loopFusedPortIso`; untouched occurrences
preserve the original position. Then prove injection of all new
contracted edge-end positions uniformly across fused/fused,
untouched/untouched and impossible fused/untouched branches.

**Not yet proved:** that the value-selected rays satisfy this uniform
position reflection, nor that the occurrence-expanded source index
policy equals Eng's original thesis §49.33 literal template mutation.
Consequently this remains conditional source reconstruction, not a
proof of the unrestricted 2022 Theorem 2.25 / thesis §49.38.
