# Every retained graph-edge endpoint has a real source ray

> **Retired (20 October 2026, #104).** `DiagramOver.objectiveCanonicalResidualCarrier`, `ObjectiveCanonicalResidualDiagram`, `DiagramOver.canonicalTracedRetainedRay`, `CanonicalTracedRetainedRays`, `CanonicalResidualVertexLabels` and others, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

> **Retired (20 October 2026, #89).** The routed rays (`canonicalRetainedSourceRay` and its two routers) and `CanonicalPrefixResidualObligations` described here no longer exist. The traced construction proves all three obligations: `DiagramOver.objectiveCanonicalResidualCarrier` in `ObjectiveCanonicalResidualDiagram`, using the traced rays `DiagramOver.canonicalTracedRetainedRay` of `CanonicalTracedRetainedRays`. The modules are now `CanonicalResidualVertexLabels` and [`CanonicalResidualConstellation`](../TranscendentalSyntax/CanonicalResidualConstellation.lean). See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 — source-first continuation of [PR #39](https://github.com/synthetic-research/transcendental-syntax/pull/39) and tracking [issue #30](https://github.com/synthetic-research/transcendental-syntax/issues/30).

## The specific gap

PR #38's `PrincipalPrefixResidualCarrier` expects a function

```lean
selectedRay : (e : Fin indices.edgeCount) → (side : Bool) →
  IndexedRay Φ'
    (vertexLabel (if side then contractedGraph.target e
                             else contractedGraph.source e))
```

Supplying this function manually is **not** a source contraction theorem. It could postulate source-ray membership that the canonical fusion actually fails to supply. PR #39 built genuine `IndexedRay` values *locally* for a chosen fused-star survivor, but those do not immediately produce a function on *all actual surviving graph edges*.

## Checked proof in PR #40

`CanonicalRetainedEdgeRouting.lean` fills the membership/vertex portion of the carrier over the explicit *occurrence-expanded candidate source constellation*.

- `canonicalResidualVertexLabel`: for each **new `Fin`-indexed graph vertex**, transport it across the invertible contraction vertex-index map and assign source label 0 if fused, or original occurrence label `v.val + 1` if untouched.
- `canonicalResidualVertexLabel_defined`: every assigned source label denotes a star in the constructed occurrence-expanded constellation. Repeated original source templates are independently substituted; none of their distinct graph occurrences is identified by template-index coincidence.
- `nonloopRetainedSourceRayAtOldPort`: a total, proof-driven source-ray router for a retained edge end under a **distinct-vertex** selected contraction. If it came from an endpoint being fused, use the earlier proven canonical two-star survivor index; otherwise use the corresponding materialized occurrence-specific substituted source star.
- `loopRetainedSourceRayAtOldPort`: the corresponding total router when the selected edge was a **self-loop**, removing two distinct original ray positions and preserving other vertex occurrences.
- `retainedEdge_newVertex_eq`: the actual new source or target vertex of a numerically reindexed residual edge is exactly the image under contraction of the **old ray port's graph vertex**.
- `canonicalRetainedSourceRay`: combine these cases to construct a real `IndexedRay` for **every** retained edge and side, with a source label that is exactly the corresponding vertex of the new contracted `FiniteMultigraph`.

Old `DiagramRayInjective` is used only where necessary to prove that a surviving edge's port cannot be either consumed ray. The construction requires a mathematical selected substitution, not a new graph-edge membership hypothesis, and handles repeated templates, surviving parallel edges and the self-loop case.

## Canonical diagram assembly interface

`CanonicalResidualDiagramObligations.lean` additionally defines:

- `canonicalResidualRawStar` and `canonicalResidualConstellation`: the canonical loop/non-loop substituted fused star and the full occurrence-expanded source constellation, with no new source RawStar supplied by callers.
- `CanonicalPrefixResidualObligations`: precisely three remaining proof obligations on the ACTUAL generated source rays: opposite prefix/plain arguments, exact erased-value provenance, and old-port reflection if new edge-end ports coincide. It contains **no source labels, source-ray membership proofs, dependency-edge Dual witnesses, or separate erased unification assumptions**.
- `CanonicalPrefixResidualObligations.toCarrier`: constructs the exact `PrincipalPrefixResidualCarrier` of PR #38 using the total `canonicalRetainedSourceRay` function and the now-checked vertex membership proof.
- `CanonicalPrefixResidualObligations.toPresentedDiagram`: under original 2022 correctness, old ray injectivity and the three explicit proof gates, constructs an actual connected, simple-ray-link source `PresentedDiagram` over the canonical residual constellation.

This is an **exact conditional source diagram theorem** rather than a mere term or graph construction. However, the three remaining conditions are still hypotheses, and the published full reduction theorem is not yet established.

## Plain-principal substitution preserves the source prefix fragment

`PrincipalPrefixSourcePreservation.lean` defines `PrefixSourceRay A r` for an outer selected signed colour whose arguments are wholly plain. `ScopedTerm.reified_prefix_after_plain_subst` proves that any **plain-valued** occurrence-scoped substitution preserves the entire prefix shape and keeps all arguments plain after reification. Applying the already proved `selectedEdgePrincipal_plain`, `DiagramOver.principal_reified_prefix_stable` proves this **for every mathematical principal selected-edge MGU**, every source ray satisfying `PrefixSourceRay` and every original graph occurrence.

This makes the target `prefixRays` property a consequence of the original *prefix-only source syntax plus exact routed value provenance*, rather than a new requirement that an MGU somehow preserve colours. We still must identify the actual `canonicalRetainedSourceRay` value with the correspondingly substituted old endpoint in all fused/untouched routing cases; hence `CanonicalPrefixResidualObligations.prefixRays` is not yet removed as a field. Original `Dual` alone is insufficient to establish the paper's stated prefix-only syntax restriction in the ambient nested-colour language.

## What this *does not* yet prove

This eliminates `PrincipalPrefixResidualCarrier.vertexLabel`, `vertexDefined` and `selectedRay` as *unconstructed data* in the candidate source model. It now also constructs a **genuine residual source diagram conditionally** on exactly its last three mathematical obligations:

1. **Exact erased ray-value provenance:** for each routed source ray, identify its full original-edge occurrence and prove that its erased value equals the correspondingly substituted/reified underlying equation endpoint. PR #39 has the pointwise algebra and fused-ray values; the uniform branch case analysis has not yet been proved.
2. **Port reflection across all branches:** if two *new* link end ports have equal new graph vertex plus source-star ray index, they must have the **same original old occurrence port**. PR #39 gives fused-fused injectivity; for untouched-untouched the original Fin position is retained; fused-untouched must be ruled out by distinct source labels.
3. **Prefix-only syntax preservation:** for the paper-used objective sublanguage (opposite-coloured prefix with plain arguments), show the substituted endpoint rays still have this syntactic shape under the proved plain-valued principal unifier. The unrestricted internally-coloured source syntax is deliberately excluded; PR #37 remains a counterexample in the source-inspired unrestricted model.

Once those are checked, the already proved `PrincipalPrefixResidualCarrier.toPresentedDiagram` in PR #38 can be applied under 2022 correctness and old ray injectivity; it constructs connectedness and simple ray links without independently assuming duality.

**Source-fidelity caveat:** The occurrence-expanded constellation is a concrete *candidate repair* to the source's problematic repeated-occurrence/template indexing; this work does not yet prove its result is precisely the thesis's printed §49.33 fusion, nor the unrestricted version of the 2022 Theorem 2.25.
