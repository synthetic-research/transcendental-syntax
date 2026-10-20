# Canonical finite ray positions close the last source-port gate

> **Retired (20 October 2026, #104).** `TracedRetainedSourceRays`, `CanonicalTracedRetainedRays`, `canonicalTracedRetainedRay_reflectsOldPort`, `ObjectiveCanonicalResidualDiagram` and `PrincipalPrefixResidualCarrier`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

**Research date:** 19 October 2026  
**Track:** objective/prefix-only source diagram contraction, issue #30  
**Predecessors:** PRs #38–#41

## Why the last gate was nontrivial

An indexed source star may contain several **identical coloured terms at different ray positions**. PR #41 constructed a genuine new source ray and proved its full term value is the substituted old endpoint, but made the choice from a value-only existential. This is not sufficient for a source dependency diagram: two different old edge ends with equal *terms* could accidentally select the same *position* in the new star, violating the graph's simple-link condition.

The missing invariant is an **old occurrence-port trace**, kept alongside the actual `IndexedRay` and its full coloured value:

```lean
newRay.value = substitutedReifiedOriginalEndpoint
canonicalPortDecode ⟨newGraphVertex, newRay.index.val⟩ =
  some originalOccurrencePort
```

This is stronger than term or erased-equation equality.

## Construction

1. `CanonicalPortDecoder.lean` defines a total **partial decoder** (returning `Option`) for any natural ray port of the new Fin-indexed graph. An untouched vertex translates to the same original diagram occurrence and ray index. On the fused vertex, the inverse of the canonical two-star non-loop or one-star self-loop finite-position isomorphism gives the exact original occurrence port, if the new ray index is in bounds. Proved inverse laws cover both cases and do not inspect ray values.
2. `TracedRetainedSourceRays.lean` proves that every retained linked endpoint on the selected old occurrence(s) or on an untouched occurrence has **one actual source IndexedRay with both certificates**, for every scoped substitution. This uses original ray injectivity to exclude consumed ports, matches old indexed-ray values by occurrence port, and uses the finite-position inverse theorems. Parallel residual links that become self-loops remain independent indexed incidences.
3. `CanonicalTracedRetainedRays.lean` transports those certificates through the exact `ContractionFinIndex` and produces a source-ray selection on every end of the reindexed contracted multigraph. Its `canonicalTracedRetainedRay_reflectsOldPort` theorem applies the decoder to any equality of new graph ray ports to derive equality of **old occurrence ports**. The ray-selection theorem needs no MGU: it holds for arbitrary occurrence-scoped substitutions.
4. `ObjectiveCanonicalResidualDiagram.lean` constructs the full `PrincipalPrefixResidualCarrier` and the consequent connected `PresentedDiagram` and quotient-level `DiagramOver`. Every source label, actual indexed ray, opposite-prefix/plain-argument syntax, erased-equation provenance, and old-port reflection is now **derived**. The hypotheses are exactly the **original** diagram's `correct2022`, `DiagramRayInjective`, the explicit `ObjectivePrefixOnly` source fragment restriction, and a chosen mathematical `ScopedEquation.PrincipalUnifier` for the selected underlying edge. The finite contraction index is fixed canonically by `canonicalContractionFinIndex`.

## Precise scope

The resulting contraction theorem is a theorem **about our explicit occurrence-expanded candidate raw constellation**, not a proof that this candidate is extensionally the **literal mutation** of the original source constellation in Eng's thesis §49.33. The construction materializes an independent substituted source star for each old graph occurrence, because repeated old source-star templates may be substituted differently in occurrence-scoped variables; old ambient raw templates remain at a separate index offset. That is a mathematically explicit reconstruction choice. The published source definitions and their possible inconsistencies remain a separate fidelity question.

Nor does this theorem prove a principal MGU always exists for every signature and selected equation: it takes a *mathematical principal unifier* as an argument. Original correctness guarantees a common unifier of the erased family; source-level existence of principal unifiers is a further unification theorem, not silently assumed.

Most importantly, **no statement of the unrestricted internally-coloured subjective source theory follows**. The theorem requires the explicit original objective/prefix-only restriction. The nested-colour obstruction formalized in PR #37 remains outside its scope.

## Next research

- Compare the constructed occurrence-expanded diagram to the paper's exactly printed definition of fusion (2022 Def. 2.22) and thesis §49.33. State a correspondence theorem only if source-level representative, template multiplicity and variable-scope conventions admit it.
- Establish a selected principal MGU existence theorem for the concrete signature/unification grammar, where appropriate.
- Investigate whether the full subjective and iterated actualisation/normalisation statements are invariant under this candidate reconstruction; do not assume so.
