# Study 51 — Actual free rays of the 2022 fused source and the first actualisation square

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `paper2022FusedFreeRay_afterEquationFusion` (later `DiagramOver.fusedFreeRay_afterEquationFusion`) no longer exists; it follows from `DiagramOver.fusedFreeRay_selectedPrincipal` (`ContractionFreePorts`), `ScopedTerm.toSource_subst` (`ScopedUnifierReification`) and `DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation` (`Actualisation`). `contractedFreePortBijection`, the carrier bijection named below, has no successor; the free-port correspondence on the step's diagram over Φ+φ is `DiagramOver.contractEdgeFreePortBijection` (`ContractionFreePorts`), and actualisation `DiagramOver.contractEdge_actualisation_instances` (`ContractionActualisation`).

19 October 2026 · continuation of merged PRs #47–#50 · source fidelity issue #30.

## Question and discipline

Eng–Seiller (2022), Definition 2.22, constructs the **nondeleting** source `Φ+φ`: the new fused star `φ` is added while the original source templates are retained. Definition 2.23 and Lemma 2.24 concern *principal actualisation* using the complete diagram equation problem. The existence of a residual correct diagram and the closure of the objective/prefix-only subfragment (#48–#50) do **not** by themselves establish actualisation equality.

Earlier modules `ContractionStarTerms`, `FusionFreeRayNaturality`, `FusionFreeRayValues` and `Actualisation` already prove real facts about old occurrence ports, finite local fusion, and principal **equation-family** fusion. However, these facts were not previously stated together for an actual **free, indexed ray** of #48's new source `DiagramOver (quotientOfRaw (Φ+φ))`. Study 51 addresses that first-stage gap, without inventing a principal new-diagram solution.

## Lean-verified steps

### Selected substitution values before the remainder solution

`FusionFreeRayValues.lean` now has two general theorems, each valid for **any** scoped substitution `θ`:

- `nonloopCanonicalFreeRay_subst`: for each original free endpoint occurrence of a selected non-loop, find its unique original-port-traced `FusedStarPositions` position, and prove the actual finite `nonloopCanonicalRawStar` ray equals the fully coloured `θ`-substituted, source-reified original free ray.
- `loopCanonicalFreeRay_subst`: the corresponding exact result for selected self-loops, where there is only one original star occurrence and two consumed ray positions.

Both retain the position (not just the term), distinguish repeated ray values, and require no global principal solution.

### Actual 2022 Φ+φ indexed membership

`Paper2022FusedFreeActualisation.lean` constructs `paper2022FusedIndexedRay`, a true `IndexedRay` of `δ.withFusedStar fused` at **source index zero**.

`paper2022FusedFreeRay_subst` identifies, for every old free endpoint ray, an actual Fin position of the correctly selected **loop/nonloop** `canonicalResidualRawStar`. It proves two facts *simultaneously*:

1. the source-position `canonicalPortDecode` returns the **same original occurrence port**, not a term-equal replacement;
2. the genuine 2022 fused-source ray's fully coloured term is the `θ`-substituted original free ray, faithfully reified into the old occurrence-variable Nat code.

`paper2022FusedFreeRay_selectedPrincipal` specializes this theorem to the mathematical selected-edge `PrincipalUnifier u`, as actually used to construct the new source in #48. No separate raw-star stability hypothesis occurs.

### A genuinely free ray of the completed source *diagram*

`Paper2022FusedFreePort.lean` proves:

- `paper2022Residual_endPort_decodes`: every linked endpoint of #48's new source diagram decodes to its exact old linked port, through #47's unchanged finite positions and the canonical trace.
- `paper2022Residual_free_of_decodes`: a **new available ray** whose decoder is an **old free port** cannot be consumed by any surviving new edge. This proof uses actual source edge incidences; it does not infer freedom from a source-star count alone.
- `paper2022Residual_fusedVertexLabel`: the fused graph vertex actually carries source label zero in the 2022 constellation.
- **`paper2022FusedFreeRay_is_free`**: for each originally free selected-endpoint ray, exhibit a genuine free ray *of the actual quotient-level new diagram*, backed by a source index-zero `IndexedRay`. Its decoder recovers the old free occurrence and its fully coloured source value is the selected MGU instance. This handles loops, parallel surviving edges, and reused old templates.

### The two-stage principal equation-fusion value square

`paper2022FusedFreeRay_afterEquationFusion` uses the already-verified `ScopedTerm.sourceSubstitution` and `ScopedTerm.toSource_subst` to show that applying a **source Nat-variable rendering** of a principal *remainder equation-family* solution to that genuine 2022 fused source ray produces the source-reified actualisation under the **composed original whole-problem principal solution** `PrincipalProblemSolution.afterEquationFusion δ e₀ u r`.

This identifies the full *coloured value* of the principal equation-theoretic two-stage calculation **at the exact new source ray**, not at an artificial occurrence-expanded star.

## Exact remaining obligations for Lemma 2.24

1. **All new free occurrences**, not only free rays originally at the selected edge's endpoints. Old untouched source templates remain unchanged under `Φ+φ`; each new untouched free port must be explicitly paired with its original free port.
2. The **converse** free-index transport: every new free ray must arise from exactly one old free occurrence. The existing `contractedFreePortBijection` is an abstract occurrence-carrier bijection, not yet a proved equivalence with the actual new `DiagramOver`'s `FreePort` subtype.
3. A new **principal full residual-diagram solution** (not merely the common `correct2022` solution of #49), plus a comparison of its different contracted-vertex scoped substitution to the old source Nat-code rendition of the principal equation-family remainder substitution.
4. **Output equivalence**: source residual stars may agree only up to the correct independent α-quotient, and the paper's printed `IdRays(δ)` uses source template labels. `RepeatedOccurrenceFreeRays.lean` already proves a genuine counterexample showing that a template-indexed value function cannot in general recover two distinct occurrence-indexed free rays, even for a correct, ray-injective diagram under every principal solution. This indexing ambiguity must be handled explicitly rather than silently discarding duplicate occurrences.
5. Published Lemma 2.24, Theorem 2.25, the literal `|P(δ)|` set-cardinality convention, permissive shared-port diagrams, and thesis §49.33 globally deleting source update remain **unproved** by Study 51.

No pointwise first-stage equality is promoted to principal new-diagram actualisation without the missing proof. No new `sorry` or axioms should be introduced. CI must pass for this report's claimed results.
