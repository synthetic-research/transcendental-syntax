# Diagram contraction: verified fragments and remaining source gates

18 October 2026 · draft PR #23 · primary source: Eng, *An exegesis of transcendental syntax*, **HAL tel-04179276v2**, §§49.16, 49.21, 49.27, 49.30–49.38 (uploaded typeset PDF, March 2026). See [primary-PDF audit](thesis-2023-fusion-audit.md).

## Mathematical objective

The thesis describes (§49.33) a reduction that deletes one linked pair of rays and its edge, contracts distinct endpoint vertices (or modifies one star in the self-loop case), propagates a unifier, and yields another valid diagram over an updated constellation. It then claims (§49.37) preservation of actualisation and (§49.38) reduction to actualisation after **one step per graph edge**, for correct diagrams.

**Current research separates four representations**: (1) graph topology and edge identities; (2) indexed local ray inventories; (3) occurrence-scoped coloured terms and unification; (4) updated source constellation and dependency homomorphism. The first three have individual Lean results; no theorem yet constructs the fourth.

## Source-only Lean contributions

| Component | Checked statement, with exact scope | Not claimed |
| --- | --- | --- |
| `ContractionCarrier.lean` | `FiniteMultigraph.ContractedVertices` identifies exactly the endpoints of the selected edge in a distinguished merged vertex, even when they coincide; `ContractedEdges` retains all other edge identities. `FiniteMultigraph.Walk.contract` maps original walks to contracted walks, treating the selected edge as a zero-step path. `contraction_connected` preserves connectedness; `parallelEdge_becomes_loop` preserves the previously parallel edge as a **graph self-loop**. | A re-enumerated `FiniteMultigraph` with `Fin` counts, or a new `PresentedDiagram` |
| `ContractionIncidence.lean` | Assuming `DiagramRayInjective`, every **remaining edge end** has an original occurrence-ray port distinct from both consumed ports. The assignment stays injective as a function from remaining **(edge, side)** identities to surviving old ports and its graph-vertex image agrees with the contraction map. | A fresh fused-star ray index for every port, or reconstructed edge duality over the post-substitution constellation |
| `ContractionIncidence.lean` | For any old port not consumed by the selected edge, `residualPortIncident_iff_original` and `residualPort_free_iff_original` characterize exact preservation of **occurrence-local** linked/free status after deleting that edge. These statements need no ray-injectivity assumption. | The very different printed formula for `free(δ)` in thesis §49.21, which quantifies over rays of the ambient *dependency graph* using `deg^Φ_C` |
| `FusionPositions.lean`, `FusionStar.lean` | Distinct-vertex fusion carries all unconsumed ray indices as a **tagged disjoint sum**; `fusedStarPortIso` is an index isomorphism to exactly the eligible original ray occurrences; coloured term substitution composes at each local surviving index. | A self-loop rule or a canonical new source star under globally repacked Nat variable names |
| `FusionPositions.lean`, `FusionLoop.lean` | Self-loop contraction has **one** original source star and removes two selected, distinct ray indices. `loopRayCountsEqual` derives common star cardinality from source graph-homomorphism coherence; `loopSelectedPositionsDistinct` derives distinct positions from ray-link simplicity. `loopFusedPortIso` describes exactly the remaining single-star indices; `loopFusedRay_afterEquationFusion` proves coloured sequential/composed substitution equality on them. | A new source constellation or a quotient-level actualisation-preservation theorem |
| `DiagramIncidence.lean` | On existing *simple-link* diagrams, ray injectivity is equivalent to injective **edge-end** use of ray ports, including the two ends of a graph loop. | A claim that this candidate edge-end formalization is literally the same as the per-vertex **edge** map printed in thesis §49.16 |

All statements are relative to the existing `SourceStellar` carrier, its explicit indexed graph and original source presentations. They retain **edge identity**, **ray position**, **graph occurrence**, **colours**, and **variable scope** rather than equating duplicated ray terms.

## Remaining source-fidelity gates — required before §49.37/§49.38

1. **Constellation update is ill-typed if read literally globally.** §49.33 says `IΦ′ = IΦ − {i,i′}` but also defines a fresh fused index `iw` and leaves other occurrence labels unchanged. Repeated occurrences of a removed star template are permitted by §49.18. Specify and justify **the index inventory of the updated constellation** (or a separate occurrence-local inventory), without silently dropping unrelated occurrences.
2. **Loop incidence phrasing.** The printed `δ_v : Neigh(v) → IdRays(δ(v))` assigns one ray to an incident **edge**; the same-vertex branch consumes two distinct rays of that edge. The endpoint-pair implementation is a proposed precise interpretation, **not yet sourced as equivalent**.
3. **Global versus diagram-free rays.** §49.21's `deg^Φ_C` on the ambient dependency graph does not equal the actual incidence relation on a selected diagram occurrence by definition. Verify the intended interpretation before equating actualisation outputs. The `FreePort` lemma alone is not enough.
4. **Full contraction graph and its homomorphism.** Re-enumerate the contracted finite graph, construct well-scoped source stars and the modified constellation, prove every remaining link's *duality* and endpoint membership after unification, and re-establish connection and injective ray assignment for both loop and non-loop cases.
5. **Functorial/quotient invariance and correctness.** Transport under labelled graph isomorphisms and independent α-renaming; prove that the remaining problem's principal solution and actualisation coincide with the original after contraction at the **output star** level. Only then consider confluence/termination and exact `|Eδ|` steps.

**Disposition:** retain existing theorem and all new source-only modules, with PR #23 **draft/unmerged**. The graph topology is now mathematically checked, and both local fusion branches have distinct candidate implementations. None is represented as a proof of the entire 2026 thesis theorem.
