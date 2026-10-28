# Study 52 — Actual free-occurrence equivalence after 2022 Φ+φ fusion

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `ContractedFreePort`, the abstract carrier named below, no longer exists and has no successor. The correspondence that this note proves on the step's diagram over Φ+φ is `DiagramOver.contractEdgeFreePortBijection` (`ContractionFreePorts`).

19 October 2026 · follows merged PR #51 · Eng–Seiller (2022), Definitions 2.16, 2.18, 2.22–2.23 · issue #30.

## Question

Study 51 proved source membership, precise selected-MGU value, and actual **free status** of every previously free ray at the selected edge's endpoint(s). That is not enough for Lemma 2.24: the fused source diagram must also retain free rays at **untouched** graph vertices, avoid introducing any spurious free positions, and respect occurrence multiplicities. In particular a source-template label cannot substitute for a diagram-vertex occurrence identifier; the checked counterexample in `RepeatedOccurrenceFreeRays.lean` demonstrates this even for correct ray-injective diagrams with principal solutions.

We prove the complete index correspondence **on the actual quotient-level `DiagramOver`** constructed over the nondeleting paper-style source inventory `δ.withFusedStar (δ.canonicalResidualRawStar e₀ u.substitution)` in #48, not just on the abstract `ContractedFreePort` carrier. Both the old diagram and the new diagram have actual source-defined ray bounds. No star-term equality is substituted for occurrence identity.

## Main result

`DiagramOver.contractEdgeFreePortBijection` is a genuine `IndexBijection` between:

1. `{p : RayPort δ.diagram.presentation.graph // FreePort δ p}`: **all old free ray occurrences**; and
2. `{q : RayPort Δ.diagram.presentation.graph // FreePort Δ q}`, where `Δ = δ.contractEdge hi ho hc e₀ u`: **all new free ray occurrences**.

Both directions are characterized by the **same** partial source-port decoder `δ.canonicalPortDecode e₀ indices`, now proven defined on all source-available new positions and injective wherever defined. The inverse laws are checked by Lean; they are not a cardinality argument. Equal ray terms and repeated source templates remain distinct if their occurrence vertices or Fin positions differ.

### Forward: every old free occurrence survives

`Paper2022UntouchedFreePorts.lean` proves `paper2022UntouchedFreeRay_is_free`. At each untouched vertex, the raw source retains exactly the old source template at shifted label `i+1`, its unchanged finite position, and its fully coloured ray value. The exact new edge-port decoder then proves this ray is genuinely **free** in the new diagram, not merely a valid raw ray. This complements Study 51's `paper2022FusedFreeRay_is_free` for old free selected-endpoint rays, which are now in the newly fused star at index `0` with the selected substitution already applied.

`paper2022_all_original_free_rays_survive` combines the endpoint and untouched cases for EVERY original free occurrence. Crucially, it does not assume the same new value for both cases: the new fused ray is substituted, while an untouched 2022 source template is retained literally.

### Decoder position uniqueness

`Paper2022PortDecoderUnique.lean` proves `canonicalPortDecode_injective_on_some`. If two new ports decode to the same old port, they are identical. This is proved by splitting the preserved old-vertex and the single fused-vertex cases, and using the existing invertible **Fin** position reindexings. Loop fusion uses the *one-star two-deletion* index. Nonloop fusion uses the *two-star disjoint-sum* index. No term comparison is needed.

### No invalid new source ray and no consumed old port

`Paper2022AvailablePortDecode.lean` proves `paper2022Residual_available_decodes`: EVERY actual **available** new `RayPort` decodes to some original available ray position. Source availability gives an exact finite bound; the canonical port decoder can return `none` only for arbitrary out-of-range Nat positions, not for real rays of the new 2022 source diagram. The theorem also establishes original ray availability in the unchanged raw templates and in the old selected endpoint star(s).

`Paper2022DecoderPortSafety.lean` proves `canonicalPortDecode_not_selected`: an actually decoded old port cannot be either ray consumed by the selected edge. The proof uses exact finite survivor inequalities, separating self-loop and nonloop source stars. It is a positional fact independent of the residual equation solutions.

### Converse: every new free occurrence is old

`ContractionFreePorts.lean` proves `paper2022Residual_newFree_decodes_oldFree`: take any actual new `FreePort`; its source availability gives a decoded old available ray. This ray cannot be selected/consumed. If it were incident to any other original edge, the old surviving edge's corresponding new endpoint would decode to the same old port. Injectivity of the decoder then identifies it with the proposed new free port, contradicting the new `FreePort` condition. Therefore that decoded old ray is genuinely free.

This proof is on the ACTUAL surviving new edge identities, not on an abstract incidence assumption or term-equivalent relabelling. `contractEdgeFreePortBijection` uses classical unique choice only after the two existence statements, and verifies both `IndexBijection.leftInv` and `IndexBijection.rightInv` from decoding, injectivity, and source occurrence identity.

## What this proves, and what it does not

**Established:** exactly one new free ray occurrence for every old free ray occurrence, and no additional/new free ray occurrences, for #48's actual `Φ+φ` source diagram. This proves the free-index and free-occurrence multiplicity component needed for 2022 actualisation preservation, including selected self-loops, newly produced loops, parallel retained edges and repeated templates.

**Input restrictions:** original `DiagramRayInjective`, `ObjectivePrefixOnly`, `correct2022`, one selected old edge, and a supplied **mathematical principal unifier of the selected edge equation**. The result is NOT proven for the general permissive 2022 simple-link domain where a selected port can be shared by another edge; that source-validity issue was documented in earlier studies.

**Still open for the published Lemma 2.24:**

1. #49 constructed a **common** solution for the new diagram's equations, but not a **principal whole-problem solution** of its *different new occurrence-variable scope system*. The selected-edge MGU plus principal old-scope remainder solution is not automatically a principal new-diagram solution.
2. Study 51's two-stage fully coloured **value square** was at genuinely fused endpoint free rays, expressed in the old collision-free source Nat code. The untouched source free rays still require a compatible value comparison under an appropriate new-diagram principal solution.
3. The paper's displayed `IdRays(δ)` uses source-template labels, while repeated diagram occurrences can have distinct actualised ray variables; `RepeatedOccurrenceFreeRays.lean` proves that a literal single-valued template-indexed output cannot represent all such cases. Publication-faithful output equality must specify how the source notation handles occurrence indexing, residual stars and independent α-renaming.
4. No proof of the complete printed Lemma 2.24, Theorem 2.25, the paper's set-like `|P(δ)|` equation cardinality, or the thesis §49.33 global-deletion policy is claimed.

The stronger **occurrence-local** result has been proven without using or adding an MGU algorithm, new axioms, `sorry`, a post-contraction solution hypothesis, or a raw-star stability assumption. Full final-head Lean CI verification is required before merge.
