# Two real Φ+φ contractions: an occurrence-provenance diamond

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `final_ready`, `free_port_no_loss_no_duplication` and `crossOrder_original_provenance`, named below, no longer exist. The first is `DiagramOver.ContractionReady.contractEdge` (`ContractionIteration`) applied to `DiagramOver.TwoStepContraction.middle_ready`, and the other two follow from the inverse laws of `DiagramOver.TwoStepContraction.freePortBijection` (`ContractionTwoStep`), which remains with `middle_ready`, `final_edgeCount`, `crossOrderFreePortBijection`, `exists_for_order` and `objectiveTwoOrders_exist`. The nullary discharge, `objectiveTwoOrders_exist_nullary`, also removed, follows from `objectiveTwoOrders_exist` with `ScopedEquation.singleMGUExists_of_nullary` (`NullaryPrincipalUnification`).

19 October 2026 · Gate B0 · source fragment of Eng–Seiller 2022

## Question

After one source-level nondeleting Φ+φ contraction, can we contract a second *different original graph edge*, and can the two opposite orders be related without losing the identities of their final free-ray occurrences?

**Result (conditional): yes for existence, source validity and exact free-port provenance.** Not yet for equality of actualised values or stellar execution results.

## Source contract

The input is a genuine source DiagramOver with the pre-existing ContractionReady predicate: correct2022, diagram-ray injectivity and ObjectivePrefixOnly. This is stricter than the permissive shared-ray 2022 diagram calculus and excludes subjective/nested-colour interaction. Edges are Fin-indexed occurrences, even when they have equal underlying equations.

An explicit mathematical hypothesis guarantees single-equation principal unifiers in every finite variable scope. A second theorem discharges this premise for nullary signatures using the existing checked source MGU theorem.

## Verified construction

ContractionTwoStep.lean introduces TwoStepContraction with two principal MGUs. The first is in the *original* graph's scoped variable supply; the second is in the *actual first residual diagram's* newly scoped variable supply. The second edge is selected by the original surviving edge index through the canonical omission bijection. It is never inferred from the textual value of an equation.

The middle and final diagram are both the true nondeleting source update, not a proxy finite model. Theorems middle_ready and final_ready preserve correctness, local ray injectivity and objective prefix admissibility. Theorem final_edgeCount proves the exact final number of indexed edges is (n−1)−1, including parallel links and repeated equations.

Theorem freePortBijection composes the two existing genuine old/new occurrence-level bijections, identifying *every* final free ray with a unique original free ray. Theorem free_port_no_loss_no_duplication proves injectivity and surjectivity. Under the two opposite choices of first edge, crossOrderFreePortBijection relates the two final free-port inventories through the original occurrence family, and crossOrder_original_provenance proves that the original occurrence recovered from either path is literally the same. Theorems exists_for_order and objectiveTwoOrders_exist produce both paths and the cross-order bijection, rather than assuming the second MGU exists.

## Concrete repeated-template regression

The separately checked source diagram in RepeatedOccurrenceFreeRays.lean has TWO copies of the same leaf template, whose free rays have the *same* displayed template/position pair but are distinct graph-occurrence ports. TwoStepRepeatedFixture.lean (formerly Paper2022TwoStepRepeatedFixture.lean) independently proves that this existing two-edge diagram satisfies ObjectivePrefixOnly (both linked rays have opposite coloured unary heads with plain arguments), combining the previously checked correctness and ray injectivity into an actual ContractionReady witness.

For **each actual two-step proof-carrying route**, distinct_free_after_two_steps proves that the two corresponding final free port occurrences are not equal. The both_orders_preserve_distinct_free theorem checks that simultaneously for the two explicitly opposite edge orders. This is a concrete source graph regression that fails under a lossy template-indexed free-ray representation. It does not assume the two routes' substitutions or values are equal, and the choice of each principal MGU is still supplied as proof-carrying data.

## Exactly what this does not prove

The two final diagrams need not be definitionally equal. Their source constellations are separately updated, their variable scopes differ, and each chosen MGU may have a different normal form. The theorem makes **no assertion** that the two final free-ray *values*, globally principal actualisations, execution witnesses, multiplicities, or quotient residual stars agree. Hence it is not yet Eng–Seiller 2022 Lemma 3.17 or Theorem 3.18, nor unrestricted stellar-execution confluence.

The result does show that, under the paper-fragment admissibility predicates and MGU condition, the obstruction to a full two-order equivalence lies *beyond* mere existence of two valid source paths or free-port loss: source free-port provenance is checked and preserved.

## Next theorem or falsification

Relate the new-scope global principal actualisation of each two-step result via its proven cross-order port bijection; establish the necessary globally coherent factorization/variable transport, or produce a checked failure under interference. Issue #61 owns the one-step old/new actualisation transport and #62 owns output witness/multiplicity semantics. Do not infer equality of residual values from a port isomorphism.

## Primary sources

- Eng–Seiller, Multiplicative Linear Logic from a Resolution-Based Tile System (2022), https://arxiv.org/abs/2207.08465 — Definitions 2.21–2.23, Lemma 3.17, Theorem 3.18.
- Eng–Seiller, Stellar Resolution (2020), https://arxiv.org/abs/2007.16077 — occurrence-local ray injectivity.
- Eng, revised 2026 thesis, https://hal.science/tel-04179276v2 — objective/subjective restrictions.
- Source discrepancies and restrictions: https://github.com/synthetic-research/transcendental-syntax/issues/30
- Research gates: https://github.com/synthetic-research/transcendental-syntax/issues/58
