# A value-level two-step fusion diamond for ground free rays

> **Dated note (19 October 2026):** cites modules and declarations since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `ScopedTerm.ground_from_reified` and `paper2022GroundFree_actualisation` (later `DiagramOver.contractEdge_groundFree_actualisation`) no longer exist. The first follows from `ScopedTerm.fromTerm_ground_iff` and `ScopedTerm.toSource_ground` (`ContractionGroundValues`), and the second from `DiagramOver.contractEdge_groundFree_value` (`ContractionGroundValues`) with `ScopedTerm.subst_ground` (`ScopedGroundUnification`).

19 October 2026 · [#58 Gate B0.2](https://github.com/synthetic-research/transcendental-syntax/issues/58) · [PR #73](https://github.com/synthetic-research/transcendental-syntax/pull/73)

## What is being tested

Merged [PR #72](https://github.com/synthetic-research/transcendental-syntax/pull/72) constructs two genuine nondeleting Φ+φ source-contraction paths, selecting either one of two distinct original graph-edge occurrences first. It proves correctness, objective-prefix preservation, ray injectivity, and a canonical final free-port bijection through the original occurrence identities. It does **not** compare actualised ray values.

General variable-bearing value correspondence remains under active investigation in [A2 #61 / PR #68](https://github.com/synthetic-research/transcendental-syntax/pull/68). Its current one-way common-instance theorem must not be misread as reverse principal factorization or final output equality.

This PR asks a narrower, mathematically precise question with no cross-scope factorization premise: **If an old free ray is ground, can the two source contraction orders change its fully coloured value?**

The answer is **no**, under the existing repaired objective-prefix, locally ray-injective source fragment and actual selected principal unifiers. Groundness here means absence of variables *recursively under every plain or coloured constructor*; it does not erase source heads or polarities.

## The proof

The source-only Lean module `TranscendentalSyntax/ContractionGroundValues.lean` defines `Term.Ground` and proves three structural lemmas:

- `ScopedTerm.fromTerm_ground_iff`: placing a raw source term into any occurrence scope preserves and reflects groundness.
- `Term.ground_fromTerm_toSource`: re-scoping and reifying a ground source term returns **exactly the original source term**, regardless of the chosen scope code.
- `ScopedTerm.toSource_ground` and `ScopedTerm.ground_from_reified`: colour-preserving groundness survives arbitrary occurrence-code reification.

The key one-step theorem, `DiagramOver.paper2022GroundFree_value`, uses the **real** `paper2022AllForward_freeRayTerm` disjunction. At a fused vertex, the selected MGU leaves the ground old term literally unchanged, and reification introduces no new variables. At an untouched vertex, the source template is unchanged and its re-scoped free ray has exactly the same ground source value. Both cases use the actual source port returned by `contractEdgeFreePortBijection`.

`paper2022GroundFree_actualisation` additionally shows that **any** chosen principal residual solution returns the same ground source value on that actual port: arbitrary substitution cannot change a ground term.

Next, `TwoStepContraction.ground_free_value` composes the one-step theorem **twice** through the actual middle and final source diagrams of [PR #72](https://github.com/synthetic-research/transcendental-syntax/pull/72), establishing literal source-term equality and groundness at the final paired occurrence.

Finally, `TwoStepContraction.ground_actualisation_cross_order` proves the value-level diamond:

For any distinct original indexed graph edges `e₀ ≠ e₁`, any two proof-carrying source contraction routes in opposite order, any two chosen principal whole-final-diagram solutions, and **every originally ground free-ray occurrence `p`**, the two final **fully coloured** actualisations are equal as source terms after the separately appropriate `ScopeCode.forFin` reifications.

The proof does not assume or manufacture equality of vertex scope types, principal substitutions, residual source constellations, or outputs of the source stellar execution operator.

## Why this is useful and why it is restricted

This shows the real Φ+φ implementation cannot accidentally introduce, delete, recolour or otherwise change an originally ground free-ray value under two contractions, even when contraction order and principal-unifier representatives vary. It supplies an actual **value-level** result stronger than free-port cardinality/provenance alone, without relying on the one-way A2 global correspondence.

It does **not** settle B0's principal difficulty: non-ground rays can contain old variables whose Nat source codes are freshly re-scoped at fused vertices, and other unchanged templates have independent scopes. Relating their final principal actualisations requires the global coherent correspondence researched in A2. Nor does equality of selected ground ray values imply equal entire residual stars, roots, execution witnesses, multiplicity, saturation or ES2022 Theorem 3.18.

A concrete next test is a **variable-bearing free-ray counterexample**: find whether different final old/new scope transports can be mutually principal or whether nondeleting source reification leaves extra independent variables. This should be tested against genuine source diagrams, not inferred from an abstract first-order equation family.

## Provenance and restrictions

- Eng–Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System* (2022)](https://arxiv.org/abs/2207.08465): Definitions 2.21–2.23, Lemma 3.17, Theorem 3.18.
- [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30): source-version correction and objective restriction ledger.
- [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58): canonical B0 / A2 milestone tracking.
- Proof relies only on existing source modules, including `ContractionTwoStep`, `Paper2022ActualisationValueBridge` and `ScopedGroundUnification`; no import from `FiniteModel`, new axioms, or change to underlying source semantics.
