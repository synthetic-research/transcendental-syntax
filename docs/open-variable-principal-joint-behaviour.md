# B0: open-variable principal outputs and joint observational invariance

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

19 October 2026 · [Issue #58, B0.2/B0.3](https://github.com/synthetic-research/transcendental-syntax/issues/58) · [PR #74](https://github.com/synthetic-research/transcendental-syntax/pull/74)

## The operational question

Merged #71 established that solving the SAME original source equation family after selecting different first edges produces mutually principal substitutions, not necessarily equal functions. Merged #72 went further, constructing both two-step **actual nondeleting Φ+φ source diagram** paths with bijective free-ray occurrence provenance. Merged #73 proved that originally **ground** free-ray actualised values are literally equal after either actual two-step order.

For free rays with **variables**, the remaining problem is more delicate: their names are occurrence-scoped, their values may be reified as Nat source codes at a new fused vertex, and two source graphs after contraction have DIFFERENT variable scopes. One cannot demand literal textual equality of arbitrary principal outputs without first deciding which quotient/observational relation the paper's stellar execution uses.

This PR establishes an independent **negative calibration** of that naive demand in an actual source diagram and supplies a principality-invariant, *joint* observable. It is not a counterexample to the published confluence theorem.

## Source diagram and two principal witnesses

`RepeatedOccurrenceFreeRays.lean` already supplies an actual **connected, ray-injective, correct2022 source diagram** with two graph edges and three vertices. `TwoStepRepeatedFixture.lean` (formerly `Paper2022TwoStepRepeatedFixture.lean`) independently verifies it is `ObjectivePrefixOnly`.

The graph has two distinct copies of the SAME leaf source-star template and one hub. It has the following fully erased equation constraints (source signatures include coloured opposite unary g heads; their linked equations erase colours):

```text
edge 0: X_left = Y_hub(0)
edge 1: X_right = Y_hub(1)
```

Both leaf variable rays are genuinely FREE source ports, indexed separately by graph vertex, and their template-indexed pairs nevertheless coincide. The two hub names are independent variables; no underlying equation connects them.

The original certified whole-diagram principal solution `principal` chooses

```text
X_left  ↦ Y_hub(0)
X_right ↦ Y_hub(1)
```

The new `alternatePrincipal` chooses the **opposite orientation of the first equation**, still keeping the second component separate:

```text
Y_hub(0) ↦ X_left
X_right  ↦ Y_hub(1)
```

These are **not arbitrary satisfying substitutions**. Lean independently verifies both edge equations and the UNIVERSAL factorization property for the alternative using `anySolutionLeft` and `anySolutionRight`, for every possible solution of the complete real source diagram. Both are mathematical principal global solutions in Eng–Seiller 2022's Def. 2.23 sense.

At the SAME left original free port, the two fully coloured principal actualisations are different variable terms:

```text
principal.actualisation(left)          = variable (hub vertex 1, local 0)
alternatePrincipal.actualisation(left) = variable (leaf vertex 0, local 0)
```

Lean theorem `literal_open_principal_output_not_canonical` proves this inequality. Stronger, `reified_principal_outputs_not_equal` proves the SOURCE term names differ even after the actual `ScopeCode.forFin 3` collision-free reification: variable 1 versus variable 0. This is a rigorously checked obstruction to literal equality of **arbitrarily chosen principal output representatives** even when the execution graph does not change.

## A stronger invariant than individual port marginals

`PrincipalActualisationObservations.lean` (formerly `SourceJointActualisationBehaviour.lean`) defines

```text
JointRealisable(u, target) iff
    there exists ONE substitution θ such that
    for every genuinely free occurrence p,
    subst θ (u.actualisation p) = target(p).
```

This is not merely a family of separate existential substitutions. It preserves shared-variable coherence across the entire indexed free-port family. `jointRealisable_iff` proves for **any** two principal solutions of the **SAME** source diagram that they accept exactly the same joint target families. The proof composes both universal factorizations with source term substitution, using ONE transformation across every port.

`PairRealisable` is the corresponding two-port test, and `pairRealisable_iff` proves its representative invariance.

## Actual connected open-variable example

`OpenVariablePrincipalRepresentativeFixture.lean` adds three mutually complementary results:

- `literal_open_principal_output_not_canonical` and `reified_principal_outputs_not_equal`: checked counterexample to demanding literal equality of principal output names on the same actual diagram;
- `alternative_same_joint_observations`: complete equality of the two genuine principal presentations' **joint two-port observational relation** for every pair of target terms;
- `canonical_independent_joint_targets` and `any_principal_independent_joint_targets`: for **any prescribed pair of terms** `(a,b)` (including different ground constants), a **single common substitution** can simultaneously make the two free rays equal `(a,b)`, for every principal source solution. The paired independence is not an artefact of the selected orientation or a per-port marginal claim.

This distinguishes a *source syntax presentation* (the literal chosen names) from a **constraint-bearing interface behavior** (possible simultaneous actions under shared substitutions). For Synthetic, the grounded lesson is that a syntax/object graph cannot erase provenance and joint variable coherence without potentially changing contextual affordances, but it need not freeze arbitrary MGU names as semantic identity.

## Strict scope and next falsifiable theorem

**Lean-proved:** principal-representative independent joint observations of the SAME real source diagram; certified alternative whole-diagram MGU; literal principal-output inequivalence on an open free port of the concrete two-edge diagram; full two-port independent joint targets.

**NOT Lean-proved here:** cross-order joint behavioral equivalence of DIFFERENT contracted source diagrams; the two-step old/new **heterogeneous scope transport** of their global principal actualisations; equality of residual star families or stellar execution witness multiplicity; objective no-interference theorem for all diagrams; any subjective-colour theorem. Gate B0 remains OPEN.

The next integration target is to combine actual two-step contraction paths of #72, the observed joint behaviors here, and A2 #68's one-way old/new common-instance construction. To obtain real cross-order confluence, one must prove **both directions** of a coherent joint specialization relation under a justified scope comparison (or explicitly falsify reverse inclusion on a concrete fixture). The literal equality target is independently refuted, so it should not be silently substituted for that task.

## References

- Eng & Seiller, [Multiplicative Linear Logic from a Resolution-Based Tile System (2022)](https://arxiv.org/abs/2207.08465): Defs. 2.21–2.23 (occurrence-scoped unification and actualisation), Lemma 3.17 / Thm 3.18 (source execution and qualified confluence).
- [Corrected source-contract ledger #30](https://github.com/synthetic-research/transcendental-syntax/issues/30) explains why the lean model uses occurrence-local ray injectivity and `ObjectivePrefixOnly` instead of pretending to cover all permissive ES2022 diagrams.
- [B0 tracker #58](https://github.com/synthetic-research/transcendental-syntax/issues/58), [A2 #61](https://github.com/synthetic-research/transcendental-syntax/issues/61), [witness-output semantics #62](https://github.com/synthetic-research/transcendental-syntax/issues/62), [contextual adequacy #64](https://github.com/synthetic-research/transcendental-syntax/issues/64).

No FiniteModel source imports, no new axioms, `sorry` or `admit`, and no claim about unverified source theorems.
