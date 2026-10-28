# Heterogeneous joint observations across real source fusion paths

> **Current reading.** The "ground-fragment cross-order contextual theorem" below, `externalGround_crossOrder_iff` (`ExternalGroundJointObservation`), follows only from groundness: every substitution fixes a ground term, so both orders pass exactly the observations that ask for the original values. It is not a confluence result, and it says nothing about rays with variables. For those, the outputs before and after a contraction step are mutual instances (`DiagramOver.contractEdge_actualisation_instances`, `ContractionActualisation`). The principal-solution invariance below is now one theorem, `DiagramOver.PrincipalProblemSolution.realisable_iff` (`PrincipalActualisationObservations`).

## Question

The merged B0 results distinguish equation-order principality (#71), actual two-step nondeleting Phi+phi source paths with original free-port provenance (#72), identical original-ground values (#73), and noncanonical literal principal output names even for the same open-variable diagram (#74). A2's still-active [#68](https://github.com/synthetic-research/transcendental-syntax/pull/68) additionally supplies a one-way old/new principal-output common-instance map, but checks that the concrete scope-back map need not be globally invertible when untouched vertices remain. It has not established reverse factorization on actual output support.

The next language of comparison should therefore not assume two contracted diagrams' scoped variables belong to the same type. This increment defines a **joint contextual observation into one external variable scope**, proves full independence from principal representatives, and derives a **genuine cross-two-path ground-restricted contextual equivalence** from the actual two-step source constructions.

## Mathematically checked definitions

`PrincipalProblemSolution.ExternalJointRealisable (u) (target)` assigns a fully coloured target term in `ScopedTerm σ W` to every original free ray, for an **arbitrary common external scope W**. The test passes precisely when there exists ONE heterogeneous substitution `η : Fin vertexCount → Nat → ScopedTerm σ W` such that for EVERY source free port `p`: `substAcross η (u.actualisation p) = target p`. The substitution is shared by all ports, preserving variable-sharing constraints. It is not a collection of independently existential unary tests.

**`externalJointRealisable_iff`** proves that choosing a different mathematically principal global solution of the same actual source diagram does not change which complete external assignments are realisable. It relies on the already-checked mutual universal factorizations from #74 and `ScopedTerm.substAcross_comp`, not on naive inverse scope relabeling. This holds for arbitrary W, arbitrary constructor arity and all fully coloured source terms, including variables and nested signed heads.

The `substAcross_sameScope` and `externalJoint_self_iff` theorems additionally prove **conservativity**: choosing the diagram's own variable scope recovers the previously verified #74 `JointRealisable` relation, using the very same uniform substitution. The new observer interface does not silently weaken or strengthen the earlier notion when the scope is unchanged.

## Actual two-step source paths and the ground contextual theorem

The ground portion of the original diagram's interface is `DiagramOver.GroundFreePort`: true original *occurrence-indexed* free rays whose complete **fully coloured** source term has no variables. `originalGroundTarget` represents their original term in a shared external scope `Unit`, through the injective source `ScopeCode.forFin`.

`TwoStepContraction.ExternalGroundJointRealisable w r target` tests the **genuine** final source diagram after two distinct Fin-indexed contractions in the order recorded by `w`, choosing a final principal solution `r`; it indexes targets by original ground free ports and follows the **actual old-to-final free-port bijection** `w.freePortBijection`. One heterogeneous substitution of the entire *final* scoped variable supply into `Unit` must match every target together.

The lemma `ScopedTerm.ground_substAcross_external_reify` shows, by induction over arbitrary-arity constructors, that any heterogeneous substitution of a ground source-scoped term gives exactly its scope-independent fully coloured source reification in the external `Unit` scope.

**`TwoStepContraction.externalGround_forced`** combines this lemma with the actual two-step ground-free-value result from #73. It proves that, for *any* chosen final principal solution and *any* external substitution, the observed ground port value equals the exact original ground source term in the shared external scope. This is not an equality between the internal variable supplies of differently contracted graphs.

**`TwoStepContraction.externalGround_iff_original`** completely classifies the simultaneous external observations on all originally ground ports: an arbitrary target family is realisable **if and only if** it assigns each such port its canonical original fully coloured source value. For the converse, it constructs one common external substitution to exhibit joint realizability.

**`TwoStepContraction.externalGround_crossOrder_iff`** therefore proves that **two genuinely different physical Phi+phi contraction paths**, choosing the two different original edges in opposite orders, accept exactly the same complete family of ground-restricted joint external contextual tests. The two final variable scopes, two selected edge unifiers and two final principal solution witnesses may all differ.

## Scope and nonclaims

This is a nontrivial external-observation formulation and a ground-fragment cross-order contextual theorem. It does **not** establish full all-free-port contextual equivalence for open-variable rays; a global reverse of A2's noninjective scope-back map is specifically not assumed. The theorem says nothing about full residual constellations, execution-witness identity or multiplicity, subjective-colour execution, or the unrestricted source confluence theorem of Eng–Seiller 2022. Keep Gate B0 and A2 open.

Nor does this reduce the observer to a product of per-port sets: both the general theorem and the ground specialisation use ONE simultaneous substitution for the entire indexed free-port family, including repeated source-template occurrences.

## Next falsifiable task

Test the *open-variable support* of both actual two-step outputs against this heterogeneous joint interface. Prove a reverse common-instance **on the genuine free-output support** (not on all scoped variables, which A2 rules out globally), or give a real opposite-order output context distinguishing the two graphs. Then address B1 execution-witness/multiplicity equivalence separately.

## Primary provenance

- Eng–Seiller (2022), [arXiv:2207.08465](https://arxiv.org/abs/2207.08465), Defs. 2.21–2.23 and Lemma 3.17 / Theorem 3.18. The statements here apply only to the project's stricter checked occurrence-ray-injective, objective-prefix source fragment.
- Source fidelity ledger [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30); canonical research gates [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58); A2 target [#61](https://github.com/synthetic-research/transcendental-syntax/issues/61), independently developed [PR #68](https://github.com/synthetic-research/transcendental-syntax/pull/68).

No `FiniteModel` imports; no new axioms or `sorry`/`admit`. All math is source-typed and checked in `TranscendentalSyntax/ExternalGroundJointObservation.lean`.
