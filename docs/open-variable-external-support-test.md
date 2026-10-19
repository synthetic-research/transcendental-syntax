# Open-variable external contextual test: distinct output support versus shared variables

## Research checkpoint (B0.2/B0.3)

Merged PR #75 defined `ExternalJointRealisable`, using ONE substitution from a source diagram's occurrence-scoped variables into a common external observer's variable scope. It proved a complete ground-free-ray contextual equivalence for the two real Eng–Seiller 2022 Φ+φ contraction orders, but **not** for variable-bearing output rays.

Merged PR #74 had already demonstrated that different genuine global principal solutions of the SAME connected two-edge source diagram can print different variable names on the same free port while having equivalent joint behavior. Therefore literal principal-output equality is not the right general target.

The concurrently active Track A2 [PR #68](https://github.com/synthetic-research/transcendental-syntax/pull/68) proves a one-way new/old principal-output common-instance bridge, and an obstruction to globally inverting its source scope-back map when untouched vertices remain. Importantly, the obstruction is not proved to lie in ACTUAL free output support. This PR makes that distinction a concrete, Lean-checkable open-variable contextual test.

## The mathematical observation and criterion

`PrincipalProblemSolution.ExternalPairRealisable u p q a b` means a **single** heterogeneous substitution to an arbitrary common target scope W simultaneously maps actual free-port `p` to target a and port `q` to target b. Unlike two separately existential unary tests, it captures whether output positions share a variable.

The new source-only module `TranscendentalSyntax/ExternalOpenPairObservations.lean` proves:

- `externalPairRealisable_iff`: the *complete heterogeneous paired contextual relation* is invariant under changing the principal whole-diagram substitution. Its proof uses universal principal factorization in both directions and composes exactly one uniform substitution over both free-ray terms.
- `externalPair_all_of_distinct_vars`: if the chosen principal outputs are distinct scoped variable occurrences `(v,x) ≠ (w,y)`, then **every** pair of target terms `(a,b)` is jointly realisable, for ANY external type W. No ground constants, finite-model assumptions or target-scope cardinality hypotheses are needed.
- `externalPair_shared_iff`: if both output ports contain the **same** scoped variable occurrence, their paired contextual test succeeds **if and only if** a=b. This supplies a distinguishing observation separating independent from shared support.

Both conditions are on the actual fully coloured **free-ray output terms**, not on latent variables elsewhere in the source diagram. They target precisely the output-support question left open by A2's global scope-back noninjectivity.

## Nonvacuous true source test

The source fixture in `RepeatedOccurrenceFreeRays.lean` is a genuine correct2022, connected, ray-injective, objective-prefix **two-edge diagram**. Its two original free rays are distinct graph occurrences of the **same source star template**. Their complete principal actualisations are respectively hub-scope variables `(1,0)` and `(1,1)`, so the outputs are independent despite their identical displayed template key.

`the_two_observed_free_rays_are_not_ground` proves that these two real free-ray positions contain variables: the ground-only cross-order contextual result of merged #75 **does not address them**.

`every_external_pair_for_canonical` proves that ONE substitution can simultaneously assign **any** external targets `(a,b)` to these two actual free ports, even if the observer's variable scope W differs from the source's internal `Fin 3`. The stronger `every_external_pair_for_any_principal` proves the same for EVERY mathematically principal solution of this genuine diagram, not only the representative chosen in earlier fixtures.

`two_distinct_external_variables_are_simultaneously_realisable` gives an explicit distinguishing context in an external `Unit` variable scope, requiring two different variable outputs `var () 0` and `var () 1`; any output that erroneously identifies the two ports with one variable would necessarily fail this test, by `externalPair_shared_iff`.

## Actual two-step physical terminal reduction

On the SAME source fixture, every proof-carrying path of **two actual nondeleting Φ+φ contractions** leaves exactly ZERO indexed residual graph edges (`actual_two_step_final_no_edges`), irrespective of edge order and chosen MGUs. This is a specialization of the checked real-source edge-deletion theorem, not a fictional abstract equation remainder.

`actual_two_step_terminal_principal` constructs a principal solution of the real final diagram directly, requiring NO additional whole-diagram unifier assumption. Because the final graph has no links, `actual_two_step_terminal_actualisation_is_raw` proves that the terminal principal actualisation at ANY genuine free occurrence equals that final diagram's own fully coloured free-ray term.

Thus the remaining two-order open-variable confluence experiment is **reduced to checking the variable-support shape of the two free rays in two actual source residual stars**. A2's global variable-scope inverse is not required to *state* or *test* that condition; neither is full solver correctness of another principal representative.

## Precise boundary

This checkpoint proves the joint behavioral criterion and instantiates it on real variable-bearing *original* free rays. It also proves the actual physical two-step endpoints have zero residual equations and hence identity principal actualisations. It **does not yet prove** that each of the two final source stars has two independent variable outputs. Accordingly, it does **not** claim a cross-order all-port open-variable equivalence, a counterexample to ES2022 Theorem 3.18, equality of residual star representatives, execution witness identity, output multiplicity, or subjective hyperexecution. Gate B0 remains OPEN.

The next mathematically decisive proof-or-refutation is to inspect BOTH real final residual source stars on this actual two-edge fixture and prove/disprove that their two provenance-matched free ports are **distinct source variables**. If both satisfy that output-support condition, the `externalPair_all_of_distinct_vars` theorem supplies full two-port external-context equivalence immediately. If one path identifies them, the explicit `Unit`-scope `(var 0,var 1)` observation is a certified distinguishing test.

## Primary references

- Eng and Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), [arXiv:2207.08465](https://arxiv.org/abs/2207.08465): occurrence-indexed source diagrams, Definitions 2.21–2.23, and execution confluence targets Lemma 3.17 / Theorem 3.18.
- [Source fidelity ledger #30](https://github.com/synthetic-research/transcendental-syntax/issues/30): the restrictions on locally ray-injective, objective-prefix source diagrams versus the unrestricted 2022 text.
- [Gate tracker #58](https://github.com/synthetic-research/transcendental-syntax/issues/58), [A2 #61](https://github.com/synthetic-research/transcendental-syntax/issues/61), [B1 output/witness multiplicity #62](https://github.com/synthetic-research/transcendental-syntax/issues/62).

No `FiniteModel` source import, new axiom, `sorry` or `admit`; all claims correspond to checked Lean declarations.
