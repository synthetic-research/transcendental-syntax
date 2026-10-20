# Track A3 — finite source contraction and terminal principal observations

20 October 2026. Research gate: [#58 A3](https://github.com/synthetic-research/transcendental-syntax/issues/58), stacked draft [#107](https://github.com/synthetic-research/transcendental-syntax/pull/107) on [#68](https://github.com/synthetic-research/transcendental-syntax/pull/68).

## Claim and status

**Lean theorem, conditional source fragment.** Given a correct, locally ray-injective, objective-prefix source diagram with its chosen *principal whole-equation solution*, and assuming principal unifiers exist for solvable single equations in **every finite vertex-variable scope**, there is a finite sequence of actual **nondeleting ES2022 `Φ+φ` contractions** ending in a zero-edge diagram. Its genuine old-to-terminal occurrence-free-ray port map is a bijection.

More strongly, for **each external term variable scope** `W` and **each target family** `goal` indexed by the original diagram's free-ray occurrences, one common external substitution of the original principal actualisation realises `goal` **if and only if** one common external substitution of the terminal diagram's raw free-ray terms realises `goal` at the corresponding terminal occurrence ports.

The theorem `SourceStage.exists_terminal_jointActualisation` is in `TranscendentalSyntax/ContractionTerminalActualisation.lean`. Intermediate theorems are `SourceStage.Move.observes_iff`, `SourceStage.Reaches.observes_iff`, `SourceStage.exists_terminal`, and `SourceStage.terminalObserves_iff`. `DiagramOver.ContractionStep.externalJoint_iff` removes dependence on the *chosen* principal representative before iteration.

### Mathematical form

Let `δ` be the initial stage, `δ₀` its chosen principal solution, `δ*` the reached zero-edge source stage, and `ι` the composite genuine occurrence-free-port bijection. The proved equality is of jointly realisable observations:

```text
∃ η, ∀ p ∈ FreePorts(δ),
     substAcross η (actualisation(δ₀, p)) = goal(p)

    ↔

∃ ξ, ∀ p ∈ FreePorts(δ),
     substAcross ξ (freeRayTerm(δ*, ι.forward(p))) = goal(p)
```

The same `η` must work for **all** old free rays, and the same `ξ` for **all** terminal free rays. The terminal stage and `ι` are chosen *once*, not separately for each observer or goal. This preserves cross-output variable sharing and never assumes equality of the old and new vertex-variable types.

**Not claimed:** literal equality or α-equivalence of arbitrarily chosen principal output representatives, equality of stars under an unchosen quotient, a bijection of raw execution derivation witnesses, or invariance of an output cardinality.

## Source translation contract

This formalization follows the source-qualified [Gate A contract in #58](https://github.com/synthetic-research/transcendental-syntax/issues/58), not the unrestricted printed Theorem 2.25.

| Design choice | Qualification |
| --- | --- |
| Nondeleting `Φ+φ` source constellation | ES2022 Definition 2.22, distinct from the thesis's deleting/global-update variant |
| Locally ray-injective diagram | A stricter incidence requirement than the literal ES2022 Definition 2.16 simple-link condition |
| Objective-prefix rays | Explicit fragment; does **not** generalise to nested subjective colour operations |
| `FreePort` indexed by vertex occurrence and ray position | Source repair/refinement: template-indexed free rays can collapse repeated occurrences |
| `edgeCount` as induction measure | Counts every graph edge occurrence, not the cardinality of the underlying equation **set** |
| `SingleEquationMGUExists σ (Fin n)` for every `n` | Explicit assumption; neither the finite-family MGU composition nor the binary grammar bridge removes it |
| Observation equality | Simultaneous external substitution closure of fully coloured actualisations; **not** execution cardinality or witness equality |

The source paper's fusion/actualisation correspondence is the motivation. The Lean theorem is a more explicitly scoped mathematical interpretation. The restriction/repair choices must remain visible when comparing it with ES2022 Theorem 2.25 and the thesis §49.38.

## Why the induction is nontrivial

1. **Principal representative invariance.** Two principal solutions of one indexed equation family need not be literal equal substitutions. `PrincipalProblemSolution.externalJoint_iff` proves equality of all their *joint* external observations by universal principal factorisation.
2. **Genuine step semantics.** `SourceStage.Move` includes an actual `ContractionStep`, a principal old substituted-remainder solution, and a principal **new** residual-diagram solution. It does not assume output equality as a field.
3. **Discharging existence obligations.** The old remainder is solvable by `familySolvable_fusionRemainder_iff` and gets a principal solution via finite-family MGU induction; the new diagram gets its principal solution from checked residual correctness and the same hypothesis instantiated at its **new** scope.
4. **Compositional free-port transport.** `SourceStage.Reaches` composes the source-generated `IndexIso` maps while allowing each stage to have a *different* constellation, graph and variable scope. `Reaches.observes_iff` composes the A2 equality of observation relations.
5. **Finite termination.** Each selected source contraction reduces the **indexed edge count by exactly one**. Strong induction reaches zero without deleting untouched templates or pretending to normalise the equation set.
6. **Terminal base.** The identity substitution is a principal solution with zero edges; `ofNoEdges_actualisation` gives the actual terminal free-ray terms. Principal representative independence transfers that equality to the chosen terminal representative.

## Calibration and next falsification tests

`Calibration/TrackA3RepeatedOccurrenceTrace.lean` instantiates the stage on the existing connected, correct, ray-injective, **two-edge repeated-template** source fixture and checks that the two distinct actual free-ray occurrences **cannot be identified along any finite trace**. The input's principal whole-equation witness was already proved independently in `RepeatedOccurrenceFreeRays`; its objective-prefix admissibility was checked by `Paper2022TwoStepRepeatedFixture`.

This is an occurrence identity regression, **not** an independent calculation of all two-edge MGUs or final residual star values. It also does not by itself refute an ES2022 theorem: it detects the loss of information caused by substituting source-template coordinates for occurrence coordinates.

**Outstanding before Exit A:**
- Independent ES2022 Example 2.9 (2+2), Figures 11 and 14, with intermediate principal unifiers and final normal form (Gate A4).
- Negative/source-boundary comparison of ES2020 Example 24's claimed ring/cycle obstruction and checked saturated rings, plus loop/parallel-edge/repeated-template regression fixtures (Gate A5).
- Independent source-fidelity review of how the printed unindexed equation *set*, permissible link graphs, and execution output equivalence relate to the repaired occurrence-indexed calculus.
- Do not extrapolate this result to Track B's witness multiplicity, B0 confluence/noninterference, independent MLL correctness, subjective hyperexecution, or a semantics of mathematical judgments for Synthetic.

## Evidence classification

- **Lean theorems:** the principal representative invariance, genuine one-step observation equivalence, finite trace, termination, terminal observation equivalence.
- **Checked fixture:** source-ready two-edge repeated-template stage; distinct occurrence identities after any checked finite trace.
- **Conditional hypothesis:** existence of singleton principal unifiers in every finite `Fin n` vertex scope. This is not an axiom added to Lean and is not an independently established theorem of arbitrary source grammar.
- **Source translation / interpretation:** the seven explicit choices in the table above.
- **Open:** independent 2+2/ring calibration, witness counts, unrestricted original paper statement.
