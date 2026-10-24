# Equation-order coherence is not execution confluence

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

19 October 2026 · [Issue #58, Gate B0](https://github.com/synthetic-research/transcendental-syntax/issues/58) · source-level calibration toward Eng–Seiller 2022 §3.

## Mathematical target

The paper's partial pre-execution (Lemma 3.17) and confluence (Theorem 3.18) concern **stellar execution**, within their objective-fragment restrictions. Before attempting a statement about contracted constellations, distinguish the much narrower but independently valid **principal-unification order** question:

Given a finite *indexed* family of source first-order equations `P : Fin n → ScopedEquation σ V` with one common solution, choose **any** indexed equation `e` as the first one. Compute an MGU of `P(e)`, substitute it into all surviving equations, and compute an MGU of that full remaining indexed family. Do any two choices `e`, `f` have coherent results?

**Yes, up to uniform mutual instance relations.** Not necessarily as identical substitutions or identical textual residual presentations.

The source grammar has arbitrary constructor arities, signed heads, and occurrence-scoped variables, but the equation-solving predicate is ordinary *syntactic* equality in the source's underlying first-order term language.

## Formal theorems

See `TranscendentalSyntax/EquationOrderIndependence.lean` (formerly `EquationOrderConfluence.lean`), imported by the root source library.

**`SelectedFirst`** records a mathematically principal unifier of the explicitly chosen initial equation and a mathematically principal solution of its substituted `fusionRemainder`. Unlike an abstract final solution, this data witnesses the actual **selected-first** computation. Its `full` solution is constructed by the source equation `afterFusion` theorem.

**`selectedFirst_exists`** establishes that for **every** `e : Fin n`, such a selection-first pair exists whenever `P` is jointly solvable and `SingleEquationMGUExists σ V` holds. It reindexes the surviving equations by the certified omission bijection `Fin (n-1) ≃ {k : Fin n // k ≠ e}`, invokes the pre-existing finite-family induction on the substituted remainder, and reassembles the original indexed system. Duplicate original equations remain distinct indices.

**`selectedFirst_mutual_factorization`** proves that for **any** two choices and any chosen principal remainder witnesses `a,b`, there are substitutions `μ,ν` with

```text
b.full(v,x) = subst μ (a.full(v,x))
a.full(v,x) = subst ν (b.full(v,x))
```

simultaneously for **all** source variables `(v,x)`. These witnesses come from the universal factorization property of both completed principal solutions.

**`selectedFirst_allObservations_mutual_instances`** strengthens this to any indexed family of possibly fully coloured observation terms `read : J → ScopedTerm σ V`: the same `μ` works for **every `j : J`**, and the same `ν` works in the opposite direction. There is no per-ray independent postprocessing.

**`any_two_first_choices_coherent`** derives existential two-order coherence from mere global solvability plus the stated singleton-MGU existence premise.

**`DiagramOver.sourceEquationOrders_actualisations_coherent`** specializes this result to the genuine source diagram's edge-indexed equations and *real old free-port occurrence family*, preserving all repeated ray positions and fully coloured free-ray values. This only changes **the order of solving the old diagram's equations**. It does not claim anything about the contracted new source diagram's actualisation.

## Checked negative: why literal equality is false

Consider `X=Y` with scoped names `X=((),0)`, `Y=((),1)`.

The source's elementary most-general unifier theorem constructs both:

- left orientation: substitute `X ↦ Y`, leaving `Y` fixed;
- right orientation: substitute `Y ↦ X`, leaving `X` fixed.

Both satisfy and are **principal** for the exact same equation. But their values on `X` differ. The proof `principal_representatives_can_differ` checks the difference in Lean; `distinct_representatives_mutually_factor` proves that they nevertheless universally factor through each other.

Thus a proposed confluence theorem requiring **literal equality of chosen MGUs** is already false in this one-equation fragment. Mutual universal factorization, and eventually a carefully specified quotient of execution outputs, is the correct candidate invariant.

## Exact limitations / research boundary

This result is **equation-order coherence**, not the following currently unproved assertions:

- stellar reductions can be performed in either selected-edge order while retaining admissible objective/dual links and respecting the same diagram occurrence provenance;
- the two resulting **source constellations** or fully executed diagrams are observationally equivalent;
- permutations of execution histories are the intended definition of witness identity;
- execution outputs have the same cardinality, root-star observation or indexed multiplicity after arbitrary compatible partial execution;
- analogous confluence holds for nested subjective-colour hyperexecution, which may not be idempotent.

The exact theorem predicates must not be promoted to ES2022 Theorem 3.18 without a checked correspondence between **source diagram contraction** and these old-scope equation operations, as well as the noninterference/saturation and witness-identity hypotheses. In particular, [Issue #62](https://github.com/synthetic-research/transcendental-syntax/issues/62) remains responsible for output counting, and [Issue #61](https://github.com/synthetic-research/transcendental-syntax/issues/61) for old/new actualisation scopes.

**Import discipline:** pure source modules only; no import from the provisional `FiniteModel`. The singleton-MGU property remains an explicit premise in this module, since the verified unconditional binary-solver implementation is isolated behind `BinaryUnifierCorrespondence.lean`.

## Sources

- Eng & Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System* (2022)](https://arxiv.org/abs/2207.08465): Definition 2.21 (underlying problem), Definition 2.22 (fusion), Lemma 3.17 and Theorem 3.18 (partial execution/confluence).
- Eng, [revised thesis (2026)](https://hal.science/tel-04179276v2): Chapter 9 objective-execution conditions and source variants.
- [Source-audit ledger #30](https://github.com/synthetic-research/transcendental-syntax/issues/30) and [canonical research tracker #58](https://github.com/synthetic-research/transcendental-syntax/issues/58).
