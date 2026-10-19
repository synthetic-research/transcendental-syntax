# Contextual adequacy requires joint sharing constraints

19 October 2026 · [Issue #64](https://github.com/synthetic-research/transcendental-syntax/issues/64) · [Issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) B1.2/D · [PR #70](https://github.com/synthetic-research/transcendental-syntax/pull/70).

## Research question

Can the visible boundary of an open mathematical object serve as its complete interface for future interactions? A strong test goes beyond comparing displayed port terms: suppose an interface also records, for each port independently, the **complete set of possible values** that port can assume under some internally valid substitution. Is this enough to determine compatibility with an external context that uses **two ports at once**?

This work gives a negative answer in the repository's independently formalized source-scoped first-order equation language, using the *same* satisfaction predicate as the underlying problem of ES2022 Definition 2.21. It is a **symbolic interaction experiment**, not a reconstruction of the execution-based orthogonality of ES2022 Definition 5.1. The latter would require a separate proof relating this symbolic context to a valid stellar constellation and its execution witnesses.

## The experiment

Let two boundary ports carry distinct scoped variables `X=((),0)` and `Y=((),1)`.

Define two open equation systems with **identical exposed port terms**:

| Open system | Hidden internal equation | Separate value set of X | Separate value set of Y |
|---|---|---|---|
| Independent | `X=X` | Every source scoped term | Every source scoped term |
| Shared | `X=Y` | Every source scoped term | Every source scoped term |

The marginal-value statement is **fully quantified** over *all* source terms, including open terms. To realize an individual query `t` at either port, substitute both `X` and `Y` with `t`; both systems have a valid substitution. As a result, an interface that observes the two visible rays, plus **every independently reachable value of each ray**, identifies these two systems.

A *joint context* simultaneously demands `X=a` and `Y=b`, with distinct **ground** source terms `a ≠ b`. One common substitution must solve the hidden equation and both requirements.

The independent system passes: choose `X↦a` and `Y↦b`. The shared system fails: `X=Y`, `X=a`, and `Y=b` imply `a=b`, which contradicts distinctness. For the concrete fixture, use the nullary plain symbols `a = plain(0)`, `b = plain(1)`, under the signature whose every symbol has arity zero.

**Key distinction:** equality of *per-port marginal projections* of the solution relation does **not** imply equality of its *joint relation*. This counterexample is stronger than merely omitting a visible constraint, because it shows that even exhaustive independent probing cannot recover the correlation.

## Formal artifacts

Source module: `TranscendentalSyntax/ContextualSharingCounterexample.lean`. No imports from `FiniteModel`.

- `ContextualSharing.OpenPair`, `independent`, `shared`: two source equation problems with ordered exposed terms and hidden constraints.
- `boundaryOnly`, `same_boundary`: exact equality of the two displayed port families.
- `PortValue`, `independent_all_marginals`, `shared_all_marginals`, `identical_marginal_observations`: every source term is individually reachable on either side.
- `JointTest`: joint solvability of the internal equation and both boundary tests under **one substitution**.
- `independent_accepts_ground_pair`, `shared_rejects_distinct_ground_pair`: positive and negative contextual examples for arbitrary source signature with two distinct ground terms.
- `unary_interface_not_contextually_adequate`: general distinguishing theorem, proving the full marginal-equivalence property and failure of a specified context.
- `twoConstants`, `a`, `b`, `two_constants_distinguish`: explicit nullary signature and concrete counterexample.
- `JointBehaviour`, `jointBehaviour_contextual_sound`: a relational *specification* sufficient for tests of exactly this kind; it does **not** establish a finite effective interface.

## What this does and does not establish

**Mathematically established at the source-equation level:** any interface that discards the joint sharing constraint `X=Y` while preserving exact exposed terms and marginal solution sets fails to preserve all admissible **joint equation-solvability** contexts. It is not enough to attach possible-value sets to individual visible mathematical objects; coherence of values under a *single consistent substitution* is observable.

**Not established:**

1. A valid connected or saturated Eng–Seiller source diagram realizing each open equation system as a constellation, with a proof that the specified context is admissible under the source's resource-sharing/noninterference conditions.
2. Whether the distinguishing result persists for each of `⊥fin`, `⊥1`, and `⊥R` after real stellar execution, diagram identification, possible output multiplicity and the exact choice of saturation.
3. A minimal computable sufficient interface. `JointBehaviour` is the full relational observation itself, not an implementable compressed representation or a purported categorical universal construction.
4. Any general foundation for dependent mathematical judgments or user-intended mathematical meaning.

This should therefore be recorded as **a Lean-checked negative model experiment**, not as closure of Gate B1.2. Its next source-calibration task is to construct actual objective stellar diagrams exposing the two ports and compare their compatible external diagrams and execution observations using the witness identity determined by B1.0.

## Relevance to Synthetic

A mathematical representation can expose two individually valid operations or values while still omit a resource-sharing constraint that governs what can happen when those operations are performed *together*. The necessary distinction is between a **set of individual affordances** and a **coherent family of simultaneous actions/judgments**. This is a falsifiable design constraint—not evidence that the particular `OpenPair` interface is a foundation for Synthetic.

## References and source discipline

- Boris Eng & Thomas Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System*](https://arxiv.org/pdf/2207.08465), Definitions 2.21 and 5.1, Theorems 5.20–5.21. In particular, Definition 5.1's pole is execution-based, not merely first-order satisfiability; this work does **not** conflate the two.
- [Source fidelity / errata #30](https://github.com/synthetic-research/transcendental-syntax/issues/30): repairs and restrictions for objective ray injectivity, multiplicity and shared incidence.
- [Issue #62](https://github.com/synthetic-research/transcendental-syntax/issues/62): separately investigates how stellar execution **counts witnesses**, a prerequisite for interpreting cardinality-based observations.
