# Constructive two-occurrence, one-link experiment (#170 B)

**Status:** experimental restricted interaction; not a formalization or
replacement of the full Eng–Seiller source execution. See
[`Experiments/ConstructiveOneLink.lean`](../Experiments/ConstructiveOneLink.lean).

## Why this fragment

The axiom census from [#172](https://github.com/synthetic-research/transcendental-syntax/pull/172)
exhibits an instructive contrast:

| Declaration | Reported transitive axioms |
| --- | --- |
| `SourceStellar.OutputEquivalent.variant` | none |
| `SourceStellar.Term.subst_var` | `Quot.sound` |
| `SourceStellar.SourceDiagram.closed` | `propext, Quot.sound` |
| `SourceStellar.rayInjectiveExecution` | all three permitted axioms |

These are **measured dependency sets**, not proof-graph paths or statements
that any axiom is inherently necessary for the same mathematical claim.
The source-level `Term.subst_var` proof uses `funext` on argument functions;
the quotient-level closedness predicate transports `↔` through
`propext` and quotient equality; and the execution construction
chooses presentations through `Classical.choice`.

Instead of immediately replacing the quotient semantics, this experiment
asks whether a nontrivial **witness-indexed** interaction/observation
law can be checked with **no transitive axiom dependencies**.

## Exact fragment and semantics

- Two **distinct source occurrence indices**; one chosen nullary
  signed-colour port in each occurrence; both ports share their source
  colour and have opposite polarities.
- The selected port can be expressed as an actual source `Term`, using
  the checked zero arity, with no variable occurrence in the selected ray.
- Each occurrence retains an ordered list of other source `Term` rays.
  They have no colours from the selected set. Their possible variables
  are *not* solved here. Thus this is an open objective-residual fragment,
  not a general ground-term normalizer.
- `Linkable a b` is a **specified experimental sufficient condition**,
  not an iff with ES2022's general `Dual`; source duality additionally
  specifies freshness, substitution and a joint equation.
- `Executes a b r` carries the actual link certificate and a literal
  two-occurrence output. Source identities are not silently erased.
- `Output.Equivalent` has either identity or **explicit swapped-slot
  witnesses**, rather than a quotient by edge orientation.
- `Output.Observes` tests a labelled residual occurrence, including
  both its source identity and ray list.

## Tested claims

The Lean module proves:
1. A link certificate reverses (distinct occurrences, same colour,
   opposite signed polarities).
2. The original and reversed link have explicitly equivalent outputs;
   their labelled observations agree **for every residual occurrence**.
3. Output occurrences remain distinct, even when they have identical
   residual ray values.
4. A concrete nullary two-occurrence fixture with identical empty
   residual lists and distinct output identities.

The explicit strict checker
[`CheckConstructiveOneLink.lean`](../.github/scripts/CheckConstructiveOneLink.lean)
uses Lean's `collectAxioms` to **fail CI unless six named, substantive
theorems each have empty transitive axiom sets**. The repository-wide
axiom audit remains unchanged.

Reproduce:

```sh
lake build
lake env lean --run .github/scripts/CheckConstructiveOneLink.lean
```

## Important limitations

- The two slots belong to one **candidate two-occurrence interaction**.
  They do *not* represent two different saturated producing diagrams in
  the full source execution. In particular, this experiment does **not**
  discharge #62's equal-valued, different-execution-witness multiplicity
  problem, and cannot be used to infer how many stars the source's
  execution family produces.
- This fragment does not verify full source `Dual` equivalence, edge
  saturation, principal unifiers, actualisation, rewriting order,
  contraction, arbitrary diagram isomorphism, or contextual adequacy.
- Preserving the result of **reversing one fixed link** is much weaker
  than preserving all admissible external contexts. The negative
  simultaneous-sharing test of [#64](https://github.com/synthetic-research/transcendental-syntax/issues/64)
  is not resolved.
- No demonstrated correspondence with the current quotient-level
  `rayInjectiveExecution` is claimed. Such a theorem is the next
  source-qualified adequacy test and belongs under #58/#170 C.
- The zero-axiom condition is relative to Lean's intrinsic type theory,
  including its rules for inductive and dependent types, not proof of
  a foundation without assumptions.

## Next falsifiable gate

Construct a concrete **source diagram and its actualised result** in the
same restricted fragment, and prove that this witness-carrying result
corresponds to an entry of the existing quotient-indexed execution.
In doing so, test whether distinct producing **diagram classes** with
equal residual values stay distinct (not merely whether two contributing
star occurrences stay distinct). If this requires additional assumptions,
record the exact hypothesis and transitive axiom dependencies rather than
silently rewriting the semantics.
