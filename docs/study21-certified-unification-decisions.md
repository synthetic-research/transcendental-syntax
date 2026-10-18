# Study 21 — Certified finite unification decisions

## Research objective

Study 20 proved restricted finite generative completeness and joint-correctness
transport. Earlier Study 21 results transport individual solutions and their
indexed free rays, prove principality of successful finite unification
derivations, and show that one common global factor instantiates the
principal residual profile.

The next question was whether *execution* can distinguish a genuinely
inconsistent link-equation system from a computation that has simply run
out of resources. The original executable `solveFuel` returned `none`
for both situations, so interpreting `none` as proof failure would have
been unsound.

## Verified development

### Independent obstruction proofs

`UnificationObstructions.lean` establishes:

- `occurs_iff_not_absent`: recursive variable occurrence is exactly
  failure of the structural absence predicate.
- `occurs_no_fixed_point`: a finite term containing an occurrence of
  `x` below a constructor cannot equal its own substituted image at `x`.
  Its proof uses a strictly increasing finite-term weight.
- `unsat_occurs`: a non-reflexive equation `x = t` with `x` occurring
  in `t` has no solution in the free finite-term algebra.
- `unsat_atom_clash`, `unsat_atom_pair`, `unsat_pair_atom`: incompatible
  constructors have no common instance.
- `unsat_reflexive`, `unsat_flip`, `unsat_pair`, and
  `unsat_eliminate`: the refutation of a reduced equation list
  refutes the corresponding unreduced input.

### Executable, evidence-bearing search

`UnificationDecision.lean` defines the dependent result type
`Outcome eqs` with three distinct constructors:

1. `solved μ certificate`: the executable search has constructed a
   `FiniteUnification.Derivation eqs μ`; by
   `Derivation.principal`, `μ` satisfies all equations and every
   other satisfying substitution factors through it.
2. `impossible refutation`: the result contains a proof of
   `∀ ρ, ¬ Solves eqs ρ`.
3. `exhausted`: insufficient fuel, with no assertion about
   mathematical solvability.

`decideFuel` is an executable fuel-bounded traversal of the usual
leftmost reduction rules. It checks syntactic equality, finite
occurrence, variable orientation, and constructor decomposition. It
propagates either positive certificates or refutations through every
reduction. `check fuel eqs` provides a simpler three-way status for
executable regression fixtures.

Theorems `outcome_certificate`, `no_false_positive`, and
`no_false_refutation` ensure that neither decided outcome can assert
the wrong semantic result.

### Correspondence with stellar semantics

`StellarUnificationDecision.lean` composes the decision with the
occurrence-scoped equation compiler, subject to `WellFormedLinks`.
Its theorem `decide_stellar_sound` establishes:

- a successful compiled-equation derivation gives a principal
  occurrence-scoped stellar solution and a *single common substitution*
  factoring all other indexed free-ray observations;
- a refutation establishes `¬ JointlyCorrect` for the diagram;
- an exhausted run says nothing about `JointlyCorrect`.

### Regression fixtures

`UnificationDecisionExamples.lean` separately exercises an empty
system, insufficient fuel, simple successful variable elimination,
constructor clashes, recursive occurs checks, pair decomposition,
and two inconsistent equations on the same variable.

`StellarDecisionExamples.lean` models one occurrence with two
different ray ports sharing its *one* local address variable.
Linking those rays to distinct atoms is structurally well-formed
but jointly impossible. This contrasts with the preceding
`ScopedUnificationExamples` fixture, where identically numbered
variables in *different* occurrences are independent.

## Exact boundary

This is **sound three-way decision evidence at a supplied fuel bound**,
not yet a total decision procedure. In particular:

- no theorem yet establishes a uniform computable fuel bound sufficient
  for decisive results on every finite input;
- no proof yet establishes termination/completeness of an unrestricted
  first-order unification strategy independently of fuel;
- `outOfFuel` is not a refutation, even if a larger run would prove
  inconsistency;
- structural well-formedness and graph-generation certificates remain
  separate from global semantic correctness;
- canonical MGU-based stellar actualisation still needs an explicit
  residual equivalence relation, handling of variable renaming and
  output ordering, and connection to indexed execution witnesses.

## Next proof obligation

Prove a well-founded progress measure for the finite rewrite system:
the number of distinct active variables strictly decreases on safe
elimination, term constructors decrease on decomposition, and a
secondary orientation measure handles variable-side swapping.
Use that measure to derive a sufficient fuel bound and demonstrate
that `outOfFuel` is avoidable for all finite inputs. Only then claim
a total sound-and-complete MGU decision procedure for this term algebra.

## Subsequent proved milestone

The later [Study 21 termination analysis](study21-unification-termination.md)
has completed the well-founded progress and eventual-decision proof.
It additionally proves a **stable finite threshold**: for sufficiently
large fuel budgets, the same success/refutation status is always
returned. Thus the preceding discussion of termination as an open
obligation is historical, not the current status.

An explicit computable numerical fuel bound, a verified fuel-free
executable entry point, and full stellar actualisation remain open.
