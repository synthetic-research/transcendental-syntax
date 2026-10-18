# Study 21 — Eventual termination of finite unification

## The central theorem

The verified Lean theorem `UnificationFuel.exists_decisive` proves
that every finite first-order equation system admits **some finite
fuel level** at which the executable `UnificationDecision.decideFuel`
solver returns a decisive answer instead of `outOfFuel`.

`UnificationFuel.principal_or_unsatisfiable` consequently establishes:
for every finite system of equations over the free first-order algebra,
either a principal unifier exists or the system is unsatisfiable.

For well-formed finite stellar diagrams,
`StellarFiniteDecision.principal_residual_or_incorrect` connects this
classification to occurrence-scoped substitutions and all indexed
free-ray observations.

## Termination proof

Total term size is not monotone under variable elimination: substitution
can duplicate a large address term throughout the residual equation
list. The formalisation instead uses a well-founded lexicographic
rank with three natural-number components.

1. **Active variables**: the number of distinct live variable indices
   below a bound. `UnificationProgress.elimination_reduces_variables`
   proves strict decrease whenever a pivot variable is eliminated by
   a substitution that passes the occurs check.
2. **Total term weight**: `UnificationWeight` shows that deleting a
   reflexive equation or decomposing a pair equation decreases weight
   when the variable count does not decrease.
3. **Head orientation**: a one-bit marker decreases when a non-variable
   left-hand side is swapped with a variable right-hand side.

`UnificationWeight.exists_within` proves that every finite equation
system has a finite upper bound on its variable identifiers. All
reductions maintain this bound.

`UnificationTermination.state_wellFounded` verifies well-foundedness,
and its reduction lemmas verify each step decreases the rank.
`UnificationInduction.bounded_state_induction` provides induction
while preserving the variable-bound invariant.

`UnificationFuelLifting` connects recursive steps to actual executable
runs: a decisive reduction at fuel k implies a decisive original
input at fuel k+1. `UnificationFuel.exists_decisive_within` uses the
well-founded rank to construct an existential fuel witness, and
`UnificationFuel.exists_decisive` discharges the finite-bound
assumption.

## Stable sufficient-fuel threshold

The theorem `UnificationFuelThreshold.exists_sufficient_threshold`
strengthens the preceding existence result: there is a finite
threshold after which every larger fuel budget is decisive.

`UnificationFuelThreshold.decisive_next` proves that increasing fuel
cannot turn a decision into exhaustion.
`UnificationStableStatus.check_stable` proves that the exact
success/refutation status is unchanged at all greater fuel levels.
`UnificationStableStatus.exists_stable_status` combines these into
a permanent finite threshold.

## Exact limits

This establishes a **stable finite threshold**, not an explicit
closed-form computable numeric formula. The API remains
fuel-parameterised, without a verified fuel-free executable solver.

The results concern finite terms of the repository's free first-order
algebra. They do not yet establish canonical MGU actualisation,
indexed stellar execution multiplicities, unrestricted stellar
calculus adequacy, or typed/exponential-cut semantics.

The next step is deriving a computable numerical resource bound or
a fuel-free executable implementation, followed by canonical
stellar actualisation and indexed execution-witness correspondence.
