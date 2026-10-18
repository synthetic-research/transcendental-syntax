# Study 21 — Fuel-free executable first-order unification

## Result

`TotalExecutableUnifier.solve` is a **fuel-free, executable,
proof-producing** unifier for finite lists of equations between free
first-order terms (variables, atoms and binary pairs). It requires
only decidable equality for the atom symbols. There is no inconclusive
outcome or user-supplied computation budget.

The two results have independent mathematical evidence:
`solved μ certificate` carries a derivation proving the output is
a most-general unifier; `impossible refutation` carries a proof
that no substitution solves the equations.
`TotalExecutableResults.solve_sound` establishes the guarantee.

## How termination is enforced

`RecursiveUnification.decideBounded` uses `termination_by` on
the previously proved lexicographic rank: distinct live variable
count, total term weight, and a head-orientation bit. Every recursive
reduction has a strictly decreasing rank certificate. Substitution
may increase term size, but it strictly reduces the count of active
variables.

`TotalExecutableUnifier.systemBound` computes a finite upper bound
on all variable indices. `systemBound_sound` establishes its
correctness. The public `solve` function passes the computed bound
and proof internally. The superseded noncomputable witness-search
experiment has been deleted.

## Runtime regression tests

`TotalExecutableExamples.lean` evaluates the actual solver
using `#eval` under Lean 4.24.0:

| Example | Result |
| --- | --- |
| Empty system | Solved |
| `X₀ = atom 4` | Solved |
| `atom 4 = atom 5` | Impossible |
| `X₀ = pair(X₀, atom 7)` | Impossible |
| Compatible pair equation | Solved |
| `X₀ = atom 4, X₀ = atom 5` | Impossible |

The computed first three substitution entries for the simple
successful example are `[atom 4, var 1, var 2]`.

## Stellar consequences

`TotalStellarUnification` applies the executable solver to compiled
occurrence-scoped link equations. Under `WellFormedLinks`, a
successful outcome yields a principal link solution whose indexed
free-ray observations factor uniformly through one global
substitution. An impossible outcome refutes `JointlyCorrect`.

The remaining research is canonical **stellar actualisation**:
equivalence under principal-unifier renaming, residual ordering or
multiset interpretation, indexed execution-witness multiplicity,
and extension beyond the restricted finite free-term fragment.
A closed-form computational complexity bound is still open, but
no longer blocks executable unification.
