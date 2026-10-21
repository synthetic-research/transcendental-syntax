# Study 21 — Eventual termination of finite unification

`UnificationFuel.exists_decisive` shows that the retained fuelled first-order
binary-term solver eventually gives a decisive answer;
`UnificationFuel.principal_or_unsatisfiable` establishes the principal-or-
unsatisfiable classification.

The proof uses a well-founded lexicographic rank: active-variable count,
term weight and an orientation bit. The supporting modules include
`UnificationProgress`, `UnificationWeight`, `UnificationTermination`,
`UnificationInduction` and `UnificationFuelLifting`.

`UnificationFuelThreshold.exists_sufficient_threshold` proves a finite
threshold beyond which computations are decisive, while
`UnificationStableStatus` proves status stability. This does not give a
closed-form numeric bound. The later `RecursiveUnification` and
`TotalExecutableUnifier` construct a certified fuel-free solver.

The removed `StellarFiniteDecision` and associated operational material
are preserved at [commit `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel).
Source-level MGU adequacy requires the separate binary/source bridge;
these results do not imply full stellar execution.
