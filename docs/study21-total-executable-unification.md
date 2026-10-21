# Study 21 — Fuel-free executable first-order unification

`TotalExecutableUnifier.solve` is a certified, fuel-free executable
unifier for finite lists of equations over a binary free first-order term
algebra (variables, atoms and pairs). It requires decidable equality on
atom symbols and returns `TotalUnification.Result`: either a principal
unification derivation certificate or a proof of impossibility.

`RecursiveUnification.decideBounded` terminates by a well-founded rank
on active variables, term weight and orientation. The public solver uses
`TotalExecutableUnifier.systemBound` and `systemBound_sound` to supply
a verified finite variable bound.

The independently built and audited `BinaryUnifierCorrespondence` bridge
uses this solver to establish principal unifier existence for every solvable
source-scoped single equation, for any signature. This is not a theorem
about unrestricted stellar execution or fusion.

The removed `TotalExecutableResults`, `TotalStellarUnification` and
`TotalExecutableExamples` are historical: [commit `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel).
