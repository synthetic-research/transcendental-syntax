# Study 21 — Finite principal unification

The retained `Term`, `PrincipalUnifier` and `FiniteUnification` modules
formalise binary free terms and finite first-order equation systems.
`FiniteUnification.Solves E ρ` uses one substitution for all equations;
`FiniteUnification.Principal E μ` requires every solution to factor through
`μ` via a **single global substitution**.

`FiniteUnification.Derivation.principal` proves principality of successful
certificates built from reflexive deletion, orientation, decomposition and
occurs-checked variable elimination. `principal_eliminate` handles
factorisation under pivot elimination.

The retained solver and the independently built `BinaryUnifierCorrespondence`
bridge establish MGU existence for solvable source-scoped single equations,
for any signature. This does not establish unrestricted stellar execution.

The removed `ScopedUnification`, `PrincipalResidual` and example modules
are historical: [commit `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel).
