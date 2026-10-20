# Study 21 — Certified finite unification decisions

The retained `UnificationObstructions` modules establish occurs-check
and incompatible-constructor refutations, transported backwards across
the usual unification reductions.

`UnificationDecision.Outcome` has three distinct constructors:

1. `solved μ certificate` — a successful derivation whose principal
   solution is justified by `FiniteUnification.Derivation.principal`.
2. `impossible refutation` — a proof of absence of any unifier.
3. `exhausted` — insufficient fuel, with no semantic conclusion.

`UnificationDecision.decideFuel`, `outcome_certificate`,
`no_false_positive` and `no_false_refutation` prove that decisive
outcomes are sound. Subsequent retained modules establish eventual stable
decision (`UnificationFuel`, `UnificationTermination` and
`UnificationFuelThreshold`) and fuel-free execution
(`TotalExecutableUnifier.solve`).

The removed stellar-decision adaptations and `*Examples` modules remain
at [commit `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel).
These finite results are not unrestricted stellar correctness results.
