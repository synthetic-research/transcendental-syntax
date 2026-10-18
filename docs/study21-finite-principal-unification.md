# Study 21 — Finite principal unification

## The verified theorem chain

Study 20 established correspondence of source and generated finite
occurrence diagrams. The first Study 21 milestone established transport of
each solution family and each indexed free-ray observation.

In `FiniteUnification.lean`, an equation is a pair of first-order
terms. `Solves E ρ` says that one substitution solves every equation in the
finite list; `Principal E μ` additionally requires all other solutions
to factor through `μ` by a single post-substitution.

`Derivation.principal` proves that every successful certificate built
from reflexivity, orientation, pair decomposition, and occurs-checked
variable elimination yields a principal solution. In particular,
`principal_eliminate` proves factorization when a variable assignment is
composed with a principal solution for the transformed remaining equations.

In `ScopedUnification.lean`, local variables are encoded by both
occurrence index and local number. `encode_injective` proves freshness,
and `jointlyCorrect_iff_finite_solvable` proves that well-formed stellar
links are jointly correct exactly when their compiled finite equation
system is satisfiable.

`finite_diagram_principal_of_derivation` constructs a most-general
occurrence-scoped link solution from a successful finite derivation.
`PrincipalResidual.finite_diagram_principal_residual_profile` proves
that a **single global factor substitution** acts uniformly on all
surviving indexed free rays of any other link solution.

`ScopedUnificationExamples.lean` checks that two occurrences with
different local meanings for variable zero remain independent, and
provides a concrete finite elimination derivation.

## Assumptions and limits

The theorem applies to the free first-order address algebra and requires
well-formed ray endpoints, matching colours, opposite polarities, and a
**successful certified derivation**. It does not yet establish the
existence, termination, or failure completeness of an executable MGU
search algorithm. Nor does it canonically order or alpha-quotient residual
lists, count indexed execution witnesses, or prove full stellar
execution and exponential-cut adequacy.

The next task is a proof-producing executable finite unifier, followed by
termination and success/failure completeness. Preserve the distinction
between relational residual observations and canonical actualisation.
