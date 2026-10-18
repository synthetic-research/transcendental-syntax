# Study 21 — Principal residual invariance

## Verified result

`TranscendentalSyntax/PrincipalActualisation.lean` proves that principal
unifiers of the same finite first-order stellar link-equation system induce
**mutually instantiable indexed residual observations**.

For two principal unifiers `mu` and `nu` of the compiled constraints
`constraints catalog d`, the theorem `principal_mutual_factors` establishes
global factor substitutions `theta` and `psi` satisfying:

```
forall x, nu x = Term.subst theta (mu x)
forall x, mu x = Term.subst psi (nu x)
```

Crucially, these are **common** factors, not separately chosen factors
for each residual ray.

The theorem `principal_residual_mutual_instances` transports those same
substitutions to every indexed free port: a residual ray computed from
`nu` is an instance of the corresponding ray computed from `mu`, and
conversely. The free port index is unchanged in both directions; distinct
ports are not merged even when instantiated ray values coincide.

`derivations_residual_mutual_instances` applies the result to two
independently certified successful unification derivations.

`executable_residual_mutual_instances` establishes that the
fuel-free executable unifier's successful principal output is mutually
instantiable with any other successfully certified principal solution.
Its impossible branch is refuted by the independently supplied
derivation, using the solver's negative certificate.

The module is imported by `TranscendentalSyntax.lean` and has passed
Lean 4.24.0 CI without `sorry` or additional axioms.

## Exact interpretation

The result concerns `ResidualCorrespondence.FreeRayAt`: a relation
that records a specific free occurrence/ray **port** and its instantiated
ray under the chosen solution. It is invariant under changing principal
unifiers in the **mutual-instance** sense.

This does **not** establish literal equality of terms or residual lists,
nor alpha-equivalence by a bijective renaming on the relevant free-variable
support. Mutual factorisation in the full substitution space alone is
not presented as a proof that both factors are variable permutations.

It does not yet compare the concrete ordered list returned by
`OccurrenceResidual.residualWith`, establish a residual multiset quotient,
or count indexed stellar execution witnesses. No claim of full
Eng–Seiller actualisation adequacy is made.

## Next obligations

1. Prove list-wide substitution transport for `residualWith` while
   preserving indexed port identity and repeated observations.
2. Prove that mutual principal factors induce a bijective renaming on
   the variables relevant to the residual support, or identify and
   formally quotient the strongest equivalence warranted by the model.
3. Prove invariance of the resulting canonical residual object under
   principal unifier choice, including ordering or multiset semantics.
4. Relate canonical actualised residuals to indexed execution-witness
   multiplicities and saturation.

These steps must be distinguished from the restricted finite
first-order unification and joint-correctness theorems already proved.
