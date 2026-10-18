# Study 21 — Alpha-equivalence of principal finite residuals

## Research question

Study 21 previously proved that any two most-general unifiers (MGUs)
of the same finite first-order stellar link system produce mutually
instantiable **ordered, indexed residual lists**. The resulting quotient
was deliberately called a *mutual-instance* quotient: mutual
factorisation alone had not been shown to imply alpha-equivalence.

The question is whether the two factor substitutions can introduce
atoms or compound terms into variables present in a principal residual,
or whether they must, on the relevant finite variable support, be
inverse variable renamings.

## Main mathematical result

In the free first-order term algebra of variables, atoms and binary
pairs, the latter is true.

**Rigidity under substitution cycles.** The theorem
`VariableRenaming.variable_image_of_fixed_term` proves:

If `Term.subst ψ (Term.subst θ t) = t` and variable `x` occurs
in `t`, then there exists a variable `y` such that

```
θ x = Term.var y
ψ y = Term.var x
```

The proof is by induction on the free term structure. The result
uses the fact that substitution preserves atoms and constructors;
a constructor introduced at a variable cannot be removed by another
substitution.

**Indexed residuals.** Theorem
`AlphaResidual.variable_image_of_fixed_list` lifts this rigidity to
all variables occurring in the addresses of the *entire ordered list*
of surviving port-indexed rays.

`AlphaResidual.mutual_implies_alpha` then proves that the previously
verified mutual-instantiation factors are variable-only and mutually
inverse on the variables occurring in each residual. Conversely
`alpha_implies_mutual` immediately recovers mutual instantiation.

**Explicit renaming maps.** `SupportAlpha.variablePart` extracts
ordinary natural-number variable maps from the substitution factors.
The theorem `SupportAlpha.support_alpha_iff_mutual` shows that the
two finite indexed residual lists are mutually instantiable exactly
when there exist maps `f` and `g` with

```
R₂ = instantiateList (fun x => Term.var (f x)) R₁
R₁ = instantiateList (fun y => Term.var (g y)) R₂
g (f x) = x       for every variable x occurring in R₁
f (g y) = y       for every variable y occurring in R₂
```

The maps are not assumed to be permutations of **all** natural-number
indices, since unused variables do not appear in any observation.

`SupportBijection.alpha_support_bijection` additionally proves that
the maps take the corresponding observed variable support into the
opposite support. Combined with the inverse equations, this makes
them genuine inverse bijections **between those supports**.

## Canonical alpha-classes and operational interface

`AlphaClass.alphaSetoid` constructs the corresponding equivalence
relation, and `AlphaClass.alpha_class_eq_iff` identifies quotient
equality precisely with this support-renaming relation.

`AlphaClass.mutual_class_eq_iff_alpha` identifies the old
mutual-instance quotient's equality criterion with alpha-renaming.
The older quotient was therefore sufficient for the restricted free
term model, although its intended interpretation had previously
been left unproved.

`AlphaClass.principal_alpha_class_invariant` proves that every
principal unifier produces the same alpha-class for the actual
ordered, indexed stellar residual list.

`AlphaClass.actualiseAlpha` runs the verified fuel-free unifier
and returns that alpha-class or `none` for inconsistent equations.
Under well-formed finite links,
`AlphaClass.actualiseAlpha_some_iff_jointlyCorrect` establishes
that the result exists exactly when the original diagram is
jointly correct.

The unifier still has no caller-supplied fuel parameter. Its
termination proof and negative certificates are inherited
from the earlier verified finite unification modules.

## Formalisation boundaries

1. **Relative variable support.** Bijection is established for the
   variables *observed in the two residual lists*. No global
   permutation of all unused natural-number indices is constructed.
2. **Concrete normal forms.** The result is a canonical **quotient
   class**, not an algorithm that chooses a syntactically unique
   normal-form address list.
3. **Multiplicity of execution witnesses.** The ordered residual
   list preserves ray-port observations inside one selected
   diagram. No theorem yet connects these counts to distinct
   stellar execution witnesses or saturation paths.
4. **Scope of first-order semantics.** The algebra has no equations
   between its constructors, no associative/commutative quotient,
   and no full typed or exponential-cut structure. This result does
   not prove unrestricted Eng–Seiller stellar-resolution adequacy.

## Next independent obligation

Define the relevant **indexed execution witnesses** explicitly.
Study how many distinct structural interactions can produce the same
alpha-equivalent residual, and prove correspondence (including
multiplicity, as appropriate) between operational witness enumeration
and abstract stellar semantics. This must not be inferred merely
from residual-list length or quotient-class equality.
