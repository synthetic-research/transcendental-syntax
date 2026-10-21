# Old/new occurrence scope in ES2022 Φ+φ actualisation

19 October 2026 · Issue #61 / Issue #58 A2 · PR #66.

## Research question

For a correct, locally ray-injective, objective-prefix diagram `δ`, select a link `e₀` and its principal old-scope edge unifier `u`. Let `Δ` be the genuine ES2022 Definition 2.22 nondeleting `Φ+φ` residual diagram. The already proved `contractEdgeFreePortBijection` gives a bijection between original free occurrence ports and actual free ports of `Δ`, including loops, parallel surviving links and repeated templates.

Does that indexed bijection determine *coloured ray values*, and how does a principal solution of the **new** diagram evaluate them?

In contrast with an occurrence-carrier fiction, `Δ` has a different finite vertex type. The fused ray value is an old-scope term substituted by `u`, reified into the source `Nat` variable supply by `ScopeCode.forFin`, then **re-scoped at the new fused diagram vertex**.

There is no equality in the same type between the old and new scoped ray without further operations.

## Precise algebraic result

The new **heterogeneous** function

`ScopedTerm.substAcross : (V → Nat → ScopedTerm σ W) → ScopedTerm σ V → ScopedTerm σ W`

is not an ordinary `ScopedTerm.subst`: the old and new scope types need not match. In particular, it is a legitimate operation even when fusion reduces the number of diagram vertices. The code proves:

`substAcross η (subst u t) = substAcross (fun v x => substAcross η (u v x)) t`.

For any code `c`, new occurrence `w`, and new-scope substitution `ρ`, the **re-scope equation** is

```text
subst ρ (fromTerm w (toSource c t))
    = substAcross (fun v x => ρ w (c.encode v x)) t
```

and holds for every fully coloured source constructor, including nested signed colours.

## Genuine free-port value results

Let `p` be an originally free occurrence and `q = contractEdgeFreePortBijection.forward p` its **specific real** residual free occurrence (not an existential auxiliary ray).

**Selected endpoint.** When `p` belongs to either selected edge endpoint, the new raw ray satisfies, as an equality in `ScopedTerm σ (Fin Δ.vertexCount)`,

```text
Δ.freeRayTerm q =
    fromTerm q.vertex (toSource oldCode (subst u.substitution (δ.freeRayTerm p)))
```

(`paper2022FusedForward_freeRayTerm`). The proof uses the genuine decoder's injectivity, the selected fused source ray's exact value and uniqueness of source lookup by actual port position.

Applying any explicit principal full-problem residual solution `r` yields (`paper2022FusedForward_actualisation`)

```text
r.actualisation q =
    substAcross (fun v x => r.substitution q.vertex (oldCode.encode v x))
      (subst u.substitution (δ.freeRayTerm p))
```

where the first term has *new* graph scope; the expression on the right explicitly transports each encoded old scoped variable into that new scope. This is an honest new-scope value theorem; it does not identify `r` with the principal remainder solution `rOld` from an old-scope equation-family reduction.

**Untouched vertex.** When `p` belongs to neither selected endpoint, the new raw term is the exact original coloured source ray, re-scoped at `q.vertex`, without applying `u` to the unmodified source template (`paper2022UntouchedForward_freeRayTerm`). The full coverage statement `paper2022AllForward_freeRayTerm` exhausts all free ports without conflating duplicated values.

**Negative scope example.** In old scope `Fin 2`, variable `(1,0)` has Nat code 1. Copying the raw ray into new scope `Fin 1` at vertex 0 makes it variable `(0,1)`, not `(0,0)`. `ScopedTerm.rescoped_source_variable_not_local_identity` proves this inequality. So treating contraction as identity variable transport is incorrect even in a single-variable example.

## What has NOT been proved

These calculations establish the **specific raw and new-actualised values** for real residual free ports. They do **not** yet establish ES2022 Lemma 2.24 or Theorem 2.25. To compare with old global actualisation `δ`, one must relate the principal *old-scope equation-family remainder* to the principal *new-scope residual-diagram equation family*. In particular:

- the old scoped variables encoded in the fused source ray must be connected to the new fused occurrence scope, including possible sharing of old codes with new untouched scopes;
- the chosen new principal solution need only match the transported old solution up to a justified **common factoring / alpha equivalence**, not necessarily literal equality;
- the same transported substitution must work **uniformly across all free ports**, not be selected independently per port;
- repeated source templates, loops, parallel edges, and the actual old/new ray witness-equivalence must remain valid for the final output quotient.

Do not promote per-port source-ray agreement to global principal-actualisation equivalence without this coherence proof. The successful selected-scope and untouched-scope formulas should be the two inputs to that theorem.

This development does not resolve shared-ray 2022 permissive diagrams, subjective coloured execution or output witness multiplicities. The scope is the selected repaired objective fragment from Issue #58's Gate A.

## Primary sources and independent audit

- Eng & Seiller (2022), [Defs. 2.21–2.23 and Thm 2.25](https://arxiv.org/pdf/2207.08465), source of the nondeleting `Φ+φ` update and paper actualisation.
- Eng & Seiller (2020), [source occurrence/local incidence](https://arxiv.org/pdf/2007.16077).
- Eng (revised 2026 thesis), [§§49.21–49.42](https://hal.science/tel-04179276v2), compared but not used to justify the 2022 update.
- [Issue #30](https://github.com/synthetic-research/transcendental-syntax/issues/30) documents repairs to source ray injectivity, variable scoping, and template indexing.
- [Issue #61](https://github.com/synthetic-research/transcendental-syntax/issues/61) owns the full value transport target; [Issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) provides the canonical gate policy.

Evidence labels: **Lean theorem** only when the final-head CI has passed; **mathematical counterexample** for the scope-code inequality; **open obligation** for global principal-solution correspondence.
