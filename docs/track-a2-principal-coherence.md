# Track A2 — Principal actualisation across genuine 2022 contraction

**Issues:** #58 (Gate A2), #61. **Proof:** `Paper2022ActualisationScopeTransport.lean`, `Paper2022PrincipalInstanceBridge.lean`, `Paper2022RetainedEdgeScopeTransport.lean`.  
**Checked:** [Lean CI run 39269280287](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39269280287), commit `416ef5c70490840c184fb3aedd1e69caabd9187f` (root build, lint, axiom audit, import boundary and source bridge).  
**Scientific status:** An unconditional **retained-equation transport** and a **one-way common-instance theorem** are proved in the stated fragment. Full principal-output equivalence and ES2022 Theorem 2.25 are **not** proved.

## Source contract

Let `δ` be a correct (`correct2022`), ray-injective, objective-prefix source diagram, `e₀` a selected edge, and `u` a principal unifier of the selected underlying equation. Let `Δ` be the **actual** nondeleting `Φ + φ` contracted diagram from `objectivePaper2022InstanceResidualDiagramOver`, rather than an auxiliary occurrence-expanded graph.

The restrictions and repairs remain explicit: ray injectivity (ES2020 Def. 18/thesis §49.16, stronger than the literal simple-link condition of ES2022 Def. 2.16), occurrence-local free ports, edge-indexed equations, independent old diagram-variable scopes, and nondeleting ES2022 Def. 2.22 fusion. No subjective/nested-colour execution theorem is claimed.

The principal selected-edge MGU `u`, an **old-scope** principal solution `r` of the substituted remainder family, and a **new-scope** principal whole-diagram solution `ν` are independently specified. No general MGU existence assertion or solver output grammar invariant is hidden.

## The first-stage free-ray square

For each actual free ray occurrence `p`, let `q = paper2022RealFreePortIso.forward p`. Define the concrete backward scope map `τ = paper2022ScopeBack δ e₀ u`. This map acts differently at the two kinds of new vertices:

- At the **fused vertex**, source Nat-variable codes embedded in the substituted star decode to the original old occurrence and local name.
- At an **untouched vertex**, its unchanged source ray is sent through the selected MGU `u`, rather than incorrectly treating the retained template as already substituted.

For *every* real free ray (including repeated templates, self-loops, and surviving parallel edges), Lean verifies:

```text
τ (Δ.freeRayTerm q) = subst u.substitution (δ.freeRayTerm p).
```

This is `paper2022ScopeBack_actualFreeRay`. The underlying real-source ray-value and port-index correspondences were proved in merged #66 and #52.

## The terminal one-edge case

If the original graph contains one edge, its genuine residual has zero edges, and the identity substitution is a principal solution of `Δ`. The selected MGU `u` is a whole-principal solution for `δ`. Consequently, `paper2022_one_edge_actualisation_scopeBack` proves the exact principal actualisation square for all free occurrences, with no global coherence assumption.

## Arbitrary edge count: retained-edge transport is now proved

The crucial new result in `Paper2022RetainedEdgeScopeTransport.lean` covers **used link ports**, not only free ports.

First, `paper2022RetainedSide_scopeBack` proves that the *fully coloured* selected ray of each surviving edge endpoint maps through `τ` to the original corresponding edge-end ray after `u`. The proof uses the actual nondeleting source's per-vertex instance selection, the position-certified retained-ray trace, and source Nat reification.

Second, `selectedEdgePrincipal_plain` (preexisting in the source library) proves that **every selected principal unifier** of the erased underlying equation has plain images. Therefore recursive colour erasure commutes with applying `u`; no extra hypothesis of neutrality is needed. The new `paper2022RetainedSide_erasedScopeBack` and `paper2022RetainedEquation_scopeBack` lift the fully coloured endpoint result to BOTH sides of each residual *underlying equation*.

Writing `old(e)` for the corresponding surviving old edge, Lean proves:

```text
τ (Δ.underlyingEquation e).lhs
    = (δ.underlyingEquation old(e)).substitute(u).lhs

τ (Δ.underlyingEquation e).rhs
    = (δ.underlyingEquation old(e)).substitute(u).rhs.
```

Thus for ANY old remainder principal solution `r`, `r.solves` immediately discharges the former extra equation-adequacy premise `H_edge(r)`. This is the theorem `paper2022Remainder_edgeAdequacy`; it is not postulated.

## General principal actualisation: one common instance

An old-scoped term can be reembedded into the new fused vertex using the original collision-free Nat code. Write this section as `S`: `τ ∘ S = id` on old-scoped terms. From the old remainder solution `r`, construct the actual new-scoped substitution

```text
lift(r)(w,x) = S(r(τ(w,x))).
```

The checked algebra establishes `τ ∘ lift(r) = r ∘ τ`. Combined with the **now proved** retained-equation transport, `lift(r)` solves the entire underlying problem of the genuine residual diagram. We do **not** assert that the lift is principal.

For any separately supplied principal new-diagram solution `ν`, its universal property therefore factors `lift(r) = μ ∘ ν` through ONE common new-scope substitution `μ`. The new theorem `paper2022Principal_actualisation_commonInstance_source` gives, for **every free-ray occurrence p simultaneously**:

```text
τ ( μ (ν.actualisation (portIso.forward p)) )
  = (afterEquationFusion δ e₀ u r).actualisation p.
```

No extra `H_edge`, output-value-equality, or global-solution-coherence hypothesis remains. This is a **one-way uniform instance** result over the real source diagram.

### Why this does not yet prove ES2022 Theorem 2.25

The witness `μ` need not be a bijective α-renaming. A one-way substitution instance is weaker than mutual instantiation, equality in a justified quotient of output families, or invariance of execution-witness multiplicities. One cannot identify differently scoped arbitrarily chosen principal solutions by raw term equality.

The comparison is valid under explicitly supplied selected-edge and remainder/new principal solutions; unconditional existence of general principal unifiers is not claimed. The full finite contraction induction, exact source output equivalence, the independent ES2022 Example 2.9 calibration, and ES2020 Example 24/cycle negative checks are separate gate obligations.

## Next falsifiable target

**Prove reverse principal-output factorization under a specified source-respecting quotient, or construct a minimal genuine source diagram showing that the reverse comparison fails.** In particular, test whether free-source variables introduced by the nondeleting `Φ+φ` construction admit extraneous degrees of freedom invisible to the old diagram's principal output.

Keep output occurrence equivalence/multiplicity in Track B; no quotient choice should be imported into Track A without its own source specification. #58 remains the authoritative priority/exit tracker, and #30 the source-fidelity ledger.


## Reverse-scope obstruction (new, Lean-verified)

The previously proved one-way principal *output instance* must not be reversed by treating `τ` as a bijective variable renaming. The 2022 nondeleting source construction has a genuine distinction between its merged source star and its retained untouched source stars.

**General theorem.** Suppose a selected contraction leaves any old vertex `old` untouched. Fix any old local variable name `x` and any principal selected-edge substitution `u`, with no fixed-variable hypothesis. Let `S` denote the old-to-new reembedding at the fused source vertex and let

```text
newFusedTerm  := S(u(old,x))
newLocalTerm  := var(newVertex(old),x)
τ(newFusedTerm) = u(old,x) = τ(newLocalTerm).
```

The two new terms are distinct **as new-scoped syntax**: the first is a term whose variables all belong to the fused vertex (or an application of constructors), whereas the second is a variable at the untouched vertex. `paper2022OldReembed_ne_untouchedVar` proves this disjointness without assuming either term is present as a free source ray.

`paper2022ScopeBack_not_injective` therefore proves `¬ Function.Injective (ScopedTerm.changeScopes τ)`. `paper2022ScopeBack_no_global_reverse` additionally refutes the existence of any old-to-new substitution `κ` with `κ ∘ τ = id` **on every new-scoped term**.

**Concrete nonvacuous source fixture.** The already certified connected three-vertex/two-edge `RepeatedOccurrenceFreeRays.δ` uses equal source templates at two distinct leaf occurrences. The new `RepeatedOccurrenceFreeRays.selectedFirstPrincipal` is a fully **explicit** principal unifier of edge 0, with substitution

```text
u((0,0)) = var(1,0)
u((v,x)) = var(v,x)    for all other (v,x).
```

Its solution equality and its **universal factorization property** are Lean-checked. Vertex 2 remains untouched by the first contraction. `RepeatedOccurrenceFreeRays.concrete_scopeBack_not_injective` then instantiates the general noninjectivity theorem with an actual connected source fixture and an actual selected principal unifier (not merely `∃u` or an arbitrary unifier).

**Verification:** [Lean CI run 39273123682](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39273123682), code commit `dfae75a3bd87e1781f8c63cb4bb9fc75311f423f`. Root build, lint, axiom audit, import boundary and certified bridge passed.

**Logical boundary:** The equality `τ(newFusedTerm) = τ(newLocalTerm)` occurs in the **ambient new term algebra**. The constructed `newFusedTerm` need not be a ray in the actual fused source star, let alone a *free* ray. This is therefore a no-go result for **global inversion of τ**, *not* a source-level counterexample to reverse **principal free-output factorization** or to the published fusion–actualisation equality. These stronger results remain unproved and unrefuted here.

**Next Gate A2 question:** Specify the support of the *actual principal free-ray family*, including correlations among multiple outputs, and prove a restricted reverse factorization or produce a counterexample witnessed by **real free-ray occurrences**. Never quotient away repeated occurrences or the output family’s sharing structure simply to regain invertibility.
