# Track A2 — From exact free-ray transport to principal actualisation

**Issue:** #61 / #58 A2. **Status:** proof development; only the results with a reported passing Lean run should be called verified. The newest extensions in this branch need their own CI evidence.

## Scope of the mathematical statement

Fix a correct, ray-injective objective-prefix source diagram `δ`, a selected edge `e`, and a principal unifier `u` of its occurrence-indexed equation. Let `Δ` be the actual nondeleting Eng–Seiller 2022-style `Φ+φ` residual diagram, not an abstract contracted graph carrier.

- `p` is an original free ray occurrence.
- `q = paper2022RealFreePortIso.forward p` is the actual residual free occurrence.
- `τ = paper2022ScopeBack δ e u` maps newly scoped variables to old-scoped terms.
- `r` solves the old-scoped **remainder equation family** after the selected-edge MGU.
- `ν` is a principal solution of the **new diagram's** entire indexed equation family.

The source restrictions/repairs from #58 and #30 remain explicit: local ray injectivity (2020 / thesis rather than permissive literal 2022 simplicity), objective-prefix polarities, occurrence-local free rays, edge-indexed equations, and nondeleting `Φ+φ`. This is not the unrestricted thesis §49.38 theorem.

## The two maps are not interchangeable

At the fused vertex, the new raw star contains terms that were substituted with `u` and reified using the **old** `ScopeCode.forFin`. Thus `τ` *decodes* those embedded old variables.

At an untouched vertex, the new raw source star was not replaced. Thus `τ` applies the selected-edge `u` to the original occurrence's local variables.

For all genuine free occurrences, the first-stage equality is:

```text
τ (Δ.freeRayTerm (portIso.forward p))
  = ScopedTerm.subst u.substitution (δ.freeRayTerm p).
```

The underlying ray-value lemmas come from merged #66. PR #68 makes `τ` concrete and establishes its connection to the actual port correspondence.

## An unconditional terminal calibration

If `δ` has exactly one edge, then `Δ` has none. Identity is a principal solution of `Δ`; the selected-edge MGU `u` is a principal solution of `δ` itself. Consequently:

```text
τ (principalActualisation Δ q) = principalActualisation δ p.
```

The new `paper2022_one_edge_actualisation_scopeBack` theorem states this for arbitrary free ray occurrences, including the selected self-loop case. No global-remainder coherence assumption is needed.

## General edge count: one useful weaker theorem

A naïve desired equality would assume

```text
τ (ν.substitution w x) = r.substitution (τ(w,x))
```

for *arbitrarily chosen* principal solutions. That premise is neither implied by MGU existence nor automatically a consequence of the port bijection. Principal solutions are only canonical up to a factorization/renaming notion.

There is a more promising **common-instance** theorem. Reembed any old-scoped term into the new fused vertex using its old source Nat code, denoted `S`. Then `τ ∘ S = id` on old-scoped terms. Define a candidate new substitution:

```text
lift(r)(w,x) = S( r( τ(w,x) ) ).
```

It obeys `τ ∘ lift(r) = r ∘ τ` on all terms. However, the lift is not asserted to be **principal**.

Define the remaining edge-adequacy premise `H_edge(r)`: the old remainder solution `r`, after `τ`, satisfies **every actual new residual edge equation**, not merely the selected edge.

1. `H_edge(r)` implies `lift(r)` is a genuine new-diagram solution, because `S` preserves equality of the evaluated source terms.
2. Since `ν` is principal, there is **one new-scope substitution** `μ` such that `lift(r) = μ ∘ ν`.
3. For **all** free ray occurrences `p` (using the same `μ`):
   ```text
   τ ( μ (ν.actualisation (portIso.forward p)) )
     = (afterEquationFusion δ e u r).actualisation p.
   ```

This is an old-principal-output-as-instance theorem. It does **not** show `μ` is an α-renaming, reverse factorization, equality in a quotient, or a complete fusion–actualisation correspondence. The new `Paper2022PrincipalInstanceBridge.lean` formalizes exactly this conditional statement.

## Next decisive mathematical obligation

**Prove or refute `H_edge(r)` from the actual retained-link construction.** For every surviving edge end, transport the actual new source ray through `τ` and compare it with `u` applied to the corresponding old edge-end ray. Do this for both fused and untouched endpoints, including parallel edges that become loops.

If the link-level equality holds, `r.solves` discharges `H_edge(r)` for free, and the common-instance theorem becomes a genuine source theorem. If it fails, construct a minimal source-level obstruction and identify which of the 2022/2020 repair conditions it violates.

Even success here still leaves **principal-output equivalence**, not just one-way instantiation, as a separate gate. Track B controls execution witness and multiplicity equality and must not be silently preempted.

## Explicit evidence separation

- **Previously Lean-verified:** #66's two source-ray cases, actual forward free-port values, source encoding; and #68's earlier `paper2022ScopeBack_actualFreeRay` and conditional global-coherence theorem at successful run 39266078835.
- **New in this continuation:** terminal one-edge theorem, old-scope reembedding and lifting, common-instance specialization, all on PR #68. **Verification pending new workflow evidence.**
- **Not established:** universal residual edge adequacy `H_edge`, unqualified general principal actualisation equivalence, the full published theorem, subjective-colour execution, output multiplicity.

### Source-law warning: erasure versus substitution

The edge target is about **underlying** equations, not only coloured edge-end ray values. An equality between substituted *coloured* rays and their source representatives does not by itself give equality of their underlying equations if a substitution is allowed to introduce internally coloured constructors:

```text
underlying(subst u t)  ?=  subst u (underlying t)
```

This commutation is automatic for substitutions whose images are fixed by colour erasure; it is not a law for arbitrary coloured substitutions. Thus the next source theorem must either derive the necessary neutrality of the chosen principal unifier from its objective, colour-erased equation, or state that neutrality explicitly as a restriction. This is a prospective proof obligation, **not** a discovered counterexample to the principal-unifier fragment.
