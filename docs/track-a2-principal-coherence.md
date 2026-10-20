# Track A2 — Principal actualisation across genuine 2022 contraction

**Issues:** #58 (Gate A2), #61. **Proof:** `Paper2022ActualisationScopeTransport.lean`, `Paper2022PrincipalInstanceBridge.lean`, `Paper2022RetainedEdgeScopeTransport.lean`.  
**Checked:** [Lean CI run 39269280287](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39269280287), commit `416ef5c70490840c184fb3aedd1e69caabd9187f` (root build, lint, axiom audit, import boundary and source bridge).  
**Scientific status:** An unconditional **retained-equation transport** and a **one-way common-instance theorem** are proved in the stated fragment. Full principal-output equivalence and ES2022 Theorem 2.25 are **not** proved.

## Source contract

Let `δ` be a correct (`correct2022`), ray-injective, objective-prefix source diagram, `e₀` a selected edge, and `u` a principal unifier of the selected underlying equation. Let `Δ` be the **actual** nondeleting `Φ + φ` contracted diagram from `contractEdge`, rather than an auxiliary occurrence-expanded graph.

The restrictions and repairs remain explicit: ray injectivity (ES2020 Def. 18/thesis §49.16, stronger than the literal simple-link condition of ES2022 Def. 2.16), occurrence-local free ports, edge-indexed equations, independent old diagram-variable scopes, and nondeleting ES2022 Def. 2.22 fusion. No subjective/nested-colour execution theorem is claimed.

The principal selected-edge MGU `u`, an **old-scope** principal solution `r` of the substituted remainder family, and a **new-scope** principal whole-diagram solution `ν` are independently specified. No general MGU existence assertion or solver output grammar invariant is hidden.

## The first-stage free-ray square

For each actual free ray occurrence `p`, let `q = contractEdgeFreePortIso.forward p`. Define the concrete backward scope map `τ = paper2022ScopeBack δ e₀ u`. This map acts differently at the two kinds of new vertices:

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


## Exact fused normal forms and joint output behaviour (new, Lean-verified)

This continuation establishes a strictly stronger positive result, not merely another proof of the ambient noninjectivity obstruction.

### 1. An exact canonical projector

Write `τ = paper2022ScopeBack δ e₀ u` and `S = paper2022OldReembed δ e₀`. Their checked equation is `τ ∘ S = id`, whereas `S ∘ τ ≠ id` in general. Define `P = S ∘ τ` on the actual contracted graph's coloured, occurrence-scoped term algebra.

The new `Paper2022OutputNormalForm.lean` proves **without an extra diagram-correctness hypothesis**:

- `paper2022ScopeProject_back`: `τ(P(t)) = τ(t)`.
- `paper2022ScopeProject_idempotent`: `P(P(t)) = P(t)`.
- `paper2022ScopeProject_kernel`: `τ(a)=τ(b) ↔ P(a)=P(b)`.
- `paper2022ScopeProject_fixed_iff_reembedded`: `P(t)=t ↔ ∃old, S(old)=t`.
- `paper2022ScopeBack_injective_on_fixed`: scope-back *is* injective on these fixed points.

Thus the kernel quotient has a **canonical fully coloured representative** in the fused source vertex. It does **not** collapse free-port indices, and the ambient scope map is still not globally invertible.

### 2. Exact fully coloured principal free-output instance IN NEW SCOPE

With the original source hypotheses (objective-prefix, ray-injective, correct2022), selected-edge principal `u`, old remainder principal `r`, and a separately chosen new whole-diagram principal `ν`, `paper2022Principal_actualisation_fusedNormalForm` proves there is ONE common new substitution `μ` so that for **all actual free ports** `p`, with `q = portIso.forward p`:

```text
subst μ (ν.actualisation q)
  = S((afterEquationFusion δ e₀ u r).actualisation p).
```

Unlike the previous common-instance theorem, **no scope-back evaluation is needed on the equation itself**. The proof uses the explicit new residual edge transport and the genuine new principal solution's universal factorization, not a postulated output equality.

Code theorem passed [Lean CI 39274849237](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39274849237), at `bb37fc38b4531fd72aba56ce3de28d83a183cfe1`.

### 3. Bidirectional JOINT substitution behaviour ON canonical reembedded families

The new `Paper2022JointInstanceNormalForm.lean` proves `paper2022Reembed_subst_decode`: evaluating an arbitrarily post-substituted fused reembedding through `τ` is the same as applying a **single induced old-scope substitution** to the original coloured term.

Consequently, `paper2022Reembedded_jointInstances_iff` proves, for **arbitrary output index types** `I` and two whole families `f,g : I → oldTerm`:

```text
(∃ old θ, ∀i, θ(f(i)) = g(i))
  ↔
(∃ new μ, ∀i, μ(S(f(i))) = S(g(i))).
```

This is a *genuine two-way, joint, fully coloured substitution-closure correspondence*, preserving output sharing and repeated occurrence indices **inside S's image**, despite τ's ambient noninjectivity. It does not assume `I` finite.

Combining that theorem with the source principal fused-normal-form result, `paper2022Principal_jointBehaviour_inclusion` proves: **every joint output valuation realizable from the old completed principal output family, when reembedded with S, is jointly realizable from the unspecialised new principal output family.** Only ONE common substitution is used for the entire indexed family.

Both the bidirectional normal-form theorem and this source-wide inclusion passed [Lean CI 39275350195](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39275350195), commit `5ad994217654cc7d8eaa9839703ae2949f0e4af7`.

### 4. The exact missing arrow

None of the above proves that **every** joint observation of the un-specialised `ν.actualisation` can be represented, via `S`, by an old principal output observation. In other words, we have inclusion of **old joint behaviours** (in canonical new-scope encoding) into the new principal family, but NOT the reverse inclusion or a full bijective behaviour theorem. The formal obstruction to globally inverting `τ` is compatible with the bidirectional `S`-supported theorem.

To close Gate A2, prove reverse joint-behaviour inclusion under a *specified target scope/correspondence*, or exhibit a minimal real free-output-supported counterexample. The newly merged `SourceJointActualisationBehaviour.lean` (independent Track B/D work) provides an appropriate same-diagram simultaneous-substitution observation predicate; this A2 development preserves that distinction and does not quietly equate independent marginals.

This remains a **source-qualified** result, not unrestricted ES2022 Theorem 2.25, not execution-witness/multiplicity equivalence, and not an unconditional finite MGU existence theorem.


## Reverse direction: heterogeneous principal factorization and source reconstruction

**Verified algebra:** `Paper2022ReverseCrossScopeFactor.lean` (CI [39277844122](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39277844122), commit `b708ed6c22ac17667a24b5015e78aea464cd458d`) proves `ScopedEquation.PrincipalFamilySolution.factorAcrossFinite` and `factorAcrossFinite_term`. These extend homogeneous principality of an old equation-family solution to any *heterogeneously scoped* solution whose target variable type is `Fin n` with `n>0`.

The proof is constructive at the scope level: pick a real old diagram vertex as a root, inject every new `(vertex,name)` into that root's Nat names with `ScopeCode.forFin`, use homogeneous principality on the embedded family, and decode with `decodeFiniteCode`. This is intentionally **not** an inversion of the concrete 2022 `paper2022ScopeBack`, whose ambient noninjectivity has already been formally proved.

**Proposed source reduction (separate compilation status):** `Paper2022ReverseReconstructionCriterion.lean` currently states a sufficient reverse factorization contract. If a ONE common old-to-new substitution `β` (a) satisfies every original underlying edge equation in the new scope, and (b) sends *each* original fully coloured free-ray term to the *actual residual raw* free ray under the proven occurrence-level bijection, then every new principal output is an instance of the canonically reembedded old principal output family. There is no hypothesis equating principal substitutions or actualised outputs. Existence of such a `β` for the genuine 2022 `Φ+φ` source is **not** claimed. The criterion's GitHub CI is separately pending; do not treat it as formally verified until a successful run.

**Important refinement in the source reconstruction target:** Condition (b) as currently written is a *strong sufficient condition*, potentially stronger than needed. For surviving edges, original linked-end terms may become equal only **after applying the chosen new global solution**. The more natural eventual source theorem must construct `β_ν` from the new solution `ν`, solve all old equations with that single `β_ν`, and satisfy
```text
β_ν (δ.freeRayTerm p) = ν.actualisation (portIso.forward p)
```
for *every* genuine free occurrence. This is a condition on one source-variable interpretation and true rays, not an assumption that any two principal solutions agree. It should be split into selected-edge satisfaction (from `u.solves`), retained-edge satisfaction (from actual link-end provenance plus `ν.solves`), and fused/untouched free rays (using the already-proved free-ray value theorems). Merely having the old-to-new occurrence port bijection is insufficient.

**Source-local candidate:** at old vertices on the selected edge, map `(v,x)` to the new global value of the fused-vertex coding of `u(v,x)`; at an untouched vertex `v`, map `(v,x)` to the new global value of local name `x` in the retained new vertex. This preserves variables shared across different rays at the *same occurrence* while keeping repeated old source templates independent. A formal definition, the correctness proof for every surviving equation, and a free-occurrence transport lemma remain necessary. No reverse principal-output equality or counterexample has been inferred from this proposal.

This is now the **single decisive unfinished Gate A2 source obligation**, rather than a deficiency in universal principal factorization across variable supplies.


## Forward-scope reconstruction: selected edge, free ports, and retained-edge gate

The latest continuation implements a mathematically explicit 2022 **forward source interpretation**, separate from the noninjective backward scope map.

### Concrete candidate and selected edge

`Paper2022ForwardScopeReconstruction.lean` defines `paper2022ForwardScope`, a single map of EVERY original occurrence variable into the actual contracted variable supply:

```text
forward(v,x) =
  S(u(v,x))             if v is one of the selected edge's endpoints;
  var(newUntouched(v),x) otherwise.
```

This is intentionally the source-level nondeleting policy. The selected MGU is applied at the fused endpoints, whereas untouched source variables retain their original LOCAL names. The definition preserves different occurrences of repeated template stars. The module contains candidate proofs of:
- `paper2022ForwardScope_fused`, `paper2022ForwardScope_untouched` and `paper2022ForwardScope_untouched_term`;
- `paper2022ForwardScope_back`: `τ(forward(v,x)) = u(v,x)`; the term-level extension holds for nested fully coloured terms, with no global inverse assertion;
- `paper2022ForwardScope_endpoint_term` and `paper2022ForwardScope_solves_selected`: the old SELECTED edge is solved before the new global solution is applied.

### Reverse reduction and exact source predicates

`Paper2022ReverseReconstructionCriterion.lean` now also states `paper2022Principal_reverseInstance_of_actualised_reconstruction`: a ONE coherent old-variable interpretation β into the new diagram's scope, solving every old edge equation and realizing every NEW **actualised** free-ray value, is sufficient for the uniform reverse principal-output instance. This hypothesis is weaker than equality to raw new free rays before applying ν.

`Paper2022ReverseRawTransportReduction.lean` defines the actual model candidate
```text
β_ν(v,x) := ν(forward(v,x)),
```
and makes the source-local residual obligations fully explicit:
- `Paper2022RetainedRawTransport`: for each genuinely surviving OLD graph edge, the forward map evaluates both sides of the old underlying equation to the two *actual* new residual underlying-equation sides of the corresponding edge identity;
- `Paper2022FreeRawTransport`: for every genuine old free-ray occurrence, the forward map yields the actual new raw free-ray term under `contractEdgeFreePortIso`.

Its conditional `paper2022Principal_reverseInstance_of_raw_source_transport` derives the reverse common-instance factorization from these two transport properties. No desired principal-output equality is assumed.

### Exact free-output discharging (pending compilation)

`Paper2022ForwardFreeRawTransport.lean` establishes the proposed raw free-ray correspondence **separately** at selected endpoints and untouched occurrences. It uses exact finite-port decoding and the pre-existing source value theorems `paper2022FusedForward_freeRayTerm` and `paper2022UntouchedForward_freeRayTerm`. No output instances are counted or conflated by source-template equality.

The proposed `paper2022FreeRawTransport_source` removes the free-ray hypothesis. Consequently, `paper2022Principal_reverseInstance_of_retained_source` has only the single remaining `Paper2022RetainedRawTransport` hypothesis, apart from the already explicit 2022 source and principal-solution assumptions.

### Verification and strict logical status

The **only independently green result from this continuation so far** is `Paper2022ReverseCrossScopeFactor.lean`, CI [39277844122](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39277844122), which proves the cross-scope factorization of every first-order term.

The reconstruction criterion and every new forward-scope, selected-edge, free-port and linked-edge reduction declaration listed above are **committed proof candidates but are NOT YET Lean-verified**. GitHub Actions has accumulated a large pending queue. The research claims and draft PR must not describe them as checked until a workflow for the final code head is green; fix any Lean diagnostics before accepting the result. Their mathematical source premises are intentionally stronger and more explicit than the published theorem.

**Remaining proof after compilation:** eliminate `Paper2022RetainedRawTransport` from the final statement by proving literal transport of both actual surviving linked-edge endpoint terms under `paper2022ForwardScope`. This must use the real finite ray ports and the untouched-source policy, not a globally inverted `τ`, not the conditional theorem itself, and not a whole-problem principal output comparison used as a premise. All loop and parallel-edge identities remain in the Fin-indexed linked edge problem.

Only once all these theorems are compiler-verified AND linked transport is source-derived does Gate A2 reach mutual principal-instance/joint-behaviour equivalence. The separately scoped execution-level ES2022 Theorem 2.25 and occurrence multiplicity require their own comparison.


## Retained linked-edge proof candidate and external joint-output closure — latest

### Source proof candidate

`Paper2022ForwardRetainedRawTransport.lean` has been committed and imported at the root. It contains the proposed discharge of the last source gate `Paper2022RetainedRawTransport`. The proof is **not based on** the implication `τ(a)=τ(b) ⇒ a=b` (which is false globally).

For each surviving actual indexed graph edge `e` and both `side : Bool`, the new proof analyzes the true contracted vertex of the old occurrence-linked port:

1. **Fused endpoint.** The selected source ray is `contractEdgeRay e side`, the ray `contractEdge` itself uses. By `contractEdgeRay_instance`, its value under the vertex instance `contractionVertexInstance`, which is the identity at the fused vertex, is the source reification of `u(oldEdgeSideScopedTerm)`. The forward map at the old endpoint is exactly `S(u(oldEdgeSideScopedTerm))` (with the old occurrence-variable code), and reembedding equals that reified raw ray.
2. **Untouched endpoint.** The actual new source ray is identified with the OLD indexed source ray, using `contractEdgeRay_port`, `canonicalPortDecode_untouched`, and `IndexedRay.value_eq_of_position`. The proof explicitly uses both the old source-template label and finite ray position. The forward map retains exactly the local old variables at the surviving new vertex.

   Until #104, steps 1 and 2 went through the occurrence-expanded residual diagram: its instance relabelling (`paper2022InstanceRelabelling_coherentValue`) and the traced ray `canonicalTracedRetainedRay`. #104 retired both, so the migration onto `main` rewrote the two steps over `contractEdgeRay`, with the same statements.
3. **Full underlying equation.** A new heterogeneous erasure-commutation theorem, together with the already-proved plainness of a principal selected-edge unifier, erases the two full-colour raw equalities. This yields literal forward images of each surviving old equation side equal to the actual new residual equation sides; **both endpoints are proven** and linked edge identities are preserved.
4. **Reverse instance.** The existing cross-scope principal factorization and `paper2022Principal_reverseInstance_of_retained_source` then produce `paper2022Principal_reverseInstance_source`, with no ad hoc source transport hypotheses and one substitution across all real free ports.

### Output-level closure candidate

`Paper2022ExternalJointCoherence.lean` combines the already verified forward common-instance theorem with the new source-derived reverse principal-instance candidate. Its `paper2022Principal_actualisations_mutual_fusedInstances_source` yields mutually factoring families in the literal fused term scope. Its `paper2022Principal_externalJointBehaviour_iff_source` goes further: for **every external variable scope `W` and every complete target family indexed by actual old free-ray ports**, external joint realizability is equivalent before and after genuine nondeleting contraction.

A *single heterogeneous substitution* applies to every real free-ray occurrence on each side. The statement therefore preserves variable-sharing correlations; it is not independent equality of marginal value sets, alpha-equivalence on arbitrary terms, or equality of execution witness multiplicities.

### Compiler status (DO NOT overclaim)

The source-derived linked-edge theorem and external joint-behaviour theorem are **committed candidate proofs, not yet Lean-verified**. Github Actions has a significant queued-run backlog.

An earlier attempt exposed an elaboration problem in the conditional reverse reconstruction criterion at its chained `calc` expression (workflow [39279112017](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39279112017)). The current branch replaces that `calc` with explicit typed transitivity lemmas. This repair and all downstream source reconstruction files require a clean new Lean run. The last **independently green** continuation result remains the heterogeneous principal factorization ([39277844122](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39277844122)).

Until a fully green root import and axiom audit for the actual current branch head, none of the above source-derived bidirectional claims is asserted as an established theorem. PR #68 remains draft, Issue #61 remains open, and no unrestricted ES2022 Theorem 2.25 / execution multiplicity claim follows even if the scoped output theorem passes.


## Main integration checkpoint (2026-10-20)

A consolidated replay of this branch's net Track A2 changes onto main preserves the original research history in `backup/track-a2-pre-rebase-20261020`. The new implementation uses the canonical `contractEdge`, `contractEdgeFreePortIso`, and `withFusedStar` names and puts the repeated-occurrence counterexample fixture in `Calibration`. CI and general reverse-equivalence theorems require independent verification; this update asserts no new mathematical adequacy theorem.
