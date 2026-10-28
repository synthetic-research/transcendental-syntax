# Source-first stellar formalisation — Eng–Seiller 2022

> **Dated note (18 October 2026):** a snapshot of the ES2022 source crosswalk from PR #23. It cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names and status. Its fixed-presentation diagram classes (`DiagramIsomorphism`, `DiagramClass`) are retired: the current model is `DiagramOverIsomorphism` and `SourceDiagram` in [`DiagramQuotient`](../TranscendentalSyntax/DiagramQuotient.lean).
>
> **Removed in #264.** `FusionPositionSurvives`, `fusionRayPositionsEquiv`, `fusedStarPortBijection`, `fusedStarRay_subst_comp`, `fusedStarRay_afterEquationFusion` and `rayInjective_fusion_endpoint_trace`, named below, no longer exist. The survivor inventories `FusionRayPositions` and `LoopFusionPositions` (`FusionPositions`) take the place of the first two, and `DiagramOver.fusionLocalSurvivor_iff_unique_position` (`FusionStar`) states the port correspondence as a theorem. The substitution laws follow from `ScopedTerm.subst_comp` (`PrincipalUnification`) and the definition of `DiagramOver.PrincipalProblemSolution.afterEquationFusion` (`Actualisation`), and the port trace follows from `literalFusionPortTrace_iff_safe` and `fusionPortSafe_of_rayInjective` (`ContractionGraph`).
>
> **Removed in #276.** `DiagramOver.underlyingProblem`, named below, no longer exists. It was `fun e => δ.underlyingEquation e`; the current name for the edge-indexed problem P(δ) is `DiagramOver.underlyingEquation` (`UnderlyingEquations`).

> **Repository layout (18 October 2026):** The primary mathematical modules are directly under `TranscendentalSyntax/`, with concise conceptual filenames (such as `Syntax.lean`, `Diagrams.lean`, and `UnderlyingEquations.lean`). `FiniteModel/` is provisional earlier research, not a permanent peer calculus. The reorganization also corrected dependency direction and consolidated related proofs; existing Lean declaration names, theorem statements and the `TranscendentalSyntax.SourceStellar` namespace are preserved. See [module audit](module-architecture-audit.md).

> **Primary HAL thesis v2 verified (18 October 2026):** The 443-page typeset `tel-04179276v2` PDF was uploaded and §§49.10–49.38 directly examined. §49.16 explicitly requires per-vertex edge-to-ray injections; §49.33 defines separate inter-vertex and self-loop contraction; §49.38 states **|Eδ|** steps for **correct diagrams**. The type-correctness of §49.33 with repeated source-star occurrences and the global-versus-diagram free-ray formula in §49.21 remain unresolved. See [direct PDF audit](thesis-2023-fusion-audit.md). Do not identify 2020, 2022 and thesis admissibility.

> **Primary-text recheck (18 October 2026):** [Fusion source audit](primary-fusion-source-audit.md) now compares the actual 2020/2022 paper definitions, Lemma 2.24, Theorem 2.25 and the 2023 defense slides. In addition to the verified shared-ray obstruction, it identifies a separate **edge-multiplicity versus equation-set cardinality** issue for the theorem's exact reduction-step count. The **2026 v2 primary PDF is now accessible as an uploaded file**, and its relevant §49 text was independently checked; see the updated thesis audit. PR #23 was later merged (19 October 2026) without closing these gates.

> **Source selection (18 October 2026):** This document is a ledger for the **2022 permissive diagram variant**, not proof that its diagram constraint is the unique or latest intended stellar calculus. Eng–Seiller 2020 Definition 18 explicitly demands ray-injectivity; the 2022 Definition 2.16 instead demands simple ray links. The repository now also specifies a quotient-invariant ray-injective subtheory in `RayInjectivity.lean`. See [the source comparison](diagram-source-comparison.md) and [Issue #4](https://github.com/synthetic-research/transcendental-syntax/issues/4) for the revised source-selection gate.


**Status: INITIAL mathematical foundations, not a complete source calculus and NOT yet a stable semantic API.**

Source: Boris Eng and Thomas Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465). Girard's preliminary sketch and later Eng thesis are distinct research sources.

The original mathematics determines the Lean declarations. No new module imports the old occurrence model or finite execution solver, and new source Lean files stay directly under TranscendentalSyntax, while the pre-existing operational modules live in TranscendentalSyntax/FiniteModel.

| Source anchor | Lean definitions | Fidelity and limits |
| --- | --- | --- |
| Def. 2.1 | SourceStellar.Signature, Head | Countable Nat-coded variables and symbols, arity, plain/positive/negative symbols, selected colourable bases |
| Def. 2.2 | Term, Term.opposite, Term.underlying | Arbitrary arity; colours may occur internally, not only at the root |
| Def. 2.3 | Star, RawStar | Finite indexed ray family, retaining duplicate values at distinct positions |
| Notation 2.4; Convention 2.5 | Term.rename, VariablePermutation, AlphaEq, AlphaStar | Bijective α-renaming, proved equivalence relation and quotient; clarify the source's potentially looser phrase 'there exists a renaming' |
| Def. 2.6 | RawConstellation, Constellation | Subset of Nat indexes, possibly infinite, repeated stars retained; quotient-valued constellation represented separately from raw representatives |
| Def. 2.11 | HasSelectedColour, Dual | Dual rays defined semantically with signed selected colours and existential unification after disjoint even/odd variable renaming |
| Def. 2.14 | DependencyEdge | Indexed ray endpoints, their duality witness and independent edge identities; representative independence not established |
| Def. 2.16 | FiniteMultigraph, GraphHomomorphism, DiagramPresentation, SimpleRayLinks, PresentedDiagram | Nonempty connected multigraph with labelled homomorphism; simple ray-link graph, explicitly NOT ray-degree injectivity; fixed-raw graph-isomorphism quotient is now constructed separately |
| Defs. 2.4–2.16, representative transport | ConstellationRenaming, Duality, DiagramRenaming | Quotient-level constellation invariance and a **proof of source diagram presentation transport under arbitrary independent bijective renamings of each star**, including selected colours, duality, edge labels and connectivity. This is relative to the explicitly chosen bijective α-convention. |
| Def. 2.16, graph renaming convention | DiagramIsomorphism, DiagramClassRenaming | Diagram isomorphisms are bijections of graph vertices and edges preserving source-star labels and the unordered ray-port pair of every edge (including orientation flips); reflexivity/symmetry/transitivity are proved and yield a `DiagramClass` quotient **for a fixed raw presentation**. Renaming the raw stars induces a well-defined function between those quotient types. |
| Def. 2.6 and Convention 2.5, quotient presentations | ConstellationQuotient | Every indexed quotient-constellation admits a raw presentation (classically); equality of two quotient-level constellations is **equivalent** to a family of independent bijective source-star variable renamings between their raw presentations. This is conditional on the bijective α-choice. |
| Def. 2.16, combined equivalence | SourceDiagram | `DiagramOver` packages any raw diagram with an equality witnessing its ambient **quotient-level constellation**; `DiagramOverIsomorphism` admits independent graph vertex/edge reindexing and orientation reversal across different raw presentations. The equivalence and canonical `SourceDiagram` quotient are proved. `renamedDiagram_eq` identifies independent bijective α-renamings; `diagramOver_raw_renaming` proves no unrelated star inventories are silently equated. There is **no chosen representative** in this quotient definition. |
| Notation 2.18 (free rays, closedness) | FreeRays | A port is an actual indexed ray occurrence of the quotient-valued star at the diagram vertex; it is free iff no edge touches it. `freePort_iso_iff`, `diagramClosed_iso_iff`, and `SourceDiagram.closed` prove closedness is a well-defined property of the full source-diagram quotient, independent of alpha representatives and graph isomorphism. An isolated ray in a zero-edge diagram is not closed. This says **nothing about saturation**. |
| Def. 2.19 / Prop. 2.20, source extension | Extension | Extension is labelled injective graph embedding, including possible additional source-star occurrences and links, not an operational growth grammar. `sourceExtension_all_presentations` proves independence of every raw/graph representative; `sourceExtension_refl`, `sourceExtension_trans` and `sourceExtension_preorder` prove the full relation is a preorder **on the combined source-diagram quotient**. `StructurallySaturated` is defined as maximality with respect to this preorder, with no claim of decidability or old-model adequacy. In this occurrence-indexed carrier it is degenerate: `not_structurallySaturated_of_edge` (`PermissiveSaturation`) proves that no diagram with an edge is saturated. |
| Example 2.13, Def. 2.16 | Examples | Independent positive and negative dual-colour fixtures, a one-vertex diagram, and a connected two-edge fan: the source ray-link graph is simple yet one ray is reused. This formally falsifies the identification of source simplicity with ray-injectivity. |
| Notation 2.18 / Def. 2.19 (closed vs saturated) | SaturationExamples | Source-only checked counterexample `closed_but_not_saturated`: a one-link closed diagram properly extends to a two-link fan with two separate diagram vertices instantiating the same negative source-star index. The larger ray-link graph remains simple **in the selected occurrence-indexed Lean model** (but is **not** simple under literal template-indexed ray identity). This is a result about our explicitly selected diagram carrier, not proof of unconditional admissibility under printed Definition 2.16; the *distinct-template fan* above is the robust replacement. It is one instance of the general `not_structurallySaturated_of_edge`. |

> **Principal residual-duality counterexample (19 October 2026):** [Formal experiment and source-fidelity audit](principal-duality-counterexample.md) finds a ray-injective connected source diagram with valid original dependency links, a free ray, and globally solvable underlying equations, whose selected edge has a mathematically **principal** unifier but whose *actual canonical fused star* contains an original retained link that is **not dual**. The 2020/2022 correctness predicates are both satisfied on our current 2022-style carrier; this is **not** a proof that the full 2020 syntax admits nested colours, or that Eng's §49.33 theorem is false without further primary-source comparison. The proposed unconditional residual-edge homomorphism theorem is **false in the current formal model**.

> **Residual dependency-edge proof gate (19 October 2026):** [New Lean/source audit](residual-dependency-edge-gate.md) formalises a critical difference between **source-star templates** and **individually substituted diagram occurrences**. `ContractionOccurrenceStars` produces actual coloured source rays from the latter; `DualitySubstitutionCounterexample` demonstrates that duality is **not invariant under arbitrary substitution** (without disputing the principal/correct-diagram theorem); `ContractionResidualEdges` assembles an actual valid `PresentedDiagram` **conditional on** precise new ray-membership, duality and faithful-port witnesses. `ContractionFinIndexTotal` now proves that the contracted graph itself can always be represented numerically with no external finite-index certificate. The crucial residual **duality** theorem and source quotient/actualisation correspondence remain unproved.

> **Canonical fused source stars (19 October 2026):** [New proof audit](fused-raw-star-bridge.md): `ScopedReification` proves a collision-free finite-occurrence-variable encoding into Nat; `FusionFinPositions` constructs canonical index bijections for the full retained ray inventory, including **one-star two-ray deletion for graph self-loops**; `FusionCanonical` produces actual source `RawStar σ` objects with *no* external representation certificates and installs them in candidate raw/quotient constellations. This closes the local source-star representation gap, **not** the graph dependency-edge/homomorphism or published actualisation-preservation obligations.

> **Further source-only contraction results (18 October 2026):** The contraction proof ledger, since folded into the [ownership blueprint](module-ownership-blueprint.md), §2, recorded the exact contracted ray-port bijection, conditional Fin-indexed graph reconstruction, full occurrence-local free-ray **coloured term** preservation, and two separate **candidate** source-template index policies. The total `i ↦ i+1` reindexing reserves index `0` even for full-support countable constellations and transports original diagram presentations; it is not yet source-index quotient invariance or the `§49.33` contraction theorem. **Actual certificate-free coloured fused RawStars (loop and non-loop) and candidate raw/quotient constellations are now constructed**; see [reification/finite-index proof ledger](fused-raw-star-bridge.md). The **updated dependency-edge map**, post-contraction source homomorphism, quotient invariance and Eng's §49.37 theorem remain unconstructed.

> **Thesis contraction proof fragments (18 October 2026):** New source-only `ContractionCarrier`, `ContractionIncidence` and `FusionLoop` establish connectivity after deleting one selected link, survival/injectivity of all other edge-end ports, occurrence-local free-port preservation, and the **single-star** two-ray self-loop inventory with coloured substitution composition. The complete post-contraction `PresentedDiagram` and source-level actualisation equivalence remain **unproved**. See the [ownership blueprint](module-ownership-blueprint.md), §2, and the [direct HAL v2 audit](thesis-2023-fusion-audit.md). This development targets the **stricter thesis fragment**, not a claimed repair of the permissive 2022 grammar.

## Source-neutral fusion indices and thesis-motivated incidence (18 October 2026)

This update **preserves** the previously checked non-loop survivor theorem and its limits, but clarifies mathematical ownership:

- `Indexing.lean` now defines generic `IndexBijection`, without importing diagram models.
- `FusionPositions.lean` owns `FusionRayPositions` (a disjoint union of each star's surviving indexed rays), `FusionPositionSurvives` and `fusionRayPositionsEquiv`. Nothing in this module assumes a diagram or defines a source fusion step.
- `FusionPorts.lean` imports these generic indices and continues to prove the precise **literal port-survival** condition; its previous theorem names remain available.
- `FusionStar.lean` preserves `fusionLocalSurvivor_iff_unique_position` and adds the explicit `fusedStarPortBijection` between a non-loop selected edge's tagged surviving positions and independently characterized original surviving ray occurrences. It remains an **occurrence-scoped local family**, not a new source star or graph.
- `DiagramIncidence.lean` defines a port for every **edge end** `(e, side)`. For existing simple-link `PresentedDiagram` carriers, `rayInjective_iff_incidencePortInjective` proves an exact equivalence with `DiagramRayInjective`. Thus loops can be assigned two distinct *incidence* ports in this **candidate** representation.

**Important source distinction:** the uploaded HAL 2026 v2 PDF, §49.16, literally uses `δ_v:Neigh(v)→IdRays(δ(v))` on *incident edges* and states that endpoints have distinct assigned rays, even though §49.33 separately allows a *same-vertex* edge contraction using two rays. Taken literally at `v=v′`, the displayed distinctness condition becomes reflexively impossible. Using two edge *ends* is an explicit mathematical clarification by us, **not a source-verified equivalence to the thesis's printed map**. See [thesis v2 audit](thesis-2023-fusion-audit.md).

No unconditional 2022 fusion or 2023 diagram contraction has been constructed; only the underlying graph is contracted (`FiniteMultigraph.contractToFinite` in `ContractionFinIndexTotal.lean`).

## Formal source-variant comparison (2020 versus 2022)

`DiagramRayInjective` (in `RayInjectivity.lean`) formalises the additional
per-diagram-vertex ray-edge injectivity rule explicit in Eng–Seiller 2020
Definition 18. It is **a restriction of the existing 2022-style source
domain**, not a replacement source calculus or proof of matching the
entire 2020 paper. `SourceDiagram.rayInjective` descends to the combined
α/undirected-diagram quotient; `rayInjective_iso_iff` proves its
representative independence.

`RayInjectiveDiagram` is a distinct named subtheory. Its
`RayInjectiveExtension` and `RayInjectiveSaturated` quantify only over
ray-injective diagrams. In contrast, `StructurallySaturated` quantifies
over the full 2022-style permissive domain.

`SaturationExamples.base_ray_injective` and
`extended_not_ray_injective` confirm that the formerly proven
`closed_but_not_saturated` example does not belong to the restricted
theory. In that restricted theory, `rayInjective_closed_implies_saturated`
proves closed ⇒ saturated; the converse is not established. See
`docs/diagram-source-comparison.md`.
The 2026 thesis v2 primary PDF has now been examined for §§49.10–49.38;
full adequacy to its diagram and contraction definitions remains unproved.
In particular, §49.21's dependency-graph degree formula is not yet
reconciled with the occurrence-local free-port implementation.

## A verified separation: closedness is not saturation

The independent Lean fixture `SaturationExamples.closed_but_not_saturated`
constructs a one-link diagram with the nullary rays `+p(a)` and `-p(a)`
(the Lean fixture uses a nullary colour `p`, with no explicit argument),
then extends it by a second graph vertex carrying the same **negative
constellation star index**. Both finite diagrams are well formed under
the chosen source **simple ray-link graph** semantics, and the smaller one
has no free rays. An explicit injective source-graph embedding witnesses
`baseClass ⊑ extendedClass`; a cardinality obstruction refutes the reverse
extension, hence the closed base is not saturated.

**Source scope:** Definition 2.16, Notation 2.18 and Definition 2.19 in
arXiv:2207.08465v1. Figure 11 and Example 2.17 also duplicate source
star occurrences. However, the source notation for the vertices of
`RLG(δ)` may be read as identifying ray positions via `δ(v)` rather
than via the **distinct domain occurrence vertex** `v`. Our model
intentionally preserves the latter. The proof verifies the model's
meaning and a source-motivated separation; reconciling the original
ray-index notation remains a fidelity obligation. It is not a theorem
under the later thesis's stricter ray-injective convention.

This new example is **not** a reproduction of the paper's full
`2+2` recursive diagram or its actualisation. Execution is still
unformalised (source-scoped equations are in `UnderlyingEquations.lean`).

**General form.** The separation is not special to this fixture:
`not_structurallySaturated_of_edge` (`PermissiveSaturation.lean`) proves
that in the occurrence-indexed carrier *no* diagram with an edge is
`StructurallySaturated`, since copying any edge onto a fresh occurrence of
its target star gives a proper extension. The argument needs the
occurrence-indexed reading; it does not apply to `TemplateSimpleRayLinks`
or to the ray-injective subtheory.

## Source-level underlying equations and correctness variants

- **2020 Definition 22 / 2022 Definition 2.21:** `UnderlyingEquations.lean` defines an independent indexed equation family `DiagramOver.underlyingEquation` and `underlyingProblem` by colour erasure and **diagram-vertex-scoped variables** `ScopedTerm.var v x`. Two distinct diagram occurrences of one source star do not share syntactic variable names; `ScopedTerm.variables_disjoint` proves this directly. The indexed family preserves link multiplicity even if the published problem is mathematically interpreted as a set.
- `DiagramOver.equationsSolvable` quantifies over all mathematical substitutions and all edge equations; it is not the existing finite solver. `EquationInvariance.lean` lifts it to the combined α/graph quotient (`DiagramOverIsomorphism.equationsSolvable_iff`, `SourceDiagram.correct2022`); `ScopedTerm.mapScope_fromTerm` was the first naturality lemma needed for that graph-vertex transport.
- **2020 Definition 25** includes the extra requirement that a correct diagram have at least one **free ray**. **2022 Definition 2.23** requires only solvability. `DiagramCorrectness.lean` (formerly `Correctness.lean`) names these separately as `correct2020` and `correct2022`. `correct2020_implies_correct2022` and `closed_not_correct2020` are direct verified consequences; the concrete `SaturationExamples.base_correct2022_not_correct2020` witness is now **Lean-verified** (both CI checks successful at commit `4304e25b`).
- These rules differ even before attempting fusion: `Correct_{2020}` and `Correct_{2022}` need not enumerate the same executed diagrams. The 2020 source also requires nonempty stars and top-level polarised rays, whereas the 2022 signature permits empty stars and internal colours. No full 2020/2022 execution correspondence is claimed.
- **Thesis §49.16 (primary HAL v2 PDF verified):** in addition to the injection from incident edges into each vertex's local rays, the text imposes an endpoint selected-ray distinctness condition. Our `RayInjectiveDiagram` remains only a **candidate subtheory**: source ray identities for graph loops and repeated star occurrences must still be reconciled before claiming equivalence. §49.21 also raises a separate **global dependency degree versus diagram-free ray** interpretation question.
- **Next proof obligations:** reconcile thesis endpoint identities and the §49.21 free-ray formula. Solvability invariance under per-star α-renaming and undirected graph isomorphism *with transported vertex-variable scopes* is proved in `EquationInvariance.lean`, and the equation-level part of fusion is specified without the legacy solver in `EquationReduction.lean` (formerly `Fusion.lean`).

## Principal fusion reduction and witnessed actualisation (18 October 2026)

**Primary formulation:** Eng–Seiller (2022), [Definitions 2.21–2.23, Lemma 2.24, Theorem 2.25](https://arxiv.org/pdf/2207.08465). An equation problem `P(δ)` has independently scoped variables at every diagram occurrence. A step of **fusion** along an edge solves that edge equation using a *principal unifier*, propagates its substitution to the remaining rays and links, then contracts the edge. **Actualisation** substitutes a principal whole-problem solution into the **free rays**, retaining their colour annotations. The authors state a reduction/actualisation correspondence; our implementation is **not** yet that full theorem.

**Principal-solution composition (both Lean checks green at `8b9db19b`):**
- `ScopedEquation.PrincipalFamilySolution` states a **principal** whole-family solution, not mere satisfiability.
- `PrincipalFamilySolution.afterFusion` proves that if the selected equation has a principal unifier `θ` and the propagated remaining family has a principal solution `μ`, then their composition `μ ∘ θ` solves **the entire original equation family** and is itself principal. Its universal factorization theorem holds against **every** other global solution, retaining edge identities and without requiring a fused diagram.
- This is the *algebraic* principal-solution refinement of `familySolvable_fusionRemainder_iff`, **not** the existence of such a principal solution for every solvable source diagram.

**Coloured-ray actualisation composition (both Lean checks green at `54589975`):**
- `DiagramOver.PrincipalProblemSolution.afterEquationFusion` turns the composed family solution into a source diagram's explicit principal problem solution.
- `afterEquationFusion_actualisation` proves for **each actual free ray occurrence** that the big-step coloured output under `μ ∘ θ` equals applying `θ` first and then `μ`. The proof uses the same `freeRayTerm` as Definition 2.23's witnessed actualisation and `ScopedTerm.subst_comp`.
- This is genuine source-equation/actualisation agreement **given both MGU witnesses**. It does **not** construct contracted-star rays, a new graph, an output quotient class, or the full published Lemma 2.24/Theorem 2.25.

**Local fused-star positions and coloured rays (both Lean checks green at `026aea77`):**
- `FusionStar.lean` constructs `DiagramOver.FusedStarPositions`, the disjoint indexed family of rays from both incident stars **except the selected ray position on each side**. `fusedStarOriginalPort` records original diagram occurrence and ray position, not just the source-star template or the term value.
- `FusionLocalSurvivor` independently characterizes the eligible positions using original finite-star bounds and selected-index exclusion. `fusionLocalSurvivor_iff_unique_position` proves that, when the chosen edge joins **distinct diagram vertices**, each such local survivor corresponds to **exactly one** fused-star index. This is a two-sided positional correspondence rather than a definition by image.
- `fusedStarRay` instantiates the full **coloured** source rays in original occurrence-specific variable scopes. `fusedStarRay_subst_comp` and `fusedStarRay_afterEquationFusion` show that sequential substitution agrees pointwise with the composed principal solution for **all** surviving local rays, not merely for globally free rays.
- `rayInjective_fusion_endpoint_trace` packages the previously established port-safety theorem for every remaining edge in the restricted ray-injective domain.
- **Not yet established:** this is a *scoped intermediate star family*, not a source `Star σ n` or a new connected `DiagramOver`. The proof does not construct a quotient-compatible graph contraction (re-encoding occurrence scopes as Nat variables was added later, in `ScopedReification` and `FusionRawStar`); loops, cycle edges, full residual free rays, and non-ray-injective source rules remain distinct gates.

**`Fusion.lean`, now split into `PrincipalUnification.lean` and `EquationReduction.lean` — verified algebraic component (CI green `557c65ac`):**
- `ScopedEquation.PrincipalUnifier` represents a genuine MGU property: every solution of the selected equation must factor through it. Merely knowing `equationsSolvable` is not enough.
- `ScopedTerm.subst_comp` proves substitution composition at the structural term level.
- `ScopedEquation.fusionRemainder` removes *one exact edge identity* from the indexed problem and propagates the principal unifier to all other equations (even when equations are syntactically duplicated).
- `ScopedEquation.familySolvable_fusionRemainder_iff` proves **both directions** of solvability preservation for this reduction. It is a theorem about equation systems **assuming a principal unifier for the chosen edge**, **not** a constructed contracted source diagram, a claim that all equations have MGUs, or a proof of the paper's Lemma 2.24.

**`Actualisation.lean` — principal-solution witness semantics (CI green `0df067b2`, free-port refinement `fbbac860`):**
- `DiagramOver.PrincipalProblemSolution` requires a solution of *all* equations and factorisation of every other solution through it. This is intentionally stronger than `DiagramOver.equationsSolvable`, which only states existence of **some** unifier.
- The actualisation result is an indexed family over **exactly `{p // FreePort δ p}`**, preserving the source's actual diagram occurrence and ray position. `rawRayAtAvailablePort` reconstructs the corresponding ray in the raw star, and `rawRayValue_unique` plus `freeRayTerm_witness` prove its content independent of the ray-lookup proof/witness.
- `PrincipalProblemSolution.actualisation_factor` proves that **one common** further substitution specialises the entire principal residual family to the output of any other solving substitution. `ofNoEdges_actualisation` proves that the base case has the identity substitution and unchanged free-ray terms.
- The subsequent `actualisations_mutual_instances` theorem expresses equivalence between outputs of any two principal solutions via *mutual instantiation*, rather than asserting literal equality. Both CI checks passed at `fa79e907`.

**Source fidelity limits:**
1. **No diagram contraction yet.** `ContractionCarrier` and `ContractionFinIndexTotal` now contract the underlying graph, but a contracted source diagram must merge distinct diagram occurrences, remove only the consumed rays, preserve the other ports/links with new indices, and propagate the MGU. Loops, ray reuse and the 2020 ray-injective restriction need separately justified cases.
2. **No principal-unifier existence/algorithm theorem** has been proved in the independent source calculus, nor a fusion step expressed as a quotient-level source diagram operation.
3. The residual family is still relative to a representative diagram and a **principal-solution witness**. Its equivalence under `DiagramOverIsomorphism`, including α-renaming and output residual-star quotient choice, remains unproved. Mutual instantiation is not silently identified with the chosen `AlphaEq` bijective-renaming equivalence.
4. `FreePort` is indexed by graph-vertex occurrence and ray position. We have not yet supplied the finite indexed-star encoding or established source execution, multiplicity, and the published Lemma 2.24/Theorem 2.25.
5. The 2020 correctness criterion additionally requires a nonempty free-ray set; the 2022 criterion does not. These remain **separately named** and are not silently transported through fusion.

> **Correction to source admissibility (18 October 2026).** Definition 2.16 prints `IdRays(δ) = {(δ(x), j) ...}`, not unambiguously `{(x,j) ...}`. The original fan repeats *the same* negative source-star index 1, so its two links are simple under our occurrence-based `SimpleRayLinks` but **not** under a literal **source-template-indexed** reading. We formally separated those conditions in `RayLinkInterpretations.lean` and proved `extended_not_template_simple`. Therefore earlier assertions of unconditional 2022 admissibility of **that original fixture** were stronger than the paper warrants. See the [2022 ray-port and fusion interpretation audit](fusion-ray-link-identity.md).

> **Robust replacement (Lean CI green at `725a702d`).** `distinctTemplateFan` uses **three different source-star indices 0, 1, 2** (the latter two may have identical terms). The selected ray pairs `(0,0)–(1,0)` and `(0,0)–(2,0)` are distinct **under both** interpretations. Lean proves `distinctTemplateFan_template_simple`, `distinctTemplateFan_correct2022` and `distinctTemplateFan_robust_fusion_obstruction`: even with the stricter literal indexing, a graph-simple, solvable fan has no literal port-preserving residual when its shared positive ray is consumed. This does **not** prove every possible alternative fusion rewrite fails.

> **Exact characterization.** `FusionPorts.all_fusionPortSafe_iff_rayInjective` proves that *all edges* admit literal port-preserving residual traces exactly when the diagram is ray-injective. This is a theorem about port survival, **not** graph contraction, output quotient or authorial intention. 2020 Definition 18 explicitly enforces injectivity; the available **secondary indexed thesis transcription** of §49.16 also reports injection, and the primary v2 PDF has since confirmed it (§49.16; see the [thesis audit](thesis-2023-fusion-audit.md)).


## Source fusion port-survival obstruction: a correct two-edge fan (18 October 2026)

**Primary textual comparison.** Eng–Seiller 2022 [Definition 2.16](https://arxiv.org/pdf/2207.08465) requires the *ray linking graph to be simple*: no link from a ray port to itself and no repeated unordered pair of ray ports. This permits a ray port to have two **distinct neighbours**. Definition 2.22 step (3), however, removes the two rays selected by the fused edge from their respective stars, while step (5) merges the star occurrences and reconnects edges. The paper does **not explicitly specify** what happens when another link still uses one of the deleted ray occurrences. Figure 15 depicts a no-sharing situation; Theorem 2.25 makes a general fusion/actualisation claim. This is a **source interpretation gap**, not a justified permission to insert an unstated rewiring/deletion rule.

**`FusionPorts.lean` — checked mathematical obstruction (both CI checks green at `ae28274d`, strengthened at `f98dd5c9`):**
- `SurvivingPort δ e₀` retains exactly those occurrence-specific ray ports not consumed by the chosen fusion edge `e₀`.
- `FusionPortSafe δ e₀` says that *every other edge* uses only surviving ports. `LiteralFusionPortTrace δ e₀` explicitly witnesses that every unfused edge can keep its exact original left/right ports in the survivor set; it makes no assertion that full graph contraction has occurred.
- `literalFusionPortTrace_iff_safe` establishes **necessity and sufficiency** of port safety for this *literal* residual assignment.
- `fusionPortSafe_of_rayInjective` proves that the 2020-style ray-injective restriction rules out sharing of consumed ports; it does **not** construct fusion for that calculus.
- `no_literalFusionPortTrace_of_shared` proves the obstruction whenever a distinct remaining edge uses a consumed ray port.

**`SaturationExamples.lean` — concrete 2022-correct negative regression (both CI checks green at `1b00b92b`, strengthened at `f98dd5c9`):**
- The already-verified 3-occurrence, 2-edge fan is simple in the 2022 sense and **not ray-injective**. Its central positive ray (the *same diagram-vertex and ray position*) is linked to two different occurrences of the negative star.
- `extended_correct2022` proves its two independently occurrence-scoped uncoloured equations are simultaneously solvable (both unify to the same nullary plain constant). Thus the obstruction is **not** a failed-equation edge case.
- `extended_first_edge_not_fusion_port_safe` and `extended_first_edge_no_literal_fusion_trace` prove that after selecting the first edge for fusion the second edge cannot retain its original central ray endpoint, because that exact ray port has been consumed.
- `extended_correct_but_no_literal_fusion_trace` combines **2022 solvability** with **impossibility of the literal port-preserving residual**.
- **Stronger positional obstruction** (`FusionRayPositions`, `fusionRayPositions_singletons_empty`, `extended_first_fusion_has_no_residual_ray`, `extended_correct_with_stranded_second_edge`): Definition 2.22 steps (3)–(4) remove one position from each of the two singleton stars selected by the first edge. The merged star's specified disjoint-union ray index set is **empty**, although the second edge still uses the central occurrence. Thus even choosing *another* surviving ray of that merged star cannot repair the second link without deviating from the source's star-formation rule. Both CI checks passed at `f98dd5c9`.

**Strict interpretation of the result:** Our theorem rules out only residual representations which preserve every unfused link's old indexed ray endpoints as surviving ports. It does **not** prove that the authors' whole operational semantics is inconsistent: a different rule might reassign, duplicate, or delete such links, but it would need precise source justification and a separate Lean definition. It also does not prove literal fusion in *every* ray-injective diagram; port safety is necessary for straightforward preservation, while graph contraction, residual star formation, self-links, substituted duality and quotient invariance remain outstanding.

**Immediate research decision:** Do **not** silently redefine the 2022 admissible domain as ray-injective, nor assert Theorem 2.25 or a total `fusion` operation on the permissive domain. Resolve the ambiguous treatment of shared-ray links using the 2020 paper, full 2023 thesis and follow-up sources, or explicitly formulate and compare multiple interpretations. Only then build the contracted graph and test source fusion versus actualisation.

## Alpha invariance of actual equation solvability and graph transport (18 October 2026)

**Verified in Lean without the old executable solver**:

1. `EquationRenaming.lean`: `Term.underlying_rename` proves colour erasure commutes with variable renaming. `ScopedTerm.renameLocal_fromTerm` and `subst_renameLocal` make occurrence-variable renaming and substitution transport explicit. `ScopedEquation.familySolvable_renameLocal_iff` proves bijective star-local renaming preserves solvability of *all* indexed equation families.
2. Crucially, `underlyingEquation_renameRaw` identifies the **actual** source diagram's equation at each link after independently renaming every raw source star. It depends on `GraphHomomorphism.preservesSource/preservesTarget`, the source ray chosen by each dependency edge, and colour erasure. `equationsSolvable_renameRaw` then proves solvability of the actual source diagram's underlying equations is invariant **for an unchanged graph and incidence map**. Both GitHub CI checks passed at commit `c903b015`.
3. `EquationTransport.lean` proves that substitutions can be transported across a bijection of **diagram vertex scopes** (`ScopedTerm.subst_mapScope` and `ScopedEquation.familySolvable_mapScope_iff`), while bijective relabeling of the **equation edge indices** preserves solvability (`familySolvable_reindex_iff`). Both CI builds passed at `9d4fb8f5`. These are nontrivial semantic transport results, not just equality of term representations.
4. `Diagrams.lean` proves `IndexedRay.value_eq_of_position`: for a fixed raw constellation and source-star index, a selected ray term is determined by its ray position, independent of lookup-witness and dependency-edge proof data. Both checks passed at `6b1d13e4`.

**Resolved for the explicitly chosen bijective α-quotient:** The new
`EquationInvariance.lean` constructs a *term-level* equation
correspondence for every `DiagramOverIsomorphism`, including different raw
α-presentations, independent vertex and edge enumerations, and reversal
of any selected undirected link.

- `IndexedRay.value_eq_renamed` and `underlying_eq_renamed` prove that
  α-related raw constellations select corresponding ray terms at the
  same star index and ray position. The proof uses actual indexed
  lookup witnesses, not a presumed edge-equation identity.
- `DiagramOverIsomorphism.scopedRayTerm` composes source-star α-renaming with
  transport of diagram-occurrence variable scopes. It derives each
  correspondence from the edge's selected source/target ray positions.
- `DiagramOverIsomorphism.equation_correspondence` proves that the target
  equation is the transported source equation **or its side swap**.
  `familySolvable_pointwise_swap_iff` shows that independently reversing
  equation orientation cannot affect joint solvability.
- `DiagramOverIsomorphism.equationsSolvable_iff` combines those results with
  solution transport across vertex and edge bijections and
  `diagramOver_raw_renaming` to prove the **actual** source diagram's
  equation solvability descends across every combined graph/α
  isomorphism. Both Lean CI checks passed on commit `8cd7b1d3`.
- `SourceDiagram.correct2020` and `SourceDiagram.correct2022` are now
  genuine quotient-lifted correctness judgments; the former also
  transports `HasFreePort`. Neither definition selects a raw
  representative or assumes the old solver. The different correctness
  predicates are **not** identified.

**Carrier qualification:** `SourceDiagram.correct2020` formalises the **2020 correctness predicate** on the existing **2022-style ambient diagram carrier**. It does not reimpose the 2020 diagram-admissibility, nonempty-star, or head-colour grammar conditions. Full 2020 correctness is the conjunction of admissibility in the separately defined source variant and this criterion; that variant's exact source correspondence remains unproved. The 2020/2022 criteria are only being compared on their common representable diagrams.

**Still outstanding:** these theorems rely on the explicitly selected
**bijective α-equivalence convention** and the current occurrence-aware,
2022-style source diagram grammar. They do not settle the source's
ambiguous unrestricted renaming wording, the later thesis's endpoint
condition, or the semantic differences between the 2020 and 2022
execution definitions. No fusion, actualisation, execution, or
source-to-`FiniteModel` adequacy theorem has been established.

## Source-α ambiguity (new checked counterexample)

The paper's Notation 2.4 defines a renaming as a variable-to-variable
substitution and then calls stars α-equivalent when *there exists*
a renaming from one star to another. The definition does not explicitly
say "bijective". Under the literal unrestricted-function interpretation,
this **is not a symmetric relation**, as the Lean theorem
`AlphaAudit.oneWayRenaming_not_symmetric` proves:

- `[X₀,X₁]` can be renamed to `[X₀,X₀]`;
- `[X₀,X₀]` cannot be renamed to `[X₀,X₁]`.

Therefore the paper's wording requires an interpretation or correction
before its Convention 2.5 can literally define a quotient by an
equivalence relation. `VariablePermutation` currently encodes the
**bijective interpretation** and has a proven equivalence relation,
but this choice must be marked as an explicit source reconciliation,
not silently asserted to follow from Notation 2.4.

## Missing obligations — do not hide them behind wrappers

1. **Resolved for the bijective interpretation:** `SourceDiagram` is the quotient of all validated raw presentations of the *same α-constellation* by labelled undirected graph isomorphism; `renamedDiagram_eq` and `diagramOver_raw_renaming` connect it to the earlier per-star α-renaming and source diagram invariance theorems. Remaining work is reconciling the published Notation 2.4's broader ambiguity and proving faithful compatibility of future operations with this combined quotient. The ray-occurrence indexing in Definition 2.16 deserves a further source audit where `δ` repeats the same star at distinct graph vertices.
2. **Source free rays, closedness, and the extension preorder are now formalised on canonical source diagram classes**, with graph-isomorphism/α-presentation invariance and reflexivity/transitivity proved. Structural saturation is defined as maximality; on the permissive carrier it is degenerate (`not_structurallySaturated_of_edge`). Still open: validate nontrivial genuine source extensions (especially cycles, same-occurrence links and repeated stars) against published examples, compare closedness to saturation without conflating them, and prove further source properties rather than deriving them from existing implementation.
3. **Resolved for bijective α and the selected source grammar:** underlying-equation formation, diagram-isomorphism-invariant solvability and quotient-lifted correctness; principal edge-equation reduction and exact-free-port principal actualisation. **Source-indexing audit:** the original repeated-template fan is not template-simple, but a separate three-index fan is simple under both interpretations. **Negative result:** `FusionPorts.lean` and the solvable two-edge fan prove that straightforward port-preserving contraction is **not total on the permissive 2022-correct domain** when remaining links reuse a consumed ray occurrence. **Still open:** interpretation of that source ambiguity, contracted diagram formation, output quotient invariance, MGU existence, and Lemma 2.24/Theorem 2.25.
4. Define execution from correct saturated source diagrams and quantify its output/witness identity and multiplicities (Definitions 2.26–2.29).
5. Independently define MLL proof structures, vehicles and cut reduction and establish source-to-implementation simulation.
6. Reconcile later Eng/Girard alternatives, notably the meaning of ray links and variable α-equivalence.

## Stable-API gate

Do not present a green Lean build as adequacy. Before a stable API: resolve the source's ambiguous α-renaming convention and duplicated-star ray indexing; validate the now-proved source extension preorder and saturation definition on genuine published examples; reconcile source-version differences, finish the graph-contraction and output-quotient parts of fusion/actualisation, then formalise execution and prove its invariance; reproduce nontrivial published diagram/execution examples; and establish a genuine source-to-executable correspondence theorem for an explicitly restricted fragment. The **combined bijective source-diagram quotient** and its closedness judgment now exist and compile, but they do not yet prove those later obligations. The bijective representative-transport lemma is **proved**, but none of those broader gates follows from it. Existing Lean results are potential implementation lemmas, not the definitions of mathematical execution.
