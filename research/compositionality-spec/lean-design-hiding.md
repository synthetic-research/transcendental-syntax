# HAP design: the enriched calculus and hiding adequacy in Lean

Porter HAP, 2026-12-08. Base: `stellar/enriched-statements` at a72ce05a (the head of PR 593).
Inputs: `paper-enriched.tex` (Section 5), `paper-conditions.tex` (Section 4), `spec-note.md`,
`vha-report.md` and `walkthrough.md`. Nothing here is proved unless it says so.

## 0. Summary

- **Recommendation: representation R2, a near-instance of the library's execution.** An enriched
  object is a raw constellation of *values*, a *label* for each star index and ray position, and a
  *support*, a predicate on terms. Its diagrams are the library's diagrams over the values
  (`DiagramOver (quotientOfRaw X.values) B`). Correctness is the library's (`correct2022`), and
  so are classes (`SourceDiagram`), ray-injectivity, gluing, decomposition and T1's block
  machinery. One notion is new: **saturation relative to the obligations, read on labels**
  (`EnrichedObject.SaturatedAt`). It replaces the library's saturation, which is maximality.
- **The decisive question: no literal instance.** The library reads one term per ray for both
  duality and equations, so no encoding in the signature separates "edges read labels" from
  "equations read values". The support can be encoded as stub stars, and labels as gadget stars.
  But both encodings need fresh colours, which the fixed signature does not supply: one per
  labelled star for the gadget. Both change the diagrams, and both rest on hand theorems that
  are only reported (`thm:stubs`, the gadget's Theorem 7.1). R2 changes exactly one thing,
  saturation (§2).
- **The edge reading.** The paper's edges join ports whose *labels* are dual. R2's edges join
  ports whose *values* are dual. For values that are objective and meet (W1), the two readings
  have the same *correct* diagrams (§2.2), and classes are correct diagrams. So classes, entries
  and HA's statement are unchanged. The price is that objectivity of the values and (W1) become
  hypotheses of the edge reading, which the paper assumes throughout its Section 5.
- **Size.** HA(1) is M1–M5, about 3,200–5,000 lines. HA(1) with HA(3)'s sufficiency (Rig_pub
  gives ≃_#) adds about 1,200–2,000. HA(2) and HA(3)'s necessity add about 2,100–3,500. The
  corollaries and the algebra add about 2,700–4,500. The total beyond the statements is about
  9,000–15,000 lines, against T1's 5,809 for Section 4's analogue.
- **The statements module** is `TranscendentalSyntax/EnrichedExecution.lean`. It holds:
  - the definitions;
  - HA(1)'s two targets;
  - HA(3)'s sufficiency, and its clauses for trees and for finitely many classes;
  - sanity lemmas, with proofs, including the paper's Example `ex:enriched`(1) computed in Lean
    from a hand-computed `Exh_c(Ψ)`.

## 1. Representation

### 1.1 Labelled rays and (W1)

- **Recommended: no new type of rays.** A labelled ray is a pair of `Term σ`, the value from the
  values constellation and the label from the label function. (W1) is a predicate:
  - `Term.headColour : Term σ → Option (Bool × Nat)` gives the colour at the head with its
    polarity, `none` for a variable or a plain head.
  - `LabelledRay v ℓ := v.headColour = ℓ.headColour ∧ ∃ μ, Term.subst μ ℓ = v`.
- **Reading.** "Same colour and polarity, or both uncoloured" is read on the head. This is the
  paper's text for objective rays, the fragment of the whole section.
- **Labels of objective values are objective.** If the value is objective and an instance of the
  label, the label is objective too: substitution keeps every colour (`HasSelectedColour.subst`).
  So the hypotheses need objectivity of the values only (`RawConstellation.Objective`, a library
  notion).
- **Each label up to its own renaming.** Every use of a label is invariant under renaming that
  label alone:
  - duality renames its two sides apart (`dual_rename_iff`);
  - (W1)'s instance relation;
  - labelled entries, which rename each label independently.

  So labels need no scope structure. This is the paper's "Labels and sharing" paragraph, which
  is checked by hand. The Lean proofs should cite `dual_rename_iff` at each use.

### 1.2 Enriched objects, O(X), union, ι and inert templates

- **The object.**

  ```lean
  structure EnrichedObject (σ : Signature) where
    values  : RawConstellation σ        -- the stars of L, with their values
    label   : Nat → Nat → Term σ        -- the label at a star index and a ray position
    support : Term σ → Prop             -- Σ, a set of templates
  ```

- **Options for labels.**
  - **(a) A total function on (star index, position).** This is the recommendation. Labels at
    positions with no ray are junk and never read: obligations read labels only at an
    `IndexedRay`. It is presentation-independent, because two raw presentations of one
    `Constellation` differ only by renaming each star's variables
    (`quotientOfRaw_eq_iff_renaming`), and keep star indices and positions. So the label at a
    port of any `DiagramOver (quotientOfRaw X.values) B` is
    `X.label (vertex's star index) p.position`.
  - **(b) A parallel `RawConstellation` of the same shape.** It needs an invariant that the
    shapes match, and casts on arities everywhere.
  - **(c) A new star type of pairs.** The library's diagrams, equations and actualisation would
    not apply.
- **Options for the support.**
  - **(a) A predicate.** This is the recommendation. Obligations act only through `Dual`, which
    is invariant under renaming, so the support need not be closed under renaming or be
    countable.
  - **(b) A list.** It is finite, but the support after hiding contains all labels, which can be
    infinitely many.
  - **(c) A constellation of one-ray stars.** It is countable, but brings presentation
    bookkeeping for no use.

  ≈ compares obligations explicitly up to renaming.
- **Obligations.** `X.IsLabel ℓ := ∃ i (r : IndexedRay X.values i), X.label i r.index.val = ℓ`,
  and `X.Obligation t := X.IsLabel t ∨ X.support t`.
- **Union.** `X.union Y` interleaves the values as `RawConstellation.disjointUnion` does: X at
  the even indices, Y at the odd ones. Labels follow the same parity, and the supports are
  joined. So `O(X ⊎ Y) = O(X) ∪ O(Y)`, which a lemma for M1 will show.
- **Embedding.** `embed Φ := ⟨Φ, Φ.rayAt, ∅⟩`, where `Φ.rayAt i k` is the ray at index `i` and
  position `k`, and junk elsewhere.
- **Inert templates.** `X.Inert P' t` holds when `t` is in the support and either:
  - no colour occurs in it; or
  - a colour of `P'` occurs in it, and no label of X is `Dual` for all colours to `t`.

  Readings:
  - "Dual" in the paper's inertness names no selection. It is read with all colours, which
    equals duality for `P'` when `P'` is closed under `op` and `t` is objective.
  - "Uncoloured" is read as "no colour anywhere", which equals the head reading on objective
    rays.

  This is the corrected definition, with MS's uncoloured case (record 7528663930), which the
  adversarial check confirmed (record 7529192664).

### 1.3 Hide_A, ι, Exh_P = Êx_P, composition

- **`Hide_A(X)`, `EnrichedObject.hide hMGU A X`.**
  - **Values.** `RawConstellation.ofFamily` places, at the number of each class
    κ ∈ Cl_A(X) (`natCode`, injective on classes), the values of κ's residual.
  - **Labels.** The same index carries the labels of that residual.
  - **Support.** `Σ ∪ labels(L)`.

  The residual of a presentation (`DiagramOver.labelledResidual`) lists the free ports in
  `freePortOrder`. Its values are the library's output, so `LabelledStar.values` is
  `outputRawStar` by definition, and its labels are the labels at those ports. The
  representative and its principal solution are chosen (`EnrichedClass.chosenPresentation`,
  `Classical.choice`, under `hMGU`). This is the paper's "fixed representative with a fixed
  order on its free ports".
- **Not via `rayInjectiveExecutionRaw`.** It goes through `UnorderedAlphaStar.rep`, which
  reorders the rays and would lose the alignment of values with labels.
- **Hide is noncomputable and uses `Classical.choice`.** So does every statement about it. This
  is inherent: the paper fixes representatives too.
- **`Exh_P(Ψ)`, written `Êx_P` in the brief, `RawConstellation.enrich hMGU P Ψ`.** It is defined
  directly from the library's classes of Ψ for P, as the paper defines it, and not as
  `Hide_P(ι Ψ)`. So Prop `enrichment-hiding` remains a statement to prove.
  - Its values are the residuals of the chosen library presentations.
  - Its labels are the templates at the free ports (`Ψ.rayAt`).
  - Its support is the public templates: rays of Ψ whose head colour is not in `P`.
- **Composition.** `X.compose hMGU C Y := (X.union Y).hide hMGU C`.

### 1.4 Linkability and saturation on labels and support

- **Labels at ports.** `X.portLabel δ p := X.label (δ.diagram.presentation.map.vertex p.vertex)
  p.position`, for `δ : DiagramOver (quotientOfRaw X.values) B`.
- **Saturation at a presentation.**
  `X.SaturatedAt B δ := ∀ p, FreePort δ p → ∀ t, X.Obligation t → ¬ Dual B (X.portLabel δ p) t`.
- **Invariance.** It is invariant under `DiagramOverIsomorphism`: free ports correspond by
  `freePort_iso_iff`, and isomorphisms keep star indices and positions. So it descends to
  `SourceDiagram` by `Quotient.liftOn` (`EnrichedObject.Saturated`). The proof is in the module,
  about 20 lines.
- **Classes.** `EnrichedClass X B := {d : RayInjectiveDiagram (quotientOfRaw X.values) B //
  X.Saturated B d.val ∧ d.val.correct2022}`. This is the library's `RayInjectiveCorrectSaturatedDiagram`
  with the saturation replaced.
- **Not maximality.** A free port may be linkable only to a support template, which has no star.
  Example 1 (`ex:enriched`): `[+e(a)]` cannot be extended, since its value is dual to no ray. Yet
  it is not saturated, since its label `+e(X)` is dual to `−e(b)`. The sanity lemmas check this.
- **For ι(Φ) it is the library's saturation.** This is the core of Prop `embedding`: the
  criterion `rayInjectiveSaturated_iff_freePort_not_linkable`, with the label at a port being its
  ray.

### 1.5 Entries and labelled entries

- **Presentations.** `EnrichedClass.Presentation κ` has a `DiagramOver`, `represents` and a
  principal solution: the library's `Presentation` fields, for the new class type. The library's
  structure is indexed by its own class type, so it cannot be reused directly.
- **Entries.** The entry is the values of the residual, as an `UnorderedAlphaStar`, that is,
  the library's output star. `κ.HasEntry s := ∃ P, ⟦P.residual.values⟧ = s`. The relational
  form chooses nothing and needs no `hMGU`. That every two presentations give one entry is the
  library's `output_variant` argument, for M1.
- **Labelled entries.**
  - A `LabelledStar` has a size, values and labels.
  - `LabelledStar.Iso` is a bijection of positions, one variable permutation for all values, and
    one variable permutation for each label separately: the paper's "joint renaming of values,
    independent renaming of each label, and reordering".
  - `κ.HasLabelledEntry s := ∃ P, P.residual.Iso s`.
- **The execution.**
  - `X.Entries B s := ∃ κ, κ.HasEntry s`.
  - ≃_E is `EntriesAgree`: the same sets of entries.
  - ≃_# is `CountsAgree`: for every entry, a bijection between the classes with that entry. The
    multiplicities are cardinals, finite or countable. A bijection is the reading that covers
    both.

### 1.6 ≈, ≈_set, (WF1), (WF2), Rig^x, Rig_pub(A,B)

- **The labelled star at an occurrence.** `X.starAt o` is the star's values with the labels at
  its positions.
- **≈ (`EnrichedObject.Equiv P`).** A bijection of occurrences, a `LabelledStar.Iso` at each,
  and `ObligationsAgree P`. The last says the non-inert obligations of each object are, up to
  renaming, non-inert obligations of the other.
- **≈_set (`SetEquiv P`).** Each labelled star of one object is `Iso` to some star of the other,
  and the obligations agree in the same way. ≈ and ≈_set depend on the private colours `P`,
  through inertness, as Def `ctx-equiv` does.
- **(WF1) and (WF2).**
  - (WF1): every label with a public head colour is a renaming of a template.
  - (WF2): no label with a colour in `P` is `Dual` for all colours to an obligation.
- **Admissible contexts and the contextual equivalences.**
  - `Admissible P W` asks objective values, (W1), and no colour of `P` in any value, label or
    template (`Avoids`).
  - ≡_E (`ContextEquivE`) and ≡_# (`ContextEquivN`) quantify over admissible `W`, with all colours
    selected.
- **Rig_pub(A,B) (`RigPub A B`).** For every class κ ∈ Cl_A(X), every presentation δ of κ, every
  automorphism α of δ (a `DiagramOverIsomorphism δ δ`), and every free port `p` whose label has a
  colour in `B` and none in `A`, `mapRayPort α.vertex p = p`.
  - The ∀-presentation form chooses nothing. It is equivalent to the paper's form, because
    automorphism groups of isomorphic representatives are conjugate.
  - It is T1's `RawConstellation.Rigid`, read on labels and with every class of `A`.
- **Rig^x is not defined now.** The reattachment δ′^α moves edge ends at residual vertices. In
  R2 its edges are value-dual only because principal solutions are invariant under automorphisms
  up to renaming. That is the fibre lemma of M7, so Rig^x is M7's first definition.

## 2. The decisive question

### 2.1 No literal instance

The library's execution maps a constellation and a selection to classes. Edges join rays that
are `Dual`. Equations are on the same rays, with colours erased. Saturation is maximality, which
on the ray-injective domain is "no free port linkable to a ray of the constellation"
(`rayInjectiveSaturated_iff_freePort_not_linkable`). The enriched execution differs in three
ways:
1. Edges read labels, and equations read values.
2. Saturation is relative to O(X), which contains support templates that label no star.
3. Saturation reads labels.

Encodings considered:
- **Labels in the signature.** A ray would have to carry both terms, and then `Dual` and the
  equations unify both, since the library reads one term per ray for both. No term-level
  encoding separates them.
- **The support as stars.** This is `Stub(Σ)` with a fresh colour `z ∈ B`.
  - It needs a colour that the fixed `σ` may not have.
  - It changes the diagrams, since stubs are vertices.
  - It is right only with `z` selected.
  - It rests on `thm:stubs`, "hand, reported (SPEC), not checked by the coordinator".
- **Labels as gadget stars.** `G_s`, `M_s` and a private colour `d_s` for each labelled star.
  - It needs infinitely many fresh colours for an infinite `L`.
  - It adds a private link to every class.
  - It rests on the gadget's Theorem 7.1, hand, reported.
- **The support as a parameter of the library's saturation.** No such parameter exists, and
  maximality cannot express templates without stars.

So enriched execution is not an instance. To make it one, the signature, the diagrams and two
unchecked theorems would all change, and T1's blocks would no longer act on the same diagrams.

### 2.2 R2: what stays and what changes

| Ingredient | Library | R2 | Change |
| --- | --- | --- | --- |
| Diagrams | `DiagramOver Ψ B`, edges `Dual B` on rays | the same, over `quotientOfRaw X.values`: edges `Dual B` on **values** | Paper: on labels. Same **correct** diagrams under objectivity and (W1), below. |
| Correctness | `correct2022`: underlying equations, one scope per vertex | unchanged, on values | none: the paper's "values of each vertex renamed apart" |
| Saturation | maximality (`RayInjectiveSaturated`) | `X.Saturated B`: no free port's **label** dual to an **obligation** | new; equal to the library's for ι(Φ) |
| Classes | `SourceDiagram` (iso classes keeping star indices and positions) | unchanged; `EnrichedClass` replaces `RayInjectiveCorrectSaturatedDiagram` | new subtype |
| Entries | output star (`outputRawStar`, `freePortOrder`, `OutputVariant`) | unchanged | labelled entries new |
| Gluing, decomposition | `Gluing`, `DiagramOver.decompose`, `PartPredicate` | unchanged | — |
| T1's blocks | `StarBlock`, `BlockExpansion` | construction reused; `expanded_saturated` not | saturation transfer new and simpler |

**The edge lemma (M1), assuming objective values and (W1).**
- **Value-dual implies label-dual.** Each value is an instance of its label, so `dual_of_subst`
  (the note's (F1)) applies. The labels have selected colours because (W1) keeps the head
  colour.
- **Label-dual and correct imply value-dual.** A correct diagram solves each edge's underlying
  equation in one scope per vertex. Renaming the two sides apart solves it too. The values have
  the labels' opposite head colours, so the erased equation gives full duality
  (`dual_prefix_of_erased_unifiable`; T1 uses the same pattern in `contractionEdge_dual`).

So R2 drops only incorrect label-dual diagrams with an edge whose values are not dual, which
never form classes. Saturation is a condition on the diagram itself and does not quantify over
extensions, so dropping them changes nothing.

**What R2 costs.**
- (i) The edge reading, and with it objectivity and (W1) as explicit hypotheses.
- (ii) A new saturation, with its own invariance, already proved.
- (iii) The class-level API, re-instantiated for `EnrichedClass`: presentations, one entry per
  class, chosen presentations, the residual constellation. That is about 200–300 lines, mostly
  copies of short proofs.
- (iv) T1's saturation lemmas (`blockDiagram_saturated`, `BlockExpansion.expanded_saturated`,
  `contraction_saturated`) are not reused. Their enriched analogues are easier: the same free
  ports, the same labels, the same obligations.

**R1, the literal alternative.** Build diagrams over the label constellation, with a separate
family of value equations. This is the paper word for word, but correctness, principal
solutions, actualisation, (F2) (`factor_substAcross`, `actualisation_factor`) and the entries
would all have to be rebuilt on a second constellation. It reuses less than R2 and buys nothing
for HA, whose classes are correct diagrams. **Not recommended.**

## 3. Proof map (R2)

Notation: S = Cl_B(Hide_A X ⊎ W), U = Cl_B(X ⊎ W). In `X ⊎ W`, X sits at the even indices and W
at the odd ones. In `Hide_A X ⊎ W`, the residual of κ sits at index `2·natCode κ`.

| Step of HA's proof | Reused as is | Generalised | New |
| --- | --- | --- | --- |
| Edge reading | `dual_of_subst`, `dual_prefix_of_erased_unifiable`, `ObjectiveRay`, `HasSelectedColour.subst` | — | label/value duality lemmas, labels of objective values objective |
| Step 0 (an A-edge lies in X) | `Dual`'s first two conjuncts | — | `Avoids.not_dual` (proved in the module) |
| Lemma 2.2 (an A-component is an A-class relative to O(X)) | `DiagramOver.PartPredicate` with `inPart` = edges dual for A on values, `decompositionPartOver`, `decompositionPart_rayInjective`, `decompositionPart_correct`, `decompositionPart_freePort_iff` | — | the component's enriched saturation: a port freed by cutting a non-A-edge has a value, hence a label, with no colour of A (objectivity, `OpClosed A`) |
| Lemma 2.3 (contraction) | `decompose`, `decompose_isomorphism`, `partIso`, `partOf_iso`; (F2) | T1's `StagedContraction` specific half: `ContractedStar` and the contracted solution, edges and correctness, rebuilt for residuals at `2·natCode κ`, with no `execVariant` (the residual is the presentation's own output) | saturation transfer (the same free ports, labels and obligations, with `O(Hide_A X ⊎ W) = O(X ⊎ W)`); the labelled entry |
| Lemma 2.4 (expansion) | `StarBlock`, `BlockExpansion.gluing`, `expanded`, `expanded_rayInjective`, `liftSolution_solves`, `expanded_correct`, `freePorts`, `blockPort`, `expansion_outputVariant` | blocks: κ's chosen presentation moved from A to B (`DependencyEdge.mono`) and onto even indices, like T1's `oddBlock`; one-vertex blocks at W's stars, like `evenBlock` | the expansion's enriched saturation; "δ′ has no A-edge" (by F1 and (W1) on labels, and the A-saturation of the hidden classes); `rayInjectiveExecution_expanded`'s analogue for `EnrichedClass` |
| Classes, round trip, onto (HA(1)) | `Gluing.isoPart`, `isoParts`, `isoLinks`, `exists_embedEdge_of_parts`, `BlockExpansion.gluingIsomorphism`, `expandedIsomorphism` (T1 Classes) | T1's `stagedExpansionClass_eq` and `StagedContraction.expansionContractionIsomorphism`, for the hidden blocks | the map on `EnrichedClass`, and HA(1) |
| Injectivity under Rig_pub (HA(3), sufficiency) | T1's plan: `classMapIsoBack`, `stagedBlock_port_rigid`, `stagedIsoOfExpansions`, with blocks found as A-components | `stagedExpansion_partOf_iff`, as "A-components are the copies" | only ports with colours in B∖A carry edges at residual vertices |
| Trees give Rig_pub | `not_dual_self` (the swap case), `IndexedRay.value_eq_of_position` | — | **a centre lemma for finite trees**: every automorphism fixes a vertex or flips an edge (not in the library) |
| Finitely many classes give trees (F3) | `DiagramOver.cyclicCover`, `cyclicCover_rayInjective`, `cyclicCover_correct`, `cyclicCover_freePort_iff`, `cyclicCover_vertexCount` | `cyclicCover_saturated`, for enriched saturation: lifted free ports keep their star index and position, hence their labels | — |
| Fibres and counts (HA(2)) | `DiagramOverIsomorphism.principalProblemSolution_transport`, `actualisation_outputEquivalent`, `OutputEquivalent.variant` | — | reattachments δ′^α; principal solutions invariant under automorphisms up to renaming; fibre = reattachment classes; **finitely many automorphisms of a finite diagram** (an enumeration of bijections of `Fin n`, no Fintype); **bijections between countably infinite sets of classes** (`natCode`, classical) |
| Necessity of Rig_pub (HA(3)) | `DiagramOver.single`, `ofList` | — | the probe context W_κ (no fresh constant is needed for non-injectivity, since star indices keep the probes apart); the probe diagram's correctness and saturation; the reattachment not isomorphic to it |

## 4. Milestones

Line estimates are for new code, calibrated on T1 (statements 380, expansion 1,540, contraction
2,485, classes 1,404).

| M | Content | Lines | After | Parallel with |
| --- | --- | --- | --- | --- |
| M0 | **This draft.** Definitions, HA(1)'s targets, HA(3)'s sufficiency, trees and finiteness clauses, sanity lemmas | 1,216 written (estimate was ~700): 551 for the definitions and targets, 665 for the sanity lemmas and Example `ex:enriched`(1) | — | — |
| M1 | Foundations: the edge lemmas; one entry per class (`output_variant` for `EnrichedClass`); `LabelledStar.Iso` an equivalence; union lookups and `O(X ⊎ Y)`; Prop `embedding`, all of it (classes, residuals, entries) | 500–800 | M0 | — |
| M2 | Hide's API: occurrences ↔ classes; residual ports, values and labels; `O(Hide_A X) = O(X)`; Hide keeps objectivity and (W1); Step 0; no A-edge over `Hide_A X ⊎ W` | 500–800 | M1 | — |
| M3 | Contraction (Lemmas 2.2, 2.3): A-components as a `PartPredicate`, their enriched saturation, contracted stars, solution, edges, correctness, saturation, entry and labelled entry | 900–1,400 | M2 | M4 |
| M4 | Expansion (Lemma 2.4): hidden and W blocks, `BlockExpansion`, saturation transfer, entries | 600–900 | M2 | M3 |
| M5 | Classes: exp well defined, round trip, onto; **HA(1)** | 700–1,100 | M3, M4 | — |
| M6 | Injectivity under Rig_pub; **HA(3) sufficiency**; trees give Rig_pub (centre lemma); finitely many classes give trees (covers) | 1,200–2,000 | M5 | M7, M9a |
| M7 | Reattachments; invariance of principal solutions under automorphisms; fibres; finiteness of automorphisms; countable bijections; **HA(2)** | 1,500–2,500 | M5 | M6, M9a |
| M8 | The probe and **HA(3) necessity** | 600–1,000 | M7 | M9b |
| M9a | On sets: Prop `enrichment-hiding`, Lemma `pruning`, ≈_set gives ≡_E, **cor:T7 and cor:N2 on sets**, **prop:union** | 900–1,400 | M5 | M6, M7 |
| M9b | On counts: ≈ gives ≡_#, T7 and N2 on counts, with Rig_pub and Rig^x | 300–600 | M6, M7 | M8 |
| M10 | Prop `coherence`, Lemma `support-after-hiding`, **thm:algebra** (i)–(vi) | 1,500–2,500 | M5, M7, M9a | — |

M0's sanity lemmas already give four small items of M1 and M2: `O(X ⊎ Y)`
(`obligation_union_iff`), `O(Hide_A X) = O(X)` (`obligation_hide_iff`), Hide's occurrences ↔
classes (`hideOccurrences`), and the classes of an object with no link (`unlinkedClasses`). The
M1 and M2 estimates are left as they were, since these items were small.

Order: M0, M1, M2, then M3 with M4, then M5, which completes HA(1). After M5, M6, M7 and M9a can
run in parallel, then M8 and M9b, then M10. For the user's decision:
- **HA(1) alone:** M1–M5, about 3,200–5,000 lines.
- **Adding Rig_pub's sufficiency (M6):** about 4,400–7,000.
- **All of HA:** M1–M8, about 6,500–10,500.
- **With the corollaries and the algebra:** about 9,000–15,000.

## 5. Risks

1. **The centre lemma for finite trees** (M6). Every automorphism of a finite tree fixes a vertex
   or flips an edge. The flip is excluded by `not_dual_self`. The library has no centre or
   centroid of a tree. The note's argument (CMP §1.3) is terse: "automorphisms preserve
   positions, hence labels, and the swap case needs Dual(ℓ, ℓ)". It needs the centre to apply.
   Estimate 300–600 lines.
2. **Finiteness of automorphism groups without Mathlib** (M7). Automorphisms are pairs of
   `IndexBijection`s. Listing them needs an enumeration of the functions `Fin n → Fin n` and of
   edge maps.
3. **Countable bijections** (M7). "If U_e is infinite, both are countably infinite" needs a
   bijection between infinite sets of classes coded by `natCode`, which is classical.
   `IndexBijection` has no Schröder–Bernstein.
4. **Invariance of principal solutions under automorphisms** (M7). The fibre lemma needs the
   value at α(k) to be a renaming of the value at k. The library transports principal solutions
   along isomorphisms (`principalProblemSolution_transport`, `actualisation_outputEquivalent`),
   so this is likely a composition of existing lemmas, but it is not proved.
5. **Choice.** Hide, Exh and `natCode` choose data with `Classical.choice`. The targets mention
   Hide, so their proofs will use it too. The other class notions choose nothing, but `#print
   axioms` still lists `Classical.choice` for every notion that mentions classes: the library's
   `SourceDiagram.correct2022` depends on it through its proof of invariance
   (`DiagramOverIsomorphism.equationsSolvable_iff`), as the library's own class type
   `RayInjectiveCorrectSaturatedDiagram` does. Only the notions on objects, rays and diagrams
   (saturation, `≈`, `≈_set`, `HidingHypotheses`) are free of it. Found with the statements
   module's axiom probe; this section said "choice-free" before.
6. **Aligned analogues** (M3–M5). T1 aligns classes on the raw constellation (`aligned`), and
   its contraction reads the stars of `rayInjectiveExecutionRaw` through `execVariant`. Hide's
   residuals are the chosen presentations' own outputs, which is simpler. But T1's staged-specific
   halves cannot be instantiated: they are rebuilt.
7. **Unused hypotheses.** HA(1)'s proof uses objectivity of X's and W's values, and (W1) for X.
   (W1) for W seems not to be used. The targets assume both, as the paper's "enriched object"
   does. The design flags this rather than dropping it.
8. **The fixed signature.** HA needs no fresh symbol: the probe's markers are unnecessary for
   non-injectivity. Three things outside HA do need fresh symbols: `thm:stubs` and the gadget
   need fresh colours, and the ≃_# failure at the probe context needs fresh constants.

## 6. Readings of the paper (ambiguities)

Each is recorded in the module's docstrings as well.

- **R-edge.** Edges are read on values. This gives the same correct diagrams as the paper's
  reading on labels, under objectivity and (W1) (§2.2). It is to be proved in M1.
- **R-W1.** "Same colour and polarity, or both uncoloured" is read on the head colour.
- **R-occurs.** "No colour of A occurs" in W is read as `¬ HasSelectedColour A` of every value,
  label and template: anywhere in the term, not only at the head.
- **R-objective.** "Throughout this section rays are objective" becomes objective values of X
  and W. Labels follow by (W1). Templates are not constrained: HA's proof does not use it.
- **R-inert.** In inertness, "dual" is read for all colours and "uncoloured" as no colour
  anywhere (§1.2).
- **R-public.** Σ_Ψ is the templates whose head colour is not in P. Uncoloured templates are not
  public, as the corrected Prop `enrichment-hiding` requires.
- **R-labelled-entry.** Labels are renamed independently position by position, and values
  jointly.
- **R-count.** ≃_# is read as a bijection of classes for each entry, and |S_e| ≥ |U_e| as the
  restriction of the surjection exp.
- **R-rig.** Rig_pub's "a colour in B∖A" is read on the label at the port (equal to the value's,
  by (W1)), as some colour of B and none of A.
- **R-finite.** "Cl_A(X) finite" means the classes lie in one list.
- **R-tree.** A class is a tree when no edge of a presentation lies on a cycle
  (`FiniteMultigraph.OnCycle`).
- **R-hide.** Hide's representative and port order are chosen. The paper fixes them, and every
  statement is invariant up to ≈, to prove in M2.
- **R-context.** An admissible context is an enriched object, with objective values and (W1),
  free of P anywhere.

No statement of the section was found false in this design. The three side statements that the
adversarial check refuted are already corrected in `paper-enriched.tex`, and the definitions
here follow the corrected text. The corrections are inertness for uncoloured templates, the
counting clause of `prop:coherence` per entry with finitely many classes, and idempotence up to
≈.

## 7. Decisions for the user

These choices change what the theorem says, not only how it is proved.

1. **R2 or R1.** R2 states HA over the library's diagrams with value-dual edges. It equals the
   paper only under objectivity and (W1), which become hypotheses. R1 is literal and costs
   perhaps 40% more. *Recommendation: R2.*
2. **HA's hypotheses in Lean.** Objective values of X and W, (W1) for X and W, `OpClosed A`,
   `OpClosed B`, A ⊆ B, W free of A anywhere, and `hMGU` (proved for every signature by the
   bridge). Should (W1) for W, which the proof seems not to use, stay as the paper's "enriched
   object"? *Recommendation: keep it until M5 shows whether it is used.*
3. **The form of HA(1).** Either the existence of an entry- and labelled-entry-preserving
   surjection S → U (T1's `StagedExpansionSurjective` style, the draft's target), or a theorem
   about the expansion itself. HA(2) and HA(3)'s necessity need the expansion as a definition, so
   the final statement should name it after M5. *Recommendation: existential now, the named map
   at M5.*
4. **Counts.** ≃_# as bijections of classes per entry, covering infinite multiplicities, or
   only finite multiplicities compared. *Recommendation: bijections, as the paper's cardinals.*
5. **Contexts.** Enriched admissible contexts, as the paper has them, with plain ones as ι(T).
   This decides whether ≡ is a congruence for union (thm:algebra(ii)). *Recommendation: enriched.*
6. **Scope.** HA(1) only (about 3,200–5,000 lines); HA(1) with Rig_pub's sufficiency (about
   4,400–7,000); all of HA (about 6,500–10,500); or with the corollaries and the algebra (about
   9,000–15,000).
7. **Choice in Hide.** Accept `Classical.choice` in Hide, as `rayInjectiveExecutionRaw` does.
   The alternative is to parametrise Hide by a family of presentations, which makes the
   statements choose nothing but makes them heavier; `#print axioms` would still list choice,
   through the library's correctness (item 5 of §5). *Recommendation: accept choice.*
8. **Readings R-inert, R-public and R-occurs** (§6). Each changes the statement of a side result
   (inertness, Prop `enrichment-hiding`, admissibility) if read otherwise.
