import Experiments.CaseTyped.ContextComposition

/-!
# R_c⁺: naturality, invariance and equivariance of the context specialization

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean the P2 follow-ups of the review of
#505 on HD4e's specialization (`CaseTyped.ContextSpecialization`; the H-track's HD4 record,
issuecomment-7327782545): its naturality under substitution, its invariance under a change of the
context's representative, and its equivariance under a renaming of the candidate's variables, each
stated at the level of equality that it proves. Its fixtures are in
`CaseTyped.ContextNaturalityCalibration`.

**What it proves.** Throughout, `p : Γ → A` is case-defined, `M` is a candidate at `A → B` with the
arrow shape star by star and `ContextOK p M`, `(Δ, w)` are HD4e's outputs along `p`
(`IsContextSpecialization`), and the specialization is the ground split
`groundSplit (genValues Γ) w`.
- *Naturality under substitution*, for case-defined `u : Δ → Γ` and every composite `E` of `u` then
  `p` (`CompositeExecution`):
  - *relationally* (`arrowRel_contextSpecialization_composite_iff`): the specialization along `E`
    relates `δ` to `z` iff `u` relates `δ` to some `γ` that the specialization along `p` relates to
    `z`. An equality of relations, `R_M ∘ R_p ∘ R_u` on both sides.
  - *pointwise, literally* (`isContextSpecialization_composite_eq`): at `(δ, γ)` in `R_u`, the
    specialized pattern along `E` at `δ` and its context are the ones along `p` at `γ`, equal as
    terms and as sort contexts.
  - *as constellations, literally* (`groundSplit_composite_eq`): the specialization along `E` is
    the one along `p` reindexed by `u`, `groundSplit (genValues Δ) (w ∘ ū)`, for any function `ū`
    reading `u` on the closed values of `Δ`. For every such `ū`, `(Δ ∘ ū, w ∘ ū)` are outputs
    along `E` (`isContextSpecialization_composite`), and one exists
    (`exists_valueMap_of_caseArrow`).
  - *operationally, up to `≃_c`* (`composite_contextSpecialization_naturality`): every composite of
    `u` then the specialization along `p` is R_c-shaped and a member, with the relation of the
    specialization along `E`, and `≃_c` to it; for `M` a per-star arrow with a star, it is `≃_c` to
    every composite of `E` then `M` (`composite_naturality_equivC`). All of it packaged:
    `contextSpecializationNaturality`.
- *Invariance under the context's representative*, for case-defined `p' ≃_c p`:
  `IsContextSpecialization` along `p` and along `p'` is one predicate
  (`isContextSpecialization_congr_equivC`), so the specialized patterns agree at every closed value
  and the two specializations are one constellation (`groundSplit_eq_of_equivC`), a literal equality
  of the canonical construction; whereas the composites with a per-star `M` along `p` and along `p'`
  are only `≃_c`, with one relation (`composite_equivC_of_equivC_context`).
- *Equivariance under renaming the candidate's variables* (`renameRawConstellation ν M`, each star
  `k` renamed by its own permutation `ν_k`): the arrow shape, typing, per-star arrows, admission,
  the relation and `ContextOK` do not see it (`arrowShape_renameRawConstellation`,
  `admitsInput_renameRawConstellation_iff`, `arrowRel_renameRawConstellation_iff`,
  `contextOK_renameRawConstellation_iff`, and their kin). The specialized output of a renamed star
  is the renamed output (`specializedOutput_renameRawConstellation`); so the specialized pattern of
  `ν · M` at `γ` is literally `ν_k` applied to `M`'s, `k` the star admitting `p(γ)`, with its
  context renamed (`isContextSpecialization_rename_eq`), and each specialized star is the renamed
  star (`groundStar_rename_eq`): an equality after the named renaming, not of the two patterns. The
  two specializations have one relation and are `≃_c` (`contextSpecialization_rename_equivC`); they
  are different constellations when the renaming moves a fresh output variable (the calibration's
  `contextSpecialization_rename_ctxFreshVar`).

**Source contract.**
- The review of #505, issuecomment-7339543221 (its P2): "naturality of specialization under
  substitution, first relationally and then pointwise equality of specialized patterns for fixed M.
  Prove invariance under context representative change and equivariance under candidate variable
  renaming; don't mistake literal canonical equality for general semantic equality."
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4d, l. 25: "For case-defined
  u:Δ→Γ, ContextOK(p,M) implies ContextOK(p∘u,M) by #496's relation theorem … It is independent of
  p's representative by D1-b; it cannot be independent of arbitrary unshaped M modulo existing
  EquivC (HD4a). Dependence on im(p) suffices for the validity predicate but not for the indexed
  term or substitution itself". HD4e, l. 31: "For ContextOK(p,M) and each closed γ choose its unique
  y selected by p's graph probes and unique k selected by the anchored probe. Match the guard π_k to
  y … replace just those variables in output t_k by their matched values, leaving fresh output
  variables unchanged."
- ES2022 Convention 2.5 as the library reads it (`renameRawConstellation`, `RawStar.Variant`): each
  star renamed by its own permutation of the variables.

**What is not claimed.**
- Literal equality where only `≃_c` holds: a composite is an execution and the specialization a
  construction, and a renamed specialization is a presentation of the other, not the same
  constellation.
- Naturality of `ContextOK` along arbitrary arrows (HD4d's locality is
  `CaseTyped.ContextSpecialization`'s), or anything for a candidate without the arrow shape. Nothing
  about comprehension, dependent types, substitution of dependent types or an internal contextual
  judgement: `ContextOK` stays the external predicate.
- No definition of Gate 0, and none of `ContextOK`, `IsContextSpecialization` or
  `SpecializedOutput`, is changed, and no target is.

**Choices made here.**
- *"Specialising along `p ∘ u`"* is along a composite `E` of `u` then `p`. `IsContextSpecialization`
  reads `E` through `R_E = R_p ∘ R_u` (Lemma A), so every composite gives the same predicate.
- *"Specialising along `p` and then substituting"* is read twice: as the specialization along `p`
  reindexed by `u` on closed values, a constellation, compared literally; and as a composite of `u`
  then the specialization along `p`, an execution, compared up to `≃_c`.
- *The value map `ū`* is any function reading `u` on `V_Δ`; one exists by choice
  (`exists_valueMap_of_caseArrow`), terms having no decidable equality to define it by cases.
- *A renaming* is the library's star-local `renameRawConstellation ν M`, a variable permutation per
  star. The specialized output's equivariance asks the input site case-typed, so that the guard's
  variables are sent to closed values, which a renaming fixes.

**Choice.** `Classical.choice` is used by `exists_valueMap_of_caseArrow` (it chooses `ū`); through
#496's Lemma A (`compositionLemmaA_holds`) by `isContextSpecialization_composite`,
`isContextSpecialization_composite_eq`, `groundSplit_composite_eq` and
`arrowRel_contextSpecialization_composite_iff`; through Lemma A without determinacy
(`composite_execution_shaped`) and D1-b (`equivC_iff_arrowRel`) by
`composite_contextSpecialization_naturality`, `composite_naturality_equivC` and
`contextSpecializationNaturality`; through D1-b by `isContextSpecialization_congr_equivC`,
`groundSplit_eq_of_equivC`, `composite_equivC_of_equivC_context` and
`contextSpecialization_rename_equivC`. The renaming lemmas,
`specializedOutput_renameRawConstellation`,
`groundStar_rename_of_ground`, `isContextSpecialization_rename_eq` and `groundStar_rename_eq` use
none.

**Ledger** (plan §4). Scope: base. Generated here: `isContextSpecialization_composite_eq`,
`groundSplit_composite_eq`, `arrowRel_contextSpecialization_composite_iff` and
`contextSpecializationNaturality` (G1.rel, given S0.*, S1.wire);
`composite_contextSpecialization_naturality`, `composite_naturality_equivC` and
`composite_equivC_of_equivC_context` (G1.eqc, given S0.*, S1.wire); `groundSplit_eq_of_equivC` and
`contextSpecialization_rename_equivC` (G1.eqc, given S0.*); `isContextSpecialization_rename_eq` and
`groundStar_rename_eq` (G1.rel, given S0.*); each with the HD4 record. Support: the value map, the
reindexed outputs, the invariance of the predicate and the renaming lemmas on shape, admission,
relation and `ContextOK` (S0.sequent); the renamed rays, stars and specialized outputs (S0.pres);
typing under a renaming and a renamed star's variables (S0.universe); a renamed term's variables
(S0.sorts). Supplied here: nothing.

**Imports.** `CaseTyped.ContextComposition`, for `composite_contextSpecialization_equivC`; through
it `CaseTyped.ContextSpecialization` (`ContextOK`, `IsContextSpecialization`, `SpecializedOutput`,
`guardSubst`, `exists_isContextSpecialization`, `isContextSpecialization_unique`,
`groundSplit_eq_of_isContextSpecialization`, `arrowRel_contextSpecialization_iff`,
`rcShaped_contextSpecialization`, `arrowSequent_contextSpecialization`,
`contextOK_of_compositeExecution`, `contextOK_congr_equivC`, `specializedOutput_unique`,
`admitsInput_of_specializedOutput`), `CaseTyped.Composition` (`compositionLemmaA_holds`,
`composite_execution_shaped`), `CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`,
`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`), `CaseTyped.DeterminacyCriterion`
(`caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`), `CaseTyped.ErasureInvariance`
(`RayTyped.rename`, `eq_siteRay_of_rename`, `exists_of_hasVar_rename`), `CaseTyped.Grounding`
(`starVars`, `mem_starVars`, `ground_of_isValue`), `CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`), `CaseTyped.Realisation` (`groundSplit`, `groundStar`),
`CaseTyped.PointBiorthogonals` (`genValues`, `mem_genValues_iff`), `CaseTyped.InternalCompleteness`
(`exists_occurs_of_rcShaped`), `CaseTyped.ArrowPlacement` (`ArrowShape`, `PerStarArrow`,
`arrowShape_of_rcShaped`, `arrowLocation_isCaseTyped`) and the library's `renameRawConstellation`,
`renameRawStar`, `renameRawConstellation_symm`, `VariablePermutation`, `Term.subst_rename` and
`SourceDualDescent.rename_subst`. It imports no calibration module;
`CaseTyped.ContextNaturalityCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Naturality under substitution -/

section Naturality

variable {κ : Nat → Option (CaseSort genSignature.Base)} {d g a b : Nat}
  {D G A B : CaseSort genSignature.Base} {u p M E : RawConstellation signature}
  {Δ : Term signature → SortCtx genSignature} {w : Term signature → Term signature}

/-- **A case-defined arrow read as a function on closed values** (support; ledger S0.sequent): for a
case-defined `u : Δ → Γ`, some function `ū` sends every closed value of `Δ` to a value that `u`
relates it to (IC6: a member is exhaustive, so `R_u` is total). Chosen with `Classical.choice`:
terms have no decidable equality to define it by cases. It is unique on `V_Δ`
(`caseArrow_functional`). -/
theorem exists_valueMap_of_caseArrow (hd : κ d = some D) (hg : κ g = some G)
    (hu : CaseArrow κ d g u) :
    ∃ ū : Term signature → Term signature, ∀ δ ∈ genValues D,
      ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ) := by
  classical
  have htot : ∀ δ, ∃ γ, δ ∈ genValues D →
      ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ := by
    intro δ
    by_cases hδ : δ ∈ genValues D
    · obtain ⟨γ, hγ⟩ := (exhaustiveAt_iff_arrowRel
        (arrowShape_of_rcShaped hd hg hu.1.toRcShaped)).mp
        ((arrowSequent_iff_exhaustiveAt hd hg hu.1.toRcShaped).mp hu.2) δ (mem_genValues_iff.mp hδ)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨δ, fun h => absurd h hδ⟩
  exact ⟨fun δ => Classical.choose (htot δ), fun δ hδ => Classical.choose_spec (htot δ) hδ⟩

/-- **The outputs of the specialization along `p`, read along `u`, specialize along every composite
of `u` then `p`** (support; ledger S0.sequent): for case-defined `u : Δ → Γ` and `p : Γ → A`, HD4e's
outputs `(Δ, w)` along `p` and a function `ū` reading `u` on the closed values of `Δ`, the outputs
`δ ↦ (Δ (ū δ), w (ū δ))` are HD4e's along every composite `E`: the pair `(ū δ, y)` of `R_p` that
`w (ū δ)` is specialized at gives the pair `(δ, y)` of `R_E = R_p ∘ R_u` (Lemma A,
`compositionLemmaA_holds`). No `ContextOK` is used here. -/
theorem isContextSpecialization_composite (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {ū : Term signature → Term signature}
    (hū : ∀ δ ∈ genValues D,
      ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ)) :
    IsContextSpecialization κ d a b D E M (fun δ => Δ (ū δ)) (fun δ => w (ū δ)) := by
  have hrelE := ((compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE).2
  intro δ hδ
  have hγ : ū δ ∈ genValues G := mem_genValues_iff.mpr (isValue_of_arrowRel
    (arrowLocation_sortAt_input.trans hd) (arrowLocation_sortAt_output.trans hg) (hū δ hδ)).2
  obtain ⟨y, k, hpy, hspec⟩ := hw (ū δ) hγ
  exact ⟨y, k, (hrelE δ y).mpr ⟨ū δ, hū δ hδ, hpy⟩, hspec⟩

/-- **Naturality, pointwise: the specialized pattern at `δ` along `p ∘ u` is literally the one at
`u(δ)` along `p`** (generated; ledger G1.rel, given S0.*, S1.wire; the review of #505, P2: "then
pointwise equality of specialized patterns for fixed M"): for case-defined `u : Δ → Γ` and
`p : Γ → A`, `M` with the arrow shape star by star and `ContextOK p M`, every composite `E` of `u`
then `p`, and any outputs `(Δ, w)` of HD4e's specialization along `p` and `(Δ', w')` along `E`: at
every closed value `δ` of `Δ` and `(δ, γ)` in `R_u`, `Δ' δ = Δ γ` and `w' δ = w γ`, equalities of
sort contexts and of terms. `E` relates `δ` to the one `y` that `p` relates `γ` to (Lemma A,
`R_u` and `R_p` functional), one star of `M` admits `y` (`ContextOK`), and `t_{k,y}` with its
context is fixed by `k` and `y` (`specializedOutput_unique`). -/
theorem isContextSpecialization_composite_eq (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ d a b D E M Δ' w') :
    ∀ δ ∈ genValues D, ∀ γ,
      ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ →
        Δ' δ = Δ γ ∧ w' δ = w γ := by
  have hrelE := ((compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE).2
  intro δ hδ γ hδγ
  obtain ⟨y, k, hEy, hspec'⟩ := hw' δ hδ
  obtain ⟨γ₀, hδγ₀, hpy⟩ := (hrelE δ y).mp hEy
  have hγγ : γ₀ = γ := (caseArrow_functional hd hg hu).2.2 δ γ₀ γ hδγ₀ hδγ
  rw [hγγ] at hpy
  have hγ : γ ∈ genValues G := mem_genValues_iff.mpr (isValue_of_arrowRel
    (arrowLocation_sortAt_input.trans hd) (arrowLocation_sortAt_output.trans hg) hδγ).2
  obtain ⟨y₁, k₁, hpy₁, hspec⟩ := hw γ hγ
  have hyy : y₁ = y := (caseArrow_functional hg ha hp).2.2 γ y₁ y hpy₁ hpy
  rw [hyy] at hspec
  obtain ⟨k₀, -, huniq⟩ := hok γ y hpy
  have hkk : k₁ = k := (huniq k₁ (admitsInput_of_specializedOutput hspec)).trans
    (huniq k (admitsInput_of_specializedOutput hspec')).symm
  rw [hkk] at hspec
  exact specializedOutput_unique hM hspec' hspec

/-- **Naturality, literally: the specialization along `p ∘ u` is the specialization along `p`
reindexed by `u`** (generated; ledger G1.rel, given S0.*, S1.wire): under the hypotheses of
`isContextSpecialization_composite_eq`, for every function `ū` reading `u` on the closed values of
`Δ`, the ground split along `E` equals, as a constellation, the ground split over `V_Δ` whose star
at
`δ` carries `w (ū δ)`: `groundSplit (genValues Δ) w' = groundSplit (genValues Δ) (w ∘ ū)`. Its
guards stay the closed values of `Δ`; only the outputs are read along `u`. -/
theorem groundSplit_composite_eq (hd : κ d = some D) (hg : κ g = some G) (ha : κ a = some A)
    (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ d a b D E M Δ' w') {ū : Term signature → Term signature}
    (hū : ∀ δ ∈ genValues D,
      ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ)) :
    groundSplit (genValues D) w' = groundSplit (genValues D) (fun δ => w (ū δ)) := by
  unfold groundSplit
  rw [List.map_congr_left fun δ hδ => by
    rw [(isContextSpecialization_composite_eq hd hg ha hu hp hM hok hE hw hw' δ hδ (ū δ)
      (hū δ hδ)).2]]

/-- **Naturality, relationally: the relation of the specialization along `p ∘ u` is that of the
specialization along `p`, after `R_u`** (generated; ledger G1.rel, given S0.*, S1.wire; the review
of #505, P2: "naturality of specialization under substitution, first relationally"): under the
hypotheses of `isContextSpecialization_composite_eq`, the ground split along `E` relates `δ` to
`z` iff `u` relates `δ` to some `γ` that the ground split along `p` relates to `z`. Both relations
are `R_M ∘ R_p ∘ R_u` (`arrowRel_contextSpecialization_iff`, Lemma A); `E` is case-defined and
`ContextOK E M` holds (`contextOK_of_compositeExecution`). An equality of relations, not of
constellations. -/
theorem arrowRel_contextSpecialization_composite_iff (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ d a b D E M Δ' w') (δ z : Term signature) :
    ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues D) w') δ z ↔
      ∃ γ, ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ ∧
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues G) w) γ z := by
  obtain ⟨hEc, hrelE⟩ := (compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE
  rw [arrowRel_contextSpecialization_iff hd ha hb hEc hM
    (contextOK_of_compositeExecution hd hg ha hu hp hok hE) hw']
  constructor
  · rintro ⟨y, hEy, hMyz⟩
    obtain ⟨γ, hδγ, hpy⟩ := (hrelE δ y).mp hEy
    exact ⟨γ, hδγ, (arrowRel_contextSpecialization_iff hg ha hb hp hM hok hw γ z).mpr
      ⟨y, hpy, hMyz⟩⟩
  · rintro ⟨γ, hδγ, hγz⟩
    obtain ⟨y, hpy, hMyz⟩ := (arrowRel_contextSpecialization_iff hg ha hb hp hM hok hw γ z).mp hγz
    exact ⟨y, (hrelE δ y).mpr ⟨γ, hδγ, hpy⟩, hMyz⟩

/-- **Naturality, operationally: every composite of `u` then the specialization along `p` is `≃_c`
to the specialization along `p ∘ u`** (generated; ledger G1.eqc, given S0.*, S1.wire): under the
hypotheses of `isContextSpecialization_composite_eq`, every composite `F` of `u` then the ground
split along `p` (the cut at `Γ`) is R_c-shaped, a member of `⊢ Δ^⊥, B`, and has the relation of
the ground split along `E`; so the two are `≃_c` (D1-b, `equivC_iff_arrowRel`). `F` is an execution
and the ground split a construction: they are compared, not identified. Lemma A without
determinacy (`composite_execution_shaped`) gives `F`'s shape and relation, `u` being case-defined
and the ground split an R_c-shaped member (`rcShaped_contextSpecialization`,
`arrowSequent_contextSpecialization`). -/
theorem composite_contextSpecialization_naturality (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ d a b D E M Δ' w') {F : RawConstellation signature}
    (hF : CompositeExecution g u (groundSplit (genValues G) w) F) :
    RcShaped κ (arrowPlacement d b) F ∧ arrowSequent κ d b F ∧
      (∀ δ z, ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1) F δ z ↔
        ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues D) w') δ z) ∧
      EquivC (arrowLocation κ d b) F (groundSplit (genValues D) w') := by
  obtain ⟨ρ₀, ρ₁, hρ, hFx⟩ := hF
  obtain ⟨hFrc, hFm, hFrel⟩ := composite_execution_shaped hρ hd hg hb hu.1.toRcShaped hu.2
    (caseArrow_functional hd hg hu).2.2 (rcShaped_contextSpecialization hg ha hb hM hw)
    (arrowSequent_contextSpecialization hg ha hb hM hw) hFx
  have hrel : ∀ δ z, ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1) F δ z ↔
      ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues D) w') δ z := fun δ z =>
    (hFrel δ z).trans
      (arrowRel_contextSpecialization_composite_iff hd hg ha hb hu hp hM hok hE hw hw' δ z).symm
  have hgs' := rcShaped_contextSpecialization hd ha hb hM hw'
  exact ⟨hFrc, hFm, hrel, (equivC_iff_arrowRel SortOracle.gen hd hb hFrc hgs'
    (exists_occurs_of_rcShaped hFrc) (exists_occurs_of_rcShaped hgs')).mpr hrel⟩

/-- **The naturality square closes operationally** (generated; ledger G1.eqc, given S0.*, S1.wire):
for case-defined `u : Δ → Γ` and `p : Γ → A`, a per-star arrow `M : A → B` with a star and
`ContextOK p M`, and HD4e's outputs `w` along `p`, every composite `F` of `u` then the ground split
along `p` is `≃_c` to every composite `E'` of `E` then `M`, for every composite `E` of `u` then `p`:
`u ; (p ; M)ˢᵖᵉᶜ ≃_c (u ; p) ; M`. Both are `≃_c` to the ground split along `E`
(`composite_contextSpecialization_naturality`, and `composite_contextSpecialization_equivC` with
`ContextOK E M`); the outputs along `E` are chosen (`exists_isContextSpecialization`). Only `≃_c`
is claimed: the two are different executions. -/
theorem composite_naturality_equivC (hd : κ d = some D) (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {F E' : RawConstellation signature}
    (hF : CompositeExecution g u (groundSplit (genValues G) w) F)
    (hE' : CompositeExecution a E M E') : EquivC (arrowLocation κ d b) F E' := by
  have hEc := ((compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE).1
  have hokE := contextOK_of_compositeExecution hd hg ha hu hp hok hE
  obtain ⟨Δ', w', hw'⟩ := exists_isContextSpecialization hd ha hEc hM.shape hokE
  obtain ⟨-, -, -, hF'⟩ :=
    composite_contextSpecialization_naturality hd hg ha hb hu hp hM.shape hok hE hw hw' hF
  obtain ⟨-, -, -, hE''⟩ := composite_contextSpecialization_equivC hd ha hb hEc hM hMne hokE hw' hE'
  exact hF'.trans hE''.symm

/-- **Naturality of HD4e's specialization under substitution, at each level of equality**
(generated; ledger G1.rel, given S0.*, S1.wire; the review of #505, P2: "naturality of
specialization under substitution, first relationally and then pointwise equality of specialized
patterns for fixed M"): for case-defined `u : Δ → Γ` and `p : Γ → A`, `M` with the arrow shape star
by star and `ContextOK p M`, any outputs `(Δ, w)` along `p`, and every composite `E` of `u` then
`p`:
- `ContextOK E M` (HD4d, `contextOK_of_compositeExecution`);
- a function `ū` reading `u` on `V_Δ` exists (`exists_valueMap_of_caseArrow`, by choice), and for
  every one, `(Δ ∘ ū, w ∘ ū)` are outputs along `E` (`isContextSpecialization_composite`);
- for any outputs `(Δ', w')` along `E`:
  - *relationally*, the ground split along `E` relates `δ` to `z` iff `u` relates `δ` to some `γ`
    that the ground split along `p` relates to `z`;
  - *pointwise, literally*, `Δ' δ = Δ γ` and `w' δ = w γ` at every `(δ, γ)` in `R_u`;
  - *literally*, the ground split along `E` is the one along `p` reindexed by any `ū`;
  - *up to `≃_c`*, every composite of `u` then the ground split along `p` is `≃_c` to it, with one
    relation; they are an execution and a construction, so no more is claimed. -/
theorem contextSpecializationNaturality (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (hE : CompositeExecution g u p E) (hw : IsContextSpecialization κ g a b G p M Δ w) :
    ContextOK κ d a b E M ∧
      (∃ ū : Term signature → Term signature, ∀ δ ∈ genValues D,
        ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ)) ∧
      (∀ ū : Term signature → Term signature, (∀ δ ∈ genValues D,
          ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ)) →
        IsContextSpecialization κ d a b D E M (fun δ => Δ (ū δ)) (fun δ => w (ū δ))) ∧
      ∀ (Δ' : Term signature → SortCtx genSignature) (w' : Term signature → Term signature),
        IsContextSpecialization κ d a b D E M Δ' w' →
        (∀ δ z, ArrowRel genSignature (arrowLocation κ d b) (rootSite 0) (rootSite 1)
            (groundSplit (genValues D) w') δ z ↔
          ∃ γ, ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ ∧
            ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
              (groundSplit (genValues G) w) γ z) ∧
        (∀ δ ∈ genValues D, ∀ γ,
          ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ →
            Δ' δ = Δ γ ∧ w' δ = w γ) ∧
        (∀ ū : Term signature → Term signature, (∀ δ ∈ genValues D,
            ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ (ū δ)) →
          groundSplit (genValues D) w' = groundSplit (genValues D) (fun δ => w (ū δ))) ∧
        ∀ F, CompositeExecution g u (groundSplit (genValues G) w) F →
          EquivC (arrowLocation κ d b) F (groundSplit (genValues D) w') :=
  ⟨contextOK_of_compositeExecution hd hg ha hu hp hok hE, exists_valueMap_of_caseArrow hd hg hu,
    fun _ hū => isContextSpecialization_composite hd hg ha hu hp hE hw hū,
    fun _ _ hw' => ⟨arrowRel_contextSpecialization_composite_iff hd hg ha hb hu hp hM hok hE hw hw',
      isContextSpecialization_composite_eq hd hg ha hu hp hM hok hE hw hw',
      fun _ hū => groundSplit_composite_eq hd hg ha hu hp hM hok hE hw hw' hū,
      fun _ hF => (composite_contextSpecialization_naturality hd hg ha hb hu hp hM hok hE hw hw'
        hF).2.2.2⟩⟩

end Naturality

/-! ## Invariance under the context's representative -/

section Invariance

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p p' M : RawConstellation signature}
  {Δ : Term signature → SortCtx genSignature} {w : Term signature → Term signature}

/-- **HD4e's outputs along `p` are its outputs along any `p' ≃_c p`** (support; ledger S0.sequent):
for case-defined `p` and `p'` with `p ≃_c p'`, `IsContextSpecialization` reads `p` through its
relation only, and the relations are equal (D1-b, `equivC_iff_arrowRel`). The same predicate on
`(Δ, w)`, not merely equivalent outputs. -/
theorem isContextSpecialization_congr_equivC (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hp' : CaseArrow κ g a p')
    (h : EquivC (arrowLocation κ g a) p p') :
    IsContextSpecialization κ g a b G p M Δ w ↔ IsContextSpecialization κ g a b G p' M Δ w := by
  have hrel := (equivC_iff_arrowRel SortOracle.gen hg ha hp.1.toRcShaped hp'.1.toRcShaped
    (exists_occurs_of_rcShaped hp.1.toRcShaped) (exists_occurs_of_rcShaped hp'.1.toRcShaped)).mp h
  refine forall_congr' fun γ => imp_congr_right fun _ => exists_congr fun y =>
    exists_congr fun k => ?_
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨(hrel γ y).mp h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨(hrel γ y).mpr h₁, h₂⟩⟩

/-- **Invariance: the specialization along `p` is literally the specialization along any
`p' ≃_c p`**
(generated; ledger G1.eqc, given S0.*; the review of #505, P2: "Prove invariance under context
representative change"): for case-defined `p` and `p'` with `p ≃_c p'`, `M` with the arrow shape
star by star and `ContextOK p M`, and any outputs `(Δ, w)` along `p` and `(Δ', w')` along `p'`, the
contexts and the specialized patterns agree at every closed value of `Γ`, and the two ground
splits are one constellation. This literal equality holds because the construction reads `p`
through `R_p` alone (`isContextSpecialization_congr_equivC`) and its outputs are unique on `V_Γ`
(`isContextSpecialization_unique`); it is an equality of the canonical construction, not of `p`
and `p'`, which are only `≃_c`. -/
theorem groundSplit_eq_of_equivC (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hp' : CaseArrow κ g a p')
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hok : ContextOK κ g a b p M)
    (h : EquivC (arrowLocation κ g a) p p') {Δ' : Term signature → SortCtx genSignature}
    {w' : Term signature → Term signature} (hw : IsContextSpecialization κ g a b G p M Δ w)
    (hw' : IsContextSpecialization κ g a b G p' M Δ' w') :
    (∀ γ ∈ genValues G, Δ γ = Δ' γ ∧ w γ = w' γ) ∧
      groundSplit (genValues G) w = groundSplit (genValues G) w' := by
  have hw'p := (isContextSpecialization_congr_equivC hg ha hp hp' h).mpr hw'
  exact ⟨isContextSpecialization_unique hg ha hp hM hok hw hw'p,
    groundSplit_eq_of_isContextSpecialization hg ha hp hM hok hw hw'p⟩

/-- **Invariance, operationally: the composites along `p` and along `p' ≃_c p` are `≃_c`, not
equal** (generated; ledger G1.eqc, given S0.*, S1.wire; the review of #505, P2: "don't mistake
literal canonical equality for general semantic equality"): for case-defined `p ≃_c p'`, a per-star
arrow `M` with a star and `ContextOK p M`, every composite `E` of `p` then `M` and every composite
`E'` of `p'` then `M` have one relation and are `≃_c`: both are `≃_c` to the one ground split of
`groundSplit_eq_of_equivC` (`composite_contextSpecialization_equivC`, with `ContextOK p' M` by
`contextOK_congr_equivC`). `E` and `E'` are executions of different cuts; only `≃_c` is claimed.
For a candidate that is no case-defined arrow, so outside `compositionCongr`. -/
theorem composite_equivC_of_equivC_context (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hp' : CaseArrow κ g a p')
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    (h : EquivC (arrowLocation κ g a) p p') {E E' : RawConstellation signature}
    (hE : CompositeExecution a p M E) (hE' : CompositeExecution a p' M E') :
    (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E' γ z) ∧
      EquivC (arrowLocation κ g b) E E' := by
  have hok' := (contextOK_congr_equivC hg ha hp hp' h).mp hok
  obtain ⟨Δ₀, w₀, hw₀⟩ := exists_isContextSpecialization hg ha hp hM.shape hok
  have hw₀' := (isContextSpecialization_congr_equivC hg ha hp hp' h).mp hw₀
  obtain ⟨-, -, hrel, heq⟩ := composite_contextSpecialization_equivC hg ha hb hp hM hMne hok hw₀ hE
  obtain ⟨-, -, hrel', heq'⟩ :=
    composite_contextSpecialization_equivC hg ha hb hp' hM hMne hok' hw₀' hE'
  exact ⟨fun γ z => (hrel γ z).trans (hrel' γ z).symm, heq.trans heq'.symm⟩

end Invariance

/-! ## Equivariance under renaming the candidate's variables

A renaming of `M`'s variables is the library's star-local renaming by permutations,
`renameRawConstellation ν M` (ES2022 Convention 2.5, `CaseTyped`'s `RawStar.Variant`): each star
`k` renamed by its own permutation `ν k`. -/

section Renaming

variable {S : SortSignature} {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  (ν : Nat → VariablePermutation)

/-- **The star `k` of a renamed constellation** (support; ledger S0.pres). -/
theorem renameRawConstellation_apply (k : Nat) :
    renameRawConstellation ν M k = (M k).map (renameRawStar (ν k)) := rfl

/-- **The rays of a renamed constellation are the renamed rays** (support; ledger S0.pres). -/
theorem rayRef_renameRawConstellation (k p : Nat) :
    (renameRawConstellation ν M).rayRef k p = (M.rayRef k p).map (Term.rename (ν k).forward) := by
  cases hk : M k with
  | none =>
      have h₁ : renameRawConstellation ν M k = none := by
        rw [renameRawConstellation_apply, hk]
        rfl
      unfold RawConstellation.rayRef
      rw [h₁, hk]
      rfl
  | some s =>
      have h₁ : renameRawConstellation ν M k = some (renameRawStar (ν k) s) := by
        rw [renameRawConstellation_apply, hk]
        rfl
      rw [rayRef_eq_rayAt h₁, rayRef_eq_rayAt hk]
      unfold starRayAt
      by_cases hp : p < s.1
      · rw [dite_eq_left (show p < (renameRawStar (ν k) s).1 from hp), dite_eq_left hp]
        rfl
      · rw [dite_eq_right (show ¬ p < (renameRawStar (ν k) s).1 from hp), dite_eq_right hp]
        rfl

/-- **A renamed constellation has its stars where the constellation has them** (support; ledger
S0.pres). -/
theorem occurs_renameRawConstellation_iff {k : Nat} :
    Occurs (renameRawConstellation ν M) k ↔ Occurs M k := by
  unfold Occurs
  rw [renameRawConstellation_apply, Option.isSome_map]

/-- **Renaming keeps the arrow shape** (support; ledger S0.sequent): signs and sites are kept, ray
by ray. -/
theorem arrowShape_renameRawConstellation (hM : ArrowShape i o M) :
    ArrowShape i o (renameRawConstellation ν M) where
  sign h := by
    rw [rayRef_renameRawConstellation] at h
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    rw [eq_siteRay_of_rename he] at hr
    exact hM.sign hr
  input k hk := by
    obtain ⟨p, π, hp⟩ := hM.input k ((occurs_renameRawConstellation_iff ν).mp hk)
    exact ⟨p, Term.rename (ν k).forward π, by rw [rayRef_renameRawConstellation, hp]; rfl⟩
  output k hk := by
    obtain ⟨p, t, hp⟩ := hM.output k ((occurs_renameRawConstellation_iff ν).mp hk)
    exact ⟨p, Term.rename (ν k).forward t, by rw [rayRef_renameRawConstellation, hp]; rfl⟩
  uniq h h' := by
    rw [rayRef_renameRawConstellation] at h h'
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp h'
    rw [eq_siteRay_of_rename he] at hr
    rw [eq_siteRay_of_rename he'] at hr'
    exact hM.uniq hr hr'

/-- **Renaming keeps typing** (support; ledger S0.universe): each star under its context renamed
(`RayTyped.rename`). -/
theorem typed_renameRawConstellation (hM : Typed S L M) :
    Typed S L (renameRawConstellation ν M) := by
  intro k s' hs'
  rw [renameRawConstellation_apply] at hs'
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨Γ, hΓ⟩ := hM k s hs
  exact ⟨fun z => Γ ((ν k).backward z), fun j => (hΓ j).rename (ν k)⟩

/-- **Renaming keeps a per-star arrow** (support; ledger S0.sequent): its support, typing and
shape. -/
theorem perStarArrow_renameRawConstellation {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    (hM : PerStarArrow κ a b M) : PerStarArrow κ a b (renameRawConstellation ν M) := by
  obtain ⟨N, hN⟩ := hM.support
  exact ⟨⟨N, fun k hk => hN k ((occurs_renameRawConstellation_iff ν).mp hk)⟩,
    typed_renameRawConstellation ν hM.typed, arrowShape_renameRawConstellation ν hM.shape⟩

/-- **A renamed star admits what the star admits** (support; ledger S0.sequent): the context and
the closed substitution are renamed with the variables. -/
theorem admitsInput_renameRawConstellation_of {x : Term signature} {k : Nat}
    (h : AdmitsInput S L i M x k) : AdmitsInput S L i (renameRawConstellation ν M) x k := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, θ, hθ, hx⟩ := h
  refine ⟨renameRawStar (ν k) s, fun z => Γ ((ν k).backward z), p, Term.rename (ν k).forward π,
    by rw [renameRawConstellation_apply, hs]; rfl, fun j => (hΓ j).rename (ν k), ?_,
    fun z => θ ((ν k).backward z), fun z τ hz => hθ _ τ hz, ?_⟩
  · show Term.rename (ν k).forward (s.2 p) = _
    rw [hp]
    rfl
  · rw [Term.subst_rename]
    simp only [(ν k).leftInv]
    exact hx

/-- **Admission does not see a renaming** (support; ledger S0.sequent): the converse renames back
(`renameRawConstellation_symm`). -/
theorem admitsInput_renameRawConstellation_iff {x : Term signature} {k : Nat} :
    AdmitsInput S L i (renameRawConstellation ν M) x k ↔ AdmitsInput S L i M x k := by
  refine ⟨fun h => ?_, admitsInput_renameRawConstellation_of ν⟩
  have h' := admitsInput_renameRawConstellation_of (fun k => (ν k).symm) h
  rwa [renameRawConstellation_symm] at h'

/-- **A renamed constellation realises the pairs the constellation realises** (support; ledger
S0.sequent). -/
theorem arrowRel_renameRawConstellation_of {x y : Term signature} (h : ArrowRel S L i o M x y) :
    ArrowRel S L i o (renameRawConstellation ν M) x y := by
  obtain ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩ := h
  refine ⟨k, renameRawStar (ν k) s, fun z => Γ ((ν k).backward z),
    by rw [renameRawConstellation_apply, hs]; rfl, fun j => (hΓ j).rename (ν k), p, q,
    Term.rename (ν k).forward π, Term.rename (ν k).forward t, ?_, ?_,
    fun z => σ ((ν k).backward z), fun z τ hz => hσ _ τ hz, ?_, ?_⟩
  · show Term.rename (ν k).forward (s.2 p) = _
    rw [hp]
    rfl
  · show Term.rename (ν k).forward (s.2 q) = _
    rw [hq]
    rfl
  · rw [Term.subst_rename]
    simp only [(ν k).leftInv]
  · rw [Term.subst_rename]
    simp only [(ν k).leftInv]

/-- **The relation does not see a renaming** (support; ledger S0.sequent). -/
theorem arrowRel_renameRawConstellation_iff {x y : Term signature} :
    ArrowRel S L i o (renameRawConstellation ν M) x y ↔ ArrowRel S L i o M x y := by
  refine ⟨fun h => ?_, arrowRel_renameRawConstellation_of ν⟩
  have h' := arrowRel_renameRawConstellation_of (fun k => (ν k).symm) h
  rwa [renameRawConstellation_symm] at h'

/-- **`ContextOK` does not see a renaming of the candidate** (support; ledger S0.sequent). -/
theorem contextOK_renameRawConstellation_iff {κ : Nat → Option (CaseSort S.Base)} {g a b : Nat}
    {p : RawConstellation signature} :
    ContextOK κ g a b p (renameRawConstellation ν M) ↔ ContextOK κ g a b p M := by
  unfold ContextOK
  simp only [admitsInput_renameRawConstellation_iff]

/-- **The variables of a renamed star** (support; ledger S0.universe): `x` is one iff `ρ⁻¹ x` is a
variable of the star. -/
theorem mem_starVars_renameRawStar (ρ : VariablePermutation) (s : RawStar signature) (x : Nat) :
    x ∈ starVars (renameRawStar ρ s) ↔ ρ.backward x ∈ starVars s := by
  rw [mem_starVars, mem_starVars]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨y, hy, rfl⟩ := exists_of_hasVar_rename (ν := ρ.forward) (t := s.2 j) hj
    exact ⟨j, by rw [ρ.leftInv]; exact hy⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h := hj.rename ρ.forward
    rwa [ρ.rightInv] at h

/-- **The variables of a renamed term, at an image** (support; ledger S0.sorts). -/
theorem forward_mem_varList_rename_iff (ρ : VariablePermutation) (t : Term signature) (x : Nat) :
    ρ.forward x ∈ (Term.rename ρ.forward t).varList ↔ x ∈ t.varList := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := exists_of_hasVar_rename (Term.hasVar_of_mem_varList h)
    have hxy : y = x := by rw [← ρ.leftInv y, hyx, ρ.leftInv]
    exact Term.mem_varList (hxy ▸ hy)
  · intro h
    exact Term.mem_varList ((Term.hasVar_of_mem_varList h).rename ρ.forward)

/-- **Equivariance of `t_{k,y}`: the specialized output of a renamed star is the renamed specialized
output** (support; ledger S0.pres; the review of #505, P2: "equivariance under candidate variable
renaming"): at a case-typed input, if `v` under `Δ` is star `k`'s `t_{k,y}`, then
`Term.rename (ν k).forward v` under `Δ ∘ (ν k)⁻¹` is the renamed star's. The guard's variables are
sent to closed values, which a renaming fixes; the other variables, the fresh ones among them, are
renamed. -/
theorem specializedOutput_renameRawConstellation (hcti : L.IsCaseTyped i) {y : Term signature}
    {k : Nat} {Δ : SortCtx S} {v : Term signature} (h : SpecializedOutput S L i o M y k Δ v) :
    SpecializedOutput S L i o (renameRawConstellation ν M) y k
      (fun x => Δ ((ν k).backward x)) (Term.rename (ν k).forward v) := by
  obtain ⟨s, Γ, p, q, π, t, σ, hs, hΓ, hp, hq, hσ, hπ, rfl, rfl⟩ := h
  obtain ⟨τi, -, hτi⟩ := hcti
  have hπT : InT S Γ τi π := inT_of_rayTyped hτi (hp ▸ hΓ p)
  have hground : ∀ x, x ∈ π.varList → Term.Ground (σ x) := fun x hm => by
    obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hπT (Term.hasVar_of_mem_varList hm)
    exact ground_of_isValue (hσ x s' hs')
  refine ⟨renameRawStar (ν k) s, fun z => Γ ((ν k).backward z), p, q, Term.rename (ν k).forward π,
    Term.rename (ν k).forward t, fun z => σ ((ν k).backward z),
    by rw [renameRawConstellation_apply, hs]; rfl, fun j => (hΓ j).rename (ν k), ?_, ?_,
    fun z τ hz => hσ _ τ hz, ?_, ?_, ?_⟩
  · show Term.rename (ν k).forward (s.2 p) = _
    rw [hp]
    rfl
  · show Term.rename (ν k).forward (s.2 q) = _
    rw [hq]
    rfl
  · rw [Term.subst_rename]
    simp only [(ν k).leftInv]
    exact hπ
  · funext x
    show (if (ν k).backward x ∈ starVars s then Γ ((ν k).backward x) else none) =
      (if x ∈ starVars (renameRawStar (ν k) s) then Γ ((ν k).backward x) else none)
    by_cases hm : (ν k).backward x ∈ starVars s
    · rw [ite_eq_left hm, ite_eq_left ((mem_starVars_renameRawStar (ν k) s x).mpr hm)]
    · rw [ite_eq_right hm, ite_eq_right fun h => hm ((mem_starVars_renameRawStar (ν k) s x).mp h)]
  · rw [SourceDualDescent.rename_subst, Term.subst_rename]
    refine Term.subst_congr_hasVar _ _ fun x _ => ?_
    show Term.rename (ν k).forward (if x ∈ π.varList then σ x else .var x) =
      (if (ν k).forward x ∈ (Term.rename (ν k).forward π).varList then σ ((ν k).backward
        ((ν k).forward x)) else .var ((ν k).forward x))
    by_cases hm : x ∈ π.varList
    · rw [ite_eq_left hm, ite_eq_left ((forward_mem_varList_rename_iff (ν k) π x).mpr hm),
        (ν k).leftInv, LocalisedStellar.rename_eq_self_of_ground (hground x hm)]
    · rw [ite_eq_right hm,
        ite_eq_right fun h => hm ((forward_mem_varList_rename_iff (ν k) π x).mp h)]
      rfl

/-- **A ground star renamed is the ground star of the renamed output** (support; ledger S0.pres):
for a ground guard `c`, `groundStar c (ρ v)` is `groundStar c v` renamed by `ρ`. -/
theorem groundStar_rename_of_ground (ρ : VariablePermutation) {c : Term signature}
    (hc : Term.Ground c) (v : Term signature) :
    groundStar c (Term.rename ρ.forward v) = renameRawStar ρ (groundStar c v) := by
  unfold groundStar binaryStar renameRawStar renameStar
  congr 1
  funext j
  by_cases hj : j.val = 0
  · simp only [hj, ite_true, LocalisedStellar.rename_siteRay,
      LocalisedStellar.rename_eq_self_of_ground hc]
  · simp only [hj, ite_false, LocalisedStellar.rename_siteRay]

end Renaming

section Equivariance

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {Δ : Term signature → SortCtx genSignature} {w : Term signature → Term signature}
  (ν : Nat → VariablePermutation)

/-- **Equivariance, pointwise: the specialized pattern of the renamed candidate is the renamed
pattern** (generated; ledger G1.rel, given S0.*; the review of #505, P2: "equivariance under
candidate variable renaming"): for a case-defined `p : Γ → A`, `M` with the arrow shape star by star
and `ContextOK p M`, a renaming `ν` of `M`'s stars, and any outputs `(Δ, w)` along `p` for `M` and
`(Δ', w')` for `ν · M`: at every closed value `γ` of `Γ`, with `(γ, y)` in `R_p` and `k` the star of
`M` that admits `y`, `w' γ = ν_k(w γ)` and `Δ' γ = Δ γ ∘ ν_k⁻¹`. A literal equality of terms after
the named renaming `ν_k` of the admitting star, not an equality of `w' γ` and `w γ`: a fresh
output variable is renamed. -/
theorem isContextSpecialization_rename_eq (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ g a b G p (renameRawConstellation ν M) Δ' w') :
    ∀ γ ∈ genValues G, ∀ y k,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y k →
        Δ' γ = (fun x => Δ γ ((ν k).backward x)) ∧ w' γ = Term.rename (ν k).forward (w γ) := by
  intro γ hγ y k hpy hk
  obtain ⟨y₁, k₁, hpy₁, hspec'⟩ := hw' γ hγ
  obtain ⟨y₀, k₀, hpy₀, hspec⟩ := hw γ hγ
  have hfun := (caseArrow_functional hg ha hp).2.2
  rw [hfun γ y₁ y hpy₁ hpy] at hspec'
  rw [hfun γ y₀ y hpy₀ hpy] at hspec
  obtain ⟨k₂, -, huniq⟩ := hok γ y hpy
  have hk₀ : k₀ = k := (huniq k₀ (admitsInput_of_specializedOutput hspec)).trans (huniq k hk).symm
  have hk₁ : k₁ = k := (huniq k₁ ((admitsInput_renameRawConstellation_iff ν).mp
    (admitsInput_of_specializedOutput hspec'))).trans (huniq k hk).symm
  rw [hk₀] at hspec
  rw [hk₁] at hspec'
  exact specializedOutput_unique (arrowShape_renameRawConstellation ν hM) hspec'
    (specializedOutput_renameRawConstellation ν (arrowLocation_isCaseTyped ha hb).1 hspec)

/-- **Equivariance, star by star: each star of the renamed specialization is the renamed star**
(generated; ledger G1.rel, given S0.*): under the hypotheses of
`isContextSpecialization_rename_eq`, the star `[+i(γ), −o(w' γ)]` is `[+i(γ), −o(w γ)]` renamed by
the admitting star's permutation `ν_k`, the guard `γ` being closed. So the two ground splits are
presentations of one another star by star (`RawConstellation.PresentationEquiv`), not one
constellation. -/
theorem groundStar_rename_eq (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ g a b G p (renameRawConstellation ν M) Δ' w') :
    ∀ γ ∈ genValues G, ∀ y k,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y k →
        groundStar γ (w' γ) = renameRawStar (ν k) (groundStar γ (w γ)) := by
  intro γ hγ y k hpy hk
  rw [(isContextSpecialization_rename_eq ν hg ha hb hp hM hok hw hw' γ hγ y k hpy hk).2]
  exact groundStar_rename_of_ground (ν k) (ground_of_isValue (mem_genValues_iff.mp hγ)) _

/-- **Equivariance, semantically: the specializations of `M` and of its renaming have one relation
and are `≃_c`** (generated; ledger G1.eqc, given S0.*): under the hypotheses of
`isContextSpecialization_rename_eq`, both relations are `R_M ∘ R_p`, a renaming keeping `R_M`
(`arrowRel_renameRawConstellation_iff`), and both ground splits are R_c-shaped with a star, so
`≃_c` (D1-b). `ContextOK` holds for the renaming (`contextOK_renameRawConstellation_iff`). -/
theorem contextSpecialization_rename_equivC (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) (hw : IsContextSpecialization κ g a b G p M Δ w)
    {Δ' : Term signature → SortCtx genSignature} {w' : Term signature → Term signature}
    (hw' : IsContextSpecialization κ g a b G p (renameRawConstellation ν M) Δ' w') :
    (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) w') γ z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) w) γ z) ∧
      EquivC (arrowLocation κ g b) (groundSplit (genValues G) w')
        (groundSplit (genValues G) w) := by
  have hM' := arrowShape_renameRawConstellation ν hM
  have hok' := (contextOK_renameRawConstellation_iff ν).mpr hok
  have hrel : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
      (groundSplit (genValues G) w') γ z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) w) γ z := fun γ z => by
    rw [arrowRel_contextSpecialization_iff hg ha hb hp hM' hok' hw',
      arrowRel_contextSpecialization_iff hg ha hb hp hM hok hw]
    exact exists_congr fun y =>
      ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, (arrowRel_renameRawConstellation_iff ν).mp h₂⟩,
        fun ⟨h₁, h₂⟩ => ⟨h₁, (arrowRel_renameRawConstellation_iff ν).mpr h₂⟩⟩

  have hgs := rcShaped_contextSpecialization hg ha hb hM hw
  have hgs' := rcShaped_contextSpecialization hg ha hb hM' hw'
  exact ⟨hrel, (equivC_iff_arrowRel SortOracle.gen hg hb hgs' hgs (exists_occurs_of_rcShaped hgs')
    (exists_occurs_of_rcShaped hgs)).mpr hrel⟩

end Equivariance

end TranscendentalSyntax.MLL.CaseTyped
