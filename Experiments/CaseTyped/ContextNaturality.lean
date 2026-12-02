import Experiments.CaseTyped.ContextComposition

/-!
# R_c⁺: naturality, invariance and equivariance of the context specialization (draft)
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
`Δ`, the ground split along `E` equals, as a constellation, the ground split over `V_Δ` whose star at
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

end Naturality

end TranscendentalSyntax.MLL.CaseTyped
