import Experiments.CaseTyped.ProductPairing
import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.PerStarCalibration

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Tables of arrow stars, typed row by row -/

section Rows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **The rays of a row's star are typed** (support; ledger S0.universe): `[+i(c), −o(d)]` at the
arrows' location, under any context that puts `c` in `T_A` and `d` in `T_B`.
`CaseTyped.Realisation`'s `rayTyped_groundStar` with an open guard. -/
theorem rayTyped_row (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx genSignature}
    {c d : Term signature} (hc : InT genSignature Γ A c) (hd : InT genSignature Γ B d)
    (j : Fin (groundStar c d).1) :
    RayTyped genSignature (arrowLocation κ a b) Γ ((groundStar c d).2 j) := by
  show RayTyped genSignature _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, c, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hc⟩⟩
  · exact .inl ⟨false, rootSite 1, d, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, hd⟩⟩

/-- **A table whose rows are typed is a per-star arrow** (support; ledger S0.sequent): finite,
typed row by row, and of the arrow shape (`plainArrowShape_rowTable`). No condition between the
rows: two guards may unify, or be equal. -/
theorem perStarArrow_rowTable (ha : κ a = some A) (hb : κ b = some B)
    {F : List (Term signature × Term signature)}
    (hF : ∀ r ∈ F, ∃ Γ : SortCtx genSignature, InT genSignature Γ A r.1 ∧
      InT genSignature Γ B r.2) : PerStarArrow κ a b (rowTable F) where
  support := ⟨F.length, fun _ hk => occurs_rowTable.mp hk⟩
  typed k s hs := by
    rw [rowTable_apply] at hs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨Γ, hc, hd⟩ := hF r (List.mem_of_getElem? hr)
    exact ⟨Γ, rayTyped_row ha hb hc hd⟩
  shape := (plainArrowShape_rowTable fun r hr => by
    obtain ⟨Γ, hc, hd⟩ := hF r hr
    exact ⟨hc.plainTerm, hd.plainTerm⟩).shape

/-- **The tuples of a row's star** (support; ledger S0.sequent): `[+i(c), −o(d)]` relates `x` to
`y` exactly when a closed sorted substitution, under a context typing the row, sends `c` to `x`
and `d` to `y`. -/
theorem starJointRel_row_iff (ha : κ a = some A) (hb : κ b = some B) {c d : Term signature}
    (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar c d)
        (pairValues x y) ↔
      ∃ (Γ : SortCtx genSignature) (σ : Nat → Term signature), InT genSignature Γ A c ∧
        InT genSignature Γ B d ∧ ClosedSorted genSignature Γ σ ∧ Term.subst σ c = x ∧
        Term.subst σ d = y := by
  constructor
  · rintro ⟨Γ, hΓ, σ, hσ, hin, hout⟩
    have h0 : RayTyped genSignature (arrowLocation κ a b) Γ
        (LocalisedStellar.siteRay true (rootSite 0) c) := hΓ ⟨0, Nat.zero_lt_two⟩
    have h1 : RayTyped genSignature (arrowLocation κ a b) Γ
        (LocalisedStellar.siteRay false (rootSite 1) d) := hΓ ⟨1, Nat.one_lt_two⟩
    exact ⟨Γ, σ, inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) h0,
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) h1, hσ,
      hin ⟨0, Nat.zero_lt_two⟩ c rfl, hout 0 (by decide) ⟨1, Nat.one_lt_two⟩ d rfl⟩
  · rintro ⟨Γ, σ, hc, hd, hσ, rfl, rfl⟩
    refine ⟨Γ, rayTyped_row ha hb hc hd, σ, hσ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
    · revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        rfl
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        rfl

/-- **The tuples of the identity row** (support; ledger S0.sequent): `[+i(x), −o(x)]` relates each
value of `A` to itself, and nothing else. -/
theorem starJointRel_idRow_iff (ha : κ a = some A) (hb : κ b = some A) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar X X)
        (pairValues x y) ↔ x = y ∧ IsValue genSignature A x := by
  rw [starJointRel_row_iff ha hb]
  constructor
  · rintro ⟨Γ, σ, hc, -, hσ, rfl, rfl⟩
    exact ⟨rfl, isValue_subst_of_closedSorted hσ hc⟩
  · rintro ⟨rfl, hx⟩
    refine ⟨fun n => if n = 0 then some A else none, fun _ => x, inT_X (sortInhabited_gen A),
      inT_X (sortInhabited_gen A), fun n s hn => ?_, rfl, rfl⟩
    have hn' : (if n = 0 then some A else none) = some s := hn
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at hn'
      cases hn'
      exact hx
    · rw [ite_eq_right h0] at hn'
      cases hn'

/-- **The star of a table at an occurrence is its row's** (support; ledger S0.sequent). -/
theorem starAt_rowTable {F : List (Term signature × Term signature)}
    (k : (rowTable F).Occurrence) :
    ∃ r, F[k.val]? = some r ∧ (rowTable F).starAt k = groundStar r.1 r.2 := by
  obtain ⟨r, hr⟩ := exists_row_of_occurs k.property
  exact ⟨r, hr, starAt_eq_of_eq_some (by rw [rowTable_apply, hr]; rfl)⟩

/-- **The joint relation of two closed rows** (support; ledger S0.sequent): the stars
`[+i(c₁), −o(d₁)]` and `[+i(c₂), −o(d₂)]`, of closed values, are compatible exactly when
`c₁ = c₂`, and then relate that guard to `pair(d₁, d₂)` only
(`CaseTyped.PerStarCalibration`'s `starJointRel_groundStar_iff`, on each). -/
theorem pairStarRel_closedRows_iff {κ₁ κ₂ : Nat → Option (CaseSort genSignature.Base)}
    {C : CaseSort genSignature.Base} (ha₁ : κ₁ a = some A) (hb₁ : κ₁ b = some B)
    (ha₂ : κ₂ a = some A) (hb₂ : κ₂ b = some C) {c₁ d₁ c₂ d₂ : Term signature}
    (hc₁ : IsValue genSignature A c₁) (hd₁ : IsValue genSignature B d₁)
    (hc₂ : IsValue genSignature A c₂) (hd₂ : IsValue genSignature C d₂)
    (v : Nat → Term signature) :
    PairStarRel genSignature (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (groundStar c₁ d₁)
        (groundStar c₂ d₂) v ↔ v 0 = c₁ ∧ v 0 = c₂ ∧ v 1 = pairTerm d₁ d₂ := by
  constructor
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    obtain ⟨h₁x, rfl⟩ := (starJointRel_groundStar_iff ha₁ hb₁ hc₁ hd₁ _ _).mp h₁
    obtain ⟨h₂x, rfl⟩ := (starJointRel_groundStar_iff ha₂ hb₂ hc₂ hd₂ _ _).mp h₂
    exact ⟨h₁x, h₂x, hv1⟩
  · rintro ⟨h₁, h₂, hv1⟩
    exact ⟨d₁, d₂, hv1, (starJointRel_groundStar_iff ha₁ hb₁ hc₁ hd₁ _ _).mpr ⟨h₁, rfl⟩,
      (starJointRel_groundStar_iff ha₂ hb₂ hc₂ hd₂ _ _).mpr ⟨h₂, rfl⟩⟩

end Rows

/-! ## Counting occurrences through an injective key onto a listed set -/

private theorem exists_one_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ : β} (hall : ∀ b, b = b₀) :
    ∃ a₀, fw a₀ = b₀ ∧ ∀ a, a = a₀ := by
  obtain ⟨a₀, h₀⟩ := hsurj b₀
  exact ⟨a₀, h₀, fun a => hinj ((hall (fw a)).trans h₀.symm)⟩

private theorem exists_two_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ b₁ : β} (hne : b₀ ≠ b₁) (hall : ∀ b, b = b₀ ∨ b = b₁) :
    ∃ a₀ a₁, fw a₀ = b₀ ∧ fw a₁ = b₁ ∧ a₀ ≠ a₁ ∧ ∀ a, a = a₀ ∨ a = a₁ := by
  obtain ⟨a₀, h₀⟩ := hsurj b₀
  obtain ⟨a₁, h₁⟩ := hsurj b₁
  refine ⟨a₀, a₁, h₀, h₁, fun h => hne (by rw [← h₀, ← h₁, h]), fun a => ?_⟩
  rcases hall (fw a) with h | h
  · exact .inl (hinj (h.trans h₀.symm))
  · exact .inr (hinj (h.trans h₁.symm))

private theorem exists_three_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ b₁ b₂ : β} (h₀₁ : b₀ ≠ b₁) (h₀₂ : b₀ ≠ b₂)
    (h₁₂ : b₁ ≠ b₂) (hall : ∀ b, b = b₀ ∨ b = b₁ ∨ b = b₂) :
    ∃ a₀ a₁ a₂, fw a₀ = b₀ ∧ fw a₁ = b₁ ∧ fw a₂ = b₂ ∧ a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
      ∀ a, a = a₀ ∨ a = a₁ ∨ a = a₂ := by
  obtain ⟨a₀, e₀⟩ := hsurj b₀
  obtain ⟨a₁, e₁⟩ := hsurj b₁
  obtain ⟨a₂, e₂⟩ := hsurj b₂
  refine ⟨a₀, a₁, a₂, e₀, e₁, e₂, fun h => h₀₁ (by rw [← e₀, ← e₁, h]),
    fun h => h₀₂ (by rw [← e₀, ← e₂, h]), fun h => h₁₂ (by rw [← e₁, ← e₂, h]), fun a => ?_⟩
  rcases hall (fw a) with h | h | h
  · exact .inl (hinj (h.trans e₀.symm))
  · exact .inr (.inl (hinj (h.trans e₁.symm)))
  · exact .inr (.inr (hinj (h.trans e₂.symm)))

/-! ## A duplicated star: two keys with one relation -/

/-- **The star `[+i(inl ⋆), −o(⋆)]` twice**, at `2 → 1` (calibration; ledger G1.comp; the review
of #527, item 6: "Add duplicated identical stars … as regressions"): the table of the row
`(inl ⋆, ⋆)` twice. A per-star arrow, not R_c-shaped: its two guards are equal. -/
def calDupRows : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, unitTerm), (inlTerm unitTerm, unitTerm)]

/-- **The one star `[+i(inl ⋆), −o(⋆)]`**, at `2 → 1` (calibration; ledger G1.comp): the table of
the one row `(inl ⋆, ⋆)`. -/
def calInlRow : RawConstellation signature := rowTable [(inlTerm unitTerm, unitTerm)]

/-- **A duplicated star: the keyed correspondence has two keys with one relation, and uniqueness
by relation fails** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #527, item 6: "Do not generalize pairing_bijection verbatim to arbitrary per-star
factors: relation-based uniqueness is FALSE for duplicated or overlapping equal-relation
branches"), with `f = [+i(inl ⋆), −o(⋆)] ⊎ [+i(inl ⋆), −o(⋆)]`, one star twice, and
`g = [+i(inl ⋆), −o(⋆)]`, at `2 → 1`.
- *The factors*: both are per-star arrows, and `f` is not R_c-shaped, its two guards being equal.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`pairing_exists_execution_perStar`).
- *Every `f × g`* has exactly two occurrences, with one relation (`prodOf_keys_perStar`): the keys
  `(0, 0)` and `(1, 0)`.
- *Every pairing execution*, for every `f × g`, has exactly two occurrences, each relating
  `inl ⋆` to `pair(⋆, ⋆)` and nothing else: two keys, both compatible, with one joint relation
  (`pairing_keys_perStar`). Its splits are not well-shaped (`pairing_splitsWellShaped_iff`): an
  ill-split result. And no bijection of its occurrences with the compatible pairs is
  characterised by relations: the conclusion of `pairing_bijection` is false here, the two pairs
  having one relation.
No `HMGU` but for existence. -/
theorem calPairing_duplicatedStar :
    (PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calDupRows ∧
        ¬ RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calDupRows ∧
        PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calInlRow) ∧
      (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calDupRows calInlRow F) ∧
        ∃ P, PairingExecution 0 calDupRows calInlRow P) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
          calDupRows calInlRow F →
        ∃ c₀ c₁ : F.Occurrence, c₀ ≠ c₁ ∧ (∀ c, c = c₀ ∨ c = c₁) ∧
          ∀ v, StarJointRel genSignature (prodOfLoc Fixtures.two (.prod .one .one)) (rootSite 5)
              [rootSite 1] (F.starAt c₀) v ↔
            StarJointRel genSignature (prodOfLoc Fixtures.two (.prod .one .one)) (rootSite 5)
              [rootSite 1] (F.starAt c₁) v) ∧
      ∀ F E, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calDupRows calInlRow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E →
        (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
          (∀ (o : E.Occurrence) (x y : Term signature),
            StarJointRel genSignature
                (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                [rootSite 1] (E.starAt o) (pairValues x y) ↔
              x = inlTerm unitTerm ∧ y = pairTerm unitTerm unitTerm) ∧
          ¬ SplitsWellShaped (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) E ∧
          ¬ ∃ e : IndexBijection E.Occurrence
              {kl : calDupRows.Occurrence × calInlRow.Occurrence //
                ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
                  (calInlRow.starAt kl.2) v},
            ∀ o, (∀ v, StarJointRel genSignature
                  (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                  [rootSite 1] (E.starAt o) v ↔
                PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (calDupRows.starAt (e.forward o).1.1) (calInlRow.starAt (e.forward o).1.2) v) ∧
              ∀ kl, e.forward o = kl ↔
                ∀ v, (StarJointRel genSignature
                    (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                    [rootSite 1] (E.starAt o) v ↔
                  PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                    (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                    (calDupRows.starAt kl.1.1) (calInlRow.starAt kl.1.2) v) := by
  have h0 : arrowTyping Fixtures.two .one 0 = some Fixtures.two := rfl
  have h1 : arrowTyping Fixtures.two .one 1 = some (.one : CaseSort genSignature.Base) := rfl
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hu : IsValue genSignature .one unitTerm := .unit
  have hrow : ∀ r ∈ [(inlTerm unitTerm, unitTerm), (inlTerm unitTerm, unitTerm)],
      r = (inlTerm unitTerm, unitTerm) := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
    exact hr
  have hf : PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calDupRows :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rw [hrow r hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hl, isValue_iff_inT_none.mp hu⟩
  have hg : PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calInlRow :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hl, isValue_iff_inT_none.mp hu⟩
  have hfne : ∃ k, Occurs calDupRows k := ⟨0, rfl⟩
  have hgne : ∃ k, Occurs calInlRow k := ⟨0, rfl⟩
  have hnrc : ¬ RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calDupRows :=
    fun hrc => arrow_guards_apart h0 hrc (k := 0) (k' := 1) (by decide)
      (rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩)
      (rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩) ⟨fun z => .var z, fun z => .var z, rfl⟩
  -- the stars, and the occurrences, of the two factors
  have hfstar : ∀ k : calDupRows.Occurrence,
      calDupRows.starAt k = groundStar (inlTerm unitTerm) unitTerm := fun k => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable k
    exact hs.trans (by rw [hrow r (List.mem_of_getElem? hr)])
  have hgstar : ∀ l : calInlRow.Occurrence,
      calInlRow.starAt l = groundStar (inlTerm unitTerm) unitTerm := fun l => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable l
    exact hs.trans (by rw [List.mem_singleton.mp (List.mem_of_getElem? hr)])
  let k₀ : calDupRows.Occurrence := ⟨0, rfl⟩
  let k₁ : calDupRows.Occurrence := ⟨1, rfl⟩
  let l₀ : calInlRow.Occurrence := ⟨0, rfl⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hk : ∀ k : calDupRows.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    have hlt : k.val < 2 := occurs_rowTable.mp k.property
    have hc : k.val = 0 ∨ k.val = 1 := by omega
    exact hc.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have hlall : ∀ l : calInlRow.Occurrence, l = l₀ := fun l =>
    Subtype.ext (Nat.lt_one_iff.mp (occurs_rowTable.mp l.property))
  refine ⟨⟨hf, hnrc, hg⟩, fun hMGU => ?_, fun F hF => ?_, fun F E hF hE => ?_⟩
  · obtain ⟨hF, -, hP⟩ := pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne
    exact ⟨hF, hP⟩
  · obtain ⟨fw, hinj, hsurj, hrel, -⟩ := prodOf_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne hF
    obtain ⟨c₀, c₁, e₀, e₁, hne, hall⟩ := exists_two_of_keys hinj hsurj
      (b₀ := (k₀, l₀)) (b₁ := (k₁, l₀)) (fun h => hk₀₁ (congrArg Prod.fst h)) fun kl => by
        rcases hk kl.1 with h | h
        · exact .inl (Prod.ext h (hlall _))
        · exact .inr (Prod.ext h (hlall _))
    refine ⟨c₀, c₁, hne, hall, fun v => ?_⟩
    rw [hrel c₀ v, hrel c₁ v, hfstar, hfstar, hgstar, hgstar]
  · obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne
      (κ := arrowTyping Fixtures.two (.prod .one .one)) rfl rfl hF hE
    -- the joint relation of every pair of stars
    have hpair : ∀ (kl : calDupRows.Occurrence × calInlRow.Occurrence) (v : Nat → Term signature),
        PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
          (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
          (calInlRow.starAt kl.2) v ↔
        v 0 = inlTerm unitTerm ∧ v 1 = pairTerm unitTerm unitTerm := fun kl v => by
      rw [hfstar, hgstar, pairStarRel_closedRows_iff h0 h1 h0 h1 hl hu hl hu]
      exact ⟨fun ⟨h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h, h'⟩⟩
    have hcompat : ∀ kl : calDupRows.Occurrence × calInlRow.Occurrence,
        PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
          (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
          (calInlRow.starAt kl.2) (pairValues (inlTerm unitTerm) (pairTerm unitTerm unitTerm)) :=
      fun kl => (hpair kl _).mpr ⟨rfl, rfl⟩
    have hsp : ¬ SplitsWellShaped
        (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) E := fun hsp =>
      hk₀₁ (congrArg Prod.fst ((pairing_splitsWellShaped_iff SortOracle.gen SortCode.gen
        sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne
        (κ := arrowTyping Fixtures.two (.prod .one .one)) rfl rfl hF hE).mp hsp (k₀, l₀) (k₁, l₀)
        _ _ (hcompat _) (hcompat _) rfl))
    refine ⟨?_, fun o x y => ?_, hsp, ?_⟩
    · obtain ⟨o₀, o₁, -, -, hne, hall⟩ := exists_two_of_keys hinj hsurj
        (b₀ := ⟨(k₀, l₀), _, hcompat _⟩) (b₁ := ⟨(k₁, l₀), _, hcompat _⟩)
        (fun h => hk₀₁ (congrArg (fun p => p.1.1) h)) fun p => by
          rcases hk p.1.1 with h | h
          · exact .inl (Subtype.ext (Prod.ext h (hlall _)))
          · exact .inr (Subtype.ext (Prod.ext h (hlall _)))
      exact ⟨o₀, o₁, hne, hall⟩
    · rw [hrel o, hpair]
      rfl
    · rintro ⟨e, he⟩
      let p₀ : {kl : calDupRows.Occurrence × calInlRow.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
            (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
            (calInlRow.starAt kl.2) v} := ⟨(k₀, l₀), _, hcompat _⟩
      let p₁ : {kl : calDupRows.Occurrence × calInlRow.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
            (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
            (calInlRow.starAt kl.2) v} := ⟨(k₁, l₀), _, hcompat _⟩
      have h01 : e.forward (e.backward p₀) = p₁ :=
        ((he (e.backward p₀)).2 p₁).mpr fun v => by
          rw [(he (e.backward p₀)).1 v, hpair, hpair]
      rw [e.rightInv] at h01
      exact hk₀₁ (congrArg (fun p => p.1.1) h01)

end TranscendentalSyntax.MLL.CaseTyped
