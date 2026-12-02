import Experiments.CaseTyped.ContextualCongruenceProofs
import Experiments.CaseTyped.ProvenanceCalibration

/-!
# R_c⁺: the contextual congruence of per-star arrows, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three fixtures that
`CaseTyped.ContextualCongruence` states, at `2 → 1`, from the theorems of
`CaseTyped.ContextualCongruenceProofs`. Nothing imports it.

**What it proves.**
- `Fixtures.fixtureCollapseGuards_holds`: HD3e's two collapses, `calCollapseGeneric` and
  `calCollapseSplit` of `CaseTyped.ProvenanceCalibration` (the fixture spells them out on
  `groundSplit`; `calCollapseGeneric_eq_groundSplit` and `calCollapseSplit_eq_groundSplit` are
  `rfl`), have one relation and different guards: the generic star admits both `l` and `r`
  (`calCollapseGeneric_admitsInput`), and the split's two stars admit one each
  (`calCollapseSplit_admitsInput`), so no star of the split admits what the generic star admits,
  an R_c-shaped arrow having one star for each input. T3's separation at `l` and `r` is
  `guardSeparatedAt_of_covers`: the context `[+i(⋆), −o(ℓ)]`, `ℓ` the anti-unifier of `l` and `r`,
  composes to a member with the generic collapse and to a constellation that fails every test with
  the split one, for every selected execution, with both existing under `HMGU`. This is
  `calCollapse_not_equivC` read through the guards, with `ℓ` in place of the fresh variable of
  `calFreshOutput`.
- `Fixtures.fixtureRepeatedGeneric_holds`: the generic star twice and three times, by T5
  (`contextRepeatedStar_holds`).
- `Fixtures.fixtureContainedBranch_holds`: `(R, R, T)` and `(R, R)`, `T` the star at `l`, cover each
  other (`PointCover`), since every star of either relates values of `2` to `⋆` and each `R`
  relates them all (`starRelates_calGenericSplit_out`, `starRelates_calGeneric`); so they have the
  same capped hitting function (`sameHitting_of_pointCover`) and are context-equivalent
  (`contextEquiv_of_pointCover`), while `T` admits `l` alone and is a star of `(R, R)` at no index.

**Source contract.** The track's brief (porter C1, wave 6), its three fixtures; HD3e, #58 record
7327598315, ll. 37–39, for the two collapses.

**What is not claimed.** Anything beyond these three instances; no count of occurrences or of
classes is stated, and no identity type, higher structure or category.

**Choices made here.** The generic star's variable is `X`, the variable `0`, as in
`calCollapseGeneric`, sorted at `2` by the generic point's context (`genericCtx`, of
`CaseTyped.Exactness`), which sorts nothing else.

**Choice.** The three fixture theorems use `Classical.choice`, through
`CaseTyped.ContextualCongruenceProofs` (`guardSeparatedAt_of_covers`, `contextRepeatedStar_holds`,
`contextEquiv_of_pointCover`) and through `calCollapseGeneric_rcShaped` and
`calCollapseSplit_rcShaped`'s relations; so do `calCollapseGeneric_admitsInput` and
`calCollapseSplit_admitsInput`. The two `rfl` equalities, `perStarArrow_calGenericSplit`,
`starRelates_calGeneric` and `starRelates_calGenericSplit_out` use none.

**Ledger** (plan §4). Scope: base. Calibration, proved: the three fixture theorems (G1.comp;
`fixtureCollapseGuards_holds` given S0.*, S1.wire and L.hMGU, the other two given S0.* and
S1.wire). Support, proved: the lemmas on the fixtures' stars (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.ContextualCongruenceProofs`, for the theorems applied.
`CaseTyped.ProvenanceCalibration`, for the two collapses with their shape and relations
(`calCollapseGeneric_rcShaped`, `calCollapseGeneric_arrowRel`, `calCollapseSplit_rcShaped`,
`calCollapseSplit_arrowRel`, `starJointRel_groundSplit_iff`, `inlTerm_unit_ne_inrTerm_unit`). No
module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## HD3e's two collapses -/

section Collapses

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **The generic collapse, spelled out** (support; ledger S0.sequent): the fixture's first
constellation is `calCollapseGeneric`, by definition. -/
theorem calCollapseGeneric_eq_groundSplit :
    calCollapseGeneric = groundSplit [X] fun _ => unitTerm := rfl

/-- **The split collapse, spelled out** (support; ledger S0.sequent): the fixture's second
constellation is `calCollapseSplit`, by definition. -/
theorem calCollapseSplit_eq_groundSplit :
    calCollapseSplit = groundSplit (genValues Fixtures.two) fun _ => unitTerm := rfl

/-- **The generic collapse's star admits every value of `2`** (support; ledger S0.sequent): the
collapse relates each of them to `⋆` (`calCollapseGeneric_arrowRel`), and it has one star. -/
theorem calCollapseGeneric_admitsInput (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    {x : Term signature} (hx : IsValue genSignature Fixtures.two x) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calCollapseGeneric x 0 := by
  have hp := perStarArrow_of_rcShaped ha (calCollapseGeneric_rcShaped (κ := κ) ha hb)
  obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates hp.shape).mp
    ((calCollapseGeneric_arrowRel ha hb).mpr ⟨hx, rfl⟩)
  have hlt : k < [X].length := occurs_groundSplit.mp hk.occurs
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hlt
  exact hk.admitsInput hp.shape

/-- **The split collapse's two stars admit `l` and `r`, one each** (support; ledger S0.sequent):
the star of a closed guard relates its guard as the split does
(`starJointRel_groundSplit_iff`). -/
theorem calCollapseSplit_admitsInput (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calCollapseSplit
        (inlTerm unitTerm) 0 ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calCollapseSplit
        (inrTerm unitTerm) 1 := by
  have hp := perStarArrow_of_rcShaped ha (calCollapseSplit_rcShaped (κ := κ) ha hb)
  have key : ∀ {k : Nat} {c : Term signature}, (genValues Fixtures.two)[k]? = some c →
      IsValue genSignature Fixtures.two c →
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calCollapseSplit c k := by
    intro k c hc hv
    have hs : calCollapseSplit k = some (groundStar c unitTerm) :=
      groundSplit_eq_some.mpr ⟨c, hc, rfl⟩
    have hrel : StarRelates κ a b calCollapseSplit k c unitTerm :=
      ⟨_, hs, (starJointRel_groundSplit_iff
        (fun d hd => ground_of_isValue (mem_genValues_iff.mp hd)) hs c unitTerm).mpr
        ⟨hc, (calCollapseSplit_arrowRel ha hb).mpr ⟨hv, rfl⟩⟩⟩
    exact hrel.admitsInput hp.shape
  exact ⟨key rfl (.inl .unit), key rfl (.inr .unit)⟩

/-- **Fixture, proved: HD3e's two collapses have one relation and different guards, and T3
separates them** (calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`Fixtures.fixtureCollapseGuards`): one relation, `V_2 × {⋆}` for both; not the same guards, the
split being R_c-shaped, so that one star of it would be both the star that admits `l` and the star
that admits `r`; and the separation at `l` and `r`, from the cover
(`guardSeparatedAt_of_covers`). -/
theorem Fixtures.fixtureCollapseGuards_holds : Fixtures.fixtureCollapseGuards := by
  intro κ u a b hu ha hb
  have hgen := calCollapseGeneric_rcShaped (κ := κ) ha hb
  have hsplit := calCollapseSplit_rcShaped (κ := κ) ha hb
  obtain ⟨hl, hr⟩ := calCollapseSplit_admitsInput (κ := κ) ha hb
  have hgl := calCollapseGeneric_admitsInput (κ := κ) ha hb
    (.inl .unit : IsValue genSignature Fixtures.two (inlTerm unitTerm))
  have hgr := calCollapseGeneric_admitsInput (κ := κ) ha hb
    (.inr .unit : IsValue genSignature Fixtures.two (inrTerm unitTerm))
  refine ⟨fun x y => (calCollapseGeneric_arrowRel ha hb).trans
    (calCollapseSplit_arrowRel ha hb).symm, fun hsg => ?_,
    guardSeparatedAt_of_covers hu ha hb hgen (perStarArrow_of_rcShaped ha hsplit) (.inl .unit)
      (.inr .unit) ⟨⟨0, hgl, hgr⟩, 0, 1, by decide, hl, hr⟩⟩
  obtain ⟨k', -, hk'⟩ := hsg.1 0 rfl
  have h0 : k' = 0 := admitsInput_unique_of_rcShaped ha hsplit ((hk' _).mp hgl) hl
  have h1 : k' = 1 := admitsInput_unique_of_rcShaped ha hsplit ((hk' _).mp hgr) hr
  exact absurd (h0.symm.trans h1) (by decide)

end Collapses

/-! ## Generic stars at `2 → 1` -/

section GenericStars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {dom : List (Term signature)}

/-- The generic star's payloads under the generic point's context (`genericCtx`, of
`CaseTyped.Exactness`): its variable, `0`, at the sort `2`, and nothing else. -/
private theorem inT_generic : InT genSignature (genericCtx Fixtures.two) Fixtures.two X ∧
    InT genSignature (genericCtx Fixtures.two) .one unitTerm :=
  ⟨inT_genericPoint (sortInhabited_gen _), InTWith.unit⟩

private theorem inT_closedL : InT genSignature (fun _ => none) Fixtures.two (inlTerm unitTerm) ∧
    InT genSignature (fun _ => none) .one unitTerm :=
  ⟨isValue_iff_inT_none.mp (.inl .unit), InTWith.unit⟩

/-- **A split whose guards are the generic variable or `l`, with the output `⋆`, is a per-star
arrow `2 → 1`** (support; ledger S0.sequent), whatever the number of its stars
(`perStarArrow_groundSplit`). -/
theorem perStarArrow_calGenericSplit (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    (hdom : ∀ c ∈ dom, c = X ∨ c = inlTerm unitTerm) :
    PerStarArrow κ a b (groundSplit dom fun _ => unitTerm) :=
  perStarArrow_groundSplit ha hb fun c hc => by
    rcases hdom c hc with rfl | rfl
    · exact ⟨_, inT_generic.1, inT_generic.2⟩
    · exact ⟨_, inT_closedL.1, inT_closedL.2⟩

/-- **A generic star relates every value of `2` to `⋆`** (support; ledger S0.sequent): its
variable takes the value (`starRelates_groundSplit_iff`). -/
theorem starRelates_calGeneric (ha : κ a = some Fixtures.two) (hb : κ b = some .one) {k : Nat}
    (hk : dom[k]? = some X) {x : Term signature} (hx : IsValue genSignature Fixtures.two x) :
    StarRelates κ a b (groundSplit dom fun _ => unitTerm) k x unitTerm := by
  refine (starRelates_groundSplit_iff ha hb hk inT_generic.1 inT_generic.2 x unitTerm).mpr
    ⟨fun n => if n = 0 then x else .var n, fun n s hn => ?_, ite_eq_left rfl, subst_unitTerm _⟩
  have hn' : (if n = 0 then some Fixtures.two else none) = some s := hn
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at hn'
    cases hn'
    show IsValue genSignature Fixtures.two (if n = 0 then x else .var n)
    rw [ite_eq_left h0]
    exact hx
  · rw [ite_eq_right h0] at hn'
    cases hn'

/-- **Every star of such a split relates values of `2` to `⋆` only** (support; ledger
S0.sequent): its pairs are pairs of the arrow's relation, between values of `2` and of `1`. -/
theorem starRelates_calGenericSplit_out (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    (hdom : ∀ c ∈ dom, c = X ∨ c = inlTerm unitTerm) {k : Nat} {x z : Term signature}
    (h : StarRelates κ a b (groundSplit dom fun _ => unitTerm) k x z) :
    IsValue genSignature Fixtures.two x ∧ z = unitTerm := by
  have hp := perStarArrow_calGenericSplit (κ := κ) ha hb hdom
  obtain ⟨hx, hz⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb)
    ((arrowRel_iff_exists_starRelates hp.shape).mpr ⟨k, h⟩)
  exact ⟨hx, eq_unitTerm_of_isValue_one hz⟩

private theorem mem_two_generic : ∀ c ∈ [X, X], c = X ∨ c = inlTerm unitTerm := fun c hc => by
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl rfl
  · exact .inl (List.mem_singleton.mp hc)

private theorem mem_two_generic_l : ∀ c ∈ [X, X, inlTerm unitTerm],
    c = X ∨ c = inlTerm unitTerm := fun c hc => by
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl rfl
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl rfl
    · exact .inr (List.mem_singleton.mp hc)

/-- **Fixture, proved: the generic star twice against three times** (calibration; ledger G1.comp,
given S0.* and S1.wire; the statement `Fixtures.fixtureRepeatedGeneric`): T5
(`contextRepeatedStar_holds`), the generic star at the indices `0` and `1`, and a third copy at
`2`. -/
theorem Fixtures.fixtureRepeatedGeneric_holds : Fixtures.fixtureRepeatedGeneric := by
  intro κ a b ha hb
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_calGenericSplit ha hb mem_two_generic
  have hT5 := contextRepeatedStar_holds κ a b Fixtures.two .one ha hb
    (groundSplit [X, X] fun _ => unitTerm) (groundSplit [X, X, X] fun _ => unitTerm)
    (groundStar X unitTerm) 0 1 2 h2 (by decide) rfl rfl rfl fun m => by
      match m with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | m + 3 => rfl
  exact ⟨h2, hT5.1, hT5.2⟩

/-- **Fixture, proved: a branch inside two others** (calibration; ledger G1.comp, given S0.* and
S1.wire; the statement `Fixtures.fixtureContainedBranch`): `(R, R, T)` and `(R, R)` cover each
other, every pair of either being a value of `2` with `⋆`, which each `R` relates; so they have the
same capped hitting function and are context-equivalent. `T`'s guard `l` is not `R`'s variable,
and no star of `(R, R)` admits `l` alone: each admits `r`, which `T` does not. -/
theorem Fixtures.fixtureContainedBranch_holds : Fixtures.fixtureContainedBranch := by
  intro κ a b ha hb
  have h3 : PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) :=
    perStarArrow_calGenericSplit ha hb mem_two_generic_l
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_calGenericSplit ha hb mem_two_generic
  have c₁ : PointCover κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
      (groundSplit [X, X] fun _ => unitTerm) :=
    ⟨fun k x z h => by
        obtain ⟨hx, rfl⟩ := starRelates_calGenericSplit_out ha hb mem_two_generic_l h
        exact ⟨0, starRelates_calGeneric ha hb rfl hx⟩,
      fun k₁ k₂ x₁ z₁ x₂ z₂ _ g₁ g₂ => by
        obtain ⟨hx₁, rfl⟩ := starRelates_calGenericSplit_out ha hb mem_two_generic_l g₁
        obtain ⟨hx₂, rfl⟩ := starRelates_calGenericSplit_out ha hb mem_two_generic_l g₂
        exact ⟨0, 1, by decide, starRelates_calGeneric ha hb rfl hx₁,
          starRelates_calGeneric ha hb rfl hx₂⟩⟩
  have hsame : ∀ {k : Nat} {x z : Term signature},
      StarRelates κ a b (groundSplit [X, X] fun _ => unitTerm) k x z →
      StarRelates κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) k x z := by
    intro k x z h
    obtain ⟨hx, rfl⟩ := starRelates_calGenericSplit_out ha hb mem_two_generic h
    have hk : k < [X, X].length := occurs_groundSplit.mp h.occurs
    have hX : [X, X, inlTerm unitTerm][k]? = some X := by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    exact starRelates_calGeneric ha hb hX hx
  have c₂ : PointCover κ a b (groundSplit [X, X] fun _ => unitTerm)
      (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) :=
    ⟨fun k _ _ h => ⟨k, hsame h⟩, fun k₁ k₂ _ _ _ _ hkk g₁ g₂ => ⟨k₁, k₂, hkk, hsame g₁, hsame g₂⟩⟩
  refine ⟨h3, h2, sameHitting_of_pointCover c₁ c₂, contextEquiv_of_pointCover ha hb h3 h2 c₁ c₂,
    rfl, fun k hk => ?_, fun hsg => ?_⟩
  · have hr : (groundSplit [X, X] fun _ => unitTerm).rayRef k 0 =
        some (LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm)) := by
      rw [LocalisedStellar.rayRef_of_some hk]
      rfl
    obtain ⟨c, hc, h | h⟩ := rayRef_groundSplit.mp hr
    · have hcX : c = X := (mem_two_generic c (List.mem_of_getElem? hc)).elim id fun e => by
        rcases List.mem_cons.mp (List.mem_of_getElem? hc) with h' | h'
        · exact h'
        · exact List.mem_singleton.mp h'
      exact ctorTerm_ne_var (((LocalisedStellar.siteRay_inj h.2).2.2).trans hcX)
    · exact absurd h.1 (by decide)
  · obtain ⟨k', hk', hiff⟩ := hsg.1 2 rfl
    have hk2 : k' < [X, X].length := occurs_groundSplit.mp hk'
    have hX : [X, X][k']? = some X := by
      match k', hk2 with
      | 0, _ => rfl
      | 1, _ => rfl
    have hadm := (starRelates_calGeneric (κ := κ) ha hb hX
      (.inr .unit : IsValue genSignature Fixtures.two (inrTerm unitTerm))).admitsInput h2.shape
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput h3.shape ((hiff _).mpr hadm)
    obtain ⟨σ, -, hσ, -⟩ := (starRelates_groundSplit_iff ha hb
      (rfl : [X, X, inlTerm unitTerm][2]? = some (inlTerm unitTerm)) inT_closedL.1 inT_closedL.2
      _ z).mp hz
    rw [LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit))] at hσ
    exact inlTerm_unit_ne_inrTerm_unit hσ

end GenericStars

end TranscendentalSyntax.MLL.CaseTyped
