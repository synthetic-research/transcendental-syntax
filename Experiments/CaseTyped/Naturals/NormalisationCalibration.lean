import Experiments.CaseTyped.Naturals.Normalisation
import Experiments.CaseTyped.HubChains

/-!
# R_c⁺ with N: a calibration of semantic determinacy, two fresh variables

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #518 asks for
with `semanticDeterminacyNat` (item 7: "then semanticDeterminacyNat (existential CaseArrow, exact
relation, EquivC), with a non-determinate singleton-fresh and genuine N-fresh counterexample"). Both
fixtures are the one arrow `[x ↦ w] = [+i(x), −o(w)]`, `w` fresh (`Fixtures.freshArrow`, the
sources' `[x ↦ w]` of IK report l. 273), at two output types.

**What it proves.**
- *One-star arrows* (`rcShaped_twoRayStar`): over any sort signature, the arrow `[+i(π), −o(t)]`,
  the base's `CaseTyped.twoRayStar` at the arrows' sites, with `π` in `T_A` and `t` in `T_B` under
  one sort context, is R_c-shaped (`rcShaped_of_arrowShape`).
- *`[x ↦ w]` at `N → B`*, for every type `B` of `M_c^N`: it is R_c-shaped (`freshArrow_rcShaped`)
  and exhaustive (`freshArrow_exhaustiveAt`), its relation is `V_N × V_B`
  (`arrowRel_freshArrow_iff`), it is not determinate (`freshArrow_not_determinate`), and the output
  ray of its normal form is `−o(w)` filled along `B` (`rayRef_freshNormalNat_freshArrow`): `B`'s
  value when `B` is a singleton type, `w` itself when it is not.
- *A fresh variable at a singleton type, which the normalisation repairs*
  (`freshArrow_unit_repaired`): at `N → 1`, `[x ↦ w]` is R_c-shaped and exhaustive with a functional
  relation (`freshArrow_unit_functional`), not determinate, so no case-defined arrow; its normal
  form `[+i(x), −o(⋆)]` is a case-defined arrow with the same relation, and `≃_c` to it.
- *A genuine fresh variable at `N`, which is not functional, so has no such arrow*
  (`freshArrow_nat_no_caseArrow`): at `N → N`, `[x ↦ w]` is R_c-shaped and exhaustive, its relation
  `ℕ × ℕ` is not functional (`freshArrow_nat_not_functional`), the criterion fails, the
  normalisation leaves `w` in place, and no case-defined arrow is `≃_c` to it or has its relation.
  So `semanticDeterminacyNat`'s hypothesis that the relation is functional cannot be dropped.

**Source contract.** The review of #518 (item 7) and of #509 (issuecomment-7342955052, item 6 (i):
"Nat itself is not singleton"). IK report l. 273 ("[x ↦ w], with w : N fresh"); DT report
ll. 24–25 (Study 8's counterexample, a fresh output variable with two values) and l. 324 (the
admissible partner); VDT report l. 246 (the one-value precision); the TFa record 7230024791
(corrected) §2 ("at a one-value codomain, [+i(w), −o(v : 1)] ≃_c const ⋆"). They are the review's
calibration of the Lean reading at N, not script verdicts.

**What is not claimed.** `Fixtures.fixtureFreshThenPred`, the composite of `[x ↦ w]` with `pred`,
which stays stated. The copy and discard laws on these arrows. Anything on the nose.

**Choices made here.**
- *The fixtures reuse `Fixtures.freshArrow`* of `CaseTyped.Naturals.Targets`, the arrow of
  `fixtureFreshThenPred`, read at `N → 1` and at `N → N`; `κ` and the atoms are any with those
  types.
- *The normal form is read at its rays* (`rayRef`), not as an equality of constellations.
- *The one-star arrow is the base's `CaseTyped.twoRayStar`* (D-5's, in `CaseTyped.HubChains`),
  whose ray lemmas are reused. That it is R_c-shaped at the arrows' sites is proved here, over any
  signature: the base's `rcShaped_calOneStar` is at the generated types, for another presentation
  of the star, and in a calibration module, which is not imported.

**Choice.** `freshArrow_unit_repaired` and `freshArrow_nat_no_caseArrow` use `Classical.choice`,
through `caseArrow_freshNormalNat` and `equivC_caseArrow_iff_at` (D1-b, IC6). The rest uses none.

**Ledger** (plan §4). Scope: naturals. Calibrations (kind calibration), proved: every declaration
here (G3.PM), the datum `freshArrowCtx` among them. Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.Naturals.Normalisation`, for the normalisation at N (`freshNormalNat`,
`natUnitLike`, `caseArrow_freshNormalNat`, `oneValueSort_nat_iff`), and through it N's oracle,
values and targets (`Fixtures.freshArrow`), `CaseTyped.DeterminacyCriterion`
(`equivC_caseArrow_iff_at`, `functional_of_rcAdmissible_at`), `CaseTyped.FreshNormalisation`
(`rayRef_freshNormal_at`, `freshFillRay_minus_at`, `keptVars`), `CaseTyped.FreshVariables`
(`functional_of_freshOutputsOneValue`) and `CaseTyped.ArrowPlacement` (`rcShaped_of_arrowShape`).
`CaseTyped.HubChains`, for the two-ray star `twoRayStar` and its rays (`twoRayStar_rayRef`,
`twoRayStar_rayRef_zero`, `twoRayStar_rayRef_one`, `twoRayStar_isSome`). No calibration module is
imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## One-star arrows `[+i(π), −o(t)]`

The base's two-ray star `CaseTyped.twoRayStar i π o t`, the constellation `[+i(π), −o(t)]` (D-5's
projections and diagonal are such stars), at the arrows' sites. -/

section OneStar

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {π t : Term signature}

/-- (calibration; ledger G3.PM) The one star of `[+i(π), −o(t)]`, at the index `0`. -/
theorem twoRayStar_apply {k : Nat} {s : RawStar signature}
    (h : CaseTyped.twoRayStar (rootSite 0) π (rootSite 1) t k = some s) :
    k = 0 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) π,
      LocalisedStellar.siteRay false (rootSite 1) t] := by
  obtain rfl := CaseTyped.twoRayStar_isSome (by rw [h]; rfl)
  exact ⟨rfl, (Option.some.inj h).symm⟩

/-- **The star of `[+i(π), −o(t)]` is typed** at the arrows' location (calibration; ledger G3.PM),
for `π` in `T_A` and `t` in `T_B` under one sort context. -/
theorem twoRayStar_typed (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    (hπ : InT S Γ A π) (ht : InT S Γ B t) :
    ∀ j, RayTyped S (arrowLocation κ a b) Γ
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) π,
        LocalisedStellar.siteRay false (rootSite 1) t]).2 j)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hπ⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, ht⟩⟩
  | ⟨n + 2, h⟩ => absurd h (by simp [listStar])

/-- **A one-star arrow `[+i(π), −o(t)]` is R_c-shaped** (calibration; ledger G3.PM), over any sort
signature, for `π` in `T_A` and `t` in `T_B` under one sort context: by `rcShaped_of_arrowShape`,
as the base's calibrations take their one-star arrows. -/
theorem rcShaped_twoRayStar (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    (hπ : InT S Γ A π) (ht : InT S Γ B t) :
    RcShaped κ (arrowPlacement a b) (CaseTyped.twoRayStar (rootSite 0) π (rootSite 1) t) := by
  have hoccurs : ∀ {k}, Occurs (CaseTyped.twoRayStar (rootSite 0) π (rootSite 1) t) k → k = 0 :=
    fun {k} hk => CaseTyped.twoRayStar_isSome hk
  have hshape : ArrowShape (rootSite 0) (rootSite 1)
      (CaseTyped.twoRayStar (rootSite 0) π (rootSite 1) t) :=
    ⟨fun {k p c ℓ u} h => by
        rcases (CaseTyped.twoRayStar_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨0, π, CaseTyped.twoRayStar_rayRef_zero⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨1, t, CaseTyped.twoRayStar_rayRef_one⟩,
      fun {k p p' c ℓ u u'} h h' => by
        rcases (CaseTyped.twoRayStar_rayRef h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (CaseTyped.twoRayStar_rayRef h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl⟩
  have htyped : Typed S (arrowLocation κ a b)
      (CaseTyped.twoRayStar (rootSite 0) π (rootSite 1) t) := fun k s hs => by
    obtain ⟨rfl, rfl⟩ := twoRayStar_apply hs
    exact ⟨Γ, twoRayStar_typed ha hb hπ ht⟩
  exact rcShaped_of_arrowShape ha hb hshape htyped ⟨1, fun k hk => by rw [hoccurs hk]; decide⟩
    ⟨0, rfl⟩ fun hne h h' =>
      absurd ((CaseTyped.twoRayStar_rayRef h).1.trans (CaseTyped.twoRayStar_rayRef h').1.symm) hne

end OneStar

/-! ## `[x ↦ w]`, `w` fresh, between types of `M_c^N` -/

section Fresh

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {B : CaseSort natSignature.Base}

/-- **A sort context for `[x ↦ w]`** (calibration; ledger G3.PM): `x`, the variable `0`, of sort
`N`, and `w`, the variable `1`, of the output type. -/
def freshArrowCtx (B : CaseSort natSignature.Base) : SortCtx natSignature :=
  fun y => if y = 0 then some sortNat else if y = 1 then some B else none

/-- (calibration; ledger G3.PM) `Fixtures.freshArrow` is the one-star arrow `[+i(x), −o(w)]`. -/
theorem freshArrow_eq_twoRayStar :
    Fixtures.freshArrow = CaseTyped.twoRayStar (rootSite 0) X (rootSite 1) (.var 1) :=
  rfl

/-- (calibration; ledger G3.PM) Its star is typed under `freshArrowCtx`. -/
theorem freshArrow_typed (ha : κ a = some sortNat) (hb : κ b = some B) :
    ∀ j, RayTyped natSignature (arrowLocation κ a b) (freshArrowCtx B)
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) (.var 1)]).2 j) :=
  twoRayStar_typed ha hb (.var ⟨rfl, natSortInhabited _⟩) (.var ⟨rfl, natSortInhabited _⟩)

/-- **`[x ↦ w]` is R_c-shaped at `N → B`** (calibration; ledger G3.PM), for every type `B` of
`M_c^N`. -/
theorem freshArrow_rcShaped (ha : κ a = some sortNat) (hb : κ b = some B) :
    RcShaped κ (arrowPlacement a b) Fixtures.freshArrow :=
  rcShaped_twoRayStar (Γ := freshArrowCtx B) ha hb (.var ⟨rfl, natSortInhabited _⟩)
    (.var ⟨rfl, natSortInhabited _⟩)

/-- (calibration; ledger G3.PM) The closed sorted substitution `x ↦ v`, `w ↦ u`. -/
theorem closedSorted_freshArrowCtx {v u : Term signature} (hv : IsValue natSignature sortNat v)
    (hu : IsValue natSignature B u) :
    ClosedSorted natSignature (freshArrowCtx B) fun y => if y = 0 then v else u := by
  intro y s hy
  show IsValue natSignature s (if y = 0 then v else u)
  unfold freshArrowCtx at hy
  by_cases h0 : y = 0
  · rw [ite_eq_left h0] at hy ⊢
    cases hy
    exact hv
  · rw [ite_eq_right h0] at hy ⊢
    by_cases h1 : y = 1
    · rw [ite_eq_left h1] at hy
      cases hy
      exact hu
    · rw [ite_eq_right h1] at hy
      cases hy

/-- **The relation of `[x ↦ w]` at `N → B` is `V_N × V_B`** (calibration; ledger G3.PM): every
value of `N` is related to every value of `B`, the output's variable being fresh. -/
theorem arrowRel_freshArrow_iff (ha : κ a = some sortNat) (hb : κ b = some B)
    {x y : Term signature} :
    ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) Fixtures.freshArrow x y ↔
      IsValue natSignature sortNat x ∧ IsValue natSignature B y := by
  constructor
  · exact isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb)
  · rintro ⟨hx, hy⟩
    exact ⟨0, _, freshArrowCtx B, rfl, freshArrow_typed ha hb, ⟨0, by decide⟩, ⟨1, by decide⟩, X,
      .var 1, rfl, rfl, _, closedSorted_freshArrowCtx hx hy, rfl, rfl⟩

/-- **`[x ↦ w]` is exhaustive at `N`** (calibration; ledger G3.PM): every numeral is an instance of
`x`. -/
theorem freshArrow_exhaustiveAt (ha : κ a = some sortNat) (hb : κ b = some B) :
    ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) sortNat Fixtures.freshArrow :=
  fun v hv => ⟨0, _, freshArrowCtx B, ⟨0, by decide⟩, X, rfl, freshArrow_typed ha hb, rfl, _,
    closedSorted_freshArrowCtx hv (isValue_natValue B), rfl⟩

/-- **`[x ↦ w]` is not determinate** (calibration; ledger G3.PM): `w` is in the output and not in
the input, at every output type. -/
theorem freshArrow_not_determinate (ha : κ a = some sortNat) (hb : κ b = some B) :
    ¬ Determinate (arrowLocation κ a b) (arrowPlacement a b) Fixtures.freshArrow := by
  intro h
  obtain ⟨p, ℓ, t, -, hp, ht⟩ := h 0 _ rfl (freshArrowCtx B) (freshArrow_typed ha hb) 1 B
    ⟨1, by decide⟩ rfl (hasVar_siteRay (b := false) (ℓ := rootSite 1) (t := .var 1) rfl)
  match p, hp with
  | ⟨0, _⟩, hp =>
      have hX : X = t := (LocalisedStellar.siteRay_inj hp).2.2
      rw [← hX] at ht
      exact absurd (show (0 : Nat) = 1 from ht) (by decide)
  | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
  | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])

/-- (calibration; ledger G3.PM) The normalisation keeps no occurrence of `w`: it is in no ray of
the star but the output. -/
theorem freshArrow_not_kept :
    decide (1 ∈ keptVars (rootSite 1) (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (.var 1)])) = false := by
  refine decide_eq_false fun hm => ?_
  obtain ⟨p, hpm, hpy⟩ := mem_keptVars.mp hm
  match p, hpm, hpy with
  | ⟨0, _⟩, _, hpy =>
      obtain ⟨_, hpy⟩ := hpy
      exact absurd (show (0 : Nat) = 1 from hpy) (by decide)
  | ⟨1, _⟩, hpm, _ =>
      have htrue : isMinusRayAt (rootSite 1)
          (LocalisedStellar.siteRay false (rootSite 1) (.var 1)) = true :=
        isMinusRayAt_siteRay.mpr ⟨rfl, rfl⟩
      exact absurd (htrue.symm.trans hpm) (by decide)
  | ⟨n + 2, h⟩, _, _ => exact absurd h (by simp [listStar])

/-- **The output ray of the normal form of `[x ↦ w]`** (calibration; ledger G3.PM): `−o(w)` with
`w` filled along the output type `B`, kept when `B` is no singleton type and replaced by `B`'s
value when it is. -/
theorem rayRef_freshNormalNat_freshArrow (B : CaseSort natSignature.Base) :
    (freshNormalNat (rootSite 1) B Fixtures.freshArrow).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1)
        (if natUnitLike B then natValue B else .var 1)) := by
  have hs : Fixtures.freshArrow 0 = some (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (.var 1)]) := rfl
  unfold freshNormalNat
  rw [rayRef_freshNormal_at natOracle natUnitLike natValue hs,
    freshArrow_eq_twoRayStar, CaseTyped.twoRayStar_rayRef_one, Option.map_some,
    freshFillRay_minus_at]
  show some (LocalisedStellar.siteRay false (rootSite 1)
    (if decide (1 ∈ keptVars (rootSite 1) (listStar
        [LocalisedStellar.siteRay true (rootSite 0) X,
          LocalisedStellar.siteRay false (rootSite 1) (.var 1)])) || !natUnitLike B then .var 1
      else natValue B)) = _
  rw [freshArrow_not_kept, Bool.false_or]
  cases natUnitLike B <;> rfl

end Fresh

/-! ## A fresh variable at a singleton type: the normalisation repairs it -/

section SingletonFresh

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}

/-- **At `N → 1`, the relation of `[x ↦ w]` is functional** (calibration; ledger G3.PM): its
outputs are values of `1`, which has one. -/
theorem freshArrow_unit_functional (ha : κ a = some sortNat) (hb : κ b = some .one) :
    ∀ x y y', ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow x y' → y = y' := fun _ _ _ h h' =>
  (eq_unitTerm_of_isValue_one ((arrowRel_freshArrow_iff ha hb).mp h).2).trans
    (eq_unitTerm_of_isValue_one ((arrowRel_freshArrow_iff ha hb).mp h').2).symm

/-- **A non-determinate arrow with a fresh variable at a singleton type, which the normalisation
repairs** (calibration; ledger G3.PM; the review of #518, item 7: "with a non-determinate
singleton-fresh and genuine N-fresh counterexample"; DT report l. 324, the admissible partner; VDT
report l. 246, the one-value precision; TFa record 7230024791 (corrected) §2, "at a one-value
codomain, [+i(w), −o(v : 1)] ≃_c const ⋆"): `[+i(x), −o(w)]` at `N → 1`, `w : 1` fresh. It is
R_c-shaped, exhaustive, with a functional relation, and not determinate, so no case-defined arrow.
Its normal form `f°` has the same guard and the output `−o(⋆)`, `w` replaced by the value of `1`;
`f°` is a case-defined arrow, with the relation of `f`, and `f ≃_c f°`. -/
theorem freshArrow_unit_repaired (ha : κ a = some sortNat) (hb : κ b = some .one) :
    (RcShaped κ (arrowPlacement a b) Fixtures.freshArrow ∧
      ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) sortNat Fixtures.freshArrow ∧
      ¬ Determinate (arrowLocation κ a b) (arrowPlacement a b) Fixtures.freshArrow ∧
      ¬ CaseArrow κ a b Fixtures.freshArrow) ∧
    ((freshNormalNat (rootSite 1) .one Fixtures.freshArrow).rayRef 0 0 =
        some (LocalisedStellar.siteRay true (rootSite 0) X) ∧
      (freshNormalNat (rootSite 1) .one Fixtures.freshArrow).rayRef 0 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) unitTerm)) ∧
    CaseArrow κ a b (freshNormalNat (rootSite 1) .one Fixtures.freshArrow) ∧
    (∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        (freshNormalNat (rootSite 1) .one Fixtures.freshArrow) x y ↔
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow x y) ∧
    EquivC (arrowLocation κ a b) Fixtures.freshArrow
      (freshNormalNat (rootSite 1) .one Fixtures.freshArrow) := by
  have hf := freshArrow_rcShaped ha hb
  have hex := freshArrow_exhaustiveAt ha hb
  have hnd := freshArrow_not_determinate ha hb
  refine ⟨⟨hf, hex, hnd, fun h => hnd h.1.determinate⟩, ⟨?_, rayRef_freshNormalNat_freshArrow .one⟩,
    caseArrow_freshNormalNat ha hb hf hex (freshArrow_unit_functional ha hb)⟩
  exact (rayRef_freshNormalNat_plus_iff hf.typed).mpr CaseTyped.twoRayStar_rayRef_zero

end SingletonFresh

/-! ## A genuine fresh variable at `N`: not functional, so no such arrow -/

section NatFresh

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}

/-- **At `N → N`, the relation of `[x ↦ w]` is not functional** (calibration; ledger G3.PM): `0`
is related to `0` and to `1`. -/
theorem freshArrow_nat_not_functional (ha : κ a = some sortNat) (hb : κ b = some sortNat) :
    ¬ ∀ x y y', ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow x y' → y = y' := fun h =>
  absurd (numeral_injective (h (numeral 0) (numeral 0) (numeral 1)
    ((arrowRel_freshArrow_iff ha hb).mpr ⟨isValue_numeral 0, isValue_numeral 0⟩)
    ((arrowRel_freshArrow_iff ha hb).mpr ⟨isValue_numeral 0, isValue_numeral 1⟩))) (by decide)

/-- **A genuine fresh variable at `N`, which is not functional, so has no such arrow**
(calibration; ledger G3.PM; the review of #518, item 7; IK report l. 273, "[x ↦ w], with w : N
fresh"; DT report ll. 24–25, Study 8's counterexample, at `N`): `[+i(x), −o(w)]` at `N → N`,
`w : N` fresh. It is R_c-shaped and exhaustive, but its relation is `ℕ × ℕ`, not functional: the
criterion fails, `N` being no one-value type, and the normalisation leaves `w` in place. So it is
`≃_c` to no case-defined arrow, and no case-defined arrow has its relation: the hypothesis of
`semanticDeterminacyNat` that the relation is functional cannot be dropped. -/
theorem freshArrow_nat_no_caseArrow (ha : κ a = some sortNat) (hb : κ b = some sortNat) :
    (RcShaped κ (arrowPlacement a b) Fixtures.freshArrow ∧
      ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) sortNat Fixtures.freshArrow) ∧
    (¬ FreshOutputsOneValue natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        Fixtures.freshArrow ∧
      (freshNormalNat (rootSite 1) sortNat Fixtures.freshArrow).rayRef 0 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) (.var 1))) ∧
    (¬ ∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) Fixtures.freshArrow g) ∧
    ¬ ∃ g, CaseArrow κ a b g ∧
      ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y ↔
        ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          Fixtures.freshArrow x y := by
  have hf := freshArrow_rcShaped ha hb
  have hnf := freshArrow_nat_not_functional ha hb
  refine ⟨⟨hf, freshArrow_exhaustiveAt ha hb⟩, ⟨fun hfresh => hnf ?_,
    rayRef_freshNormalNat_freshArrow sortNat⟩, ?_, ?_⟩
  · exact functional_of_freshOutputsOneValue (arrowLocation_isCaseTyped ha hb).1
      (arrowLocation_isCaseTyped ha hb).2 (arrowShape_of_rcShaped ha hb hf) hf.splits hfresh
  · rintro ⟨g, hg, hfg⟩
    exact hnf ((equivC_caseArrow_iff_at natOracle isValue_natValue oneValueSort_nat_iff ha hb hf
      (exists_occurs_of_rcShaped hf)).mp ⟨g, hg, hfg⟩).2
  · rintro ⟨g, hg, hrel⟩
    exact hnf fun x y y' hy hy' => functional_of_rcAdmissible_at ha hb hg.1 x y y'
      ((hrel x y).mpr hy) ((hrel x y').mpr hy')

end NatFresh

end TranscendentalSyntax.MLL.CaseTyped.Naturals
