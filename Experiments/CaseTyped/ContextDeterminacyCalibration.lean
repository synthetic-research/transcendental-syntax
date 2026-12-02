import Experiments.CaseTyped.ContextDeterminacy
import Experiments.CaseTyped.ContextCompositionCalibration

/-!
# R_c⁺: a calibration of relative determinacy (the review of #510, P1)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of
`CaseTyped.ContextDeterminacy`: along one context, HD3d's constant `f = a` at `1 → 2`, `ContextOK`
and reachable functionality come apart both ways. Each claim is quantified over every composite,
and each existence claim is stated apart, under `HMGU`, so that nothing holds by vacuity.

**What it proves.**
- *A uniquely admitting branch with a fresh output of sort `2`* (`contextDeterminacy_ctxFreshTwo`):
  `f` then `[+i(x), −o(y)]` at `2 → 2` (`calFreshOutput`, `y` fresh). Its one star admits
  `a = inl ⋆` and no other star does, so `ContextOK f M` holds; it relates `a` to `inl ⋆` and to
  `inr ⋆`, so `M` is not reachably functional. Every composite has exactly one occurrence admitting
  `⋆`, is R_c-shaped and a member of `⊢ 1^⊥, 2`, relates `⋆` to the two values of `2`, has a fresh
  output variable of a type with two values, and is `≃_c` to no case-defined arrow.
- *The converse separation, duplicate branches with one value* (`contextDeterminacy_ctxRepeat`):
  `f` then #502's `M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) relates `a` to `⋆` alone, so it is
  reachably functional, as every candidate into `1` is, and fails `ContextOK`, two of its stars
  admitting `a`. Every
  composite has two occurrences admitting `⋆`, and its relation is a total function, yet it is not
  a member and is `≃_c` to no case-defined arrow (`composite_equivC_caseArrow_iff`). For contrast,
  `f` then `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`), `≃_c` to `M_a` (#502) and also relating `a`
  to `⋆` alone, satisfies both, and the normal form of every composite is a case-defined arrow,
  `≃_c` to it. So whether a composite is
  `≃_c` to a case-defined arrow is no function of the raw `≃_c`-class of `M`, nor of `R_M` at the
  inputs that `f` reaches.

**Source contract.**
- The review of #510, its P1: "Add a fixture with a uniquely admitting branch and a fresh output
  variable at sort 2: ContextOK holds but functionality fails. Retain the converse separation with
  duplicate branches producing the same value"; and its item 5: "duplicate reachable branches give
  two occurrences despite identical output values … Retain these regressions".
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4b, l. 15: "a single fresh
  output variable of sort 2 gives one input-matching branch but two output values; two duplicate
  closed stars give two input matches but one output value". HD4c, l. 19: "Use f constant a from
  HD3: ContextOK(f,M), not ContextOK(f,M')". HD4f, l. 37: "Relative branch uniqueness is stricter
  than extensional functionality. The duplicate-star example at b is functionally single-valued but
  fails ContextOK at b".
- The HD3 record, issuecomment-7327598315, HD3d (`f`, the constant `a`).

**What is not claimed.** That a composite is a case-defined arrow itself: the positive case is
stated of its normal form. HD4e's extensional repair of `M_a`'s composites, other fixtures, and
empty factors (#504). No Gate 0 definition, no `ContextOK` and no target is changed.

**Choices made here.**
- *The fixtures* are #502's, #505's and #496's, imported, not redefined: `ctxRepeatA` and
  `ctxRepeatB` (`CaseTyped.ContextCalibration`), `ctxConstInl`
  (`CaseTyped.ContextSpecializationCalibration`) and `calFreshOutput`
  (`CaseTyped.CompositionCalibration`), the last at `2 → 2`, so that both fixtures share the context
  `f`; its relation is `calFreshOutput_arrowRel`, at any types.
- *Counts* are `ClassCount` with equality on indices, read off a list without repetition
  (`classCount_eq_length`), as `CaseTyped.ContextCompositionCalibration` counts them.
- *The contrast* `M_b` is stated with its normal form, `composite_caseArrow_freshNormal`.

**Choice.** `Classical.choice` is used by both theorems, through `CaseTyped.Composition`, IC6, D1-a
and D1-b: `contextDeterminacy_ctxFreshTwo` and `contextDeterminacy_ctxRepeat`.

**Ledger** (plan §4). Scope: base. Calibration: the two fixture theorems (G1.D4, with the HD4
record, and HD3's for `f`). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextDeterminacy`, for the theorems (`ReachablyFunctional`,
`composite_functional_iff_reachablyFunctional`, `composite_arrowSequent_iff_contextOK`,
`composite_freshOutputsOneValue_iff_reachablyFunctional`,
`composite_equivC_caseArrow_iff_reachablyFunctional`, `composite_caseArrow_freshNormal`,
`composite_equivC_caseArrow_iff`, `contextDeterminacy`); `CaseTyped.ContextCompositionCalibration`,
for #510's fixtures (`contextComposition_ctxRepeat`, `classCount_eq_length`,
`groundSplit_two_one_perStarArrow`). Through it `CaseTyped.ContextCalibration` (`ctxRepeatA`,
`ctxRepeatB`, `exists_subst_of_admitsInput_groundSplit`, `inl_unit_ne_inr_unit`),
`CaseTyped.ContextSpecializationCalibration` (`ctxConstInl`, `ctxConstInl_arrowRel`,
`ctxConstInl_caseArrow`, `contextOK_ctxRepeat`), `CaseTyped.CompositionCalibration`
(`calFreshOutput`, `calFreshOutput_rcShaped`, `calFreshOutput_arrowRel`, `genValues_two`),
`CaseTyped.Realisation` (`arrowRel_groundSplit_iff`) and `CaseTyped.ContextComposition`
(`composite_admitsInput_count`). It is a calibration module: it
imports `CaseTyped.ContextCompositionCalibration` to reuse its fixtures, as the brief of this step
asks, and no other calibration module directly; no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## A uniquely admitting branch with a fresh output of sort `2` -/

section FreshTwo

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `[+i(x), −o(y)]` at `2 → 2`: a uniquely admitting branch with a fresh output of sort
`2`, so `ContextOK` holds, reachable functionality fails, and no composite is `≃_c` to a
case-defined arrow** (calibration; ledger G1.D4, given S0.*, S1.wire, L.hMGU; the review of #510,
P1: "Add a fixture with a uniquely admitting branch and a fresh output variable at sort 2: ContextOK
holds but functionality fails"; HD4b, l. 15: "a single fresh output variable of sort 2 gives one
input-matching branch but two output values"). At `1 → 2 → 2`: `f` (`ctxConstInl`), the constant `a
= inl ⋆`, then `M = [+i(x), −o(y)]` (`calFreshOutput`), `x` and `y` of sort `2`, `y` fresh. `M` is
R_c-shaped; its one star admits `a`, and no other star does, so `ContextOK f M`; and `M` relates `a`
to `inl ⋆` and to `inr ⋆`, so it is not reachably functional. With principal unifiers a composite
exists; and every composite `E`
- has exactly one occurrence admitting `⋆` (`composite_admitsInput_count`);
- is R_c-shaped and a member of `⊢ 1^⊥, 2` (`composite_arrowSequent_iff_contextOK`, D1-a);
- relates `⋆` to `inl ⋆` and to `inr ⋆`, and to nothing else (#503's relation, `R_M ∘ R_f`);
- has a fresh output variable of a type with two values
  (`composite_freshOutputsOneValue_iff_reachablyFunctional`);
- is `≃_c` to no case-defined arrow (`composite_equivC_caseArrow_iff_reachablyFunctional`). -/
theorem contextDeterminacy_ctxFreshTwo (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement a b) calFreshOutput ∧
      (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
        (inlTerm unitTerm) k ↔ k = 0) ∧
      ContextOK κ g a b ctxConstInl calFreshOutput ∧
      ¬ ReachablyFunctional κ g a b ctxConstInl calFreshOutput ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl calFreshOutput E) ∧
      ∀ E, CompositeExecution a ctxConstInl calFreshOutput E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 1 ∧
        RcShaped κ (arrowPlacement g b) E ∧ arrowSequent κ g b E ∧
        (∀ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E unitTerm z ↔
          z = inlTerm unitTerm ∨ z = inrTerm unitTerm) ∧
        ¬ FreshOutputsOneValue genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hrel := ctxConstInl_arrowRel hg ha
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (hrel _ _).mpr ⟨rfl, rfl⟩
  have hMrc : RcShaped κ (arrowPlacement a b) calFreshOutput := calFreshOutput_rcShaped ha hb
  have hM : PerStarArrow κ a b calFreshOutput := perStarArrow_of_rcShaped ha hMrc
  have hMne : ∃ j, (calFreshOutput j).isSome = true := ⟨0, rfl⟩
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  -- the one star admits `a`, and no other star does
  have hzero : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      (inlTerm unitTerm) k → k = 0 := fun k h => by
    obtain ⟨c, -, hc, -⟩ := exists_subst_of_admitsInput_groundSplit (dom := [X])
      (u := fun _ => Fixtures.varY) h
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  have hadm : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      (inlTerm unitTerm) k ↔ k = 0 := fun k => by
    refine ⟨hzero k, ?_⟩
    rintro rfl
    obtain ⟨k', hk'⟩ := exists_admitsInput_of_arrowRel
      ((calFreshOutput_arrowRel (κ := κ) ha hb).mpr ⟨hl, hl⟩)
    obtain rfl := hzero k' hk'
    exact hk'
  have hok : ContextOK κ g a b ctxConstInl calFreshOutput := fun γ y h => by
    obtain ⟨-, rfl⟩ := (hrel γ y).mp h
    exact ⟨0, (hadm 0).mpr rfl, fun k' hk' => (hadm k').mp hk'⟩
  -- `a` goes to both values of `2`
  have hnrf : ¬ ReachablyFunctional κ g a b ctxConstInl calFreshOutput := fun h =>
    inl_unit_ne_inr_unit (h unitTerm (inlTerm unitTerm) _ _ hpy
      ((calFreshOutput_arrowRel ha hb).mpr ⟨hl, hl⟩) ((calFreshOutput_arrowRel ha hb).mpr ⟨hl, hr⟩))
  refine ⟨hMrc, hadm, hok, hnrf, (contextDeterminacy hg ha hb hcase hM hMne hok).1, fun E hE => ?_⟩
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hmem := (composite_arrowSequent_iff_contextOK hg ha hb hcase hM hMne hE).mpr hok
  -- the relation at `⋆`: `R_M` at `a`, every value of `2`
  have hEstar : ∀ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E
      unitTerm z ↔ z = inlTerm unitTerm ∨ z = inrTerm unitTerm := fun z => by
    have hz : IsValue genSignature Fixtures.two z ↔
        z = inlTerm unitTerm ∨ z = inrTerm unitTerm := by
      rw [← mem_genValues_iff, genValues_two]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine (hErel unitTerm z).trans (Iff.trans ⟨?_, ?_⟩ hz)
    · rintro ⟨_, _, hyz⟩
      exact ((calFreshOutput_arrowRel ha hb).mp hyz).2
    · intro hzv
      exact ⟨inlTerm unitTerm, hpy, (calFreshOutput_arrowRel ha hb).mpr ⟨hl, hzv⟩⟩
  exact ⟨((composite_admitsInput_count hg ha hb hcase hM hMne hE hpy 1).1).mpr
      (classCount_eq_length (ks := [0]) (by decide) fun k => by rw [hadm k]; simp),
    rcShaped_of_arrowSequent hg hb hmem, hmem, hEstar,
    fun h => hnrf ((composite_freshOutputsOneValue_iff_reachablyFunctional hg ha hb hcase hM hMne
      hok hE).mp h),
    fun h => hnrf ((composite_equivC_caseArrow_iff_reachablyFunctional hg ha hb hcase hM hMne hok
      hE).mp h)⟩

end FreshTwo

/-! ## The converse separation: duplicate branches with one value -/

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `M_a`: reachably functional, `ContextOK` failing, and no composite `≃_c` to a
case-defined arrow; `f` then `M_b`: both, and every composite's normal form is a case-defined
arrow** (calibration; ledger G1.D4, given S0.*, S1.wire, L.hMGU; the review of #510, P1: "Retain the
converse separation with duplicate branches producing the same value"; HD4f, l. 37: "Relative branch
uniqueness is stricter than extensional functionality"; HD4c, l. 19: "Use f constant a from HD3").
At `1 → 2 → 1`, `f` (`ctxConstInl`) reaches `a = inl ⋆` alone, where stars `0` and `1` of `M_a = {a
→ ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) admit the input, each with the output `⋆`, and star `0` alone of
`M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`); `M_b ≃_c M_a` (#502). Both relate `a` to `⋆` alone
(`arrowRel_groundSplit_iff`), so both are reachably functional, as every candidate into `1` is;
`ContextOK f M_b` holds and `ContextOK f M_a` fails (`contextOK_ctxRepeat`). With principal unifiers
composites exist; and
- every composite `E` of `f` then `M_a` has exactly two occurrences admitting `⋆` (#510,
  `contextComposition_ctxRepeat`), and its relation is a total function (exhaustive, and functional
  by `composite_functional_iff_reachablyFunctional`), yet it is not a member
  (`composite_arrowSequent_iff_contextOK`) and is `≃_c` to no case-defined arrow
  (`composite_equivC_caseArrow_iff`): `ContextOK` cannot be dropped from relative determinacy;
- every composite `E` of `f` then `M_b` has a normal form `E°` that is a case-defined arrow, and
  `E ≃_c E°` (`composite_caseArrow_freshNormal`). -/
theorem contextDeterminacy_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    (∀ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA
        (inlTerm unitTerm) z ↔ z = unitTerm) ∧
      (∀ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatB
        (inlTerm unitTerm) z ↔ z = unitTerm) ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatA ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatB ∧
      ContextOK κ g a b ctxConstInl ctxRepeatB ∧
      EquivC (arrowLocation κ a b) ctxRepeatB ctxRepeatA ∧
      (HMGU → (∃ E, CompositeExecution a ctxConstInl ctxRepeatA E) ∧
        ∃ E, CompositeExecution a ctxConstInl ctxRepeatB E) ∧
      (∀ E, CompositeExecution a ctxConstInl ctxRepeatA E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 2 ∧
        ArrowRelTotalFunction genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) .one E ∧
        ¬ arrowSequent κ g b E ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxRepeatB E →
        CaseArrow κ g b (freshNormal (rootSite 1) .one E) ∧
          EquivC (arrowLocation κ g b) E (freshNormal (rootSite 1) .one E) := by
  obtain ⟨hcase, hokB, hnokA, -, -, heq⟩ := contextOK_ctxRepeat hg ha hb
  obtain ⟨-, -, hex, hallA, -⟩ := contextComposition_ctxRepeat hg ha hb
  have hrc := hcase.1.toRcShaped
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hB : PerStarArrow κ a b ctxRepeatB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hAne : ∃ j, (ctxRepeatA j).isSome = true := ⟨0, rfl⟩
  have hBne : ∃ j, (ctxRepeatB j).isSome = true := ⟨0, rfl⟩
  -- both relate `a` to `⋆` alone: their guards are values of `2`, their outputs `⋆`
  have hdom : ∀ {l : List (Term signature)},
      (∀ c ∈ l, c = inlTerm unitTerm ∨ c = inrTerm unitTerm) → ∀ c ∈ l,
        IsValue genSignature Fixtures.two c ∧
          InT genSignature ((fun _ _ => none : Term signature → SortCtx genSignature) c) .one
            unitTerm := fun hl c hc =>
    ⟨by rcases hl c hc with rfl | rfl
        · exact .inl .unit
        · exact .inr .unit, .unit⟩
  have hrelA : ∀ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
      ctxRepeatA (inlTerm unitTerm) z ↔ z = unitTerm := fun z => by
    unfold ctxRepeatA
    rw [arrowRel_groundSplit_iff ha hb (hdom (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)), instanceSet_value_iff (τ := .one) .unit]
    simp
  have hrelB : ∀ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
      ctxRepeatB (inlTerm unitTerm) z ↔ z = unitTerm := fun z => by
    unfold ctxRepeatB
    rw [arrowRel_groundSplit_iff ha hb (hdom (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)), instanceSet_value_iff (τ := .one) .unit]
    simp
  -- every candidate into `1` is reachably functional: `1` has one value
  have hone : ∀ M, ReachablyFunctional κ g a b ctxConstInl M := fun M _ _ z z' _ hz hz' =>
    (eq_unitTerm_of_isValue_one (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hz).2).trans
      (eq_unitTerm_of_isValue_one (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
        (arrowLocation_sortAt_output.trans hb) hz').2).symm
  refine ⟨hrelA, hrelB, hone _, hnokA, hone _, hokB, heq, hex, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨h2, hEex, -⟩ := hallA E hE
    obtain ⟨hEp, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
      (exists_occurs_of_rcShaped hrc) hA hAne).2 E hE
    exact ⟨h2, ⟨(exhaustiveAt_iff_arrowRel hEp.shape).mp hEex,
        (composite_functional_iff_reachablyFunctional hg ha hb hcase hA hAne hE).mpr (hone _)⟩,
      fun h => hnokA ((composite_arrowSequent_iff_contextOK hg ha hb hcase hA hAne hE).mp h),
      fun h => hnokA ((composite_equivC_caseArrow_iff hg ha hb hcase hA hAne hE).mp h).1⟩
  · obtain ⟨h1, h2, -⟩ := composite_caseArrow_freshNormal hg ha hb hcase hB hBne hokB (hone _) hE
    exact ⟨h1, h2⟩

end Repeat

end TranscendentalSyntax.MLL.CaseTyped
