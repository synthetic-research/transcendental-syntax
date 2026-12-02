import Experiments.CaseTyped.ContextRepair
import Experiments.CaseTyped.ContextDeterminacyCalibration

/-!
# R_c⁺: a calibration of the extensional repair (the review of #516, items 3 and 6)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.ContextRepair`,
along one context, HD3d's constant `f = a` at `1 → 2`. Each claim about composites is quantified
over every composite, and each existence claim is stated apart, under `HMGU`, so that nothing holds
by vacuity.

**What it proves.**
- *`M_a`, both ways* (`contextRepair_ctxRepeat`): `f` then #502's `M_a = {a → ⋆, a → ⋆, b → ⋆}`
  (`ctxRepeatA`) is reachably total and reachably functional, and fails `ContextOK`. The positive
  regression of the extensional repair: the ground table `{⋆ → ⋆}` at `1 → 1` (`ctxUnitTable`) is a
  case-defined arrow whose relation is exactly `R_{M_a} ∘ R_f = {(⋆, ⋆)}`, and every composite has
  that relation. The negative regression of raw `≃_c`: no composite is `≃_c` to the table, nor to
  any case-defined arrow (#516).

**Source contract.**
- The review of #516, item 6: "RepeatA should be the positive regression of extensional repair and
  negative regression of raw EquivC".
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4f, l. 37: "The duplicate-star
  example at b is functionally single-valued but fails ContextOK at b". HD4e, l. 31: "a separate
  extensional repair can exist even though ContextOK fails".
- The HD3 record, issuecomment-7327598315, HD3d (`f`, the constant `a`).

**What is not claimed.** That a composite is a case-defined arrow, or equal to the table; a general
theorem beyond `CaseTyped.ContextRepair`'s; that the repair composes. No Gate 0 definition, no
`ContextOK`, no `ReachablyFunctional` and no target is changed.

**Choices made here.**
- *The fixtures* are #502's and #505's, imported, not redefined: `ctxRepeatA`
  (`CaseTyped.ContextCalibration`) and `ctxConstInl` (`CaseTyped.ContextSpecializationCalibration`).
- *The repaired arrow* is named as the ground table that `CaseTyped.ContextRepair` builds,
  `groundSplit (genValues 1) fun _ => ⋆`, the one closed star `[+i(⋆), −o(⋆)]`.

**Choice.** `Classical.choice` is used by `contextRepair_ctxRepeat`, through
`CaseTyped.Composition`, IC6, D1-a and D1-b. `ctxUnitTable` uses none.

**Ledger** (plan §4). Scope: base. Calibration: `ctxUnitTable` (data, G1.cmor) and the fixture
theorem `contextRepair_ctxRepeat` (G1.D4, given S0.*, S1.wire, L.hMGU), with the HD4 record, and
HD3's for `f`. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextRepair`, for the theorems (`ReachablyTotal`,
`caseArrow_groundSplit_reachable`, `composite_equivC_repair_iff_contextOK`);
`CaseTyped.ContextDeterminacyCalibration`, for #516's fixture (`contextDeterminacy_ctxRepeat`).
Through it `CaseTyped.ContextCompositionCalibration` (`groundSplit_two_one_perStarArrow`),
`CaseTyped.ContextCalibration` (`ctxRepeatA`) and `CaseTyped.ContextSpecializationCalibration`
(`ctxConstInl`, `ctxConstInl_arrowRel`, `ctxConstInl_caseArrow`). It is a calibration module: it
imports `CaseTyped.ContextDeterminacyCalibration` to reuse its fixtures, as the brief of this step
allows, and no other calibration module directly; no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## `M_a`, both ways: the repair's positive regression, and raw `≃_c`'s negative one -/

/-- **The ground table `{⋆ → ⋆}` at `1 → 1`** (calibration; ledger G1.cmor; the review of #516,
item 6: "by explicit ground-table realization"): the ground split over `V_1` with the output `⋆`,
the one closed star `[+i(⋆), −o(⋆)]`. It is the ground table that `CaseTyped.ContextRepair` builds
for a context `1 → A → 1` that is reachably total, every candidate into `1` being reachably
functional. -/
def ctxUnitTable : RawConstellation signature := groundSplit (genValues .one) fun _ => unitTerm

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `M_a`: the extensional repair holds, by relation, and raw `≃_c` fails** (calibration;
ledger G1.D4, given S0.*, S1.wire, L.hMGU; the review of #516, item 6: "RepeatA should be the
positive regression of extensional repair and negative regression of raw EquivC"; HD4f, l. 37: "The
duplicate-star example at b is functionally single-valued but fails ContextOK at b"). At
`1 → 2 → 1`, `f` (`ctxConstInl`) reaches `a = inl ⋆` alone, where stars `0` and `1` of
`M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) admit the input, each with the output `⋆`. So `M_a`
is reachably total and reachably functional along `f`, and `ContextOK f M_a` fails
(`contextDeterminacy_ctxRepeat`, #516).
- *The repair, positive*: the ground table `{⋆ → ⋆}` (`ctxUnitTable`) is a case-defined arrow
  `1 → 1`; its relation is exactly `{(⋆, ⋆)}`, which is `R_{M_a} ∘ R_f`
  (`caseArrow_groundSplit_reachable`); and every composite of `f` then `M_a` has that relation. An
  equality of relations.
- *Raw `≃_c`, negative*: no composite of `f` then `M_a` is `≃_c` to the table
  (`composite_equivC_repair_iff_contextOK`), nor to any case-defined arrow (#516,
  `composite_equivC_caseArrow_iff`).

With principal unifiers a composite exists, so neither clause holds by vacuity. -/
theorem contextRepair_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ReachablyTotal κ g a b .one ctxConstInl ctxRepeatA ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatA ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧
      CaseArrow κ g b ctxUnitTable ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
        γ z ↔ γ = unitTerm ∧ z = unitTerm) ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
          γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxRepeatA E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxRepeatA E →
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
            γ z) ∧
        ¬ EquivC (arrowLocation κ g b) E ctxUnitTable ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  obtain ⟨hrelA, -, hrfA, hnokA, -, -, -, hex, hallA, -⟩ := contextDeterminacy_ctxRepeat hg ha hb
  have hcase := ctxConstInl_caseArrow hg ha
  have hrel := ctxConstInl_arrowRel hg ha
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hAne : ∃ j, (ctxRepeatA j).isSome = true := ⟨0, rfl⟩
  -- the output that each closed value of `1` reaches: `⋆`, through `a`
  have hu : ∀ γ, IsValue genSignature .one γ → ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA y
          unitTerm := fun γ hγ =>
    ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨eq_unitTerm_of_isValue_one hγ, rfl⟩, (hrelA _).mpr rfl⟩
  obtain ⟨hT, hTrel⟩ := caseArrow_groundSplit_reachable (u := fun _ => unitTerm) hg ha hb hcase
    hrfA hu
  have hTunit : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
      ctxUnitTable γ z ↔ γ = unitTerm ∧ z = unitTerm := fun γ z => (hTrel γ z).trans ⟨?_, ?_⟩
  · refine ⟨fun γ hγ => let ⟨y, h₁, h₂⟩ := hu γ hγ; ⟨y, _, h₁, h₂⟩, hrfA, hnokA, hT, hTunit,
      hTrel, fun hMGU => (hex hMGU).1, fun E hE => ?_⟩
    obtain ⟨hEf, hiff⟩ :=
      composite_equivC_repair_iff_contextOK hg ha hb hcase hA hAne hE hT hTrel
    exact ⟨hEf, fun h => hnokA (hiff.mp h), (hallA E hE).2.2.2⟩
  · rintro ⟨y, hpy, hyz⟩
    obtain ⟨rfl, rfl⟩ := (hrel γ y).mp hpy
    exact ⟨rfl, (hrelA z).mp hyz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨rfl, rfl⟩, (hrelA _).mpr rfl⟩

end Repeat

end TranscendentalSyntax.MLL.CaseTyped
