import Experiments.CaseTyped.CaseArrowContextProofs

/-!
# R_c⁺: the case-defined arrows up to the contextual relations, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two fixtures of
`CaseTyped.CaseArrowContexts`, the calibration of its part 2 (the η condition on the case-defined
arrows), after the review of #546 (review 6173378116), item 5. **Both fixtures are proved as
stated.** Nothing imports this module, and every declaration here is in the namespace
`CaseArrowContexts`.

**What it proves.** At every typing with an atom `a` of sort `2` and an atom `t` of a generated
type `T`, for every closed value `v` of `T`:
- *the constant `x ↦ v` fails η, and its split passes* (`fixtureConstantSplitEta_holds`): the two
  arrows of #546's `constantSplitApart`, which are case-defined, `≃_c` and told apart by a context
  (part 1), are the two sides of the dichotomy. The constant's one star relates `inl ⋆` and
  `inr ⋆` to `v` (`starRelates_constArrow`), so it is not tag-confined
  (`not_tagConfined_constArrow`), has one total star, fails #546's criterion, and, for every
  supplied restriction and copairing `F`, does not have `SameJointHitting` with `F` and, under
  `HMGU` with a product atom, is not `PairingContextEquiv` to it. The split's stars have the
  closed guards `inl ⋆` and `inr ⋆`, so it is tag-confined (`tagConfined_groundSplit_two`), and
  η holds there up to both relations, with no `HMGU`.
- *the iff is about the case-defined arrows only* (`fixtureTwiceCriterion_holds`): the constant
  star taken twice, `x ↦ v` at the indices `0` and `1`, is a per-star arrow
  (`perStarArrow_twice`) whose two stars relate the same pairs (`starRelates_twice_iff`); it is
  no case-defined arrow, its splits being ill-shaped; it is not tag-confined; and it passes the
  criterion, a pattern that one of its stars hits being hit by the other.

**Where `HMGU` and the atoms enter.** Only in the constant's last clause, through
`caseArrowEtaTagConfinement_holds`' completeness, with an atom of sort `T × 2` or `2 × T`. The
other clauses are about supplied executions or about no execution.

**Source contract.** The fixtures are `CaseTyped.CaseArrowContexts`' (`fixtureConstantSplitEta`,
`fixtureTwiceCriterion`), from the review of #546 (review 6173378116), item 5, and the brief of
this step (porter C5, wave 6 of #58's C3 programme), item 2: "If the iff is false, keep the
statement, report the counterexample"; the second fixture shows where the hypothesis that the
arrow is case-defined is used. The library facts used: #546's `constantSplitApart_holds` and
`etaCriterion_iff_twoStars` (`CaseTyped.CoproductEtaProofs`, ll. 889 and 523); #534's
`CoproductContexts.arrowRel_constArrow_at`, read through `CaseTyped.CoproductEtaProofs`'s
imports; `arrowRel_iff_exists_starRelates`, `starRelates_groundSplit_iff`,
`perStarArrow_groundSplit` and `not_splitsWellShaped_of_starRelates`
(`CaseTyped.ContextualCongruenceProofs`, ll. 650, 1773, 1758 and 833); `groundSplit_eq_some` and
`occurs_groundSplit` (`CaseTyped.Realisation`, ll. 178 and 184); `mem_genValues_iff`
(`CaseTyped.PointBiorthogonals`, l. 179); `twoRayStar_isSome` (`CaseTyped.HubChains`, l. 1232);
and this step's `caseArrowEtaTagConfinement_holds`, `caseArrowTagDichotomy_holds` and
`etaCriterion_of_tagConfined` (`CaseTyped.CaseArrowContextProofs`).

**What is not claimed.** Anything beyond the two fixtures: they read the general theorems at two
arrows each. Every failure is for the supplied injections and copairing; nothing is said of a
coproduct or of a category. The constant star taken twice is ill-split and no member.

**Choices made here.**
- *The fixtures are at every `T` and every closed value `v`*, not at one typing, so that `T = 1`
  is #534's fixture `x ↦ ⋆ : 2 → 1` and the others are its generalisation.
- *The constant's relation is read through its arrow relation* (#534's
  `arrowRel_constArrow_at`), its one star being at the index `0`.

**Choice.** Four of the seven declarations use `Classical.choice`: `starRelates_constArrow`,
through #546's `constantSplitApart_holds`, which gives that the constant is case-defined, and
`not_tagConfined_constArrow` through it; `fixtureConstantSplitEta_holds`, through it and the
theorems of `CaseTyped.CaseArrowContextProofs` that it reads; and `fixtureTwiceCriterion_holds`,
through #546's `etaCriterion_iff_twoStars`. `tagConfined_groundSplit_two`, `perStarArrow_twice`
and `starRelates_twice_iff` use `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Calibration, proved: the two fixtures' `_holds` theorems, with
their statements' items and given ids; `starRelates_constArrow`, `not_tagConfined_constArrow`,
`tagConfined_groundSplit_two`, `perStarArrow_twice` and `starRelates_twice_iff` (G1.comp, given
S0.*).

**Imports.** `CaseTyped.CaseArrowContextProofs`, for the theorems the fixtures read; through it
`CaseTyped.CaseArrowContexts`, the fixtures' statements, and `CaseTyped.CoproductEtaProofs`. No
other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseArrowContexts

section Fixtures

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a t : Nat}
  {T : CaseSort genSignature.Base} {v : Term signature}

/-- **The constant's star relates every value of `2` to `v`** (calibration; ledger G1.comp,
given S0.*): the constant `x ↦ v` is case-defined (#546's `constantSplitApart`), so of the arrow
shape; its arrow relation is every value of `2` with `v` (#534's `arrowRel_constArrow_at`), the
union of its stars' relations (`arrowRel_iff_exists_starRelates`); and its one star is at the
index `0` (`twoRayStar_isSome`). -/
theorem starRelates_constArrow (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) {x : Term signature}
    (hx : IsValue genSignature Fixtures.two x) :
    StarRelates κ a t (CoproductContexts.constArrow v) 0 x v := by
  have hc : CaseArrow κ a t (CoproductContexts.constArrow v) :=
    (CoproductEta.constantSplitApart_holds κ a t T v ha ht hv).1.1
  obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates
    (perStarArrow_of_rcShaped ha hc.1.toRcShaped).shape).mp
    ((CoproductContexts.arrowRel_constArrow_at (sortInhabited_gen _) ha ht hv x v).mpr ⟨hx, rfl⟩)
  obtain rfl := twoRayStar_isSome hk.occurs
  exact hk

/-- **The constant is not tag-confined** (calibration; ledger G1.comp, given S0.*): its star
relates `inl ⋆` and `inr ⋆` (`starRelates_constArrow`). -/
theorem not_tagConfined_constArrow (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) :
    ¬ TagConfined κ a t (CoproductContexts.constArrow v) := fun hc =>
  hc 0 ⟨⟨unitTerm, v, starRelates_constArrow ha ht hv (.inl .unit)⟩,
    ⟨unitTerm, v, starRelates_constArrow ha ht hv (.inr .unit)⟩⟩

/-- **The ground split of the values of `2` is tag-confined** (calibration; ledger G1.comp, given
S0.*): each of its stars has a closed value of `2` for its guard (`groundSplit_eq_some`,
`mem_genValues_iff`), and relates that value only (`starRelates_groundSplit_iff`), a closed term
being its own instance; `inl ⋆` and `inr ⋆` are apart (`injTerm_inj`). No choice. -/
theorem tagConfined_groundSplit_two (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) :
    TagConfined κ a t (groundSplit (genValues Fixtures.two) fun _ => v) := by
  rintro k ⟨⟨u, z, r⟩, ⟨u', z', r'⟩⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp r.occurs
  obtain ⟨c, hc, -⟩ := groundSplit_eq_some.mp hs
  have hcv : IsValue genSignature Fixtures.two c := mem_genValues_iff.mp (List.mem_of_getElem? hc)
  have guard : ∀ {x z : Term signature},
      StarRelates κ a t (groundSplit (genValues Fixtures.two) fun _ => v) k x z → x = c :=
    fun hr => by
      obtain ⟨σ, -, hσ, -⟩ := (starRelates_groundSplit_iff ha ht hc (isValue_iff_inT_none.mp hcv)
        (isValue_iff_inT_none.mp hv) _ _).mp hr
      exact hσ.symm.trans (LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hcv) σ)
  exact absurd (injTerm_inj ((guard r).trans (guard r').symm)).1 (by decide)

/-- **The constant star taken twice is a per-star arrow `2 → T`** (calibration; ledger G1.comp,
given S0.*): the ground split of the guards `x` and `x`, each with the output `v`, typed under the
generic point's context (`perStarArrow_groundSplit`). No choice. -/
theorem perStarArrow_twice (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) : PerStarArrow κ a t (groundSplit [X, X] fun _ => v) :=
  perStarArrow_groundSplit ha ht fun c hc => by
    obtain rfl : c = X := by
      rcases List.mem_cons.mp hc with h | h
      · exact h
      · exact List.mem_singleton.mp h
    exact ⟨genericCtx Fixtures.two, inT_genericPoint (sortInhabited_gen _),
      InTWith.mono (fun _ _ h => h.elim) hv⟩

/-- **Each of the two stars relates every value of `2` to `v`, and nothing else** (calibration;
ledger G1.comp, given S0.*): at the indices `0` and `1`, the star `x ↦ v`, whose instances are the
values of `2` with `v` (`starRelates_groundSplit_iff`, `instanceSet_genericPoint_iff`). So the
two stars relate the same pairs. No choice. -/
theorem starRelates_twice_iff (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) {k : Nat} (hk : k < 2) (x z : Term signature) :
    StarRelates κ a t (groundSplit [X, X] fun _ => v) k x z ↔
      IsValue genSignature Fixtures.two x ∧ z = v := by
  have hk' : ([X, X] : List (Term signature))[k]? = some X := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rfl
    · rfl
  have hvT : InT genSignature (genericCtx Fixtures.two) T v :=
    InTWith.mono (fun _ _ h => h.elim) hv
  rw [starRelates_groundSplit_iff (u := fun _ => v) ha ht hk'
    (inT_genericPoint (sortInhabited_gen _)) hvT]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨(instanceSet_genericPoint_iff (sortInhabited_gen _) _).mp ⟨σ, hσ, rfl⟩,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) σ⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, hσx⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen _) x).mpr hx
    exact ⟨σ, hσ, hσx, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) σ⟩

end Fixtures

/-- **Fixture: the constant from `2` fails η, and its split passes, proved** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `fixtureConstantSplitEta`): both
arrows are case-defined (#546's `constantSplitApart_holds`); the constant is not tag-confined
(`not_tagConfined_constArrow`), so has one total star (`caseArrowTagDichotomy_holds`); the split
is tag-confined (`tagConfined_groundSplit_two`); and `caseArrowEtaTagConfinement_holds` gives the
rest, at `B = C = 1` and `A = T`. -/
theorem fixtureConstantSplitEta_holds : fixtureConstantSplitEta := by
  intro κ a t T v ha ht hv
  obtain ⟨⟨hc, hs, -⟩, -, -⟩ := CoproductEta.constantSplitApart_holds κ a t T v ha ht hv
  have hn := not_tagConfined_constArrow ha ht hv
  have hconf := tagConfined_groundSplit_two ha ht hv
  obtain ⟨hiffC, hsupC⟩ := caseArrowEtaTagConfinement_holds κ a t T .one .one ha ht _ hc
  obtain ⟨hiffS, hsupS⟩ := caseArrowEtaTagConfinement_holds κ a t T .one .one ha ht _ hs
  refine ⟨⟨hc, hn, (caseArrowTagDichotomy_holds κ a t T .one .one ha ht _ hc).mp hn,
    fun h => hn (hiffC.mp h), fun E₁ E₂ F h₁ h₂ hF => ?_⟩,
    ⟨hs, hconf, hiffS.mpr hconf, fun E₁ E₂ F h₁ h₂ hF => ?_⟩⟩
  · obtain ⟨hS, -, hcomp⟩ := hsupC E₁ E₂ F h₁ h₂ hF
    exact ⟨fun h => hn (hS.mp h), fun hMGU d hd hP => hn (hcomp hMGU d hd hP)⟩
  · obtain ⟨hS, hsound, -⟩ := hsupS E₁ E₂ F h₁ h₂ hF
    exact ⟨hS.mpr hconf, hsound hconf⟩

/-- **Fixture: the iff is about the case-defined arrows only, proved** (calibration; ledger
G1.comp, given S0.*; the statement `fixtureTwiceCriterion`): the constant star taken twice is a
per-star arrow (`perStarArrow_twice`); its two stars relate `inl ⋆` to `v`, so its splits are
ill-shaped (`not_splitsWellShaped_of_starRelates`) and it is no case-defined arrow; its star at
`0` relates `inl ⋆` and `inr ⋆` (`starRelates_twice_iff`), so it is not tag-confined; and a
pattern that one of its stars hits through a tag is hit by both, the two stars relating the same
pairs, which is the criterion's positive form (#546's `etaCriterion_iff_twoStars`). -/
theorem fixtureTwiceCriterion_holds : fixtureTwiceCriterion := by
  intro κ a t T v ha ht hv
  have hD := perStarArrow_twice ha ht hv
  have rel : ∀ {k : Nat}, k < 2 → ∀ {x : Term signature},
      IsValue genSignature Fixtures.two x →
      StarRelates κ a t (groundSplit [X, X] fun _ => v) k x v :=
    fun {_} hk {_} hx => (starRelates_twice_iff ha ht hv hk _ _).mpr ⟨hx, rfl⟩
  have hl : IsValue genSignature Fixtures.two (injTerm false unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (injTerm true unitTerm) := .inr .unit
  refine ⟨hD, fun hc => not_splitsWellShaped_of_starRelates ha hD (by decide : (0 : Nat) ≠ 1)
      (rel (by decide) hl) (rel (by decide) hl) hc.1.toRcShaped.splits,
    fun hc => hc 0 ⟨⟨_, _, rel (by decide) hl⟩, ⟨_, _, rel (by decide) hr⟩⟩, ?_⟩
  refine CoproductEta.etaCriterion_iff_twoStars.mpr ?_
  rintro A B C - - Γ W - ⟨k, ⟨u, z, hi, r⟩, -⟩
  have hz := (starRelates_twice_iff ha ht hv (occurs_groundSplit.mp r.occurs) _ _).mp r
  exact ⟨0, 1, by decide, ⟨_, _, hi, (starRelates_twice_iff ha ht hv (by decide) _ _).mpr hz⟩,
    ⟨_, _, hi, (starRelates_twice_iff ha ht hv (by decide) _ _).mpr hz⟩⟩

end CaseArrowContexts

end TranscendentalSyntax.MLL.CaseTyped
