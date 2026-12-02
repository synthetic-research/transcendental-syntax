import Experiments.CaseTyped.ContextComposition
import Experiments.CaseTyped.ContextCalibration
import Experiments.CaseTyped.ContextSpecializationCalibration

/-!
# R_c⁺: a calibration of the cut-level `ContextOK` theorem (HD4e)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of
`CaseTyped.ContextComposition`: the cut-level `ContextOK` theorem on the fixtures of #502 and #505,
and the count API of `CaseTyped.AnchoredProbes` where nothing matches. Each claim is quantified over
every composite, every closed input or every star index, and each existence claim is stated apart,
under `HMGU`, so that nothing holds by vacuity.

**What it proves.**
- *The candidates are per-star arrows* (`ctxOverlap_perStarArrow`,
  `groundSplit_two_one_perStarArrow`): #502's `ctxOverlap`, `ctxRepeatB`, `ctxRepeatA` and
  `ctxTwiceB`, none R_c-shaped, are typed ground splits with the arrow shape and finite support.
- *`ctxAntiDiag` then `ctxOverlap`* (`contextComposition_ctxOverlap`): `ContextOK` holds, although
  `ctxOverlap` is ill-split; so every composite is R_c-shaped, exhaustive and a member, exactly one
  of its occurrences admits each closed input, and it is `≃_c` to #505's specialization.
- *`ctxConstInl` then `ctxRepeatA`, and then `ctxRepeatB`* (`contextComposition_ctxRepeat`):
  `ContextOK f M_a` fails, and every composite of `f` then `M_a` has exactly two occurrences that
  admit `⋆`, so none is R_c-shaped, though each is exhaustive; `ContextOK f M_b` holds, and every
  composite of `f` then `M_b` has exactly one, and is R_c-shaped and exhaustive. `M_a ≃_c M_b`
  (#502), so the composites tell apart what raw `≃_c` identifies.
- *The empty output* (`contextComposition_ctxTwiceB`), the regression that the review of #503 asks
  for ("the output can be empty"): `f` then `ctxTwiceB`, two factors with a star, has no solvable
  pair, so every composite is empty (`composite_occurs_iff_solvablePair`): no occurrence admits `⋆`,
  as no star of `ctxTwiceB` admits `inl ⋆` (`|K_M(p(⋆))| = 0`); `ContextOK` fails, and the composite
  is neither R_c-shaped nor exhaustive. With principal unifiers a composite exists, so this is no
  vacuity. The no-match fixtures of the count API on a member with a star: no anchored class at
  `inl ⋆` (`anchoredClassCount_zero_iff`), and none for the graph probe at `(inl ⋆, ⋆)`, the pair
  being outside `R_M` (`graphAnchoredClassCount_zero_iff`).

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4e, l. 33: "the number of
  residual occurrences whose input admits γ equals |K_M(p(γ))| … Therefore the residual is globally
  RcShaped/exhaustive iff ContextOK". HD4c, l. 19: "Use f constant a from HD3: ContextOK(f,M), not
  ContextOK(f,M'); neither globally valid". HD4d, l. 27: "each reachable point matches exactly one,
  yet the guards overlap at (a,a), which is unreachable".
- The reviews of #505 (P1), #502 (items 4 and 6) and #503 ("Make explicit the nonempty-factor
  restriction; the output can be empty"), as `CaseTyped.ContextComposition` cites them; and #502's
  item 4: "Add explicit no-match nonempty and empty graph fixture in followup".

**What is not claimed.** The empty member against a graph probe, two raw classes and none anchored,
which `graphProbe_empty` proves for every such member in `CaseTyped.AnchoredProbes`; composites
with an empty factor (#504); determinacy of the composites; anything about other fixtures. No Gate
0 definition is changed.

**Choices made here.**
- *The fixtures* are #502's and #505's, imported, not redefined: `ctxAntiDiag`, `ctxOverlap`,
  `ctxRepeatB`, `ctxRepeatA` and `ctxTwiceB` (`CaseTyped.ContextCalibration`), and `ctxConstInl`
  (`CaseTyped.ContextSpecializationCalibration`). The types and atoms are those modules': `2 → 2 × 2
  → 1` for the anti-diagonal, `1 → 2 → 1` for the constant `f = a`.
- *Counts* are `ClassCount` with equality on indices, read off a list without repetition of the
  indices (`classCount_eq_length`), as `calIdEtaTwo_two_pairs` counts occurrences.
- *The specialization* compared with the composites is the one `contextSpecialization` gives.

**Choice.** `Classical.choice` is used by every theorem about a composite, through
`CaseTyped.Composition` (`contextComposition_ctxOverlap`, `contextComposition_ctxRepeat`,
`contextComposition_ctxTwiceB`). `classCount_eq_length`, `ctxOverlap_perStarArrow` and
`groundSplit_two_one_perStarArrow` use none.

**Ledger** (plan §4). Scope: base. Calibration: the three fixture theorems (G1.comp, with the HD4
record, and HD3's for `f`). Support: `classCount_eq_length` (S0.psh) and the per-star arrows
(S0.sequent). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextComposition`, for the theorem (`contextComposition`,
`composite_admitsInput_count`, `composite_contextSpecialization_equivC`,
`composite_occurs_iff_solvablePair`, `admitsInput_unique_of_rcShaped`);
`CaseTyped.ContextCalibration`, for #502's fixtures (`ctxOverlap`, `ctxOverlap_typed`,
`ctxRepeatA`, `ctxRepeatB`, `ctxRepeat_admits`, `ctxTwiceB`, `typed_groundSplit_two_one`,
`exists_subst_of_admitsInput_groundSplit`, `inl_unit_ne_inr_unit`); and
`CaseTyped.ContextSpecializationCalibration`, for #505's (`ctxConstInl`, `ctxConstInl_arrowRel`,
`contextOK_ctxOverlap`, `contextOK_ctxRepeat`). Through them `CaseTyped.ContextSpecialization`
(`contextSpecialization`), `CaseTyped.AnchoredProbes` (`anchoredClassCount_zero_iff`,
`graphAnchoredClassCount_zero_iff`), `CaseTyped.Realisation` (`groundSplit`,
`supportBelow_groundSplit`, `arrowShape_groundSplit`, `rayRef_groundSplit`) and
`CaseTyped.CoPoints` (`Fixtures.not_unifiable_inl_inr`). It is a calibration module: this step's
brief allows it to import `CaseTyped.ContextCalibration` and
`CaseTyped.ContextSpecializationCalibration`; through them `CaseTyped.CompositionCalibration` is in
its closure. It imports no other calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Counts read off a list, and the candidates as per-star arrows -/

section Candidates

/-- **A predicate on indices that holds of exactly the members of a list without repetition holds
of exactly its length many** (support; ledger S0.psh): the list's entries are the `ClassCount`
representatives under equality. -/
theorem classCount_eq_length {P : Nat → Prop} {ks : List Nat} (hks : ks.Nodup)
    (h : ∀ k, P k ↔ k ∈ ks) : ClassCount P Eq ks.length :=
  ⟨fun m => ks[m], fun m => (h _).mpr (List.getElem_mem m.isLt),
    fun m m' hmm' => Fin.ext ((List.Nodup.getElem_inj hks).mp hmm'),
    fun k hk => let ⟨m, hm, he⟩ := List.mem_iff_getElem.mp ((h k).mp hk); ⟨⟨m, hm⟩, he.symm⟩⟩

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **HD4d's `ctxOverlap` is a per-star arrow `2 × 2 → 1`** (support; ledger S0.sequent): a typed
ground split (`ctxOverlap_typed`), with the arrow shape and finite support. -/
theorem ctxOverlap_perStarArrow (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one) :
    PerStarArrow κ a b ctxOverlap :=
  ⟨⟨_, supportBelow_groundSplit⟩, (ctxOverlap_typed ha hb).1, (ctxOverlap_typed ha hb).2⟩

/-- **A ground split of values of `2` with the output `⋆` is a per-star arrow `2 → 1`** (support;
ledger S0.sequent): `ctxRepeatB`, `ctxRepeatA` and `ctxTwiceB` are such
(`typed_groundSplit_two_one`). -/
theorem groundSplit_two_one_perStarArrow (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    {l : List (Term signature)} (hl : ∀ c ∈ l, c = inlTerm unitTerm ∨ c = inrTerm unitTerm) :
    PerStarArrow κ a b (groundSplit l fun _ => unitTerm) :=
  ⟨⟨_, supportBelow_groundSplit⟩, typed_groundSplit_two_one ha hb hl, arrowShape_groundSplit⟩

end Candidates

/-! ## HD4d's member along the anti-diagonal: `ContextOK`, so R_c-shaped composites -/

section Overlap

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`ctxAntiDiag` then `ctxOverlap`: `ContextOK` holds, so every composite is R_c-shaped and
exhaustive, although `ctxOverlap` is ill-split** (calibration; ledger G1.comp; HD4e, l. 33; HD4d,
l. 27: "each reachable point matches exactly one, yet the guards overlap at (a,a), which is
unreachable"). At `2 → 2 × 2 → 1`: the anti-diagonal `p` (`ctxAntiDiag`) is a case-defined arrow,
`ContextOK p M` holds for `M = ctxOverlap`, and `M` is not R_c-shaped (`contextOK_ctxOverlap`). With
principal unifiers a composite exists; and every composite `E` (`contextComposition`):
- is R_c-shaped and exhaustive, so a member of `⊢ 2^⊥, 1`;
- has exactly one occurrence admitting each closed value of `2`, as exactly one star of `M` admits
  each value of `p` (`composite_admitsInput_count`);
- is `≃_c` to #505's specialization of `M` along `p` (`composite_contextSpecialization_equivC`). -/
theorem contextComposition_ctxOverlap (hg : κ g = some Fixtures.two)
    (ha : κ a = some Fixtures.twoTwo) (hb : κ b = some .one) :
    ContextOK κ g a b ctxAntiDiag ctxOverlap ∧ ¬ RcShaped κ (arrowPlacement a b) ctxOverlap ∧
      (HMGU → ∃ E, CompositeExecution a ctxAntiDiag ctxOverlap E) ∧
      ∃ Δ u, IsContextSpecialization κ g a b Fixtures.two ctxAntiDiag ctxOverlap Δ u ∧
        ∀ E, CompositeExecution a ctxAntiDiag ctxOverlap E →
          RcShaped κ (arrowPlacement g b) E ∧
          ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) Fixtures.two E ∧
          arrowSequent κ g b E ∧
          (∀ γ, IsValue genSignature Fixtures.two γ →
            ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq 1) ∧
          EquivC (arrowLocation κ g b) E (groundSplit (genValues Fixtures.two) u) := by
  obtain ⟨hcase, hok, -, hnrc⟩ := contextOK_ctxOverlap hg ha hb
  have hM := ctxOverlap_perStarArrow ha hb
  have hMne : ∃ j, (ctxOverlap j).isSome = true := ⟨0, rfl⟩
  obtain ⟨hex, -⟩ := contextComposition hg ha hb hcase hM hMne
  obtain ⟨Δ, u, hu, -⟩ := contextSpecialization hg ha hb hcase hM.shape hok
  have hrc := hcase.1.toRcShaped
  have htot : ∀ γ, IsValue genSignature Fixtures.two γ → ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxAntiDiag γ y :=
    (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
      ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hcase.2)
  refine ⟨hok, hnrc, hex, Δ, u, hu, fun E hE => ?_⟩
  obtain ⟨hErc, hmem, -, heq⟩ :=
    composite_contextSpecialization_equivC hg ha hb hcase hM hMne hok hu hE
  refine ⟨hErc, (arrowSequent_iff_exhaustiveAt hg hb hErc).mp hmem, hmem, fun γ hγ => ?_, heq⟩
  obtain ⟨y, hpy⟩ := htot γ hγ
  obtain ⟨k, hk, huniq⟩ := hok γ y hpy
  exact ((composite_admitsInput_count hg ha hb hcase hM hMne hE hpy 1).1).mpr
    (classCount_eq_length (ks := [k]) (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      fun k' => ⟨fun h => List.mem_singleton.mpr (huniq k' h),
        fun h => (List.mem_singleton.mp h) ▸ hk⟩)

end Overlap

/-! ## HD3d's constant `f = a` then `M_a` and `M_b`: two occurrences at `⋆`, or one -/

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`ctxConstInl` then `ctxRepeatA`: `ContextOK` fails, and every composite has two occurrences
admitting `⋆`, so none is R_c-shaped; then `ctxRepeatB`: `ContextOK` holds, and every composite
is R_c-shaped and exhaustive** (calibration; ledger G1.comp; HD4e, l. 33; HD4c, l. 19: "Use f
constant a from HD3: ContextOK(f,M), not ContextOK(f,M'); neither globally valid"). At
`1 → 2 → 1`, `f` (`ctxConstInl`) reaches `a = inl ⋆` alone, where stars `0` and `1` of
`M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) admit the input and star `0` alone of
`M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`) (`ctxRepeat_admits`); `M_a ≃_c M_b` (#502). With
principal unifiers composites exist; and
- every composite of `f` then `M_a` has exactly two occurrences admitting `⋆`
  (`composite_admitsInput_count`), so two of its guards share the value `⋆` and it is not
  R_c-shaped (`admitsInput_unique_of_rcShaped`); it is exhaustive;
- every composite of `f` then `M_b` has exactly one, and is R_c-shaped and exhaustive
  (`contextComposition`). -/
theorem contextComposition_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧ ContextOK κ g a b ctxConstInl ctxRepeatB ∧
      (HMGU → (∃ E, CompositeExecution a ctxConstInl ctxRepeatA E) ∧
        ∃ E, CompositeExecution a ctxConstInl ctxRepeatB E) ∧
      (∀ E, CompositeExecution a ctxConstInl ctxRepeatA E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 2 ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        ¬ RcShaped κ (arrowPlacement g b) E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxRepeatB E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 1 ∧
        RcShaped κ (arrowPlacement g b) E ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E := by
  obtain ⟨hcase, hokB, hnokA, -⟩ := contextOK_ctxRepeat hg ha hb
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hB : PerStarArrow κ a b ctxRepeatB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hAne : ∃ j, (ctxRepeatA j).isSome = true := ⟨0, rfl⟩
  have hBne : ∃ j, (ctxRepeatB j).isSome = true := ⟨0, rfl⟩
  obtain ⟨hexA, -⟩ := contextComposition hg ha hb hcase hA hAne
  obtain ⟨hexB, hallB⟩ := contextComposition hg ha hb hcase hB hBne
  refine ⟨hnokA, hokB, fun hMGU => ⟨hexA hMGU, hexB hMGU⟩, fun E hE => ?_, fun E hE => ?_⟩
  · -- two occurrences admit `⋆`, as two stars of `M_a` admit `inl ⋆`
    have h2 : ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm)
        Eq 2 :=
      ((composite_admitsInput_count hg ha hb hcase hA hAne hE hpy 2).1).mpr
        (classCount_eq_length (ks := [0, 1]) (by decide) fun k => by
          rw [(ctxRepeat_admits ha hb k).2.1]
          simp)
    obtain ⟨rep, hP, hdist, -⟩ := id h2
    refine ⟨h2, exhaustiveAt_iff_admitsInput.mpr fun γ hγ => ?_, fun hrc => ?_⟩
    · rw [eq_unitTerm_of_isValue_one hγ]
      exact ⟨_, hP 0⟩
    · exact absurd (hdist 0 1 (admitsInput_unique_of_rcShaped hg hrc (hP 0) (hP 1))) (by decide)
  · obtain ⟨hrc, hexh⟩ := (hallB E hE).2.mpr hokB
    exact ⟨((composite_admitsInput_count hg ha hb hcase hB hBne hE hpy 1).1).mpr
      (classCount_eq_length (ks := [0]) (by decide) fun k => by
        rw [(ctxRepeat_admits ha hb k).1]
        simp), hrc, hexh⟩

end Repeat

/-! ## The empty output: two factors with a star, and no solvable pair -/

section Empty

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`ctxConstInl` then `ctxTwiceB`: both factors have a star, yet every composite is empty**
(calibration; ledger G1.comp; the review of #503: "Make explicit the nonempty-factor restriction;
the output can be empty"; the review of #502, item 4: "Add explicit no-match nonempty … fixture").
At `1 → 2 → 1`, `f` (`ctxConstInl`) reaches `inl ⋆` alone, and both stars of `ctxTwiceB`
(`[+i(b), −o(⋆)]` twice) have the guard `inr ⋆`, which `inl ⋆` does not unify with
(`Fixtures.not_unifiable_inl_inr`): no pair is solvable. So
- no star of `ctxTwiceB` admits `inl ⋆`, its anchored classes there number `0`
  (`anchoredClassCount_zero_iff`), and the graph probe at `(inl ⋆, ⋆)` has none either, the pair
  being outside its relation (`graphAnchoredClassCount_zero_iff`): the count API's no-match
  fixtures on a member with a star;
- `ContextOK f ctxTwiceB` fails;
- with principal unifiers a composite exists; and every composite is empty
  (`composite_occurs_iff_solvablePair`), so no occurrence admits `⋆`, `|K_M(p(⋆))| = 0`
  (`composite_admitsInput_count`), and it is neither R_c-shaped nor exhaustive. -/
theorem contextComposition_ctxTwiceB (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    (∀ k j, ¬ SolvablePair ctxConstInl ctxTwiceB k j) ∧
      (∀ k, ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxTwiceB
        (inlTerm unitTerm) k) ∧
      AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxTwiceB (inlTerm unitTerm) 0 ∧
      GraphAnchoredClassCount (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxTwiceB
        (inlTerm unitTerm) unitTerm 0 ∧
      ¬ ContextOK κ g a b ctxConstInl ctxTwiceB ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxTwiceB E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxTwiceB E →
        (∀ k, ¬ Occurs E k) ∧
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 0 ∧
        ¬ RcShaped κ (arrowPlacement g b) E ∧
        ¬ ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E := by
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hM : PerStarArrow κ a b ctxTwiceB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inrTerm unitTerm, inrTerm unitTerm]) (by simp)
  have hMne : ∃ j, (ctxTwiceB j).isSome = true := ⟨0, rfl⟩
  have hpne : ∃ k, (ctxConstInl k).isSome = true := ⟨0, rfl⟩
  -- no pair is solvable: `f`'s output `inl ⋆` against the guards `inr ⋆`
  have hnosol : ∀ k j, ¬ SolvablePair ctxConstInl ctxTwiceB k j := by
    rintro k j ⟨q, t, q', u, hq, hq', hu⟩
    obtain ⟨c, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := rayRef_groundSplit.mp hq
    · exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj h
    obtain ⟨c', hc', ⟨-, h'⟩ | ⟨-, h'⟩⟩ := rayRef_groundSplit.mp hq'
    · have hc'b : c' = inrTerm unitTerm := by
        have := List.mem_of_getElem? hc'
        simpa using this
      rw [(LocalisedStellar.siteRay_inj h').2.2, hc'b] at hu
      exact Fixtures.not_unifiable_inl_inr hu
    · exact absurd (LocalisedStellar.siteRay_inj h').1 (by decide)
  -- no star of `ctxTwiceB` admits `inl ⋆`
  have hnone : ∀ k, ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxTwiceB
      (inlTerm unitTerm) k := fun k h => by
    obtain ⟨c, θ, hc, hθ⟩ := exists_subst_of_admitsInput_groundSplit
      (dom := [inrTerm unitTerm, inrTerm unitTerm]) (u := fun _ => unitTerm) h
    have hcb : c = inrTerm unitTerm := by
      have := List.mem_of_getElem? hc
      simpa using this
    subst hcb
    rw [LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inr .unit))] at hθ
    exact inl_unit_ne_inr_unit hθ.symm
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have ho : (arrowLocation κ a b).CaseTypedAt (rootSite 1) .one :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩
  obtain ⟨hex, -⟩ := contextComposition hg ha hb hcase hM hMne
  refine ⟨hnosol, hnone,
    (anchoredClassCount_zero_iff SortOracle.gen rootSite_zero_ne_one hi hM.shape hM.typed
      (.inl .unit)).mpr hnone,
    (graphAnchoredClassCount_zero_iff SortOracle.gen rootSite_zero_ne_one hi ho hM.shape hM.typed
      (.inl .unit) .unit).mpr fun h => let ⟨k, hk⟩ := exists_admitsInput_of_arrowRel h; hnone k hk,
    fun hok => let ⟨k, hk, _⟩ := hok unitTerm (inlTerm unitTerm) hpy; hnone k hk,
    hex, fun E hE => ?_⟩
  have hempty : ∀ k, ¬ Occurs E k := fun k hk =>
    let ⟨k', j, h⟩ := (composite_occurs_iff_solvablePair hg ha hb (perStarArrow_of_rcShaped hg hrc)
      hpne hM hMne hE).mp ⟨k, hk⟩
    hnosol k' j h
  have hzero : ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm)
      Eq 0 :=
    ((composite_admitsInput_count hg ha hb hcase hM hMne hE hpy 0).1).mpr
      (classCount_eq_length (ks := []) List.nodup_nil fun k =>
        ⟨fun h => (hnone k h).elim, fun h => (List.not_mem_nil h).elim⟩)
  refine ⟨hempty, hzero, fun hErc => ?_, fun hEex => ?_⟩
  · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hErc
    exact hempty k hk
  · obtain ⟨k, s, -, -, -, hs, -⟩ := hEex unitTerm .unit
    exact hempty k (by unfold Occurs; rw [hs]; rfl)

end Empty

end TranscendentalSyntax.MLL.CaseTyped
