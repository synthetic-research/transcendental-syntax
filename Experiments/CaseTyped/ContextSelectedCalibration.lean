import Experiments.CaseTyped.ContextSelected
import Experiments.CaseTyped.ContextDeterminacyCalibration

/-!
# R_c⁺: a calibration of the selected composites, with a candidate that has no star

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.ContextSelected`:
along one context, HD3d's constant `f = a` at `1 → 2`, a candidate with no star and a candidate with
stars, each with every clause of `CaseTyped.ContextSelected` read off. Each claim about selected
composites is quantified over every one, and each existence claim is stated apart, under `HMGU`
only where it needs it, so that nothing holds by vacuity.

**What it proves.**
- *The candidate with no star* (`contextSelected_ctxEmpty`): `f` then the empty constellation, at
  `1 → 2 → 1`, three inhabited sorts. The empty constellation is a per-star arrow `2 → 1`. The one
  selected composite is the empty constellation, and it exists with no `HMGU`. No star admits
  `f(⋆) = inl ⋆`: the anchored classes there number `0`, the flat probe at `⋆` has no complete
  path, and no occurrence of the selected composite admits `⋆`. The candidate relates nothing, so
  it is reachably functional, vacuously; `ContextOK` fails; and the selected composite relates
  nothing, is neither R_c-shaped nor exhaustive, is no member of `⊢ 1^⊥, 1`, and is `≃_c` to no
  case-defined arrow. For contrast, the ordinary composites: with principal unifiers one exists,
  and every one has a star, so none is the selected composite.
- *A candidate with stars, where the selected and the ordinary composites coincide*
  (`contextSelected_ctxRepeatB`): `f` then #502's `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`), at
  `1 → 2 → 1`. The selected composites are exactly the composites, and one exists under `HMGU`.
  `ContextOK f M_b` holds and `M_b` is reachably functional; the flat probe at `⋆` has one class of
  complete paths; and every selected composite has exactly one occurrence admitting `⋆`, is
  R_c-shaped, exhaustive and a member of `⊢ 1^⊥, 1`, relates `⋆` to `⋆` alone, and is `≃_c` to a
  case-defined arrow.

So `CaseTyped.ContextSelected`'s iffs for membership, for R_c-shape with exhaustiveness and for the
equivalence to a case-defined arrow are read with both sides true and with both sides false, the
false ones at the candidate with no star, and its counts at `1` and at `0`. Reachable functionality
holds of both candidates; #516's calibration has a candidate where it fails.

**Source contract.**
- The review of #517 (review 6154361203), item 8: "Empty M gives E empty, zero counts, vacuously
  functional but ContextOK/membership false. Keep existence separate; empty M needs no HMGU"; the
  review of #516 (review 6154289915), item 7: "absorption implies empty relation (hence reachable
  functionality vacuously), ContextOK false, no membership/CaseArrow equivalence"; the review of
  #514 (review 6154126624), item 5: "Add explicit empty and nonempty incompatible zero-count
  fixtures".
- The review of #512 (review 6149883564), item 4: "Counts (ordinary, selected): both nonempty
  (|Q|,|Q|), first empty (n,0), second empty (m,0), both empty (1,0)"; here the second factor is
  the empty one, with `m = 1`.
- The H3c record, #58 comment 7327471280: H3c.1, l. 13 ("if n=0<m, the m f–wire paths"); the HD4
  record, issuecomment-7327782545: HD4c, l. 19 ("Use f constant a from HD3") and l. 21 ("for empty
  M anchoring rejects incomplete paths"); the HD3 record, issuecomment-7327598315, HD3d (`f`, the
  constant `a`).

**What is not claimed.** Anything at a sort with no closed value: the three sorts here are `1`, `2`
and `1`, and the candidate with no star is the empty constellation between `2` and `1`, not an
arrow from or to an empty type. Any reading of the ordinary composites of the empty candidate
beyond their having a star (they are H3b's and #512's incomplete cuts). Other fixtures: the review
of #514's nonempty incompatible zero count for the flat probe, and #517's typed incompatible tables,
are not here. No Gate 0 definition, no `ContextOK`, no `IsSelectedExecution` and no target is
changed.

**Choices made here.**
- *The context* is #505's `ctxConstInl`, as in `CaseTyped.ContextDeterminacyCalibration`, so that
  both fixtures share it; it reaches `inl ⋆` alone (`ctxConstInl_arrowRel`).
- *The candidate with no star* is the empty constellation itself, at `2 → 1`
  (`perStarArrow_empty`).
- *The candidate with stars* is #502's `ctxRepeatB`, imported, for which `ContextOK` and reachable
  functionality both hold (`contextDeterminacy_ctxRepeat`), so that the iffs are read with both
  sides true.
- *The ordinary composites of the empty candidate* are read through #512's closed tables: `f` is
  the table of its one row, and the empty constellation the empty table, both by definition
  (`cutTableClassesSecondEmpty_holds`, `tableExecutionExists_holds`).
- *Counts* are `ClassCount` with equality on indices: the count `1` is read off a list without
  repetition (`classCount_eq_length`), and the zero counts are `CaseTyped.ContextSelected`'s.

**Choice.** `Classical.choice` is used by both theorems, through `SelectedCompositeExecution`, the
flat probe, `CaseTyped.Composition`, IC6, D1-a and D1-b: `contextSelected_ctxEmpty` and
`contextSelected_ctxRepeatB`.

**Ledger** (plan §4). Scope: base. Calibration: the two fixture theorems (G1.D4, given S0.*,
S1.wire and L.hMGU, with the H3c and HD4 records, and HD3's for `f`); the selection is #512's
`IsSelectedExecution` (supplied, S0.exec). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextSelected`, for the theorems (`selectedComposite_iff_composite`,
`selectedComposite_iff_eq_empty`, `selectedComposite_admitsInput_count`,
`selectedComposite_admitsInput_count_empty`, `selectedComposite_arrowSequent_iff_contextOK`,
`selectedComposite_rcShaped_exhaustive_iff_contextOK`, `selectedComposite_not_arrowSequent_empty`,
`selectedComposite_arrowRel_iff`, `selectedComposite_equivC_caseArrow_iff`,
`selectedComposite_equivC_caseArrow_empty`, `flatAnchoredClassCount_iff_selectedComposite`,
`flatAnchoredClassCount_iff_eq_zero`, `exists_selectedComposite`,
`exists_selectedComposite_empty`, `perStarArrow_empty`,
`reachablyFunctional_of_forall_not_occurs`, `occurs_of_admitsInput`); and
`CaseTyped.ContextDeterminacyCalibration`, for #516's fixture (`contextDeterminacy_ctxRepeat`).
Through them `CaseTyped.ContextCompositionCalibration` (`classCount_eq_length`,
`groundSplit_two_one_perStarArrow`), `CaseTyped.ContextCalibration` (`ctxRepeatB`,
`ctxRepeat_admits`), `CaseTyped.ContextSpecializationCalibration` (`ctxConstInl`,
`ctxConstInl_arrowRel`, `ctxConstInl_caseArrow`), `CaseTyped.ContextProbe`
(`flatAnchoredClassCount_iff_classCount`), `CaseTyped.ContextComposition`
(`not_contextOK_of_forall_not_occurs`), `CaseTyped.AnchoredProbes`
(`anchoredClassCount_zero_iff`), `CaseTyped.CutDischarge` (`rowTable`, `ClosedRows`,
`cutTableClassesSecondEmpty_holds`, `tableExecutionExists_holds`), `CaseTyped.Composition`
(`compositeRelocations_root`) and `CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`). It
is a calibration module: it imports `CaseTyped.ContextDeterminacyCalibration` and, through it, the
calibration modules that one imports, none of `TreeCalibration`, `ErasureCalibration` or
`EmptySortCalibration`; no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The candidate with no star -/

section EmptyCandidate

/-- The one row of `f` is closed: `⋆` and `inl ⋆` are closed values. -/
private theorem closedRows_ctxConstInl : ClosedRows [(unitTerm, inlTerm unitTerm)] := by
  have hu : IsValue genSignature .one unitTerm := .unit
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  exact ⟨⟨InTWith.plainTerm hu, ground_of_isValue hu⟩, ⟨InTWith.plainTerm hl, ground_of_isValue hl⟩⟩

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then the empty constellation, at `1 → 2 → 1`: the selected composite is empty, the counts
are zero, the candidate is reachably functional, and `ContextOK`, membership and the equivalence to
a case-defined arrow fail** (calibration; ledger G1.D4, given S0.*, S1.wire, L.hMGU, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #517, item 8: "Empty M gives E
empty, zero counts, vacuously functional but ContextOK/membership false. Keep existence separate;
empty M needs no HMGU"; the review of #516, item 7). `f` (`ctxConstInl`) is the constant
`a = inl ⋆` at `1 → 2`, and the candidate is the empty constellation at `2 → 1`; the three sorts
are inhabited. Read off `CaseTyped.ContextSelected`:
- the empty constellation is a per-star arrow `2 → 1` (`perStarArrow_empty`);
- *the two cases*: `E` is a selected composite iff `E` is the empty constellation
  (`selectedComposite_iff_eq_empty`);
- *existence*: a selected composite exists, with no `HMGU` (`exists_selectedComposite_empty`);
- the candidate is reachably functional (`reachablyFunctional_of_forall_not_occurs`), and
  `ContextOK` fails (#510's `not_contextOK_of_forall_not_occurs`);
- at `f(⋆) = inl ⋆` the candidate has no anchored class (`anchoredClassCount_zero_iff`), and at any
  relocations the flat probe at `⋆` has no complete path (`flatAnchoredClassCount_iff_eq_zero`);
- every selected composite `E` has no occurrence admitting `⋆`
  (`selectedComposite_admitsInput_count`), relates nothing, is neither R_c-shaped nor exhaustive,
  is no member of `⊢ 1^⊥, 1` (`selectedComposite_not_arrowSequent_empty`), and is `≃_c` to no
  case-defined arrow (`selectedComposite_equivC_caseArrow_empty`).

For contrast, the ordinary composites, to which conservativity does not apply here
(`selectedComposite_iff_composite` asks the candidate a star): with principal unifiers a composite
exists (`tableExecutionExists_holds`), and every composite has a star, the class of `f`'s star
joined to the wire being correct and saturated (`cutTableClassesSecondEmpty_holds`), so none is the
selected composite. The selection, not ordinary execution, makes the composite empty. -/
theorem contextSelected_ctxEmpty (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    PerStarArrow κ a b (emptyConstellation signature) ∧
      (∀ E, SelectedCompositeExecution a ctxConstInl (emptyConstellation signature) E ↔
        E = emptyConstellation signature) ∧
      (∃ E, SelectedCompositeExecution a ctxConstInl (emptyConstellation signature) E) ∧
      ReachablyFunctional κ g a b ctxConstInl (emptyConstellation signature) ∧
      ¬ ContextOK κ g a b ctxConstInl (emptyConstellation signature) ∧
      AnchoredClassCount (arrowLocation κ a b) (rootSite 0) (emptyConstellation signature)
        (inlTerm unitTerm) 0 ∧
      (∀ ρ₀ ρ₁, CompositeRelocations ρ₀ ρ₁ →
        FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ ctxConstInl
          (emptyConstellation signature) unitTerm 0) ∧
      (∀ E, SelectedCompositeExecution a ctxConstInl (emptyConstellation signature) E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 0 ∧
        (∀ γ z,
          ¬ ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z) ∧
        ¬ RcShaped κ (arrowPlacement g b) E ∧
        ¬ ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        ¬ arrowSequent κ g b E ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl (emptyConstellation signature) E) ∧
      ∀ E, CompositeExecution a ctxConstInl (emptyConstellation signature) E →
        (∃ k, Occurs E k) ∧
          ¬ SelectedCompositeExecution a ctxConstInl (emptyConstellation signature) E := by
  have hcase := ctxConstInl_caseArrow hg ha
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hM : PerStarArrow κ a b (emptyConstellation signature) := perStarArrow_empty
  have hM₀ : ∀ j, ¬ Occurs (emptyConstellation signature) j := not_occurs_empty signature
  have hnok := not_contextOK_of_forall_not_occurs (b := b) hg ha hcase hM₀
  have hsel := selectedComposite_iff_eq_empty hg hcase hM hM₀
  -- `f` is the table of its one row, and the candidate the empty table
  have hF := closedRows_ctxConstInl
  have hG : ClosedRows ([] : List (Term signature × Term signature)) :=
    fun _ h => absurd h List.not_mem_nil
  have hstar : ∀ E, CompositeExecution a ctxConstInl (emptyConstellation signature) E →
      ∃ k, Occurs E k := by
    rintro E ⟨ρ₀, ρ₁, hρ, rep, -, -, hcov, -⟩
    obtain ⟨D, hD, -, -⟩ := cutTableClassesSecondEmpty_holds a ρ₀ ρ₁
      [(unitTerm, inlTerm unitTerm)] [] hρ hF hG rfl (List.cons_ne_nil _ _)
    obtain ⟨o, -⟩ := hcov (D ⟨0, Nat.zero_lt_one⟩) (hD _).1
    exact ⟨o.val, o.property⟩
  refine ⟨hM, hsel, exists_selectedComposite_empty hg hcase hM hM₀,
    reachablyFunctional_of_forall_not_occurs hM₀, hnok,
    (anchoredClassCount_zero_iff SortOracle.gen rootSite_zero_ne_one
      ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩ hM.shape hM.typed
      (.inl .unit)).mpr fun k h => hM₀ k (occurs_of_admitsInput h),
    fun ρ₀ ρ₁ hρ => (flatAnchoredClassCount_iff_eq_zero hg ha hb hρ hcase hM hM₀ .unit 0).mpr rfl,
    fun E hE => ?_, fun hMGU => ?_, fun E hE => ⟨hstar E hE, fun hs => ?_⟩⟩
  · obtain ⟨hrel, -, -, hnarrow⟩ :=
      selectedComposite_equivC_caseArrow_empty hg ha hb hcase hM hM₀ hE
    have hzero : ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E
        unitTerm) Eq 0 :=
      ((selectedComposite_admitsInput_count hg ha hb hcase hM hE hpy 0).1).mpr
        (((selectedComposite_admitsInput_count_empty hg hcase hM hM₀ hE).2 _ 0).mpr rfl)
    have hnmem := (selectedComposite_not_arrowSequent_empty hg ha hb hcase hM hM₀ hE).1
    obtain rfl := (hsel E).mp hE
    refine ⟨hzero, hrel, fun h => ?_, fun h => ?_, hnmem, hnarrow⟩
    · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped h
      exact hM₀ k hk
    · obtain ⟨k, s, -, -, -, hs, -⟩ := h unitTerm .unit
      cases hs
  · obtain ⟨E, hE⟩ := tableExecutionExists_holds a _ _ [(unitTerm, inlTerm unitTerm)] []
      compositeRelocations_root hF hG hMGU
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  · obtain ⟨k, hk⟩ := hstar E hE
    rw [(hsel E).mp hs] at hk
    exact hM₀ k hk

end EmptyCandidate

/-! ## A candidate with stars: the selected and the ordinary composites coincide -/

section Coincide

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `M_b`, at `1 → 2 → 1`: the selected composites are the composites, each with one
occurrence admitting `⋆`, a member, and `≃_c` to a case-defined arrow** (calibration; ledger G1.D4,
given S0.*, S1.wire, L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec); the
review of #517, item 8; the review of #512, item 7: "For nonempty M use #512's conservativity").
`f` (`ctxConstInl`) is the constant `a = inl ⋆` at `1 → 2`, and `M_b = {a → ⋆, b → ⋆, b → ⋆}`
(`ctxRepeatB`) a per-star arrow `2 → 1` with three stars, of which star `0` alone admits `a`. Read
off `CaseTyped.ContextSelected`:
- *the two cases*: `E` is a selected composite iff it is a composite
  (`selectedComposite_iff_composite`);
- *existence*: with principal unifiers a selected composite exists (`exists_selectedComposite`);
- `ContextOK f M_b` holds and `M_b` is reachably functional (#516's fixture,
  `contextDeterminacy_ctxRepeat`);
- at any relocations the flat probe at `⋆` has exactly one class of complete paths (#514's
  `flatAnchoredClassCount_iff_classCount`);
- every selected composite `E` has exactly one occurrence admitting `⋆`, as many as the flat
  probe's classes (`flatAnchoredClassCount_iff_selectedComposite`), is R_c-shaped and exhaustive
  (`selectedComposite_rcShaped_exhaustive_iff_contextOK`), is a member of `⊢ 1^⊥, 1`
  (`selectedComposite_arrowSequent_iff_contextOK`), relates `⋆` to `⋆` and nothing else
  (`selectedComposite_arrowRel_iff`), and is `≃_c` to a case-defined arrow
  (`selectedComposite_equivC_caseArrow_iff`). -/
theorem contextSelected_ctxRepeatB (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    (∀ E, SelectedCompositeExecution a ctxConstInl ctxRepeatB E ↔
        CompositeExecution a ctxConstInl ctxRepeatB E) ∧
      (HMGU → ∃ E, SelectedCompositeExecution a ctxConstInl ctxRepeatB E) ∧
      ContextOK κ g a b ctxConstInl ctxRepeatB ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatB ∧
      (∀ ρ₀ ρ₁, CompositeRelocations ρ₀ ρ₁ →
        FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ ctxConstInl ctxRepeatB unitTerm 1) ∧
      ∀ E, SelectedCompositeExecution a ctxConstInl ctxRepeatB E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 1 ∧
        RcShaped κ (arrowPlacement g b) E ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        arrowSequent κ g b E ∧
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          γ = unitTerm ∧ z = unitTerm) ∧
        ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  have hcase := ctxConstInl_caseArrow hg ha
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hM : PerStarArrow κ a b ctxRepeatB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hMne : ∃ j, (ctxRepeatB j).isSome = true := ⟨0, rfl⟩
  obtain ⟨-, hrelB, -, -, hrf, hok, -⟩ := contextDeterminacy_ctxRepeat hg ha hb
  -- exactly one star of `M_b` admits `inl ⋆`
  have hone : ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxRepeatB
      (inlTerm unitTerm)) Eq 1 :=
    classCount_eq_length (ks := [0]) (by decide) fun k => by
      rw [(ctxRepeat_admits ha hb k).1]
      simp
  -- so the flat probe at `⋆` has one class of complete paths, at any relocations
  have hflat : ∀ ρ₀ ρ₁, CompositeRelocations ρ₀ ρ₁ →
      FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ ctxConstInl ctxRepeatB unitTerm 1 :=
    fun ρ₀ ρ₁ hρ => (flatAnchoredClassCount_iff_classCount hg ha hb hρ hcase hM hpy 1).mpr hone
  refine ⟨selectedComposite_iff_composite hg hcase hM hMne,
    exists_selectedComposite hg ha hb hcase hM hMne, hok, hrf, hflat, fun E hE => ?_⟩
  obtain ⟨hrc, hex⟩ :=
    (selectedComposite_rcShaped_exhaustive_iff_contextOK hg ha hb hcase hM hE).mpr hok
  refine ⟨(flatAnchoredClassCount_iff_selectedComposite hg ha hb compositeRelocations_root hcase hM
      hE hpy 1).mp (hflat _ _ compositeRelocations_root), hrc, hex,
    (selectedComposite_arrowSequent_iff_contextOK hg ha hb hcase hM hE).mpr hok, fun γ z => ?_,
    (selectedComposite_equivC_caseArrow_iff hg ha hb hcase hM hE).mpr ⟨hok, hrf⟩⟩
  rw [selectedComposite_arrowRel_iff hg ha hb hcase hM hE]
  constructor
  · rintro ⟨y, hγy, hyz⟩
    obtain ⟨rfl, rfl⟩ := (ctxConstInl_arrowRel hg ha _ _).mp hγy
    exact ⟨rfl, (hrelB z).mp hyz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, hpy, (hrelB _).mpr rfl⟩

end Coincide

end TranscendentalSyntax.MLL.CaseTyped
