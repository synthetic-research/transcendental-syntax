import Experiments.CaseTyped.ContextualPermutationsProofs

/-!
# R_c⁺: the counting observations and the permutations of a type, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the calibration statement of
`CaseTyped.ContextualPermutations`, item 4 of the brief. Nothing imports it, no statement of any
module is changed here, and every declaration is in the namespace `ContextualPermutations`. **The
statement is proved as stated, and was not found false: `entrySwapSeparator`.**

**What it proves.** *The entries see the swap of `2`* (`entrySwapSeparator_holds`): the constant
`[(⋆, inl ⋆)]` is fully split `1 → 2`, so its context is a cut context from `2 → 2` to `1 → 2`, and
each of #570's split identity and swap has a filling under every `hMGU` (#575's `fillingExists`).
By #575's law, every filling has one block, `⋆`'s, the pre-factor cutting none
(`composeGuarded_snd`), and the function `⋆ ↦ inl ⋆` for the identity, `⋆ ↦ inr ⋆` for the swap.
At the split test of `⋆` against the discrete split of `2` the one star is matched, so there is no
leg, and by #570's `splitCensus` the entries are the matched class's, `[]`, and the lone consumers'
rays: the consumer that the image misses (`entries_one`). That is `[+o(inr ⋆)]` for the identity and
`[+o(inl ⋆)]` for the swap, two different entries, a closed consumer being its own only variant.
So the two disagree in entry support, while they agree in the five counting observations at every
cut context (`swapTwoContextual`): in cut contexts the counting observations identify the two
automorphisms of `2`, and entry support does not.

**Source contract.** The statement is `CaseTyped.ContextualPermutations`'; its source contract is
its. The facts used, besides the proofs module's: #575's `fillingExists_holds`,
`inFragment_of_filling` and `guardedPartition_of_filling` (`CaseTyped.ContextualCutContextsProofs`,
ll. 196, 139 and 265); #570's `splitCensus_holds` (`CaseTyped.ContextualSufficiencyFullProofs`,
l. 1634); `mem_genValues_iff` (`CaseTyped.PointBiorthogonals`, l. 179); `valuesCarrier` and
`valuesCarrier_isValuesOf` (`CaseTyped.TableCategoryProofs`, ll. 1101 and 1106).

**What is not claimed.** Nothing beyond the fixtures and the test named: no context with pairing, no
other test, and nothing about entry support in other contexts.

**Choices made here.**
- *The pre-factor is the fully split constant* `[(⋆, inl ⋆)]`, the specification's `unitInlTwo`, so
  that its fillings' blocks and function follow from the proofs module's lemmas.
- *The entries are read off #570's census* at the fillings themselves, presentations, with no
  transport from the composites.
- *Private helpers*: `isValue_one_eq`, `fullySplit_unitInlTwo`, `ne_empty_of_size_pos` (a copy of
  #571's), `eq_of_consumerEntry_eq` (#566's `eq_of_outputEntry_eq` at the consumer's sign),
  `instanceSet_closed_iff` and `discreteTwo_getElem?` (copies of the proofs module's private ones),
  and `entries_one`.

**Choice.** The theorem uses `Classical.choice`, through the fillings, the class carrier and the
entries.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`entrySwapSeparator_holds` (G1.comp, given S0.*, S1.wire and L.hMGU). The private helpers have no
rows.

**Imports.** `CaseTyped.ContextualPermutationsProofs`, for the proofs of the generated statements,
and through it the statements and #557's to #575's lemmas. Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualPermutations

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull ContextualCuts ContextualCutContexts

/-! ## Values at `1`, the fixture, and the consumers' entries -/

section Fixture

/-- `⋆` is the one closed value of `1` (a private helper). -/
private theorem isValue_one_eq {c : Term signature} (hc : IsValue genSignature .one c) :
    c = unitTerm := by
  have h : c ∈ [unitTerm] := mem_genValues_iff.mpr hc
  simpa using h

private theorem ground_inl : Term.Ground (inlTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inl InTWith.unit)

private theorem ground_inr : Term.Ground (inrTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inr InTWith.unit)

/-- `[(⋆, inl ⋆)]` is fully split `1 → 2` (a private helper). -/
private theorem fullySplit_unitInlTwo : FullySplit .one Fixtures.two unitInlTwo :=
  ⟨valuesCarrier .one, valuesCarrier Fixtures.two, valuesCarrier_isValuesOf _,
    valuesCarrier_isValuesOf _, List.Perm.refl _, fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact mem_genValues_iff.mpr (InTWith.inl InTWith.unit)⟩

/-- A star of positive size is not `[]` (a private helper; #571's, private there). -/
private theorem ne_empty_of_size_pos {s : UnorderedAlphaStar signature} (h : 0 < s.size) :
    s ≠ UnorderedAlphaStar.empty := fun he => by
  rw [he] at h
  exact absurd h (Nat.lt_irrefl 0)

/-- A closed consumer is its own only variant (a private helper; #566's `eq_of_outputEntry_eq`, at
the consumer's sign). -/
private theorem eq_of_consumerEntry_eq {v v' : Term signature} (hv : Term.Ground v)
    (h : consumerEntry v = consumerEntry v') : v = v' := by
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ ⟨0, Nat.one_pos⟩
  change LocalisedStellar.siteRay true (rootSite 1) (Term.rename ρ.forward v) =
    LocalisedStellar.siteRay true (rootSite 1) v' at h0
  rw [Term.rename_eq_self fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp hv x)] at h0
  exact (LocalisedStellar.siteRay_inj h0).2.2

/-- The closed instances of a closed guard are itself (a private helper; the proofs module's,
private there). -/
private theorem instanceSet_closed_iff {t w : Term signature} (ht : Term.Ground t) :
    InstanceSet genSignature (fun _ => none) t w ↔ w = t := by
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Term.subst_of_ground ht θ
  · rintro rfl
    exact ⟨Term.var, fun _ _ h => by simp at h, Term.subst_var _⟩

/-- The guards of the discrete split of `2`, by position (a private helper; the proofs module's,
private there). -/
private theorem discreteTwo_getElem? {s : Nat} {g : SortCtx genSignature × Term signature}
    (hg : discreteTwo[s]? = some g) :
    (s = 0 ∧ g = ((fun _ => none), inlTerm unitTerm)) ∨
      (s = 1 ∧ g = ((fun _ => none), inrTerm unitTerm)) := by
  match s, hg with
  | 0, hg => exact .inl ⟨rfl, (Option.some.inj hg).symm⟩
  | 1, hg => exact .inr ⟨rfl, (Option.some.inj hg).symm⟩
  | _ + 2, hg => simp at hg

end Fixture

/-! ## The entries of an arrow `1 → 2` at the discrete split -/

/-- **At the split test of `⋆` against the discrete split of `2`, the entries of an arrow `1 → 2`
with one block and a closed value `t`** (a private helper): the one star is matched, so there is no
leg (#570's `splitCensus`), and a consumer is lone exactly when `t` is not its guard
(`lone_iff_image`); so the entries are `[]` and the rays of the consumers other than `t`'s. -/
private theorem entries_one {r : Cases} (hf : InFragment .one Fixtures.two r)
    (hP : guardPartition .one r = fun β => β = fun x => x = unitTerm) {t : Term signature}
    (ht : functionOf .one Fixtures.two r unitTerm t) {Asel : Bool → Nat → Prop}
    (hA : MatchesBoth Asel) (hMGU : HMGU) (e : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((caseStars r).disjointUnion (splitTest unitTerm discreteTwo))
        Asel e ↔
      e = UnorderedAlphaStar.empty ∨
        ∃ (s : Nat) (g : SortCtx genSignature × Term signature),
          discreteTwo[s]? = some g ∧ g.2 ≠ t ∧ e = consumerEntry g.2 := by
  have hR := valueFunction_arrowRel hf
  obtain ⟨⟨k₀, s₀, hpair, -⟩, hcen⟩ :=
    splitCensus_holds .one Fixtures.two r hf unitTerm discreteTwo InTWith.unit isSplit_discreteTwo
  obtain ⟨-, cls, hsurj, -, hfork, -, hlone⟩ := hcen Asel hA
  have hnoleg : ∀ q : LegIndex r unitTerm discreteTwo, False := by
    rintro ⟨⟨j, s⟩, hnm, ⟨p, g, hp, -, -⟩⟩
    have hmem : guardPartition .one r (blockOf .one p.1) := ⟨p, List.mem_of_getElem? hp, rfl⟩
    rw [hP] at hmem
    have hb : blockOf .one p.1 unitTerm := by
      rw [show blockOf .one p.1 = fun x => x = unitTerm from hmem]
    exact hnm ⟨p, hp, hb.2⟩
  have hlone_iff : ∀ s, (∀ k, ¬ OutputMeets r discreteTwo k s) ↔
      ∀ g, discreteTwo[s]? = some g → g.2 ≠ t := by
    intro s
    rw [lone_iff_image hf isSplit_discreteTwo.2.1 s]
    constructor
    · intro hn g hg hgt
      refine hn g hg unitTerm t ht ?_
      rcases discreteTwo_getElem? hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (instanceSet_closed_iff ground_inl).mpr hgt.symm
      · exact (instanceSet_closed_iff ground_inr).mpr hgt.symm
    · intro hn g hg x w hxw hgw
      have hx := isValue_one_eq (hR.1 x w hxw).1
      subst hx
      have hwt := hR.2.2 _ _ _ hxw ht
      subst hwt
      rcases discreteTwo_getElem? hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hn _ hg ((instanceSet_closed_iff ground_inl).mp hgw).symm
      · exact hn _ hg ((instanceSet_closed_iff ground_inr).mp hgw).symm
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨i, rfl⟩ := hsurj d
    rcases i with _ | (q | s)
    · exact .inl ((hfork k₀ s₀ hpair).2 hMGU)
    · exact (hnoleg q).elim
    · obtain ⟨g, hg, he⟩ := (hlone s).2 hMGU
      exact .inr ⟨s.1, g, hg, (hlone_iff s.1).mp s.2.2 g hg, he⟩
  · rintro (rfl | ⟨s, g, hg, hgt, rfl⟩)
    · exact ⟨cls none, (hfork k₀ s₀ hpair).2 hMGU⟩
    · have hs : s < discreteTwo.length := (List.getElem?_eq_some_iff.mp hg).1
      have hl : ∀ k, ¬ OutputMeets r discreteTwo k s := (hlone_iff s).mpr fun g' hg' => by
        rw [hg] at hg'
        obtain rfl := Option.some.inj hg'
        exact hgt
      obtain ⟨g', hg', he⟩ := (hlone ⟨s, hs, hl⟩).2 hMGU
      rw [hg] at hg'
      obtain rfl := Option.some.inj hg'
      exact ⟨_, he⟩

/-! ## 4. The entries see the swap -/

/-- **Entry support sees the swap of `2`, proved** (calibration; ledger G1.comp, given S0.*, S1.wire
and L.hMGU; the statement `entrySwapSeparator`): the context's typing and the test's admissibility;
the fillings' existence (`fillingExists_holds`); every filling's block, `⋆`'s
(`guardedPartition_of_filling`, `composeGuarded_snd`), and function, `⋆ ↦ inl ⋆` for the identity
and `⋆ ↦ inr ⋆` for the swap; so their entries (`entries_one`): `[]` with `[+o(inr ⋆)]`, and `[]`
with `[+o(inl ⋆)]`, which differ. Choice: through the fillings, the class carrier and the
entries. -/
theorem entrySwapSeparator_holds : entrySwapSeparator := by
  have hu := fullySplit_unitInlTwo
  have hfu := (inFragment_rel_of_fullySplit hu).1
  obtain ⟨-, hid, hsw⟩ := splitTwoFullySplit_holds
  have hfid := (inFragment_rel_of_fullySplit hid.1).1
  have hfsw := (inFragment_rel_of_fullySplit hsw.1).1
  have hK : CutContextAt Fixtures.two Fixtures.two .one Fixtures.two unitInlContext :=
    ⟨⟨hfu, rfl⟩, rfl⟩
  have hT : SplitOrVarPointTestClass .one Fixtures.two (splitTest unitTerm discreteTwo) :=
    .inl ⟨_, _, InTWith.unit, isSplit_discreteTwo, rfl⟩
  have hu_inl : functionOf .one Fixtures.two unitInlTwo unitTerm (inlTerm unitTerm) :=
    ((inFragment_rel_of_fullySplit hu).2 _ _).mpr List.mem_cons_self
  -- every filling has one block, `⋆`'s, and the function `⋆ ↦ l(inl ⋆)`
  have hfill : ∀ {l r : Cases}, FullySplit Fixtures.two Fixtures.two l →
      Filling unitInlContext l r →
      InFragment .one Fixtures.two r ∧
        guardPartition .one r = (fun β => β = fun x => x = unitTerm) ∧
        ∀ z, functionOf Fixtures.two Fixtures.two l (inlTerm unitTerm) z →
          functionOf .one Fixtures.two r unitTerm z := by
    intro l r hl hr
    have hfl := (inFragment_rel_of_fullySplit hl).1
    have hg := guardedPartition_of_filling hr hK hfl
    have hsnd : (guardedPartition .one Fixtures.two r).2 = guardPartition .one unitInlTwo := by
      rw [hg]
      exact composeGuarded_snd hfl (blockValued_fullySplit hu)
    refine ⟨inFragment_of_filling hr hK hfl, ?_, fun z hz => ?_⟩
    · have hP : guardPartition .one r = guardPartition .one unitInlTwo := hsnd
      rw [hP, guardPartition_fullySplit hu]
      funext β
      exact propext ⟨fun ⟨v, hv, e⟩ => by rw [isValue_one_eq hv] at e; exact e,
        fun e => ⟨_, InTWith.unit, e⟩⟩
    · exact (Iff.of_eq (congrFun (congrFun (congrArg Prod.fst hg) unitTerm) z)).mpr
        ⟨inlTerm unitTerm, hu_inl, hz⟩
  have hinl_ne : inlTerm unitTerm ≠ (inrTerm unitTerm : Term signature) := inlTerm_ne_inrTerm
  refine ⟨hK, hT, fun Asel hA hMGU => ⟨fillingExists_holds hMGU _ _ _ _ _ hK _ hfid,
    fillingExists_holds hMGU _ _ _ _ _ hK _ hfsw, fun r r' hr hr' => ?_⟩⟩
  obtain ⟨hfr, hPr, hFr⟩ := hfill hid.1 hr
  obtain ⟨hfr', hPr', hFr'⟩ := hfill hsw.1 hr'
  have hr_inl := hFr _ (((inFragment_rel_of_fullySplit hid.1).2 _ _).mpr List.mem_cons_self)
  have hr'_inr := hFr' _ (((inFragment_rel_of_fullySplit hsw.1).2 _ _).mpr List.mem_cons_self)
  have E := entries_one hfr hPr hr_inl hA hMGU
  have E' := entries_one hfr' hPr' hr'_inr hA hMGU
  have hcne : consumerEntry (inrTerm unitTerm) ≠ consumerEntry (inlTerm unitTerm) := fun h =>
    hinl_ne (eq_of_consumerEntry_eq ground_inr h).symm
  -- `[+o(inr ⋆)]` is an entry of `r`, and not of `r'`; `[+o(inl ⋆)]` the other way round
  have h1 : rayInjectiveExecutionEntries hMGU
      ((caseStars r).disjointUnion (splitTest unitTerm discreteTwo)) Asel
      (consumerEntry (inrTerm unitTerm)) :=
    (E _).mpr (.inr ⟨1, _, rfl, hinl_ne.symm, rfl⟩)
  have h2 : ¬ rayInjectiveExecutionEntries hMGU
      ((caseStars r').disjointUnion (splitTest unitTerm discreteTwo)) Asel
      (consumerEntry (inrTerm unitTerm)) := fun h => by
    rcases (E' _).mp h with he | ⟨s, g, hg, hgt, he⟩
    · exact ne_empty_of_size_pos (s := consumerEntry (inrTerm unitTerm)) Nat.zero_lt_one he
    · rcases discreteTwo_getElem? hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hcne he
      · exact hgt rfl
  have h3 : rayInjectiveExecutionEntries hMGU
      ((caseStars r').disjointUnion (splitTest unitTerm discreteTwo)) Asel
      (consumerEntry (inlTerm unitTerm)) :=
    (E' _).mpr (.inr ⟨0, _, rfl, hinl_ne, rfl⟩)
  have h4 : ¬ rayInjectiveExecutionEntries hMGU
      ((caseStars r).disjointUnion (splitTest unitTerm discreteTwo)) Asel
      (consumerEntry (inlTerm unitTerm)) := fun h => by
    rcases (E _).mp h with he | ⟨s, g, hg, hgt, he⟩
    · exact ne_empty_of_size_pos (s := consumerEntry (inlTerm unitTerm)) Nat.zero_lt_one he
    · rcases discreteTwo_getElem? hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hgt rfl
      · exact hcne he.symm
  exact ⟨h1, h2, h3, h4, fun hag => h2 ((hag _).mp h1)⟩

end ContextualPermutations

end TranscendentalSyntax.MLL.CaseTyped
