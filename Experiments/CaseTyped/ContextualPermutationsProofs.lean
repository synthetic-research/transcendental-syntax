import Experiments.CaseTyped.ContextualPermutations
import Experiments.CaseTyped.ContextualCutContextsProofs
import Experiments.CaseTyped.TableCategoryProofs

/-!
# R_c⁺: the counting observations and the permutations of a type, the proofs

The case-typed regime R_c⁺ (#58, question II, gate B1.5) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. This module proves the generated
statements of `CaseTyped.ContextualPermutations`. Every declaration is in the namespace
`ContextualPermutations`, and no statement or definition of any module is changed here. **Status:
the five generated statements are proved as stated, and none was found false: of item 1,
`fullySplitCharacterised`, `fullySplitFragment` and `splitTwoFullySplit`; of item 2,
`swapTwoContextual`; of item 3, `permutationVisible`, in general, at every generated type with three
or more closed values.**

**What it proves.**
- *1. Fully split arrows* (`fullySplitCharacterised_holds`, `fullySplitFragment_holds`,
  `splitTwoFullySplit_holds`): #528's table arrows between the carriers of generated types are
  the presentations whose guards are the closed values, each once, and whose outputs are closed
  values; by #528's `caseArrow_rowTable` they are arrows of the fragment whose function is their
  rows, and a closed value's block is the value alone (`blockOf_value`), so their blocks are the
  singletons. The two-row arrows of `2` with two distinct outputs are permutations
  (`fullySplitPermutation_pair`).
- *The invariants of a fully split hole* (`BlockValued`, `TwistedPair`, `CountingPair`): a guarded
  partition is valued on its blocks when its function sends each block to one closed value. A fully
  split arrow's is (`blockValued_fullySplit`); a pre-factor keeps it, a block of the composite going
  into one block (`blockValued_pre`); a post-factor keeps it and cuts no block, a block's one image
  lying in one block of the post-factor (`composeGuarded_snd`, `blockValued_post`). Two fully split
  permutations of `E` make a twisted pair at the hole, the second's function the first's followed by
  a bijection `ρ` of `E` (`twistedPair_hole`); the pre-factors keep it (`twistedPair_pre`,
  `twistedPair_preGuarded`); at `2` it is a counting pair, one guard partition and one image or two
  constants, `ρ` keeping both values or sending one to one (`countingPair_of_twistedPair`); and the
  post-factors keep that (`countingPair_post`, `countingPair_postGuarded`).
- *The census at the far end* (`agree_of_countingPair`): two arrows of the fragment whose guarded
  partitions are a counting pair agree in the five observations at every test of
  `SplitOrVarPointTestClass`. At a typed point the census reads the blocks only (#571's
  `varPoint_starsBijection`, `matchesAt_iff_meets`, `varPointRoots_iff`). At a split test each
  output meets exactly one consumer (`outputMeets_unique`), a consumer is lone exactly when the
  image misses it (`lone_iff_image`), the lone consumers are in bijection, the same ones or all but
  one on each side (`loneBijection`), and so the indices are (`splitIndexBijection`), and the
  classes (#570's `splitMultiplicityAt`); `⊥R` asks for the matched class alone (#571's
  `splitRoots_iff`).
- *2. The swap of `2`* (`fullySplitPermutationsTwo`, `swapTwoContextual_holds`): every two fully
  split permutations of `2` are contextually equivalent in the five observations, through #575's law
  (`guardedPartition_of_filling`) and the invariants above; the split identity and the swap are
  such, with different functions.
- *3. Every nontrivial permutation of three or more values is visible* (`permutationVisible_holds`):
  the context of the review's construction exists, `i = [(inl ⋆, a), (inr ⋆, c)]`
  (`fullySplit_pair`, with a third value `c`) and the indicator `h` of `b = σ(a)`
  (`exists_indicator`, its rows read off its relation by #528's `exists_rows_of_forall_mem`). Every
  filling of it has the blocks of `i`, the singletons of `2`, and the function `h ∘ l ∘ i`
  (`indicatorFilling`). At the split test of `inl ⋆` against the discrete split of `2` an arrow with
  those blocks that sends `inr ⋆` to `inl ⋆` has 2 indices if it sends `inl ⋆` to `inr ⋆` and 3 if
  to `inl ⋆` (`splitIndexTwo`); the indices are the classes (`classes_splitIndex`); and `σ`'s
  fillings are of the first kind, `σ(c) ≠ σ(a) = b`, and `ι`'s of the second. With principal
  unifiers both have fillings (#575's `fillingExists`), so the relation fails at the selection of
  every colour (`matchesBoth_all`).

**The coordinator's hand argument, checked.** It holds, with one precision, recorded in
`swapTwoContextual`'s docstring: after the pre-factors, the blocks are not singletons in general;
what keeps them whole through the post-factors is that the function is constant on each, which the
hole's singleton blocks give. The census reads that constancy, not the outputs' closedness.

**Source contract.** The statements are `CaseTyped.ContextualPermutations`'; its source contract is
theirs. The facts used, none changed:
- #575 (`CaseTyped.ContextualCutContextsProofs`): `inFragment_of_filling`, `fillingExists_holds`
  and `guardedPartition_of_filling` (ll. 139, 196 and 265);
- #528 (`CaseTyped.TableCategoryProofs`): `perm_of_nodup_of_mem_iff`, `exists_rows_of_forall_mem`,
  `IsTableArrow.nodup_inputs`, `IsTableArrow.input_mem`, `IsTableArrow.output_mem`,
  `IsTableArrow.total`, `valuesCarrier`, `valuesCarrier_isValuesOf` and `caseArrow_rowTable`
  (ll. 290, 333, 353, 361, 366, 371, 1101, 1106 and 1580);
- #570 (`CaseTyped.ContextualSufficiencyFullProofs`): `unifiable_of_commonInstance`,
  `not_unifiable_of_disjointFamily`, `exists_outputMeets`, `splitCensus_holds`,
  `outputMeetsSemantic_holds`, `splitMultiplicityAt_holds`, `eq_of_blockOf_eq` and
  `exists_blockBijection` (ll. 190, 1229, 1270, 1634, 1658, 1692, 1723 and 1736);
- #571 (`CaseTyped.ContextualSufficiencyFullTable`): `varPoint_starsBijection`,
  `matchesAt_iff_meets`, `varPointRoots_iff`, `splitRoots_iff` and `splitOrVarPointFin_holds`
  (ll. 545, 594, 628, 695 and 831);
- `caseConditions_of_inFragment` (`CaseTyped.ContextualSufficiencyProofs`, l. 432);
  `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546); `mem_genValues_iff` and
  `genValues_nodup` (`CaseTyped.PointBiorthogonals`, ll. 179 and 209);
  `LocalisedStellar.unifiable_ground_iff` (`LocalisedStellar.InstanceTerms`, l. 131);
  `Fixtures.wellSorted_inl_inr` and `Fixtures.disjoint_inl_inr` (`CaseTyped.CoPoints`, ll. 994 and
  1002); `IndexBijection.ofBijective` and `IndexBijection.subtypeCongr`
  (`TranscendentalSyntax.Indexing`, ll. 137 and 186) and `IndexBijection.eq_of_fin`
  (`TranscendentalSyntax.CyclicCovers`, l. 80).

**What is not claimed.** Nothing beyond the statements: no completeness, no quotient or category,
no context beyond #575's chains of cuts, no test beyond `SplitOrVarPointTestClass`. The invariants
are tools for fully split holes; nothing is claimed of other holes. No closure of B1.5 or of C3;
nothing at N; nothing about HoTT, dependent types or identity types.

**Choices made here.**
- *The induction runs on `contextGuarded`*, not on the fillings: #575's law makes every filling's
  guarded partition the context's of the hole's, in every order of the cuts, so the pre-factors are
  taken first, then the post-factors.
- *Two invariants, one per side of the hole*: before it, the second relation is the first followed
  by a bijection of `2`, which the counting pair alone would not carry through a pre-factor; after
  it, one image or two constants, which is what the census reads.
- *The lone consumers of two constants* are matched by the exchange of the two consumers that hold
  the two values.
- *Item 3 is proved in general*, at every generated type with three or more closed values, within
  the brief's size limit, so no instance at `1 + 1 + 1` is stated.
- *Item 3's indicator is read off its relation* by #528's `exists_rows_of_forall_mem`, a list of
  rows along `genValues X`, rather than defined with a decision of equality of terms.
- *Item 3 counts the indices directly*, the matched class, one leg and the lone consumers, as #570's
  calibration counts its fixtures', rather than through those fixtures, which cannot be imported.
- *Helpers*: `exchangeBijection`, `optionSumBijection`, `agreeOneClasses_of_agreeMultiplicity`,
  `allMatch_iff_meets`, `mem_pair_iff`, `isValue_inl`, `isValue_inr` and `exists_third` are
  private; the second to fourth are copies of #570's and #571's private helpers.
  `isSplit_discreteTwo`, `instanceSet_closed_iff` and `discreteTwo_getElem?` are public, the
  calibration being their second consumer; the first copies #570's and #575's calibrations' private
  ones, and `isValue_two_cases` copies theirs too.

**Choice.** `Classical.choice` is used through `caseArrow_rowTable`, `valueFunction_arrowRel`,
`caseConditions_of_inFragment`, `outputMeetsSemantic_holds`, the class carrier and the fillings, and
in `countingPair_of_twistedPair`, `loneBijection`, `splitIndexBijection`, `exists_indicator` and
`classes_splitIndex`, which decide or choose. Choice-free: `isValue_two_cases`, `blockOf_value`,
`isValue_of_fullySplit`, `guardPartition_fullySplit`, `mem_guardPartition_fullySplit`,
`fullySplit_pair`, `fullySplitCharacterised_holds`, `isSplit_discreteTwo`, `matchesBoth_all`,
`instanceSet_closed_iff` and `discreteTwo_getElem?`, and the three structures.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved:
`fullySplitCharacterised_holds`, `fullySplitFragment_holds` and `splitTwoFullySplit_holds` (G1.cmor,
given S0.*); `swapTwoContextual_holds` and `permutationVisible_holds` (G1.comp, given S0.*, S1.wire
and L.hMGU). Support, proved: `isValue_two_cases`, `blockOf_value` and `instanceSet_closed_iff`
(S0.pres); `inFragment_rel_of_fullySplit`, `isValue_of_fullySplit`, `fullySplit_pair`,
`fullySplitPermutation_pair`, `isSplit_discreteTwo`, `discreteTwo_getElem?` and `exists_indicator`
(S0.sequent);
`guardPartition_fullySplit`, `mem_guardPartition_fullySplit`, the structures `BlockValued`,
`TwistedPair` and `CountingPair` with their fields, `blockValued_fullySplit`, `blockValued_pre`,
`composeGuarded_snd`, `blockValued_post`, `twistedPair_pre`, `countingPair_post`,
`twistedPair_preGuarded`, `countingPair_postGuarded`, `countingPair_of_twistedPair`,
`twistedPair_hole`, `fullySplitPermutationsTwo` and `indicatorFilling` (S0.interface);
`outputMeets_unique`, `lone_iff_image`, `loneBijection`, `splitIndexBijection`,
`agree_of_countingPair`, `matchesBoth_all`, `splitIndexTwo` and `classes_splitIndex` (S0.exec).
Private helpers have no rows.

**Imports.** `CaseTyped.ContextualPermutations`, the statements;
`CaseTyped.ContextualCutContextsProofs`, for #575's law and closure of the fillings, and through it
#570's and #571's census lemmas; `CaseTyped.TableCategoryProofs`, for #528's tables. No calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualPermutations

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull ContextualSufficiencyFullTable ContextualCuts ContextualCutContexts

/-! ## Values, blocks and fully split arrows -/

section Values

/-- **The closed values of `2` are `inl ⋆` and `inr ⋆`** (support; ledger S0.pres): `genValues 2`.
No choice. -/
theorem isValue_two_cases {c : Term signature} (hc : IsValue genSignature Fixtures.two c) :
    c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h : c ∈ [inlTerm unitTerm, inrTerm unitTerm] := mem_genValues_iff.mpr hc
  simpa using h

private theorem isValue_inl : IsValue genSignature Fixtures.two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

private theorem isValue_inr : IsValue genSignature Fixtures.two (inrTerm unitTerm) :=
  InTWith.inr InTWith.unit

/-- **A closed value's block is the value alone** (support; ledger S0.pres): a closed guard unifies
with a closed value only when they are equal. No choice. -/
theorem blockOf_value {A : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature A v) : blockOf A v = fun x => x = v := by
  funext x
  refine propext ⟨fun ⟨hx, hu⟩ => ?_, fun h => ?_⟩
  · obtain ⟨α, e⟩ := (LocalisedStellar.unifiable_ground_iff (ground_of_isValue hx)).mp hu
    rw [Term.subst_of_ground (ground_of_isValue hv)] at e
    exact e.symm
  · subst h
    exact ⟨hv, Term.var, Term.var, rfl⟩

/-- The rows of a two-row list (a private helper). -/
private theorem mem_pair_iff {a b c d x y : Term signature} :
    (x, y) ∈ [(a, b), (c, d)] ↔ x = a ∧ y = b ∨ x = c ∧ y = d := by
  simp

end Values

section FullySplit

variable {A B : CaseSort genSignature.Base} {l : Cases}

/-- **A fully split arrow is an arrow of the fragment whose function is its rows** (support; ledger
S0.sequent): #528's `caseArrow_rowTable`, a presentation's constellation being the row table of its
cases. Choice: through `caseArrow_rowTable`. -/
theorem inFragment_rel_of_fullySplit (h : FullySplit A B l) :
    InFragment A B l ∧ ∀ x y, functionOf A B l x y ↔ (x, y) ∈ l := by
  obtain ⟨X, Y, hX, hY, hl⟩ := h
  exact caseArrow_rowTable hX hY hl

/-- **The rows of a fully split arrow are closed values** (support; ledger S0.sequent). No
choice. -/
theorem isValue_of_fullySplit (h : FullySplit A B l) {p : Term signature × Term signature}
    (hp : p ∈ l) : IsValue genSignature A p.1 ∧ IsValue genSignature B p.2 := by
  obtain ⟨X, Y, hX, hY, hl⟩ := h
  exact ⟨(hX _).mp (hl.input_mem (y := p.2) hp), (hY _).mp (hl.output_mem (x := p.1) hp)⟩

/-- **A fully split arrow's blocks are the singletons of the closed values** (support; ledger
S0.interface): its guards are the closed values of `A`, each a block of its own
(`blockOf_value`). No choice. -/
theorem guardPartition_fullySplit (h : FullySplit A B l) :
    guardPartition A l = fun β => ∃ v, IsValue genSignature A v ∧ β = fun x => x = v := by
  obtain ⟨X, Y, hX, hY, hl⟩ := h
  funext β
  refine propext ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have hv := (hX _).mp (hl.input_mem (y := p.2) hp)
    exact ⟨p.1, hv, blockOf_value hv⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨y, hy⟩ := hl.total ((hX v).mpr hv)
    exact ⟨(v, y), hy, (blockOf_value hv).symm⟩

/-- **A block of a fully split arrow is a closed value's singleton** (support; ledger
S0.interface): `guardPartition_fullySplit`, read at one block. No choice. -/
theorem mem_guardPartition_fullySplit (h : FullySplit A B l) {β : Term signature → Prop} :
    guardPartition A l β ↔ ∃ v, IsValue genSignature A v ∧ β = fun x => x = v := by
  rw [guardPartition_fullySplit h]

/-- **`[(inl ⋆, b), (inr ⋆, d)]` is fully split `2 → B`, for closed values `b` and `d`** (support;
ledger S0.sequent): its guards are `genValues 2`, in its order. No choice. -/
theorem fullySplit_pair {b d : Term signature} (hb : IsValue genSignature B b)
    (hd : IsValue genSignature B d) :
    FullySplit Fixtures.two B [(inlTerm unitTerm, b), (inrTerm unitTerm, d)] := by
  refine ⟨valuesCarrier Fixtures.two, valuesCarrier B, valuesCarrier_isValuesOf _,
    valuesCarrier_isValuesOf _, List.Perm.refl _, fun r hr => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact mem_genValues_iff.mpr hb
  · exact mem_genValues_iff.mpr hd

end FullySplit

/-- **A fully split arrow is the brief's, proved** (generated; ledger G1.cmor, given S0.*; the
statement `fullySplitCharacterised`): the guards of a table arrow are a permutation of its source
carrier, which lists the closed values with no repetition; conversely the guards of such a
presentation repeat no value and are the closed values, so they are a permutation of `genValues A`
(`perm_of_nodup_of_mem_iff`), and the outputs are in `genValues B`. No choice. -/
theorem fullySplitCharacterised_holds : fullySplitCharacterised := by
  intro A B l
  constructor
  · intro h
    obtain ⟨X, Y, hX, hY, hl⟩ := h
    refine ⟨fun p hp => isValue_of_fullySplit ⟨X, Y, hX, hY, hl⟩ hp, fun c hc => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hl.1.mem_iff.mpr ((hX c).mpr hc))
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    refine ⟨k, p, hk, rfl, fun k' p' hk' he => ?_⟩
    obtain ⟨hk'l, rfl⟩ := List.getElem?_eq_some_iff.mp hk'
    obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact (List.Nodup.getElem_inj hl.nodup_inputs (hi := by simpa using hk'l)
      (hj := by simpa using hkl)).mp (by simpa using he)
  · rintro ⟨hv, hone⟩
    have hnd : (l.map Prod.fst).Nodup := by
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij he => ?_
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at he
      obtain ⟨k, p, -, -, hu⟩ := hone _ (hv _ (List.getElem_mem hi)).1
      have h1 := hu i l[i] (List.getElem?_eq_getElem hi) rfl
      have h2 := hu j l[j] (List.getElem?_eq_getElem hj) he.symm
      omega
    refine ⟨valuesCarrier A, valuesCarrier B, valuesCarrier_isValuesOf A,
      valuesCarrier_isValuesOf B, perm_of_nodup_of_mem_iff hnd (genValues_nodup A) fun x => ?_,
      fun r hr => mem_genValues_iff.mpr (hv r hr).2⟩
    show x ∈ l.map Prod.fst ↔ x ∈ genValues A
    rw [mem_genValues_iff]
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hv p hp).1
    · intro hx
      obtain ⟨k, p, hk, rfl, -⟩ := hone x hx
      exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hk, rfl⟩

/-- **A fully split arrow is an arrow of the fragment, its function is its rows, and its blocks are
the singletons, proved** (generated; ledger G1.cmor, given S0.*; the statement
`fullySplitFragment`): `inFragment_rel_of_fullySplit` and `guardPartition_fullySplit`. Choice:
through `caseArrow_rowTable`. -/
theorem fullySplitFragment_holds : fullySplitFragment := fun _ _ _ h =>
  ⟨(inFragment_rel_of_fullySplit h).1, (inFragment_rel_of_fullySplit h).2,
    guardPartition_fullySplit h⟩

/-- **A two-row fully split arrow of `2` with two outputs is a permutation** (support; ledger
S0.sequent): its function is its rows (`inFragment_rel_of_fullySplit`), injective as the outputs
differ, and onto `2` as they are its two values. Choice: through `caseArrow_rowTable`. -/
theorem fullySplitPermutation_pair {b d : Term signature}
    (hb : IsValue genSignature Fixtures.two b) (hd : IsValue genSignature Fixtures.two d)
    (hbd : b ≠ d) :
    FullySplitPermutation Fixtures.two [(inlTerm unitTerm, b), (inrTerm unitTerm, d)] := by
  have h := fullySplit_pair hb hd
  have hrel := (inFragment_rel_of_fullySplit h).2
  refine ⟨h, fun x x' y hx hx' => ?_, fun y hy => ?_⟩
  · rw [hrel, mem_pair_iff] at hx hx'
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hx' with ⟨hx1', hx2'⟩ | ⟨hx1', hx2'⟩
    · exact hx1.trans hx1'.symm
    · exact absurd (hx2.symm.trans hx2') hbd
    · exact absurd (hx2'.symm.trans hx2) hbd
    · exact hx1.trans hx1'.symm
  · have hin : ∀ x, x = inlTerm unitTerm ∧ y = b ∨ x = inrTerm unitTerm ∧ y = d →
        functionOf Fixtures.two Fixtures.two
          [(inlTerm unitTerm, b), (inrTerm unitTerm, d)] x y :=
      fun x hx => (hrel x y).mpr (mem_pair_iff.mpr hx)
    rcases isValue_two_cases hb with hb' | hb' <;> rcases isValue_two_cases hd with hd' | hd'
    · exact absurd (hb'.trans hd'.symm) hbd
    · rcases isValue_two_cases hy with hy' | hy'
      · exact ⟨_, hin _ (.inl ⟨rfl, hy'.trans hb'.symm⟩)⟩
      · exact ⟨_, hin _ (.inr ⟨rfl, hy'.trans hd'.symm⟩)⟩
    · rcases isValue_two_cases hy with hy' | hy'
      · exact ⟨_, hin _ (.inr ⟨rfl, hy'.trans hd'.symm⟩)⟩
      · exact ⟨_, hin _ (.inl ⟨rfl, hy'.trans hb'.symm⟩)⟩
    · exact absurd (hb'.trans hd'.symm) hbd

/-- **The split identity and the swap of `2` are fully split permutations, proved** (generated;
ledger G1.cmor, given S0.*; the statement `splitTwoFullySplit`): `fullySplitPermutation_pair` at
the outputs `inl ⋆, inr ⋆` and `inr ⋆, inl ⋆`; the first's function is its rows, the identity of
the values of `2` (`isValue_two_cases`). Choice: through `caseArrow_rowTable`. -/
theorem splitTwoFullySplit_holds : splitTwoFullySplit := by
  have hid := fullySplitPermutation_pair isValue_inl isValue_inr inlTerm_ne_inrTerm
  refine ⟨⟨hid.1, fun x y => ?_⟩, hid,
    fullySplitPermutation_pair isValue_inr isValue_inl inlTerm_ne_inrTerm.symm⟩
  rw [(inFragment_rel_of_fullySplit hid.1).2, mem_pair_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨isValue_inl, rfl⟩
    · exact ⟨isValue_inr, rfl⟩
  · rintro ⟨hx, rfl⟩
    rcases isValue_two_cases hx with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-! ## Guarded partitions valued on their blocks

A filling's guarded partition is read off the context and the hole's (`contextGuardedLaw`). When
the hole is fully split, its function is constant on each of its blocks, and every cut keeps that:
these are the invariants that carry it through the context. -/

section Invariants

/-- **A guarded partition valued at `E` and constant on its blocks** (support; ledger
S0.interface): its blocks are nonempty, its relation relates each point of a block to some closed
value of `E` and to closed values of `E` only, and it is constant on each block. A fully split
arrow's has it (`blockValued_fullySplit`), and every cut keeps it (`blockValued_pre`,
`blockValued_post`). -/
structure BlockValued (E : CaseSort genSignature.Base)
    (P : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    Prop where
  /-- Every block has a point. -/
  nonempty : ∀ β, P.2 β → ∃ x, β x
  /-- Every point of a block has an image. -/
  total : ∀ β, P.2 β → ∀ x, β x → ∃ z, P.1 x z
  /-- Every image is a closed value of `E`. -/
  values : ∀ x z, P.1 x z → IsValue genSignature E z
  /-- The relation is constant on each block. -/
  constant : ∀ β, P.2 β → ∀ x x' z z', β x → β x' → P.1 x z → P.1 x' z' → z = z'

/-- **Two guarded partitions, the second the first followed by `ρ`** (support; ledger
S0.interface): one guard partition, the second's relation the first's followed by `ρ`, and the
first valued at `E` and constant on its blocks. Two fully split permutations of `E` have it, `ρ`
the second after the inverse of the first (`twistedPair_hole`), and every pre-factor keeps it
(`twistedPair_pre`). -/
structure TwistedPair (E : CaseSort genSignature.Base) (ρ : Term signature → Term signature → Prop)
    (P P' : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    Prop where
  /-- One guard partition. -/
  blocks : P.2 = P'.2
  /-- The second relation is the first followed by `ρ`. -/
  relation : ∀ x z, P'.1 x z ↔ ∃ m, P.1 x m ∧ ρ m z
  /-- The first is valued at `E` and constant on its blocks. -/
  valued : BlockValued E P

/-- **Two guarded partitions that the counting observations cannot tell apart** (support; ledger
S0.interface): one guard partition, both valued at `E` and constant on their blocks, and their
relations have one image or are both constant. Read at two arrows of the fragment, it gives the
agreement in the five observations at every test of `SplitOrVarPointTestClass`
(`agree_of_countingPair`), and every post-factor keeps it (`countingPair_post`). -/
structure CountingPair (E : CaseSort genSignature.Base)
    (P P' : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    Prop where
  /-- One guard partition. -/
  blocks : P.2 = P'.2
  /-- The first is valued at `E` and constant on its blocks. -/
  valued : BlockValued E P
  /-- The second is valued at `E` and constant on its blocks. -/
  valued' : BlockValued E P'
  /-- One image, or both constant. -/
  image : (∀ z, (∃ x, P.1 x z) ↔ ∃ x, P'.1 x z) ∨
    ((∀ x x' z z', P.1 x z → P.1 x' z' → z = z') ∧ ∀ x x' z z', P'.1 x z → P'.1 x' z' → z = z')

variable {D A B C E : CaseSort genSignature.Base} {l l' u v : Cases}
  {P P' Q Q' : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)}

/-- **A fully split arrow's guarded partition is valued on its blocks** (support; ledger
S0.interface): its blocks are the singletons (`mem_guardPartition_fullySplit`), and its function
is a function from the values of `A` to those of `B` (`valueFunction_arrowRel`). Choice: through
`caseArrow_rowTable`. -/
theorem blockValued_fullySplit (h : FullySplit A B l) :
    BlockValued B (guardedPartition A B l) := by
  have hR := valueFunction_arrowRel (inFragment_rel_of_fullySplit h).1
  refine ⟨fun β hβ => ?_, fun β hβ x hx => ?_, fun x z hxz => (hR.1 x z hxz).2,
    fun β hβ x x' z z' hx hx' hz hz' => ?_⟩
  · obtain ⟨w, -, rfl⟩ := (mem_guardPartition_fullySplit h).mp hβ
    exact ⟨w, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (mem_guardPartition_fullySplit h).mp hβ
    have hxw : x = w := hx
    subst hxw
    exact hR.2.1 x hw
  · obtain ⟨w, -, rfl⟩ := (mem_guardPartition_fullySplit h).mp hβ
    have hxw : x = w := hx
    have hx'w : x' = w := hx'
    rw [hxw] at hz
    rw [hx'w] at hz'
    exact hR.2.2 w z z' hz hz'

/-- **A pre-factor keeps a guarded partition valued on its blocks** (support; ledger S0.interface):
a block of the composite is `U ∩ u⁻¹V`, sent by `u`, a function, into the block `V`, on which the
relation is constant. Choice: through `valueFunction_arrowRel`. -/
theorem blockValued_pre (hu : InFragment D A u) (hP : BlockValued E P) :
    BlockValued E (composeGuarded (guardedPartition D A u) P) := by
  have hU := valueFunction_arrowRel hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro β ⟨U, V, -, -, ⟨x, hxU, y, hxy, hyV⟩, rfl⟩
    exact ⟨x, hxU, y, hxy, hyV⟩
  · rintro β ⟨U, V, -, hV, -, rfl⟩ x ⟨-, y, hxy, hyV⟩
    obtain ⟨z, hz⟩ := hP.total V hV y hyV
    exact ⟨z, y, hxy, hz⟩
  · rintro x z ⟨y, -, hz⟩
    exact hP.values y z hz
  · rintro β ⟨U, V, -, hV, -, rfl⟩ x x' z z' ⟨-, y₁, hxy₁, hy₁⟩ ⟨-, y₁', hxy₁', hy₁'⟩
      ⟨y₂, hxy₂, hz⟩ ⟨y₂', hxy₂', hz'⟩
    have e : y₂ = y₁ := hU.2.2 x y₂ y₁ hxy₂ hxy₁
    have e' : y₂' = y₁' := hU.2.2 x' y₂' y₁' hxy₂' hxy₁'
    subst e e'
    exact hP.constant V hV y₂ y₂' z z' hy₁ hy₁' hz hz'

/-- **A post-factor cuts no block of a guarded partition valued on its blocks** (support; ledger
S0.interface): a block `W` meets `Q⁻¹V` for the block `V` of the post-factor that holds `W`'s one
image value, which exists, the post-factor's guards covering the values of `E`, and then
`W ∩ Q⁻¹V` is `W`. So the composite's blocks are the first's. Choice: through
`caseConditions_of_inFragment`. -/
theorem composeGuarded_snd (hv : InFragment E C v) (hQ : BlockValued E Q) :
    (composeGuarded Q (guardedPartition E C v)).2 = Q.2 := by
  have keep : ∀ U, Q.2 U → ∀ V : Term signature → Prop, (∃ x, U x ∧ ∃ y, Q.1 x y ∧ V y) →
      (fun x => U x ∧ ∃ y, Q.1 x y ∧ V y) = U := by
    rintro U hU V ⟨x₀, hx₀, y₀, hy₀, hV₀⟩
    funext x
    refine propext ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
    obtain ⟨y, hy⟩ := hQ.total U hU x hx
    exact ⟨y, hy, hQ.constant U hU x₀ x y₀ y hx₀ hx hy₀ hy ▸ hV₀⟩
  funext β
  refine propext ⟨?_, fun hβ => ?_⟩
  · rintro ⟨U, V, hU, -, hne, rfl⟩
    rw [keep U hU V hne]
    exact hU
  · obtain ⟨x₀, hx₀⟩ := hQ.nonempty β hβ
    obtain ⟨y₀, hy₀⟩ := hQ.total β hβ x₀ hx₀
    have hy₀v := hQ.values x₀ y₀ hy₀
    obtain ⟨p, hp, hu⟩ := (caseConditions_of_inFragment hv).exhaustive y₀ hy₀v
    have hne : ∃ x, β x ∧ ∃ y, Q.1 x y ∧ blockOf E p.1 y := ⟨x₀, hx₀, y₀, hy₀, hy₀v, hu⟩
    exact ⟨β, blockOf E p.1, hβ, ⟨p, hp, rfl⟩, hne, (keep β hβ _ hne).symm⟩

/-- **A post-factor keeps a guarded partition valued on its blocks** (support; ledger
S0.interface): the blocks are the first's (`composeGuarded_snd`), each sent to one value, and the
post-factor is a function between values (`valueFunction_arrowRel`). Choice: through
`caseConditions_of_inFragment`. -/
theorem blockValued_post (hv : InFragment E C v) (hQ : BlockValued E Q) :
    BlockValued C (composeGuarded Q (guardedPartition E C v)) := by
  have hV := valueFunction_arrowRel hv
  have hsnd := composeGuarded_snd hv hQ
  refine ⟨fun β hβ => hQ.nonempty β ((congrFun hsnd β).mp hβ), fun β hβ x hx => ?_,
    fun x z ⟨y, _, hz⟩ => (hV.1 y z hz).2,
    fun β hβ x x' z z' hx hx' ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := hQ.total β ((congrFun hsnd β).mp hβ) x hx
    obtain ⟨z, hz⟩ := hV.2.1 y (hQ.values x y hy)
    exact ⟨z, y, hy, hz⟩
  · obtain rfl := hQ.constant β ((congrFun hsnd β).mp hβ) x x' y y' hx hx' hy hy'
    exact hV.2.2 y z z' hz hz'

/-- **A pre-factor keeps a twisted pair** (support; ledger S0.interface): the composite's blocks
read the second factor's blocks only, which are one, and the relation `ρ` after the first is
carried through the pre-factor by associativity. Choice: through `valueFunction_arrowRel`. -/
theorem twistedPair_pre {ρ : Term signature → Term signature → Prop} (hu : InFragment D A u)
    (h : TwistedPair E ρ P P') :
    TwistedPair E ρ (composeGuarded (guardedPartition D A u) P)
      (composeGuarded (guardedPartition D A u) P') := by
  refine ⟨?_, fun x z => ?_, blockValued_pre hu h.valued⟩
  · unfold composeGuarded
    rw [h.blocks]
  · show (∃ y, functionOf D A u x y ∧ P'.1 y z) ↔
      ∃ m, (∃ y, functionOf D A u x y ∧ P.1 y m) ∧ ρ m z
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨m, hym, hmz⟩ := (h.relation y z).mp hyz
      exact ⟨m, ⟨y, hxy, hym⟩, hmz⟩
    · rintro ⟨m, ⟨y, hxy, hym⟩, hmz⟩
      exact ⟨y, hxy, (h.relation y z).mpr ⟨m, hym, hmz⟩⟩

/-- **A post-factor keeps a counting pair** (support; ledger S0.interface): the blocks are the
first's on each side (`composeGuarded_snd`), each side stays valued on its blocks
(`blockValued_post`), and one image stays one image, a constant stays constant, the post-factor
being a function. Choice: through `caseConditions_of_inFragment`. -/
theorem countingPair_post (hv : InFragment E C v) (h : CountingPair E Q Q') :
    CountingPair C (composeGuarded Q (guardedPartition E C v))
      (composeGuarded Q' (guardedPartition E C v)) := by
  have hV := valueFunction_arrowRel hv
  refine ⟨?_, blockValued_post hv h.valued, blockValued_post hv h.valued', ?_⟩
  · rw [composeGuarded_snd hv h.valued, composeGuarded_snd hv h.valued', h.blocks]
  · rcases h.image with himg | ⟨hk, hk'⟩
    · refine .inl fun z => ⟨?_, ?_⟩
      · rintro ⟨x, y, hy, hz⟩
        obtain ⟨x', hx'⟩ := (himg y).mp ⟨x, hy⟩
        exact ⟨x', y, hx', hz⟩
      · rintro ⟨x, y, hy, hz⟩
        obtain ⟨x', hx'⟩ := (himg y).mpr ⟨x, hy⟩
        exact ⟨x', y, hx', hz⟩
    · refine .inr ⟨?_, ?_⟩
      · rintro x x' z z' ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩
        obtain rfl := hk x x' y y' hy hy'
        exact hV.2.2 y z z' hz hz'
      · rintro x x' z z' ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩
        obtain rfl := hk' x x' y y' hy hy'
        exact hV.2.2 y z z' hz hz'

/-- **The pre-factors keep a twisted pair** (support; ledger S0.interface): `twistedPair_pre`, by
induction on the chain. Choice: through `valueFunction_arrowRel`. -/
theorem twistedPair_preGuarded {ρ : Term signature → Term signature → Prop} :
    ∀ {us : List (CaseSort genSignature.Base × Cases)} {A A' : CaseSort genSignature.Base}
      {P P' : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)},
      PreChain A us A' → TwistedPair E ρ P P' →
        TwistedPair E ρ (preGuarded A us P) (preGuarded A us P')
  | [], _, _, _, _, _, h => h
  | p :: us, A, _, P, P', hc, h => by
    show TwistedPair E ρ (preGuarded p.1 us (composeGuarded (guardedPartition p.1 A p.2) P))
      (preGuarded p.1 us (composeGuarded (guardedPartition p.1 A p.2) P'))
    exact twistedPair_preGuarded hc.2 (twistedPair_pre hc.1 h)

/-- **The post-factors keep a counting pair** (support; ledger S0.interface): `countingPair_post`,
by induction on the chain. Choice: through `caseConditions_of_inFragment`. -/
theorem countingPair_postGuarded :
    ∀ {vs : List (Cases × CaseSort genSignature.Base)} {B B' : CaseSort genSignature.Base}
      {Q Q' : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)},
      PostChain B vs B' → CountingPair B Q Q' →
        CountingPair B' (postGuarded B vs Q) (postGuarded B vs Q')
  | [], _, _, _, _, hc, h => by
    obtain rfl : _ = _ := hc
    exact h
  | q :: vs, B, B', Q, Q', hc, h => by
    show CountingPair B' (postGuarded q.2 vs (composeGuarded Q (guardedPartition B q.2 q.1)))
      (postGuarded q.2 vs (composeGuarded Q' (guardedPartition B q.2 q.1)))
    exact countingPair_postGuarded hc.2 (countingPair_post hc.1 h)

/-- **At `2`, a twisted pair by a bijection is a counting pair** (support; ledger S0.interface):
the second is valued on its blocks through `ρ`, a function; and the first's image in `2` is both
values, so the second's is too, `ρ` being onto, or at most one value, so both are constant.
Choice: the cases of the image are decided classically. -/
theorem countingPair_of_twistedPair {ρ : Term signature → Term signature → Prop}
    (h : TwistedPair Fixtures.two ρ P P')
    (hρv : ∀ m z, ρ m z → IsValue genSignature Fixtures.two z)
    (hρt : ∀ m, IsValue genSignature Fixtures.two m → ∃ z, ρ m z)
    (hρf : ∀ m z z', ρ m z → ρ m z' → z = z')
    (hρs : ∀ z, IsValue genSignature Fixtures.two z →
      ∃ m, ρ m z ∧ IsValue genSignature Fixtures.two m) :
    CountingPair Fixtures.two P P' := by
  have hv := h.valued
  have hb : ∀ β, P'.2 β → P.2 β := fun β hβ => (congrFun h.blocks β).mpr hβ
  have hv' : BlockValued Fixtures.two P' := by
    refine ⟨fun β hβ => hv.nonempty β (hb β hβ), fun β hβ x hx => ?_,
      fun x z hxz => ?_, fun β hβ x x' z z' hx hx' hz hz' => ?_⟩
    · obtain ⟨m, hm⟩ := hv.total β (hb β hβ) x hx
      obtain ⟨z, hz⟩ := hρt m (hv.values x m hm)
      exact ⟨z, (h.relation x z).mpr ⟨m, hm, hz⟩⟩
    · obtain ⟨m, -, hmz⟩ := (h.relation x z).mp hxz
      exact hρv m z hmz
    · obtain ⟨m, hm, hmz⟩ := (h.relation x z).mp hz
      obtain ⟨m', hm', hmz'⟩ := (h.relation x' z').mp hz'
      obtain rfl := hv.constant β (hb β hβ) x x' m m' hx hx' hm hm'
      exact hρf m z z' hmz hmz'
  have hconst : ∀ w, (∀ x z, P.1 x z → z = w) → CountingPair Fixtures.two P P' := by
    intro w hw
    refine ⟨h.blocks, hv, hv', .inr ⟨fun x x' z z' hz hz' => (hw x z hz).trans (hw x' z' hz').symm,
      fun x x' z z' hz hz' => ?_⟩⟩
    obtain ⟨m, hm, hmz⟩ := (h.relation x z).mp hz
    obtain ⟨m', hm', hmz'⟩ := (h.relation x' z').mp hz'
    obtain rfl := hw x m hm
    obtain rfl := hw x' m' hm'
    exact hρf _ z z' hmz hmz'
  by_cases hl : ∃ x, P.1 x (inlTerm unitTerm)
  · by_cases hr : ∃ x, P.1 x (inrTerm unitTerm)
    · refine ⟨h.blocks, hv, hv', .inl fun z => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
      · obtain ⟨m, hmz, hm⟩ := hρs z (hv.values x z hx)
        rcases isValue_two_cases hm with rfl | rfl
        · obtain ⟨x', hx'⟩ := hl
          exact ⟨x', (h.relation x' z).mpr ⟨_, hx', hmz⟩⟩
        · obtain ⟨x', hx'⟩ := hr
          exact ⟨x', (h.relation x' z).mpr ⟨_, hx', hmz⟩⟩
      · rcases isValue_two_cases (hv'.values x z hx) with rfl | rfl
        · exact hl
        · exact hr
    · refine hconst (inlTerm unitTerm) fun x z hz => ?_
      rcases isValue_two_cases (hv.values x z hz) with rfl | rfl
      · rfl
      · exact absurd ⟨x, hz⟩ hr
  · refine hconst (inrTerm unitTerm) fun x z hz => ?_
    rcases isValue_two_cases (hv.values x z hz) with rfl | rfl
    · exact absurd ⟨x, hz⟩ hl
    · rfl

/-- **Two fully split permutations make a twisted pair at the hole** (support; ledger
S0.interface): one guard partition, the singletons (`guardPartition_fullySplit`), and the second's
function is the first's followed by the second after the inverse of the first, the first being
injective. Choice: through `caseArrow_rowTable`. -/
theorem twistedPair_hole (hl : FullySplitPermutation E l) (hl' : FullySplitPermutation E l') :
    TwistedPair E (fun m z => ∃ x, functionOf E E l x m ∧ functionOf E E l' x z)
      (guardedPartition E E l) (guardedPartition E E l') := by
  have hR := valueFunction_arrowRel (inFragment_rel_of_fullySplit hl.1).1
  have hR' := valueFunction_arrowRel (inFragment_rel_of_fullySplit hl'.1).1
  refine ⟨(guardPartition_fullySplit hl.1).trans (guardPartition_fullySplit hl'.1).symm,
    fun x z => ⟨fun hxz => ?_, fun ⟨m, hxm, x', hx'm, hx'z⟩ => ?_⟩, blockValued_fullySplit hl.1⟩
  · obtain ⟨m, hm⟩ := hR.2.1 x (hR'.1 x z hxz).1
    exact ⟨m, hm, x, hm, hxz⟩
  · obtain rfl := hl.2.1 x x' m hxm hx'm
    exact hx'z

end Invariants

/-! ## The census at the far end: blocks, and at a split test the image -/

section Census

variable {A B : CaseSort genSignature.Base} {r r' : Cases} {Asel : Bool → Nat → Prop}

/-- **An output whose block has one image meets one consumer of a disjoint family** (support;
ledger S0.exec): by #570's `outputMeetsSemantic`, two consumers that the output meets hold images
of its block, which are one value, so their guards share an instance and unify. Choice: through
`outputMeetsSemantic_holds`. -/
theorem outputMeets_unique (hf : InFragment A B r) (hv : BlockValued B (guardedPartition A B r))
    {G : GuardFamily genSignature} (hws : WellSortedFamily genSignature B G)
    (hd : DisjointFamily genSignature G) {j j' s s' : Nat} (hj : j = j')
    (h : OutputMeets r G j s) (h' : OutputMeets r G j' s') : s = s' := by
  subst hj
  obtain ⟨p, g, hp, hg, x, w, hxb, hxw, hgw⟩ := (outputMeetsSemantic_holds A B r hf G hws j s).mp h
  obtain ⟨p', g', hp', hg', x', w', hxb', hxw', hgw'⟩ :=
    (outputMeetsSemantic_holds A B r hf G hws j s').mp h'
  rw [hp] at hp'
  obtain rfl := Option.some.inj hp'
  have hw : w = w' :=
    hv.constant _ ⟨p, List.mem_of_getElem? hp, rfl⟩ x x' w w' hxb hxb' hxw hxw'
  subst hw
  exact Classical.byContradiction fun hne =>
    not_unifiable_of_disjointFamily hd hg hg' hne (unifiable_of_commonInstance hgw hgw')

/-- **A consumer is lone exactly when the image misses its guard** (support; ledger S0.exec): by
#570's `outputMeetsSemantic`, an output meets a consumer exactly when its block has an image in the
consumer's instances, and every value of `A` is in a block. Choice: through
`outputMeetsSemantic_holds`. -/
theorem lone_iff_image (hf : InFragment A B r) {G : GuardFamily genSignature}
    (hws : WellSortedFamily genSignature B G) (s : Nat) :
    (∀ k, ¬ OutputMeets r G k s) ↔ ∀ g, G[s]? = some g → ∀ x w, functionOf A B r x w →
      ¬ InstanceSet genSignature g.1 g.2 w := by
  constructor
  · intro h g hg x w hxw hgw
    have hx := ((valueFunction_arrowRel hf).1 x w hxw).1
    obtain ⟨p, hp, hu⟩ := (caseConditions_of_inFragment hf).exhaustive x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    exact h k ((outputMeetsSemantic_holds A B r hf G hws k s).mpr
      ⟨p, g, hk, hg, x, w, ⟨hx, hu⟩, hxw, hgw⟩)
  · intro h k hk
    obtain ⟨p, g, -, hg, x, w, -, hxw, hgw⟩ := (outputMeetsSemantic_holds A B r hf G hws k s).mp hk
    exact h g hg x w hxw hgw

/-- A bijection exchanging two indices below `n` (a private helper). -/
private def exchangeBijection (n a b : Nat) (ha : a < n) (hb : b < n) :
    IndexBijection {s : Nat // s < n ∧ s ≠ a} {s : Nat // s < n ∧ s ≠ b} where
  forward s := ⟨if s.1 = b then a else s.1, by
    by_cases h : s.1 = b
    · rw [ite_eq_left h]
      exact ⟨ha, fun hab => s.2.2 (h.trans hab.symm)⟩
    · rw [ite_eq_right h]
      exact ⟨s.2.1, h⟩⟩
  backward s := ⟨if s.1 = a then b else s.1, by
    by_cases h : s.1 = a
    · rw [ite_eq_left h]
      exact ⟨hb, fun hba => s.2.2 (h.trans hba.symm)⟩
    · rw [ite_eq_right h]
      exact ⟨s.2.1, h⟩⟩
  leftInv := by
    rintro ⟨s, hs, hsa⟩
    apply Subtype.ext
    show (if (if s = b then a else s) = a then b else if s = b then a else s) = s
    by_cases h : s = b
    · rw [ite_eq_left h, ite_eq_left rfl]
      exact h.symm
    · rw [ite_eq_right h, ite_eq_right hsa]
  rightInv := by
    rintro ⟨t, ht, htb⟩
    apply Subtype.ext
    show (if (if t = a then b else t) = b then a else if t = a then b else t) = t
    by_cases h : t = a
    · rw [ite_eq_left h, ite_eq_left rfl]
      exact h.symm
    · rw [ite_eq_right h, ite_eq_right htb]

/-- **The lone consumers of a counting pair are in bijection** (support; ledger S0.exec): with one
image, they are the same consumers (`lone_iff_image`); with two constants, each misses all the
consumers but the one that holds its value, so the exchange of those two is a bijection. Choice:
through `outputMeetsSemantic_holds`. -/
theorem loneBijection (hf : InFragment A B r) (hf' : InFragment A B r')
    (h : CountingPair B (guardedPartition A B r) (guardedPartition A B r'))
    {c : Term signature} (hc : IsValue genSignature A c) {G : GuardFamily genSignature}
    (hG : IsSplit B G) : Nonempty (IndexBijection (LoneIndex r G) (LoneIndex r' G)) := by
  have L := lone_iff_image hf hG.2.1
  have L' := lone_iff_image hf' hG.2.1
  rcases h.image with himg | ⟨hk, hk'⟩
  · refine ⟨IndexBijection.subtypeCongr fun s => and_congr_right fun _ => ?_⟩
    rw [L s, L' s]
    exact ⟨fun hn g hg x w hxw => let ⟨x', hx'⟩ := (himg w).mpr ⟨x, hxw⟩; hn g hg x' w hx',
      fun hn g hg x w hxw => let ⟨x', hx'⟩ := (himg w).mp ⟨x, hxw⟩; hn g hg x' w hx'⟩
  · -- each side's lone consumers are all but the one that holds its constant value
    have side : ∀ {l : Cases}, InFragment A B l →
        (∀ x x' z z', functionOf A B l x z → functionOf A B l x' z' → z = z') →
        (∀ s, (∀ k, ¬ OutputMeets l G k s) ↔ ∀ g, G[s]? = some g → ∀ x w,
          functionOf A B l x w → ¬ InstanceSet genSignature g.1 g.2 w) →
        ∃ s₀, s₀ < G.length ∧ ∀ s, (s < G.length ∧ ∀ k, ¬ OutputMeets l G k s) ↔
          (s < G.length ∧ s ≠ s₀) := by
      intro l hl hkl Ll
      obtain ⟨w₀, hw₀⟩ := (valueFunction_arrowRel hl).2.1 c hc
      obtain ⟨g₀, hg₀, hg₀w⟩ := hG.2.2.2 w₀ ((valueFunction_arrowRel hl).1 c w₀ hw₀).2
      obtain ⟨s₀, hs₀⟩ := List.mem_iff_getElem?.mp hg₀
      refine ⟨s₀, (List.getElem?_eq_some_iff.mp hs₀).1, fun s => and_congr_right fun _ => ?_⟩
      rw [Ll s]
      constructor
      · intro hn hss
        subst hss
        exact hn g₀ hs₀ c w₀ hw₀ hg₀w
      · intro hne g hg x w hxw hgw
        obtain rfl := hkl x c w w₀ hxw hw₀
        exact not_unifiable_of_disjointFamily hG.2.2.1 hg hs₀ hne
          (unifiable_of_commonInstance hgw hg₀w)
    obtain ⟨s₀, hs₀, e⟩ := side hf hk L
    obtain ⟨s₀', hs₀', e'⟩ := side hf' hk' L'
    exact ⟨((IndexBijection.subtypeCongr e).trans
      (exchangeBijection G.length s₀ s₀' hs₀ hs₀')).trans (IndexBijection.subtypeCongr e').symm⟩

/-- A bijection of `Option (α ⊕ γ)` from two (a private helper; #570's `optionSumBijection`,
private there). -/
private def optionSumBijection {α β γ δ : Type} (f : IndexBijection α β)
    (g : IndexBijection γ δ) : IndexBijection (Option (α ⊕ γ)) (Option (β ⊕ δ)) where
  forward
    | none => none
    | some (.inl a) => some (.inl (f.forward a))
    | some (.inr c) => some (.inr (g.forward c))
  backward
    | none => none
    | some (.inl b) => some (.inl (f.backward b))
    | some (.inr d) => some (.inr (g.backward d))
  leftInv := by
    rintro (_ | (a | c))
    · rfl
    · exact congrArg (some ∘ Sum.inl) (f.leftInv a)
    · exact congrArg (some ∘ Sum.inr) (g.leftInv c)
  rightInv := by
    rintro (_ | (b | d))
    · rfl
    · exact congrArg (some ∘ Sum.inl) (f.rightInv b)
    · exact congrArg (some ∘ Sum.inr) (g.rightInv d)

/-- **A counting pair has its indices in bijection at every split test** (support; ledger S0.exec):
a bijection of the stars keeping their blocks (#570's `exists_blockBijection`) keeps the matched
star; each unmatched star's output meets exactly one consumer (`exists_outputMeets`,
`outputMeets_unique`), so the legs are the unmatched stars on each side; and the lone consumers are
in bijection (`loneBijection`). Choice: the stars, the consumers of the legs and the lone
bijection are chosen. -/
theorem splitIndexBijection (hf : InFragment A B r) (hf' : InFragment A B r')
    (h : CountingPair B (guardedPartition A B r) (guardedPartition A B r'))
    {c : Term signature} (hc : IsValue genSignature A c) {G : GuardFamily genSignature}
    (hG : IsSplit B G) :
    Nonempty (IndexBijection (SplitIndex r c G) (SplitIndex r' c G)) := by
  obtain ⟨π, hπ⟩ := exists_blockBijection hf hf' h.blocks
  obtain ⟨lone⟩ := loneBijection hf hf' h hc hG
  have hmat : ∀ {l : Cases} (j : Fin l.length),
      MatchesAt l c j ↔ blockOf A (l[(j : Nat)]).1 c := by
    intro l j
    constructor
    · rintro ⟨p, hp, hu⟩
      rw [List.getElem?_eq_getElem j.isLt] at hp
      obtain rfl := Option.some.inj hp
      exact ⟨hc, hu⟩
    · rintro ⟨-, hu⟩
      exact ⟨_, List.getElem?_eq_getElem j.isLt, hu⟩
  have hm : ∀ j : Fin r.length, MatchesAt r c j ↔ MatchesAt r' c (π.forward j) := fun j => by
    rw [hmat, hmat, hπ j]
  have hm' : ∀ j' : Fin r'.length, MatchesAt r' c j' ↔ MatchesAt r c (π.backward j') :=
    fun j' => by rw [hm (π.backward j'), π.rightInv]
  have hlt : ∀ {l : Cases} {j s : Nat}, OutputMeets l G j s → j < l.length :=
    fun ⟨_, _, hk, _, _⟩ => (List.getElem?_eq_some_iff.mp hk).1
  have hex : ∀ {l : Cases}, InFragment A B l → ∀ j, j < l.length → ∃ s, OutputMeets l G j s :=
    fun hl j hj => exists_outputMeets hl hG (List.getElem?_eq_getElem hj)
  let legF : IndexBijection (LegIndex r c G) (LegIndex r' c G) :=
    { forward := fun q =>
        ⟨(((π.forward ⟨q.1.1, hlt q.2.2⟩ : Fin r'.length) : Nat),
          Classical.choose (hex hf' _ (π.forward ⟨q.1.1, hlt q.2.2⟩).isLt)),
          fun hq => q.2.1 ((hm _).mpr hq),
          Classical.choose_spec (hex hf' _ (π.forward ⟨q.1.1, hlt q.2.2⟩).isLt)⟩
      backward := fun q =>
        ⟨(((π.backward ⟨q.1.1, hlt q.2.2⟩ : Fin r.length) : Nat),
          Classical.choose (hex hf _ (π.backward ⟨q.1.1, hlt q.2.2⟩).isLt)),
          fun hq => q.2.1 ((hm' _).mpr hq),
          Classical.choose_spec (hex hf _ (π.backward ⟨q.1.1, hlt q.2.2⟩).isLt)⟩
      leftInv := fun q => Subtype.ext (Prod.ext (congrArg Fin.val (π.leftInv _))
        (outputMeets_unique hf h.valued hG.2.1 hG.2.2.1 (congrArg Fin.val (π.leftInv _))
          (Classical.choose_spec (hex hf _ (Fin.isLt _))) q.2.2))
      rightInv := fun q => Subtype.ext (Prod.ext (congrArg Fin.val (π.rightInv _))
        (outputMeets_unique hf' h.valued' hG.2.1 hG.2.2.1 (congrArg Fin.val (π.rightInv _))
          (Classical.choose_spec (hex hf' _ (Fin.isLt _))) q.2.2)) }
  exact ⟨optionSumBijection legF lone⟩

/-- Classes in bijection agree in `⊥1` counting classes (a private helper; #571's, private
there). -/
private theorem agreeOneClasses_of_agreeMultiplicity {Φ Ψ X : RawConstellation signature}
    (h : AgreeMultiplicity Asel Φ Ψ X) : AgreeOneClasses Asel Φ Ψ X := by
  obtain ⟨f⟩ := h
  have key : ∀ {α β : Type} (f : IndexBijection α β), (∃ a : α, ∀ a', a' = a) →
      ∃ b : β, ∀ b', b' = b :=
    fun f ⟨a, ha⟩ => ⟨f.forward a, fun b' => by rw [← f.rightInv b', ha (f.backward b')]⟩
  exact ⟨key f, key f.symm⟩

/-- Every star matches a typed point exactly when every block meets its instances (a private
helper; #571's `allMatch_iff_meets`, private there). -/
private theorem allMatch_iff_meets (hf : InFragment A B r) {Δ : SortCtx genSignature}
    {p : Term signature} (hp : InT genSignature Δ A p) :
    (∀ k, k < r.length → MatchesAt r p k) ↔
      ∀ β, guardPartition A r β → ∃ v, β v ∧ InstanceSet genSignature Δ p v := by
  constructor
  · rintro h β ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
    exact (matchesAt_iff_meets hf hp hk).mp (h k (List.getElem?_eq_some_iff.mp hk).1)
  · intro h k hk
    exact (matchesAt_iff_meets hf hp (List.getElem?_eq_getElem hk)).mpr
      (h _ ⟨_, List.getElem_mem hk, rfl⟩)

/-- **A counting pair agrees in the five observations at every test of the class** (support;
ledger S0.exec): at a split test its indices are in bijection (`splitIndexBijection`), so its
classes are (#570's `splitMultiplicityAt`), and `⊥R`, which asks for the matched class alone
(#571's `splitRoots_iff`), agrees; at a typed point the classes are the stars (#571's
`varPoint_starsBijection`), in bijection through the blocks, and `⊥R` reads the blocks' meeting the
point and the star count (#571's `varPointRoots_iff`); `⊥1` counting classes follows from the
bijection of the classes, and `⊥fin` holds at both (#571's `splitOrVarPointFin`). Choice: through
the class carrier and the bijections. -/
theorem agree_of_countingPair (hf : InFragment A B r) (hf' : InFragment A B r')
    (h : CountingPair B (guardedPartition A B r) (guardedPartition A B r'))
    (O : PreservedObservation) (hA : MatchesBoth Asel) {X : RawConstellation signature}
    (hX : SplitOrVarPointTestClass A B X) : O.Agree Asel (caseStars r) (caseStars r') X := by
  have hP : guardPartition A r = guardPartition A r' := h.blocks
  obtain ⟨π, -⟩ := exists_blockBijection hf hf' hP
  have hnone : ∀ {α β : Type} (f : IndexBijection (Option α) (Option β)),
      (∀ i : Option α, i = none) → ∀ j : Option β, j = none := by
    intro α β f hi j
    calc j = f.forward (f.backward j) := (f.rightInv j).symm
      _ = f.forward (f.backward none) := by rw [hi (f.backward j), hi (f.backward none)]
      _ = none := f.rightInv none
  have hmult : AgreeMultiplicity Asel (caseStars r) (caseStars r') X := by
    rcases hX with ⟨c, G, hc, hG, rfl⟩ | ⟨Δ, p, e, hp, rfl⟩
    · exact (splitMultiplicityAt_holds A B Asel hA r r' hf hf' c G hc hG).mpr
        (splitIndexBijection hf hf' h hc hG)
    · obtain ⟨f⟩ := varPoint_starsBijection hf hp hA e
      obtain ⟨f'⟩ := varPoint_starsBijection hf' hp hA e
      exact ⟨(f.symm.trans π).trans f'⟩
  have hroots : ∀ hMGU : HMGU, AgreeRoots hMGU Asel (caseStars r) (caseStars r') X ∧
      AgreeRootsClasses hMGU Asel (caseStars r) (caseStars r') X := by
    intro hMGU
    rcases hX with ⟨c, G, hc, hG, rfl⟩ | ⟨Δ, p, e, hp, rfl⟩
    · obtain ⟨f⟩ := splitIndexBijection hf hf' h hc hG
      have hiff : (∀ i : SplitIndex r c G, i = none) ↔ (∀ i : SplitIndex r' c G, i = none) :=
        ⟨hnone f, hnone f.symm⟩
      have R := splitRoots_iff hf hc hG hA hMGU
      have R' := splitRoots_iff hf' hc hG hA hMGU
      exact ⟨R.1.trans (hiff.trans R'.1.symm), R.2.trans (hiff.trans R'.2.symm)⟩
    · have R := varPointRoots_iff hf hp hA e hMGU
      have R' := varPointRoots_iff hf' hp hA e hMGU
      have hall : (∀ k, k < r.length → MatchesAt r p k) ↔
          (∀ k, k < r'.length → MatchesAt r' p k) := by
        rw [allMatch_iff_meets hf hp, allMatch_iff_meets hf' hp, hP]
      have hlen : r.length = r'.length := IndexBijection.eq_of_fin π
      exact ⟨R.1.trans (by rw [hall]; exact R'.1.symm), R.2.trans (by rw [hlen]; exact R'.2.symm)⟩
  cases O with
  | multiplicity => exact hmult
  | oneClasses => exact agreeOneClasses_of_agreeMultiplicity hmult
  | rootsEntries => exact fun hMGU => (hroots hMGU).1
  | rootsClasses => exact fun hMGU => (hroots hMGU).2
  | fin =>
    exact ⟨fun _ => splitOrVarPointFin_holds A B Asel hA r' hf' X hX,
      fun _ => splitOrVarPointFin_holds A B Asel hA r hf X hX⟩

end Census

/-! ## 2. The swap of `2` in every cut context -/

/-- **Any two fully split permutations of `2` are contextually equivalent** (support; ledger
G1.comp, given S0.*, S1.wire and L.hMGU): at every context, the two fillings' guarded partitions are
the context's of the hole's (`guardedPartition_of_filling`); the holes make a twisted pair
(`twistedPair_hole`), which the pre-factors keep (`twistedPair_preGuarded`); at `2` it is a counting
pair, the second permutation after the inverse of the first being a bijection of `2`
(`countingPair_of_twistedPair`); the post-factors keep it (`countingPair_postGuarded`); and a
counting pair agrees in the five observations (`agree_of_countingPair`). Choice: through the
fillings and the class carrier. -/
theorem fullySplitPermutationsTwo (O : PreservedObservation) {l l' : Cases}
    (hl : FullySplitPermutation Fixtures.two l) (hl' : FullySplitPermutation Fixtures.two l') :
    ContextuallyEquivalent O Fixtures.two Fixtures.two l l' := by
  have hf := (inFragment_rel_of_fullySplit hl.1).1
  have hf' := (inFragment_rel_of_fullySplit hl'.1).1
  have hR := valueFunction_arrowRel hf
  have hR' := valueFunction_arrowRel hf'
  refine ⟨hf, hf', fun A' B' K hK r r' hr hr' X hX Asel hA => ?_⟩
  have hpair : CountingPair B' (guardedPartition A' B' r) (guardedPartition A' B' r') := by
    rw [guardedPartition_of_filling hr hK hf, guardedPartition_of_filling hr' hK hf']
    refine countingPair_postGuarded hK.2
      (countingPair_of_twistedPair (twistedPair_preGuarded hK.1 (twistedPair_hole hl hl'))
        (fun _ z ⟨x, _, hxz⟩ => (hR'.1 x z hxz).2) (fun m hm => ?_)
        (fun m z z' ⟨x, hxm, hxz⟩ ⟨x', hx'm, hx'z'⟩ => ?_) (fun z hz => ?_))
    · obtain ⟨x, hxm⟩ := hl.2.2 m hm
      obtain ⟨z, hz⟩ := hR'.2.1 x (hR.1 x m hxm).1
      exact ⟨z, x, hxm, hz⟩
    · obtain rfl := hl.2.1 x x' m hxm hx'm
      exact hR'.2.2 x z z' hxz hx'z'
    · obtain ⟨x, hxz⟩ := hl'.2.2 z hz
      obtain ⟨m, hm⟩ := hR.2.1 x (hR'.1 x z hxz).1
      exact ⟨m, ⟨x, hm, hxz⟩, (hR.1 x m hm).2⟩
  exact agree_of_countingPair (inFragment_of_filling hr hK hf) (inFragment_of_filling hr' hK hf')
    hpair O hA hX

/-- **The counting observations cannot tell the automorphisms of `2` apart in any cut context,
proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`swapTwoContextual`): `fullySplitPermutationsTwo`, at the split identity and the swap
(`splitTwoFullySplit_holds`); their functions differ at `inl ⋆`, so their guarded partitions do;
so the relation does not imply one guarded partition. Choice: through the fillings and the class
carrier. -/
theorem swapTwoContextual_holds : swapTwoContextual := by
  obtain ⟨-, hid, hsw⟩ := splitTwoFullySplit_holds
  have hne : guardedPartition Fixtures.two Fixtures.two splitIdTwo ≠
      guardedPartition Fixtures.two Fixtures.two splitSwapTwo := by
    intro h
    have h1 : functionOf Fixtures.two Fixtures.two splitIdTwo (inlTerm unitTerm)
        (inlTerm unitTerm) := ((inFragment_rel_of_fullySplit hid.1).2 _ _).mpr List.mem_cons_self
    have h2 : functionOf Fixtures.two Fixtures.two splitSwapTwo (inlTerm unitTerm)
        (inrTerm unitTerm) := ((inFragment_rel_of_fullySplit hsw.1).2 _ _).mpr List.mem_cons_self
    have hfun : functionOf Fixtures.two Fixtures.two splitIdTwo =
        functionOf Fixtures.two Fixtures.two splitSwapTwo := congrArg Prod.fst h
    rw [hfun] at h1
    exact inlTerm_ne_inrTerm ((valueFunction_arrowRel (inFragment_rel_of_fullySplit hsw.1).1).2.2
      _ _ _ h1 h2)
  exact ⟨fun O _ _ hl hl' => fullySplitPermutationsTwo O hl hl', hne,
    fun O => fullySplitPermutationsTwo O hid hsw,
    fun O hk => hne (hk _ _ (fullySplitPermutationsTwo O hid hsw))⟩

/-! ## 3. Every nontrivial permutation of three or more values is visible -/

section Visible

/-- **The discrete split of `2` is an exhaustive disjoint split** (support; ledger S0.sequent):
CoPoints' fixtures (`Fixtures.wellSorted_inl_inr`, `Fixtures.disjoint_inl_inr`), each value its own
instance. A copy of #570's and #575's calibrations' private `isSplit_discreteTwo`, which cannot be
imported. No choice. -/
theorem isSplit_discreteTwo : IsSplit Fixtures.two discreteTwo := by
  refine ⟨List.cons_ne_nil _ _, Fixtures.wellSorted_inl_inr, Fixtures.disjoint_inl_inr,
    fun v hv => ?_⟩
  rcases isValue_two_cases hv with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Term.var, (fun _ _ h => by simp at h), Term.subst_var _⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Term.var,
      (fun _ _ h => by simp at h), Term.subst_var _⟩

/-- **The selection of every colour matches both boundary sites** (support; ledger S0.exec). No
choice. -/
theorem matchesBoth_all : MatchesBoth fun _ _ => True :=
  ⟨⟨trivial, trivial⟩, trivial, trivial⟩

/-- **The closed instances of a closed guard are itself** (support; ledger S0.pres): at the empty
context every substitution is closed sorted, and a closed term is its own instance. No choice. -/
theorem instanceSet_closed_iff {t w : Term signature} (ht : Term.Ground t) :
    InstanceSet genSignature (fun _ => none) t w ↔ w = t := by
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Term.subst_of_ground ht θ
  · rintro rfl
    exact ⟨Term.var, fun _ _ h => by simp at h, Term.subst_var _⟩

/-- **The guards of the discrete split of `2`, by position** (support; ledger S0.sequent): `inl ⋆`
at `0` and `inr ⋆` at `1`, each at the empty context. No choice. -/
theorem discreteTwo_getElem? {s : Nat} {g : SortCtx genSignature × Term signature}
    (hg : discreteTwo[s]? = some g) :
    (s = 0 ∧ g = ((fun _ => none), inlTerm unitTerm)) ∨
      (s = 1 ∧ g = ((fun _ => none), inrTerm unitTerm)) := by
  match s, hg with
  | 0, hg => exact .inl ⟨rfl, (Option.some.inj hg).symm⟩
  | 1, hg => exact .inr ⟨rfl, (Option.some.inj hg).symm⟩
  | _ + 2, hg => simp at hg

/-- A third value, distinct from two given ones, among three distinct values (a private
helper). -/
private theorem exists_third {X : CaseSort genSignature.Base} {a b v₁ v₂ v₃ : Term signature}
    (hv₁ : IsValue genSignature X v₁) (hv₂ : IsValue genSignature X v₂)
    (hv₃ : IsValue genSignature X v₃) (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) :
    ∃ c, IsValue genSignature X c ∧ c ≠ a ∧ c ≠ b := by
  by_cases e1a : v₁ = a
  · by_cases e2b : v₂ = b
    · exact ⟨v₃, hv₃, fun h => h₁₃ (e1a.trans h.symm), fun h => h₂₃ (e2b.trans h.symm)⟩
    · exact ⟨v₂, hv₂, fun h => h₁₂ (e1a.trans h.symm), e2b⟩
  · by_cases e1b : v₁ = b
    · by_cases e2a : v₂ = a
      · exact ⟨v₃, hv₃, fun h => h₂₃ (e2a.trans h.symm), fun h => h₁₃ (e1b.trans h.symm)⟩
      · exact ⟨v₂, hv₂, e2a, fun h => h₁₂ (e1b.trans h.symm)⟩
    · exact ⟨v₁, hv₁, e1a, e1b⟩

/-- **The indicator of a value is fully split** (support; ledger S0.sequent): for a closed value `b`
of `X`, a fully split arrow `X → 2` whose function sends `b` to `inr ⋆` and every other value of `X`
to `inl ⋆`. Its rows are read off that relation along `genValues X` (#528's
`exists_rows_of_forall_mem`), so its function is its rows (`inFragment_rel_of_fullySplit`). Choice:
each value's case is decided classically. -/
theorem exists_indicator (X : CaseSort genSignature.Base) (b : Term signature) :
    ∃ h : Cases, FullySplit X Fixtures.two h ∧ ∀ x y, functionOf X Fixtures.two h x y ↔
      IsValue genSignature X x ∧
        (x = b ∧ y = inrTerm unitTerm ∨ x ≠ b ∧ y = inlTerm unitTerm) := by
  obtain ⟨F, hF, hP⟩ := exists_rows_of_forall_mem (l := genValues X)
    (P := fun x y => x = b ∧ y = inrTerm unitTerm ∨ x ≠ b ∧ y = inlTerm unitTerm)
    fun x _ => by
      by_cases e : x = b
      · exact ⟨_, .inl ⟨e, rfl⟩⟩
      · exact ⟨_, .inr ⟨e, rfl⟩⟩
  have hfs : FullySplit X Fixtures.two F := by
    refine ⟨valuesCarrier X, valuesCarrier Fixtures.two, valuesCarrier_isValuesOf _,
      valuesCarrier_isValuesOf _, ?_, fun r hr => ?_⟩
    · show (F.map Prod.fst).Perm (genValues X)
      rw [hF]
    · rcases hP r hr with ⟨-, e⟩ | ⟨-, e⟩
      · rw [e]
        exact mem_genValues_iff.mpr isValue_inr
      · rw [e]
        exact mem_genValues_iff.mpr isValue_inl
  refine ⟨F, hfs, fun x y => ?_⟩
  rw [(inFragment_rel_of_fullySplit hfs).2]
  constructor
  · intro hxy
    refine ⟨mem_genValues_iff.mp ?_, hP _ hxy⟩
    rw [← hF]
    exact List.mem_map.mpr ⟨(x, y), hxy, rfl⟩
  · rintro ⟨hx, hxy⟩
    have hmem : x ∈ F.map Prod.fst := by
      rw [hF]
      exact mem_genValues_iff.mpr hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hy : y = r.2 := by
      rcases hxy with ⟨e, hy⟩ | ⟨e, hy⟩ <;> rcases hP r hr with ⟨e', hy'⟩ | ⟨e', hy'⟩
      · exact hy.trans hy'.symm
      · exact absurd e e'
      · exact absurd e' e
      · exact hy.trans hy'.symm
    rw [hy]
    exact hr

/-- **A filling of `i` before the hole and `h` after it** (support; ledger S0.interface): by
#575's law at this context, its guarded partition is the composite of `i`'s, the hole's and `h`'s;
for a fully split `i : 2 → X` its blocks are `i`'s, the singletons of `2`, no cut dividing a block
(`composeGuarded_snd`, `blockValued_post`); and its function is `h ∘ l ∘ i`. Choice: through the
fillings. -/
theorem indicatorFilling {X : CaseSort genSignature.Base} {i h l r : Cases}
    (hi : FullySplit Fixtures.two X i) (hh : InFragment X Fixtures.two h) (hl : InFragment X X l)
    (hr : Filling (indicatorContext i h) l r) :
    InFragment Fixtures.two Fixtures.two r ∧
      guardPartition Fixtures.two r =
        (fun β => ∃ v, IsValue genSignature Fixtures.two v ∧ β = fun x => x = v) ∧
      ∀ x z, functionOf Fixtures.two Fixtures.two r x z ↔
        ∃ y, (∃ m, functionOf Fixtures.two X i x m ∧ functionOf X X l m y) ∧
          functionOf X Fixtures.two h y z := by
  have hK : CutContextAt X X Fixtures.two Fixtures.two (indicatorContext i h) :=
    ⟨⟨(inFragment_rel_of_fullySplit hi).1, rfl⟩, hh, rfl⟩
  have hg := guardedPartition_of_filling hr hK hl
  have hvi := blockValued_fullySplit hi
  have hsnd : (guardedPartition Fixtures.two Fixtures.two r).2 = guardPartition Fixtures.two i := by
    rw [hg]
    exact (composeGuarded_snd hh (blockValued_post hl hvi)).trans (composeGuarded_snd hl hvi)
  refine ⟨inFragment_of_filling hr hK hl, hsnd.trans (guardPartition_fullySplit hi),
    fun x z => Iff.of_eq (congrFun (congrFun (congrArg Prod.fst hg) x) z)⟩

/-- **At the discrete split of `2`, an arrow `2 → 2` with the two singleton blocks that sends
`inr ⋆` to `inl ⋆`** (support; ledger S0.exec): at `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`
its indices are the matched class, the leg of its one unmatched star, `inr ⋆`'s, to the consumer
`inl ⋆`, and the lone consumers. If it sends `inl ⋆` to `inr ⋆`, every consumer is met: 2 indices;
if it sends `inl ⋆` to `inl ⋆`, the consumer `inr ⋆` is lone: 3 indices (#570's `splitCensus`, read
through `outputMeetsSemantic_holds`). Choice: through `outputMeetsSemantic_holds`. -/
theorem splitIndexTwo {r : Cases} (hf : InFragment Fixtures.two Fixtures.two r)
    (hP : guardPartition Fixtures.two r =
      fun β => ∃ v, IsValue genSignature Fixtures.two v ∧ β = fun x => x = v)
    (hr : functionOf Fixtures.two Fixtures.two r (inrTerm unitTerm) (inlTerm unitTerm)) :
    (functionOf Fixtures.two Fixtures.two r (inlTerm unitTerm) (inrTerm unitTerm) →
      Nonempty (IndexBijection (SplitIndex r (inlTerm unitTerm) discreteTwo) (Fin 2))) ∧
    (functionOf Fixtures.two Fixtures.two r (inlTerm unitTerm) (inlTerm unitTerm) →
      Nonempty (IndexBijection (SplitIndex r (inlTerm unitTerm) discreteTwo) (Fin 3))) := by
  have hR := valueFunction_arrowRel hf
  have hG := isSplit_discreteTwo
  have ground_inl : Term.Ground (inlTerm unitTerm : Term signature) := ground_of_isValue isValue_inl
  have ground_inr : Term.Ground (inrTerm unitTerm : Term signature) := ground_of_isValue isValue_inr
  -- each star's block is a singleton of `2`
  have hblock : ∀ {j : Nat} {p : Term signature × Term signature}, r[j]? = some p →
      ∃ v, IsValue genSignature Fixtures.two v ∧ blockOf Fixtures.two p.1 = fun x => x = v := by
    intro j p hp
    have hmem : guardPartition Fixtures.two r (blockOf Fixtures.two p.1) :=
      ⟨p, List.mem_of_getElem? hp, rfl⟩
    rw [hP] at hmem
    exact hmem
  -- the star whose block is `inr ⋆`'s
  obtain ⟨p₀, hp₀, hb₀⟩ : ∃ p₀ ∈ r,
      (fun x => x = inrTerm unitTerm) = blockOf Fixtures.two p₀.1 := by
    have hmem : guardPartition Fixtures.two r (fun x => x = inrTerm unitTerm) := by
      rw [hP]
      exact ⟨_, isValue_inr, rfl⟩
    exact hmem
  obtain ⟨j₀, hj₀⟩ := List.mem_iff_getElem?.mp hp₀
  have hmatch : ∀ {j : Nat} {p : Term signature × Term signature}, r[j]? = some p →
      (MatchesAt r (inlTerm unitTerm) j ↔ blockOf Fixtures.two p.1 (inlTerm unitTerm)) := by
    intro j p hp
    constructor
    · rintro ⟨p', hp', hu⟩
      rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      exact ⟨isValue_inl, hu⟩
    · rintro ⟨-, hu⟩
      exact ⟨p, hp, hu⟩
  have hnm₀ : ¬ MatchesAt r (inlTerm unitTerm) j₀ := fun hm => by
    have h := (hmatch hj₀).mp hm
    rw [← hb₀] at h
    exact inlTerm_ne_inrTerm h
  have hunm : ∀ j, ¬ MatchesAt r (inlTerm unitTerm) j → j < r.length → j = j₀ := by
    intro j hnm hj
    obtain ⟨v, hv, hbv⟩ := hblock (List.getElem?_eq_getElem hj)
    rcases isValue_two_cases hv with rfl | rfl
    · exact absurd ((hmatch (List.getElem?_eq_getElem hj)).mpr (by rw [hbv])) hnm
    · exact eq_of_blockOf_eq hf (List.getElem?_eq_getElem hj) hj₀ (hbv.trans hb₀)
  -- which consumers an output meets
  have hmeet : ∀ {j : Nat} {p : Term signature × Term signature}, r[j]? = some p → ∀ s,
      OutputMeets r discreteTwo j s ↔ ∃ v, blockOf Fixtures.two p.1 v ∧
        (s = 0 ∧ functionOf Fixtures.two Fixtures.two r v (inlTerm unitTerm) ∨
          s = 1 ∧ functionOf Fixtures.two Fixtures.two r v (inrTerm unitTerm)) := by
    intro j p hp s
    rw [outputMeetsSemantic_holds _ _ r hf discreteTwo hG.2.1 j s]
    constructor
    · rintro ⟨p', g, hp', hg, v, w, hv, hvw, hgw⟩
      rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      refine ⟨v, hv, ?_⟩
      rcases discreteTwo_getElem? hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, (instanceSet_closed_iff ground_inl).mp hgw ▸ hvw⟩
      · exact .inr ⟨rfl, (instanceSet_closed_iff ground_inr).mp hgw ▸ hvw⟩
    · rintro ⟨v, hv, ⟨rfl, hvw⟩ | ⟨rfl, hvw⟩⟩
      · exact ⟨p, _, hp, rfl, v, _, hv, hvw, (instanceSet_closed_iff ground_inl).mpr rfl⟩
      · exact ⟨p, _, hp, rfl, v, _, hv, hvw, (instanceSet_closed_iff ground_inr).mpr rfl⟩
  -- the one leg: the unmatched star with the consumer `inl ⋆`
  have hinr₀ : blockOf Fixtures.two p₀.1 (inrTerm unitTerm) := by
    rw [← hb₀]
  have hleg₀ : ¬ MatchesAt r (inlTerm unitTerm) j₀ ∧ OutputMeets r discreteTwo j₀ 0 :=
    ⟨hnm₀, (hmeet hj₀ 0).mpr ⟨_, hinr₀, .inl ⟨rfl, hr⟩⟩⟩
  have hlegq : ∀ q : LegIndex r (inlTerm unitTerm) discreteTwo, q = ⟨(j₀, 0), hleg₀⟩ := by
    rintro ⟨⟨j, s⟩, hnm, hmt⟩
    have hj : j = j₀ :=
      hunm j hnm (let ⟨_, _, hk, _, _⟩ := hmt; (List.getElem?_eq_some_iff.mp hk).1)
    subst hj
    obtain ⟨v, hv, hvs⟩ := (hmeet hj₀ s).mp hmt
    rw [← hb₀] at hv
    have hv' : v = inrTerm unitTerm := hv
    subst hv'
    have hs : s = 0 := by
      rcases hvs with ⟨hs, -⟩ | ⟨-, hvw⟩
      · exact hs
      · exact absurd (hR.2.2 _ _ _ hr hvw) inlTerm_ne_inrTerm
    subst hs
    rfl
  -- the lone consumers
  have L := lone_iff_image hf hG.2.1
  have hmetAt : ∀ s v w, discreteTwo[s]? = some ((fun _ => none), w) →
      functionOf Fixtures.two Fixtures.two r v w → ¬ ∀ k, ¬ OutputMeets r discreteTwo k s :=
    fun s v w hs hvw hn => (L s).mp hn _ hs v w hvw ((instanceSet_closed_iff
      (ground_of_isValue (hR.1 v w hvw).2)).mpr rfl)
  have hlt2 : ∀ s : LoneIndex r discreteTwo, s.1 = 0 ∨ s.1 = 1 := fun s => by
    have := s.2.1
    simp only [List.length_cons, List.length_nil] at this
    omega
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have hnolone : ∀ s : LoneIndex r discreteTwo, False := fun s => by
      rcases hlt2 s with h0 | h1
      · exact hmetAt 0 _ _ rfl hr (h0 ▸ s.2.2)
      · exact hmetAt 1 _ _ rfl hl (h1 ▸ s.2.2)
    let toFin : SplitIndex r (inlTerm unitTerm) discreteTwo → Fin 2
      | none => 0
      | some (.inl _) => 1
      | some (.inr s) => (hnolone s).elim
    let ofFin : Fin 2 → SplitIndex r (inlTerm unitTerm) discreteTwo
      | ⟨0, _⟩ => none
      | _ => some (.inl ⟨(j₀, 0), hleg₀⟩)
    refine ⟨⟨toFin, ofFin, fun i => ?_, fun k => ?_⟩⟩
    · rcases i with _ | (q | s)
      · rfl
      · rw [hlegq q]
        rfl
      · exact (hnolone s).elim
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  · have hlone₁ : (1 : Nat) < discreteTwo.length ∧ ∀ k, ¬ OutputMeets r discreteTwo k 1 := by
      refine ⟨by decide, (L 1).mpr fun g hg v w hvw hgw => ?_⟩
      rcases discreteTwo_getElem? hg with ⟨h10, -⟩ | ⟨-, rfl⟩
      · exact absurd h10 (by decide)
      · have hw := (instanceSet_closed_iff ground_inr).mp hgw
        subst hw
        rcases isValue_two_cases (hR.1 v _ hvw).1 with rfl | rfl
        · exact inlTerm_ne_inrTerm (hR.2.2 _ _ _ hl hvw)
        · exact inlTerm_ne_inrTerm (hR.2.2 _ _ _ hr hvw)
    have hloneq : ∀ s : LoneIndex r discreteTwo, s = ⟨1, hlone₁⟩ := fun s => by
      rcases hlt2 s with h0 | h1
      · exact absurd (h0 ▸ s.2.2) (hmetAt 0 _ _ rfl hl)
      · exact Subtype.ext h1
    let toFin : SplitIndex r (inlTerm unitTerm) discreteTwo → Fin 3
      | none => 0
      | some (.inl _) => 1
      | some (.inr _) => 2
    let ofFin : Fin 3 → SplitIndex r (inlTerm unitTerm) discreteTwo
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some (.inl ⟨(j₀, 0), hleg₀⟩)
      | _ => some (.inr ⟨1, hlone₁⟩)
    refine ⟨⟨toFin, ofFin, fun i => ?_, fun k => ?_⟩⟩
    · rcases i with _ | (q | s)
      · rfl
      · rw [hlegq q]
        rfl
      · rw [hloneq s]
        rfl
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl

/-- **The classes at a split test are its indices** (support; ledger S0.exec): #570's
`splitCensus`, one class for each index, distinct, and no other. Choice: the inverse is chosen. -/
theorem classes_splitIndex {A B : CaseSort genSignature.Base} {r : Cases}
    (hf : InFragment A B r) {c : Term signature} (hc : IsValue genSignature A c)
    {G : GuardFamily genSignature} (hG : IsSplit B G) {Asel : Bool → Nat → Prop}
    (hA : MatchesBoth Asel) :
    Nonempty (IndexBijection (SplitIndex r c G) (Classes Asel (caseStars r) (splitTest c G))) := by
  obtain ⟨-, cls, hs, hi, -⟩ := (splitCensus_holds A B r hf c G hc hG).2 Asel hA
  exact ⟨IndexBijection.ofBijective cls (fun i i' h => hi i i' h)
    fun d => let ⟨i, hi⟩ := hs d; ⟨i, hi.symm⟩⟩

end Visible

/-- **Class multiplicity sees every nontrivial permutation of three or more values, proved**
(generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement `permutationVisible`):
`σ` moves `a` to `b`, and a third value `c` is neither (`exists_third`); `i` is the fully split
`[(inl ⋆, a), (inr ⋆, c)]` (`fullySplit_pair`), `h` the indicator of `b` (`exists_indicator`). Every
filling has the singleton blocks of `2` and the function `h ∘ l ∘ i` (`indicatorFilling`), which
sends `inr ⋆` to `inl ⋆` for `σ`, as `σ(c) ≠ σ(a) = b`, and for `ι`; and `inl ⋆` to `inr ⋆` for `σ`
and to `inl ⋆` for `ι`. So the fillings by `σ` have 2 classes and those by `ι` 3
(`splitIndexTwo`, `classes_splitIndex`), and with principal unifiers both have fillings
(`fillingExists_holds`), so the relation fails at the selection of every colour. Choice: through
the fillings, the class carrier and `exists_indicator`. -/
theorem permutationVisible_holds : permutationVisible := by
  intro X σ ι hσ hι ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, h₁₂, h₁₃, h₂₃⟩ ⟨a, ha, hna⟩
  have hfσ := (inFragment_rel_of_fullySplit hσ.1).1
  have hfι := (inFragment_rel_of_fullySplit hι.1).1
  have hRσ := valueFunction_arrowRel hfσ
  obtain ⟨b, hab⟩ := hRσ.2.1 a ha
  have hb : IsValue genSignature X b := (hRσ.1 a b hab).2
  have hba : b ≠ a := fun e => hna (e ▸ hab)
  obtain ⟨c, hc, hca, hcb⟩ := exists_third (a := a) (b := b) hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃
  have hi := fullySplit_pair (B := X) ha hc
  obtain ⟨h, hh, hhR⟩ := exists_indicator X b
  have hfi := (inFragment_rel_of_fullySplit hi).1
  have hfh := (inFragment_rel_of_fullySplit hh).1
  have hiR : ∀ x y, functionOf Fixtures.two X [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] x y ↔
      x = inlTerm unitTerm ∧ y = a ∨ x = inrTerm unitTerm ∧ y = c := fun x y => by
    rw [(inFragment_rel_of_fullySplit hi).2, mem_pair_iff]
  have hK : CutContextAt X X Fixtures.two Fixtures.two
      (indicatorContext [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] h) :=
    ⟨⟨hfi, rfl⟩, hfh, rfl⟩
  have hT : SplitOrVarPointTestClass Fixtures.two Fixtures.two
      (splitTest (inlTerm unitTerm) discreteTwo) :=
    .inl ⟨_, _, isValue_inl, isSplit_discreteTwo, rfl⟩
  -- `h` at a value other than `b`, and at `b`
  have hh_inl : ∀ y, IsValue genSignature X y → y ≠ b →
      functionOf X Fixtures.two h y (inlTerm unitTerm) :=
    fun y hy hyb => (hhR y _).mpr ⟨hy, .inr ⟨hyb, rfl⟩⟩
  have hh_inr : functionOf X Fixtures.two h b (inrTerm unitTerm) :=
    (hhR b _).mpr ⟨hb, .inl ⟨rfl, rfl⟩⟩
  have hi_inl := (hiR (inlTerm unitTerm) a).mpr (.inl ⟨rfl, rfl⟩)
  have hi_inr := (hiR (inrTerm unitTerm) c).mpr (.inr ⟨rfl, rfl⟩)
  -- the counts of the two fillings
  have hcount : ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ r r', Filling (indicatorContext [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] h) σ r →
        Filling (indicatorContext [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] h) ι r' →
        Nonempty (IndexBijection
          (Classes Asel (caseStars r) (splitTest (inlTerm unitTerm) discreteTwo)) (Fin 2)) ∧
        Nonempty (IndexBijection
          (Classes Asel (caseStars r') (splitTest (inlTerm unitTerm) discreteTwo)) (Fin 3)) := by
    intro Asel hA r r' hr hr'
    obtain ⟨hfr, hPr, hFr⟩ := indicatorFilling hi hfh hfσ hr
    obtain ⟨hfr', hPr', hFr'⟩ := indicatorFilling hi hfh hfι hr'
    -- `σ(c)`, not `b`
    obtain ⟨d, hcd⟩ := hRσ.2.1 c hc
    have hdb : d ≠ b := fun e => hca (hσ.2.1 c a b (e ▸ hcd) hab)
    have hd : IsValue genSignature X d := (hRσ.1 c d hcd).2
    have hσ_inr : functionOf Fixtures.two Fixtures.two r (inrTerm unitTerm) (inlTerm unitTerm) :=
      (hFr _ _).mpr ⟨d, ⟨c, hi_inr, hcd⟩, hh_inl d hd hdb⟩
    have hσ_inl : functionOf Fixtures.two Fixtures.two r (inlTerm unitTerm) (inrTerm unitTerm) :=
      (hFr _ _).mpr ⟨b, ⟨a, hi_inl, hab⟩, hh_inr⟩
    have hι_inr : functionOf Fixtures.two Fixtures.two r' (inrTerm unitTerm) (inlTerm unitTerm) :=
      (hFr' _ _).mpr ⟨c, ⟨c, hi_inr, (hι.2 c c).mpr ⟨hc, rfl⟩⟩, hh_inl c hc hcb⟩
    have hι_inl : functionOf Fixtures.two Fixtures.two r' (inlTerm unitTerm) (inlTerm unitTerm) :=
      (hFr' _ _).mpr ⟨a, ⟨a, hi_inl, (hι.2 a a).mpr ⟨ha, rfl⟩⟩, hh_inl a ha hba.symm⟩
    obtain ⟨e₂⟩ := (splitIndexTwo hfr hPr hσ_inr).1 hσ_inl
    obtain ⟨e₃⟩ := (splitIndexTwo hfr' hPr' hι_inr).2 hι_inl
    obtain ⟨c₂⟩ := classes_splitIndex hfr isValue_inl isSplit_discreteTwo hA
    obtain ⟨c₃⟩ := classes_splitIndex hfr' isValue_inl isSplit_discreteTwo hA
    exact ⟨⟨c₂.symm.trans e₂⟩, ⟨c₃.symm.trans e₃⟩⟩
  have hnot : ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ r r', Filling (indicatorContext [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] h) σ r →
        Filling (indicatorContext [(inlTerm unitTerm, a), (inrTerm unitTerm, c)] h) ι r' →
        ¬ AgreeMultiplicity Asel (caseStars r) (caseStars r')
          (splitTest (inlTerm unitTerm) discreteTwo) := by
    rintro Asel hA r r' hr hr' ⟨f⟩
    obtain ⟨⟨e₂⟩, ⟨e₃⟩⟩ := hcount Asel hA r r' hr hr'
    have h23 := IndexBijection.eq_of_fin ((e₂.symm.trans f).trans e₃)
    omega
  refine ⟨a, b, c, _, h, hab, hba, hc, hca, hcb, hi, hiR, hh, hhR, hK, hT,
    fun Asel hA r r' hr hr' => ⟨(hcount Asel hA r r' hr hr').1, (hcount Asel hA r r' hr hr').2,
      hnot Asel hA r r' hr hr'⟩, fun hMGU hCE => ?_⟩
  obtain ⟨r, hr⟩ := fillingExists_holds hMGU X X Fixtures.two Fixtures.two _ hK σ hfσ
  obtain ⟨r', hr'⟩ := fillingExists_holds hMGU X X Fixtures.two Fixtures.two _ hK ι hfι
  exact hnot _ matchesBoth_all r r' hr hr'
    (hCE.2.2 Fixtures.two Fixtures.two _ hK r r' hr hr' _ hT _ matchesBoth_all)

end ContextualPermutations

end TranscendentalSyntax.MLL.CaseTyped
