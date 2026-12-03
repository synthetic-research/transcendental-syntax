import Experiments.CaseTyped.TableCategoryProofs
import Experiments.CaseTyped.TableRawComposites

/-!
# R_c⁺: the table category, calibrated at its smallest tables

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of the finite category of
total-function tables with empty carriers (`CaseTyped.TableCategory`, proved in
`CaseTyped.TableCategoryProofs`): five fixtures, each stated first, as a `Fixtures.… : Prop`, and
then proved. Each claim about selected or ordinary composites is quantified over every one, and
each existence claim is stated apart, under `HMGU` only where its statement takes it, so that
nothing holds by vacuity. The last two are the regressions that the review of #528 asks (review
6164388961, item 7), and their existence clauses take no `HMGU`.

**What it proves.**
- *The four smallest cases of two tables, read in the table category*
  (`Fixtures.tableSmallestComposites_holds`), with `id_1`'s table `[(⋆, ⋆)]` (`tblIdPoint`), the
  identity table of the one-point carrier `{⋆}` (`tblPoint`), and the empty table, at any atom of
  the cut, beside the counts of ordinary execution (the review of #512, item 4: "(ordinary,
  selected): both nonempty (|Q|,|Q|), first empty (n,0), second empty (m,0), both empty (1,0)"):
  - *both nonempty*, `1 → 1 → 1`: the selected composites are the composites; one exists under
    `HMGU`; every one presents `id_1`'s table, and only tables equal to it, and has exactly one
    star: the counts `(1, 1)`;
  - *first empty*, `∅ → 1 → 1`: the empty table is the table arrow `∅ → 1`; the one selected
    composite is the empty constellation, with no `HMGU`; an ordinary composite exists under
    `HMGU`, and every one has exactly one star: `(1, 0)`;
  - *second empty*: `id_1`'s table then the empty table are table arrows through no middle
    carrier; the one selected composite is the empty constellation; an ordinary composite exists
    under `HMGU`, and every one has exactly one star: `(1, 0)`;
  - *both empty*, `∅ → ∅ → Z`: the one selected composite is the empty constellation; an ordinary
    composite exists under `HMGU`, and every one has exactly one star, the bare wire's: `(1, 0)`;
  - and the empty constellation presents the empty table only: the table arrow out of the empty
    carrier, and no table arrow out of the one-point carrier.
- *Two nonempty tables with no compatible pair are table arrows through no middle carrier*
  (`Fixtures.tableIncompatiblePair_holds`): `[(⋆, inl ⋆)]` (`tblToInl`) and `[(inr ⋆, ⋆)]`
  (`tblFromInr`), the same-sort pair `1 → 2 → 1` of the review of #517, item 5. Each is a table
  arrow, from `{⋆}` to the carrier of `2` and from the carrier `{inr ⋆}` to `{⋆}`. They have no
  compatible pair, and composable table arrows with a nonempty source have one. What rules them
  out is the second table's totality on the middle carrier: its inputs are all of the middle
  carrier's elements, so `{inr ⋆}`, and the first table's output `inl ⋆` is in the middle carrier.
  Their selected composites, and their ordinary ones, are the empty constellation, with no `HMGU`,
  which presents no table arrow out of `{⋆}`.
- *No composite through the empty carrier, unless the source is empty*
  (`Fixtures.tableThroughEmpty_holds`): a table arrow into the empty carrier has an empty source,
  and is the empty table; so no table arrow goes from the one-point carrier to the empty one, and
  nothing composes through it; from the empty source the composite through the empty carrier is
  the empty constellation, which exists with no `HMGU` and presents the empty table only.
- *A multirow, nonidentity composite with repeated outputs* (`Fixtures.tableManyToOne_holds`): on
  the carrier of `2`, the constant `inl ⋆` (`tblConstInl`), two rows with one output, then the swap
  (`tblSwap`). Their compatible pairs are `(0, 0)` and `(1, 0)`, two rows of the first through one
  row of the second, whose other row is in no pair. A selected composite exists with no `HMGU`;
  the selected composites are the composites; every one presents the constant `inr ⋆`
  (`tblConstInr`) and only tables equal to it, and has exactly two stars, one for each pair. In the
  other order every selected composite presents the constant `inl ⋆`: the two orders differ.
- *Sparse indices, reversed rays and rows out of order on both inputs, with a second raw cut*
  (`Fixtures.tableRawRegression_holds`): `tblRawSwap` and `tblRawConst` present the swap and the
  constant `inl ⋆` with their stars at the indices `3`, `7` and `2`, `5`, rays reversed, and the
  rows in the other order; neither is a row table. A selected composite of the two exists, and one
  of it, itself, then `tblRawSwap`, with no `HMGU`. Every first composite is a selected composite
  of the two row tables and presents the constant `inl ⋆`; every second one, a cut of the raw first
  composite, presents the constant `inr ⋆`; and the other bracketing presents the same table.

**Source contract.**
- The review of #512 (review 6149883564), item 4: "Counts (ordinary, selected): both nonempty
  (|Q|,|Q|), first empty (n,0), second empty (m,0), both empty (1,0). The last ordinary class is
  the bare wire"; and item 2: "nonempty incompatible factors can also yield an empty execution …
  for closed tables the exact criterion is absence of compatible pairs".
- The review of #517 (review 6154361203), item 5: "Add a same-sort example [(⋆,inl ⋆)] then
  [(inr ⋆,⋆)] at 1→2→1; both are nonempty well-typed per-star arrows but no common middle value".
- The review of #522 (review 6157090838), item 3: "do not confuse an empty constellation at
  inhabited sorts with a function out of an empty carrier".
- The review of #528 (review 6164388961), item 7: "Add a regression with sparse occurrence indices,
  reversed rays and nontrivial row order on both inputs and a second raw cut, plus a multirow
  composable nonidentity example with repeated OUTPUTS to test many-to-one".
- The H3c record, #58 comment 7327471280: H3c.1, l. 13 (the four cases of the class count); H3c.2,
  l. 21 ("For source 0, every selected output is empty; in particular id_1 ∘ !_{0,1} is empty.
  Through an empty intermediate sort a total first factor must itself be empty; the bare wire is
  rejected even though ordinary untyped execution includes it").

**What is not claimed.** What `CaseTyped.TableCategory` does not claim: no extension of `EquivC`
or of D1-b to empty sorts, no initial object among sequent members, no internal empty type,
nothing about the typed boundary obligations, and no justification of the supplied selection. The
ordinary composites of the incomplete cuts are read only for their number of stars; their output
stars are H3b's (`CaseTyped.EmptyTypeCalibration`). The carrier `{inr ⋆}` is a part of the values
of `2`, not a sort; nothing is claimed of a sort with those values. The two regressions of the
review of #528 are at the carrier of `2` and at two raw presentations: nothing general is claimed
from them, and the star counts they state, two stars for two compatible pairs, are theirs. No
Gate 0 definition, no target and no existing statement is changed.

**Choices made here.**
- *The smallest tables* are `id_1`'s `[(⋆, ⋆)]`, as the identity table of the carrier of `1`, and
  the empty table; `CaseTyped.CutDischargeCalibration` has the same four cuts, for its `calIdOne`,
  which is this table. No calibration module is imported: the counts are re-derived here from
  `CaseTyped.CutDischarge`'s class counts.
- *"Exactly one star"* is: some index carries a star, and any two that do are equal. For ordinary
  executions it is read off the class counts: every correct saturated diagram has the same stars,
  so any two representatives are isomorphic (`cutUnion_isoRel_of_vertexStars`).
- *"Through no middle carrier"* is: no carriers `X`, `Y` and `Z` make the first a table arrow
  `X → Y` and the second a table arrow `Y → Z`.
- *The incompatible pair* is the review of #517's same-sort pair, read as tables: its middle values
  `inl ⋆` and `inr ⋆` are both values of `2`, and the carrier `{inr ⋆}` shows a carrier that is
  not a sort.
- *"Repeated outputs"* is the constant `inl ⋆` on `2`, composed with the swap, so that neither
  factor is an identity and the two orders of composition give different tables.
- *The raw inputs* are built by `tblSparse`, two stars at two given indices, with
  `tblReversedStar` for a row's star with its rays reversed; `presentsTable_tblSparse` presents the
  two rows in the order opposite to the indices'. Both inputs of the first cut are raw, and the
  second cut's first input is the raw first composite; its second is a raw input again.

**Choice.** `Classical.choice` is used by the five fixtures' statements and proofs, through
`SelectedCompositeExecution` and `CompositeExecution` (the cut union's relocations and
`freezeRay`). Choice-free: the data (`tblPoint`, `tblIdPoint`, `tblTwo`, `tblInr`, `tblToInl`,
`tblFromInr`, `tblConstInl`, `tblSwap`, `tblConstInr`, `tblSparse`, `tblReversedStar`,
`tblRawSwap`, `tblRawConst`) and the lemmas on them (`isTableArrow_tblToInl`,
`isTableArrow_tblFromInr`, `not_tableCompatible_tblToInl_tblFromInr`,
`exists_tableCompatible_of_isTableArrow`, `tblInl_ne_tblInr`, `isTableArrow_tblConstInl`,
`isTableArrow_tblSwap`, `isTableArrow_tblConstInr`, `isCompositeTable_tblConstInl_tblSwap`,
`isCompositeTable_tblSwap_tblConstInl`, `tableCompatible_tblConstInl_tblSwap_iff`,
`occurs_tblSparse`, `presentsTable_tblSparse`, `variant_tblReversedStar`,
`presentsTable_tblRawSwap`, `presentsTable_tblRawConst`): 29 of this module's 39 public
declarations.

**Ledger** (plan §4). Scope: base. Calibration: the data (G1.comp), and the five fixtures with
their proofs (G1.comp, given S0.*, S1.wire and L.hMGU for the smallest cases, whose existence
clauses take `HMGU`; given S0.* and S1.wire for the other four, the review of #528's two among
them, which take none), with the H3c record. Support: the lemmas on the data (S0.sequent; the
compatible pairs and the presentations S0.exec). The selection is #512's `IsSelectedExecution`
(supplied, S0.exec). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.TableRawComposites`, for the raw continuation (`tableRawClosure_holds`,
`tableRawTransport_holds`, `tableRawAssoc_holds`, `tableRawCompositeExists_holds`), which the raw
regression reads; `CaseTyped.TableCategoryProofs`, for the table category's theorems
(`tableClosure_holds`, `tableCompositeExists_holds`, `tableCompositeExistsUnconditional_holds`,
`variant_groundStar_of_rays`, `tableUnits_holds`, `tableInitial_holds`,
`isTableArrow_idTable`, `isTableArrow_nil`, `presentsTable_empty_iff`, `valuesCarrier`,
`IsTableArrow.closedRows`, `IsTableArrow.eq_nil_iff`, `IsTableArrow.source_eq_nil`,
`IsTableArrow.total`); through it `CaseTyped.TableCategory` (the grammar), `CaseTyped.CutDischarge`
(the class counts `cutTableClassesFirstEmpty_holds`, `cutTableClassesSecondEmpty_holds`,
`cutTableClassesBothEmpty_holds`, `cutTableDischargedClasses_holds`,
`cutUnion_isoRel_of_vertexStars`, `cutUnion_slots_apart`, `LinkDiagram.IsoRel.vertexStars_iff`,
`tableExecutionExists_holds`, `selectedEmptyAbsorbs_holds`, `selectedConservativeNonempty_holds`,
`isSelectedExecution_iff_eq_empty`, `TableCompatible`), `CaseTyped.Composition`
(`compositeRelocations_root`), `CaseTyped.Sorts` (`unitTerm`, `inlTerm`, `inrTerm`,
`ctorTerm_ne_of_ne`) and `CaseTyped.Grounding` (`ground_of_isValue`). It is a calibration module:
no module imports it, and it imports no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The data -/

/-- **The one-point carrier `{⋆}`** (calibration; ledger G1.comp): the carrier of the generated
type `1`. -/
def tblPoint : TableCarrier := valuesCarrier .one

/-- **`id_1`'s table, `[(⋆, ⋆)]`** (calibration; ledger G1.comp): the identity table of the
one-point carrier, the smallest nonempty table. -/
def tblIdPoint : List (Term signature × Term signature) := idTable tblPoint

/-- **The carrier `{inl ⋆, inr ⋆}`** (calibration; ledger G1.comp): the carrier of the generated
type `2 = 1 + 1`. -/
def tblTwo : TableCarrier := valuesCarrier (.sum .one .one)

/-- **The carrier `{inr ⋆}`** (calibration; ledger G1.comp): one of the two values of `2`. A
carrier, and the values of no generated type's whole: a carrier is not a sort. -/
def tblInr : TableCarrier :=
  ⟨[inrTerm unitTerm], fun v hv => by
    have h : IsValue genSignature (.sum .one .one) (inrTerm unitTerm) := .inr .unit
    rw [List.mem_singleton.mp hv]
    exact ⟨InTWith.plainTerm h, ground_of_isValue h⟩,
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

/-- **The table `[(⋆, inl ⋆)]`** (calibration; ledger G1.comp; the review of #517, item 5): the
constant `inl ⋆` on the one-point carrier. -/
def tblToInl : List (Term signature × Term signature) := [(unitTerm, inlTerm unitTerm)]

/-- **The table `[(inr ⋆, ⋆)]`** (calibration; ledger G1.comp; the review of #517, item 5): its one
input is `inr ⋆`. -/
def tblFromInr : List (Term signature × Term signature) := [(inrTerm unitTerm, unitTerm)]

/-- **`[(⋆, inl ⋆)]` is a table arrow from `{⋆}` to the carrier of `2`** (support; ledger
S0.sequent). No choice. -/
theorem isTableArrow_tblToInl : IsTableArrow tblPoint tblTwo tblToInl :=
  ⟨List.Perm.refl _, fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact List.mem_cons_self⟩

/-- **`[(inr ⋆, ⋆)]` is a table arrow from `{inr ⋆}` to `{⋆}`** (support; ledger S0.sequent). No
choice. -/
theorem isTableArrow_tblFromInr : IsTableArrow tblInr tblPoint tblFromInr :=
  ⟨List.Perm.refl _, fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact List.mem_cons_self⟩

/-- **`[(⋆, inl ⋆)]` and `[(inr ⋆, ⋆)]` have no compatible pair** (support; ledger S0.exec): the
first's output `inl ⋆` is not the second's input `inr ⋆`, their constructors being distinct
(`ctorTerm_ne_of_ne`). No choice. -/
theorem not_tableCompatible_tblToInl_tblFromInr (k j : Nat) :
    ¬ TableCompatible tblToInl tblFromInr k j := by
  rintro ⟨r, r', hk, hj, hrr⟩
  have hr : r = (unitTerm, inlTerm unitTerm) := List.mem_singleton.mp (List.mem_of_getElem? hk)
  have hr' : r' = (inrTerm unitTerm, unitTerm) := List.mem_singleton.mp (List.mem_of_getElem? hj)
  rw [hr, hr'] at hrr
  exact ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide) hrr

/-- **Composable table arrows with a nonempty source have a compatible pair** (support; ledger
S0.exec): for table arrows `F : X → Y` and `G : Y → Z` with a row in `F`, the first row's output is
in `Y`, and `G`, total on `Y`, has a row at it. The hypothesis used of `G` is its totality on the
middle carrier. No choice. -/
theorem exists_tableCompatible_of_isTableArrow {X Y Z : TableCarrier}
    {F G : List (Term signature × Term signature)} (hF : IsTableArrow X Y F)
    (hG : IsTableArrow Y Z G) (hne : F ≠ []) : ∃ k j, TableCompatible F G k j := by
  cases F with
  | nil => exact absurd rfl hne
  | cons r t =>
      obtain ⟨z, hz⟩ := hG.total (hF.2 r List.mem_cons_self)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
      exact ⟨0, j, r, (r.2, z), rfl, hj, rfl⟩

/-! ## The data of the review of #528's regressions

Three two-row tables on the carrier of `2`, the constant `inl ⋆`, the swap and the constant
`inr ⋆`, for a composite with repeated outputs; and raw presentations of the first two, with
their stars at sparse indices, their rays reversed and their rows out of order. -/

/-- **The table of the constant `inl ⋆` on `2`** (calibration; ledger G1.comp; the review of #528,
item 7: "a multirow composable nonidentity example with repeated OUTPUTS"): the rows
`(inl ⋆, inl ⋆)` and `(inr ⋆, inl ⋆)`: two rows with one output. -/
def tblConstInl : List (Term signature × Term signature) :=
  [(inlTerm unitTerm, inlTerm unitTerm), (inrTerm unitTerm, inlTerm unitTerm)]

/-- **The table of the swap of `2`** (calibration; ledger G1.comp): the rows `(inl ⋆, inr ⋆)` and
`(inr ⋆, inl ⋆)`. -/
def tblSwap : List (Term signature × Term signature) :=
  [(inlTerm unitTerm, inrTerm unitTerm), (inrTerm unitTerm, inlTerm unitTerm)]

/-- **The table of the constant `inr ⋆` on `2`** (calibration; ledger G1.comp): the rows
`(inl ⋆, inr ⋆)` and `(inr ⋆, inr ⋆)`, the composite of the constant `inl ⋆` then the swap. -/
def tblConstInr : List (Term signature × Term signature) :=
  [(inlTerm unitTerm, inrTerm unitTerm), (inrTerm unitTerm, inrTerm unitTerm)]

/-- **`inl ⋆` is not `inr ⋆`** (support; ledger S0.sequent): their constructors differ
(`ctorTerm_ne_of_ne`). No choice. -/
theorem tblInl_ne_tblInr : inlTerm unitTerm ≠ inrTerm unitTerm :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-- **The constant `inl ⋆` is a table arrow `2 → 2`** (support; ledger S0.sequent). No choice. -/
theorem isTableArrow_tblConstInl : IsTableArrow tblTwo tblTwo tblConstInl :=
  ⟨List.Perm.refl _, fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · rw [List.mem_singleton.mp hr]
      exact List.mem_cons_self⟩

/-- **The swap is a table arrow `2 → 2`** (support; ledger S0.sequent). No choice. -/
theorem isTableArrow_tblSwap : IsTableArrow tblTwo tblTwo tblSwap :=
  ⟨List.Perm.refl _, fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_singleton.mp hr]
      exact List.mem_cons_self⟩

/-- **The constant `inr ⋆` is a table arrow `2 → 2`** (support; ledger S0.sequent). No choice. -/
theorem isTableArrow_tblConstInr : IsTableArrow tblTwo tblTwo tblConstInr :=
  ⟨List.Perm.refl _, fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_singleton.mp hr]
      exact List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- The pairs of a two-row list. -/
private theorem tblPair_mem_iff {a b c d x y : Term signature} :
    (x, y) ∈ [(a, b), (c, d)] ↔ (x = a ∧ y = b) ∨ (x = c ∧ y = d) := by
  rw [List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]

/-- **The constant `inl ⋆` then the swap is the constant `inr ⋆`** (support; ledger S0.sequent):
its table is a table of the composite function, both rows of the first table going through the
one row `(inl ⋆, inr ⋆)` of the second. No choice. -/
theorem isCompositeTable_tblConstInl_tblSwap :
    IsCompositeTable tblConstInl tblSwap tblConstInr := by
  intro x z
  unfold tblConstInl tblSwap tblConstInr
  rw [tblPair_mem_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨inlTerm unitTerm, tblPair_mem_iff.mpr (.inl ⟨rfl, rfl⟩),
        tblPair_mem_iff.mpr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨inlTerm unitTerm, tblPair_mem_iff.mpr (.inr ⟨rfl, rfl⟩),
        tblPair_mem_iff.mpr (.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨y, hxy, hyz⟩
    rcases tblPair_mem_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases tblPair_mem_iff.mp hyz with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd h tblInl_ne_tblInr
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd h tblInl_ne_tblInr

/-- **The swap then the constant `inl ⋆` is the constant `inl ⋆`** (support; ledger S0.sequent).
So the two orders of composition differ. No choice. -/
theorem isCompositeTable_tblSwap_tblConstInl :
    IsCompositeTable tblSwap tblConstInl tblConstInl := by
  intro x z
  unfold tblConstInl tblSwap
  rw [tblPair_mem_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨inrTerm unitTerm, tblPair_mem_iff.mpr (.inl ⟨rfl, rfl⟩),
        tblPair_mem_iff.mpr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨inlTerm unitTerm, tblPair_mem_iff.mpr (.inr ⟨rfl, rfl⟩),
        tblPair_mem_iff.mpr (.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨y, hxy, hyz⟩
    rcases tblPair_mem_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases tblPair_mem_iff.mp hyz with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- **The compatible pairs of the constant `inl ⋆` then the swap** (support; ledger S0.exec):
`(0, 0)` and `(1, 0)`. Both rows of the first table are compatible with the row `0` of the second,
and none with its row `1`: many to one. No choice. -/
theorem tableCompatible_tblConstInl_tblSwap_iff (k j : Nat) :
    TableCompatible tblConstInl tblSwap k j ↔ (k = 0 ∨ k = 1) ∧ j = 0 := by
  constructor
  · rintro ⟨r, r', hk, hj, hrr⟩
    have hk2 : k < 2 := (List.getElem?_eq_some_iff.mp hk).1
    have hj2 : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
    have hr : r.2 = inlTerm unitTerm := by
      rcases List.mem_cons.mp (List.mem_of_getElem? hk) with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h]
    refine ⟨by omega, ?_⟩
    match j, hj with
    | 0, _ => rfl
    | 1, hj =>
        obtain rfl : (inrTerm unitTerm, inlTerm unitTerm) = r' := Option.some.inj hj
        exact absurd (hr.symm.trans hrr) tblInl_ne_tblInr
    | n + 2, _ => omega
  · rintro ⟨hk | hk, rfl⟩
    · subst hk
      exact ⟨_, _, rfl, rfl, rfl⟩
    · subst hk
      exact ⟨_, _, rfl, rfl, rfl⟩

/-- **A constellation with two stars, at any two indices** (calibration; ledger G1.comp; the
review of #528, item 7: "sparse occurrence indices"): the star `s₁` at `k₁`, the star `s₂` at `k₂`,
and no other. -/
def tblSparse (k₁ k₂ : Nat) (s₁ s₂ : RawStar signature) : RawConstellation signature :=
  fun k => if k = k₁ then some s₁ else if k = k₂ then some s₂ else none

/-- **Its stars are at its two indices** (support; ledger S0.exec). No choice. -/
theorem occurs_tblSparse {k₁ k₂ k : Nat} {s₁ s₂ : RawStar signature} :
    Occurs (tblSparse k₁ k₂ s₁ s₂) k ↔ k = k₁ ∨ k = k₂ := by
  unfold Occurs tblSparse
  by_cases h₁ : k = k₁
  · rw [ite_eq_left h₁]
    exact ⟨fun _ => .inl h₁, fun _ => rfl⟩
  · rw [ite_eq_right h₁]
    by_cases h₂ : k = k₂
    · rw [ite_eq_left h₂]
      exact ⟨fun _ => .inr h₂, fun _ => rfl⟩
    · rw [ite_eq_right h₂]
      exact ⟨fun h => (by cases h), fun h => h.elim (fun h => absurd h h₁) fun h => absurd h h₂⟩

/-- **It presents the table of its two rows, in the other order** (support; ledger S0.exec; the
review of #528, item 7: "nontrivial row order"): if the star at `k₁` is a variant of the star of
the row `r₁` and the star at `k₂` one of `r₂`'s, the constellation presents the table `[r₂, r₁]`,
its first index going to the second row. No choice. -/
theorem presentsTable_tblSparse {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) {s₁ s₂ : RawStar signature}
    {r₁ r₂ : Term signature × Term signature} (h₁ : s₁.Variant (groundStar r₁.1 r₁.2))
    (h₂ : s₂.Variant (groundStar r₂.1 r₂.2)) :
    PresentsTable (tblSparse k₁ k₂ s₁ s₂) [r₂, r₁] := by
  have e₁ : tblSparse k₁ k₂ s₁ s₂ k₁ = some s₁ := ite_eq_left rfl
  have e₂ : tblSparse k₁ k₂ s₁ s₂ k₂ = some s₂ := by
    show (if k₂ = k₁ then some s₁ else if k₂ = k₂ then some s₂ else none) = some s₂
    rw [ite_eq_right (fun h => hne h.symm), ite_eq_left rfl]
  have o₁ : Occurs (tblSparse k₁ k₂ s₁ s₂) k₁ := occurs_tblSparse.mpr (.inl rfl)
  have o₂ : Occurs (tblSparse k₁ k₂ s₁ s₂) k₂ := occurs_tblSparse.mpr (.inr rfl)
  refine ⟨⟨fun o => if o.val = k₁ then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩,
    fun i => if i.val = 1 then ⟨k₁, o₁⟩ else ⟨k₂, o₂⟩, fun o => ?_, fun i => ?_⟩, fun o => ?_⟩
  · by_cases h : o.val = k₁
    · rw [ite_eq_left h,
        ite_eq_left (show ((⟨1, Nat.one_lt_two⟩ : Fin [r₂, r₁].length).val = 1) from rfl)]
      exact Subtype.ext h.symm
    · rw [ite_eq_right h, ite_eq_right
        (show ¬ ((⟨0, Nat.zero_lt_two⟩ : Fin [r₂, r₁].length).val = 1) from Nat.zero_ne_one)]
      exact Subtype.ext ((occurs_tblSparse.mp o.property).resolve_left h).symm
  · have hi : i.val < 2 := i.isLt
    by_cases h : i.val = 1
    · rw [ite_eq_left h, ite_eq_left
        (show (⟨k₁, o₁⟩ : (tblSparse k₁ k₂ s₁ s₂).Occurrence).val = k₁ from rfl)]
      exact Fin.ext h.symm
    · rw [ite_eq_right h, ite_eq_right
        (show ¬ (⟨k₂, o₂⟩ : (tblSparse k₁ k₂ s₁ s₂).Occurrence).val = k₁ from
          fun h' => hne h'.symm)]
      exact Fin.ext (show (0 : Nat) = i.val by omega)
  · by_cases h : o.val = k₁
    · have hs : (tblSparse k₁ k₂ s₁ s₂).starAt o = s₁ := starAt_of_eq_some (by rw [h]; exact e₁)
      show ((tblSparse k₁ k₂ s₁ s₂).starAt o).Variant
        (groundStar
          ([r₂, r₁].get (if o.val = k₁ then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩)).1
          ([r₂, r₁].get (if o.val = k₁ then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩)).2)
      rw [hs, ite_eq_left h]
      exact h₁
    · have hk : o.val = k₂ := (occurs_tblSparse.mp o.property).resolve_left h
      have hs : (tblSparse k₁ k₂ s₁ s₂).starAt o = s₂ := starAt_of_eq_some (by rw [hk]; exact e₂)
      show ((tblSparse k₁ k₂ s₁ s₂).starAt o).Variant
        (groundStar
          ([r₂, r₁].get (if o.val = k₁ then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩)).1
          ([r₂, r₁].get (if o.val = k₁ then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩)).2)
      rw [hs, ite_eq_right h]
      exact h₂

/-- **A row's star with its rays reversed, `[−o(d), +i(c)]`** (calibration; ledger G1.comp; the
review of #528, item 7: "reversed rays"). -/
def tblReversedStar (c d : Term signature) : RawStar signature :=
  binaryStar (LocalisedStellar.siteRay false (rootSite 1) d)
    (LocalisedStellar.siteRay true (rootSite 0) c)

/-- **The reversed star is a variant of the row's star** (support; ledger S0.exec):
`variant_groundStar_of_rays`. No choice. -/
theorem variant_tblReversedStar (c d : Term signature) :
    (tblReversedStar c d).Variant (groundStar c d) :=
  variant_groundStar_of_rays rfl ⟨⟨1, Nat.one_lt_two⟩, rfl⟩ ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩

/-- **A raw presentation of the swap** (calibration; ledger G1.comp; the review of #528, item 7):
stars at the indices `3` and `7` only; at `3` the row `(inr ⋆, inl ⋆)`, the table's second, with
its rays reversed; at `7` the row `(inl ⋆, inr ⋆)`, the table's first. Not the row table. -/
def tblRawSwap : RawConstellation signature :=
  tblSparse 3 7 (tblReversedStar (inrTerm unitTerm) (inlTerm unitTerm))
    (groundStar (inlTerm unitTerm) (inrTerm unitTerm))

/-- **A raw presentation of the constant `inl ⋆`** (calibration; ledger G1.comp; the review of
#528, item 7): stars at the indices `2` and `5` only, each with its rays reversed; at `2` the row
`(inr ⋆, inl ⋆)`, the table's second; at `5` the row `(inl ⋆, inl ⋆)`, its first. Not the row
table. -/
def tblRawConst : RawConstellation signature :=
  tblSparse 2 5 (tblReversedStar (inrTerm unitTerm) (inlTerm unitTerm))
    (tblReversedStar (inlTerm unitTerm) (inlTerm unitTerm))

/-- **It presents the swap's table** (support; ledger S0.exec). No choice. -/
theorem presentsTable_tblRawSwap : PresentsTable tblRawSwap tblSwap :=
  presentsTable_tblSparse (by decide) (r₁ := (inrTerm unitTerm, inlTerm unitTerm))
    (r₂ := (inlTerm unitTerm, inrTerm unitTerm)) (variant_tblReversedStar _ _)
    (RawStar.Variant.refl _)

/-- **It presents the constant's table** (support; ledger S0.exec). No choice. -/
theorem presentsTable_tblRawConst : PresentsTable tblRawConst tblConstInl :=
  presentsTable_tblSparse (by decide) (r₁ := (inrTerm unitTerm, inlTerm unitTerm))
    (r₂ := (inlTerm unitTerm, inlTerm unitTerm)) (variant_tblReversedStar _ _)
    (variant_tblReversedStar _ _)

/-! ## The fixtures, stated -/

namespace Fixtures

/-- **The statement: the four smallest cases of two tables, read in the table category, beside the
counts of ordinary execution** (calibration statement; ledger G1.comp, given S0.*, S1.wire and
L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec); stated before its proof,
`Fixtures.tableSmallestComposites_holds`; the review of #512, item 4: "Counts (ordinary, selected):
both nonempty (|Q|,|Q|), first empty (n,0), second empty (m,0), both empty (1,0)"): with `id_1`'s
table `[(⋆, ⋆)]` (`tblIdPoint`) and the empty table, at any atom of the cut,
1. *both nonempty*: `id_1`'s table is a table arrow `1 → 1`; with principal unifiers a selected
   composite of it with itself exists; the selected composites are the composites; and every one
   presents `id_1`'s table, presents only tables equal to it in the explicit equality, and has
   exactly one star. Counts `(1, 1)`.
2. *first empty*: the empty table is a table arrow `∅ → 1`; `E` is a selected composite of it then
   `id_1`'s table iff `E` is the empty constellation, with no `HMGU`; with principal unifiers an
   ordinary composite exists; and every ordinary composite has exactly one star. Counts `(1, 0)`.
3. *second empty*: `id_1`'s table then the empty table are table arrows through no middle carrier;
   `E` is a selected composite iff `E` is the empty constellation; with principal unifiers an
   ordinary composite exists; and every ordinary composite has exactly one star. Counts `(1, 0)`.
4. *both empty*: the empty table is a table arrow `∅ → ∅` and `∅ → Z`; `E` is a selected composite
   iff `E` is the empty constellation; with principal unifiers an ordinary composite exists; and
   every ordinary composite has exactly one star, the bare wire's. Counts `(1, 0)`.
5. The empty constellation, the selected composite of cases 2–4, presents the empty table and no
   other list: the table arrow out of the empty carrier, to every carrier, and no table arrow out
   of the one-point carrier. -/
def tableSmallestComposites : Prop :=
  ∀ b : Nat,
    (IsTableArrow tblPoint tblPoint tblIdPoint ∧
      (HMGU → ∃ E, SelectedCompositeExecution b (rowTable tblIdPoint) (rowTable tblIdPoint) E) ∧
      (∀ E, SelectedCompositeExecution b (rowTable tblIdPoint) (rowTable tblIdPoint) E ↔
        CompositeExecution b (rowTable tblIdPoint) (rowTable tblIdPoint) E) ∧
      ∀ E, SelectedCompositeExecution b (rowTable tblIdPoint) (rowTable tblIdPoint) E →
        PresentsTable E tblIdPoint ∧ (∀ H, PresentsTable E H → TableEq H tblIdPoint) ∧
        (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k') ∧
    (IsTableArrow emptyCarrier tblPoint [] ∧
      (∀ E, SelectedCompositeExecution b (rowTable []) (rowTable tblIdPoint) E ↔
        E = emptyConstellation signature) ∧
      (HMGU → ∃ E, CompositeExecution b (rowTable []) (rowTable tblIdPoint) E) ∧
      ∀ E, CompositeExecution b (rowTable []) (rowTable tblIdPoint) E →
        (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k') ∧
    ((¬ ∃ X Y Z : TableCarrier, IsTableArrow X Y tblIdPoint ∧ IsTableArrow Y Z []) ∧
      (∀ E, SelectedCompositeExecution b (rowTable tblIdPoint) (rowTable []) E ↔
        E = emptyConstellation signature) ∧
      (HMGU → ∃ E, CompositeExecution b (rowTable tblIdPoint) (rowTable []) E) ∧
      ∀ E, CompositeExecution b (rowTable tblIdPoint) (rowTable []) E →
        (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k') ∧
    ((∀ Z : TableCarrier, IsTableArrow emptyCarrier emptyCarrier [] ∧
        IsTableArrow emptyCarrier Z []) ∧
      (∀ E, SelectedCompositeExecution b (rowTable []) (rowTable []) E ↔
        E = emptyConstellation signature) ∧
      (HMGU → ∃ E, CompositeExecution b (rowTable []) (rowTable []) E) ∧
      ∀ E, CompositeExecution b (rowTable []) (rowTable []) E →
        (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k') ∧
    (∀ H : List (Term signature × Term signature),
      PresentsTable (emptyConstellation signature) H ↔ H = []) ∧
    ∀ Z : TableCarrier, IsTableArrow emptyCarrier Z [] ∧ ¬ IsTableArrow tblPoint Z []

/-- **The statement: two nonempty tables with no compatible pair are table arrows through no middle
carrier** (calibration statement; ledger G1.comp, given S0.* and S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); stated before its proof,
`Fixtures.tableIncompatiblePair_holds`; the review of #517, item 5: "a same-sort example
[(⋆,inl ⋆)] then [(inr ⋆,⋆)] at 1→2→1; both are nonempty well-typed per-star arrows but no common
middle value"):
- each is a table arrow: `[(⋆, inl ⋆)]` from `{⋆}` to the carrier of `2`, and `[(inr ⋆, ⋆)]` from
  the carrier `{inr ⋆}` to `{⋆}`;
- they have no compatible pair, while composable table arrows with a nonempty source have one;
- so no carriers `X`, `Y` and `Z` make the first a table arrow `X → Y` and the second a table arrow
  `Y → Z`. The hypothesis that rules them out is the second's totality on the middle carrier: a
  middle carrier of the first holds `inl ⋆`, and the elements of a source of the second are `inr ⋆`
  alone;
- at any atom of the cut, `E` is a selected composite of the two iff `E` is the empty
  constellation, and a composite iff `E` is the empty constellation, with no `HMGU`: an empty
  execution does not need an empty table;
- and what the empty constellation presents is a table arrow out of `{⋆}` to no carrier. -/
def tableIncompatiblePair : Prop :=
  IsTableArrow tblPoint tblTwo tblToInl ∧ IsTableArrow tblInr tblPoint tblFromInr ∧
  (∀ k j, ¬ TableCompatible tblToInl tblFromInr k j) ∧
  (∀ (X Y Z : TableCarrier) (F G : List (Term signature × Term signature)),
    IsTableArrow X Y F → IsTableArrow Y Z G → F ≠ [] → ∃ k j, TableCompatible F G k j) ∧
  (¬ ∃ X Y Z : TableCarrier, IsTableArrow X Y tblToInl ∧ IsTableArrow Y Z tblFromInr) ∧
  (∀ X Y : TableCarrier, IsTableArrow X Y tblToInl → inlTerm unitTerm ∈ Y.elems) ∧
  (∀ Y Z : TableCarrier, IsTableArrow Y Z tblFromInr →
    ∀ v, v ∈ Y.elems ↔ v = inrTerm unitTerm) ∧
  (∀ (b : Nat) (E : RawConstellation signature),
    (SelectedCompositeExecution b (rowTable tblToInl) (rowTable tblFromInr) E ↔
      E = emptyConstellation signature) ∧
    (CompositeExecution b (rowTable tblToInl) (rowTable tblFromInr) E ↔
      E = emptyConstellation signature)) ∧
  ∀ (Z : TableCarrier) (H : List (Term signature × Term signature)),
    PresentsTable (emptyConstellation signature) H → ¬ IsTableArrow tblPoint Z H

/-- **The statement: no composite through the empty carrier, unless the source is empty**
(calibration statement; ledger G1.comp, given S0.* and S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); stated before its proof, `Fixtures.tableThroughEmpty_holds`; #58
record 7327471280, H3c.2, l. 21: "Through an empty intermediate sort a total first factor must
itself be empty"):
- a table arrow into the empty carrier has an empty source, and is the empty table;
- so no table arrow goes from the one-point carrier to the empty carrier: nothing composes through
  the empty carrier from it;
- from the empty source, at any atom of the cut and to any carrier `Z`: the empty table is a table
  arrow `∅ → ∅` and `∅ → Z`; a selected composite of the two exists, with no `HMGU`; and every
  selected composite is the empty constellation, which presents the empty table and no other
  list. -/
def tableThroughEmpty : Prop :=
  (∀ (X : TableCarrier) (F : List (Term signature × Term signature)),
    IsTableArrow X emptyCarrier F → X.elems = [] ∧ F = []) ∧
  (¬ ∃ F, IsTableArrow tblPoint emptyCarrier F) ∧
  ∀ (b : Nat) (Z : TableCarrier),
    IsTableArrow emptyCarrier emptyCarrier [] ∧ IsTableArrow emptyCarrier Z [] ∧
    (∃ E, SelectedCompositeExecution b (rowTable []) (rowTable []) E) ∧
    ∀ E, SelectedCompositeExecution b (rowTable []) (rowTable []) E →
      E = emptyConstellation signature ∧
      ∀ H : List (Term signature × Term signature), PresentsTable E H ↔ H = []

/-- **The statement: a multirow, nonidentity composite with repeated outputs** (calibration
statement; ledger G1.comp, given S0.* and S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); stated before its proof, `Fixtures.tableManyToOne_holds`; the
review of #528, item 7: "a multirow composable nonidentity example with repeated OUTPUTS to test
many-to-one"): on the carrier of `2`, the constant `inl ⋆` (`tblConstInl`) then the swap
(`tblSwap`).
1. Each is a table arrow `2 → 2`, and so is the constant `inr ⋆` (`tblConstInr`).
2. The first has two rows with one output, and neither factor is the identity table.
3. Their compatible pairs are `(0, 0)` and `(1, 0)`: two rows of the first through one row of the
   second, whose other row is in no pair.
4. The composite's table is neither factor.
5. At any atom of the cut: a selected composite exists, with no `HMGU`; the selected composites
   are the composites; every one presents the constant `inr ⋆`, presents only tables equal to it
   in the explicit equality, each with two rows, and has exactly two stars, one for each pair,
   though the pairs share a row of the second table.
6. In the other order, the swap then the constant `inl ⋆`: a selected composite exists, and every
   one presents the constant `inl ⋆`, and only tables equal to it. So the two orders differ. -/
def tableManyToOne : Prop :=
  (IsTableArrow tblTwo tblTwo tblConstInl ∧ IsTableArrow tblTwo tblTwo tblSwap ∧
    IsTableArrow tblTwo tblTwo tblConstInr) ∧
  (tblConstInl.length = 2 ∧ (∀ r ∈ tblConstInl, r.2 = inlTerm unitTerm) ∧
    ¬ TableEq tblConstInl (idTable tblTwo) ∧ ¬ TableEq tblSwap (idTable tblTwo)) ∧
  (∀ k j, TableCompatible tblConstInl tblSwap k j ↔ (k = 0 ∨ k = 1) ∧ j = 0) ∧
  (¬ TableEq tblConstInr tblConstInl ∧ ¬ TableEq tblConstInr tblSwap) ∧
  ∀ b : Nat,
    (∃ E, SelectedCompositeExecution b (rowTable tblConstInl) (rowTable tblSwap) E) ∧
    (∀ E, SelectedCompositeExecution b (rowTable tblConstInl) (rowTable tblSwap) E ↔
      CompositeExecution b (rowTable tblConstInl) (rowTable tblSwap) E) ∧
    (∀ E, SelectedCompositeExecution b (rowTable tblConstInl) (rowTable tblSwap) E →
      PresentsTable E tblConstInr ∧
      (∀ H, PresentsTable E H → TableEq H tblConstInr ∧ H.length = 2) ∧
      ∃ k k', k ≠ k' ∧ Occurs E k ∧ Occurs E k' ∧ ∀ m, Occurs E m → m = k ∨ m = k') ∧
    (∃ E, SelectedCompositeExecution b (rowTable tblSwap) (rowTable tblConstInl) E) ∧
    ∀ E, SelectedCompositeExecution b (rowTable tblSwap) (rowTable tblConstInl) E →
      PresentsTable E tblConstInl ∧ ∀ H, PresentsTable E H → TableEq H tblConstInl

/-- **The statement: sparse indices, reversed rays and rows out of order on both inputs, with a
second raw cut** (calibration statement; ledger G1.comp, given S0.* and S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); stated before its proof,
`Fixtures.tableRawRegression_holds`; the review of #528, item 7: "a regression with sparse
occurrence indices, reversed rays and nontrivial row order on both inputs and a second raw cut"):
with `tblRawSwap`, a raw presentation of the swap, and `tblRawConst`, one of the constant `inl ⋆`.
1. *The data*: their stars are at the indices `3`, `7` and `2`, `5` only; the star of the first at
   `3` is a row's star with its rays reversed; neither is the row table of its table; and each
   presents its table.
2. *Existence, apart*: at any atoms `b` and `c`, a selected composite `E₁` of the two exists, and
   one `E₂` of `E₁` itself then `tblRawSwap`, with no `HMGU`.
3. *Every first cut*: a selected composite `E₁` of the two raw inputs is a selected composite of
   the two row tables; it presents the constant `inl ⋆`, and only tables equal to it.
4. *Every second raw cut*: a selected composite `E₂` of `E₁` itself then `tblRawSwap` presents the
   constant `inr ⋆`, and only tables equal to it.
5. *The other bracketing*: every table read off a selected composite of `tblRawSwap` then a
   selected composite of `tblRawConst` then `tblRawSwap` is equal to the constant `inr ⋆` too. -/
def tableRawRegression : Prop :=
  ((∀ k, Occurs tblRawSwap k ↔ k = 3 ∨ k = 7) ∧ (∀ k, Occurs tblRawConst k ↔ k = 2 ∨ k = 5) ∧
    tblRawSwap 3 = some (tblReversedStar (inrTerm unitTerm) (inlTerm unitTerm)) ∧
    tblRawSwap ≠ rowTable tblSwap ∧ tblRawConst ≠ rowTable tblConstInl ∧
    PresentsTable tblRawSwap tblSwap ∧ PresentsTable tblRawConst tblConstInl) ∧
  ∀ b c : Nat,
    (∃ E₁ E₂, SelectedCompositeExecution b tblRawSwap tblRawConst E₁ ∧
      SelectedCompositeExecution c E₁ tblRawSwap E₂) ∧
    (∀ E₁, SelectedCompositeExecution b tblRawSwap tblRawConst E₁ →
      SelectedCompositeExecution b (rowTable tblSwap) (rowTable tblConstInl) E₁ ∧
      PresentsTable E₁ tblConstInl ∧ (∀ H, PresentsTable E₁ H → TableEq H tblConstInl) ∧
      ∀ E₂, SelectedCompositeExecution c E₁ tblRawSwap E₂ →
        PresentsTable E₂ tblConstInr ∧ ∀ H, PresentsTable E₂ H → TableEq H tblConstInr) ∧
    ∀ (E₃ E₄ : RawConstellation signature) (L' : List (Term signature × Term signature)),
      SelectedCompositeExecution c tblRawConst tblRawSwap E₃ →
      SelectedCompositeExecution b tblRawSwap E₃ E₄ → PresentsTable E₄ L' →
        TableEq L' tblConstInr

end Fixtures

/-! ## The fixtures, proved -/

section Counts

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- An execution all of whose correct saturated diagrams have the same stars, in distinct slots,
has exactly one star, when there is such a diagram: any two representatives are isomorphic
(`cutUnion_isoRel_of_vertexStars`). -/
private theorem occurs_unique_of_vertexStars (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PlainArrowShape f) (hg : PlainArrowShape g) {l : List Nat}
    (hl : ∀ x ∈ l, ∀ y ∈ l, oneCutSlot x = oneCutSlot y → x = y)
    (hall : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      δ.VertexStars l)
    (hex : ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated)
    {Lcut : StableSite → Prop} {E : RawConstellation signature}
    (hE : IsExecution DualD Lcut (compositeUnion b ρ₀ ρ₁ f g) E) :
    (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k' := by
  obtain ⟨rep, hcs, hiso, hcov, -⟩ := hE
  refine ⟨?_, fun k k' hk hk' => ?_⟩
  · obtain ⟨δ, hδ⟩ := hex
    obtain ⟨o, -⟩ := hcov δ hδ
    exact ⟨o.val, o.property⟩
  · exact congrArg Subtype.val (hiso ⟨k, hk⟩ ⟨k', hk'⟩
      (cutUnion_isoRel_of_vertexStars hρ hf hg (hcs _).2 (hcs _).2 hl (hall _ (hcs _))
        (hall _ (hcs _))))

/-- A constellation that presents a one-row table has exactly one star. -/
private theorem occurs_unique_of_presentsTable {E : RawConstellation signature}
    {H : List (Term signature × Term signature)} (hE : PresentsTable E H)
    (hH : H.length = 1) : (∃ k, Occurs E k) ∧ ∀ k k', Occurs E k → Occurs E k' → k = k' := by
  obtain ⟨e, -⟩ := hE
  refine ⟨⟨(e.backward ⟨0, by omega⟩).val, (e.backward ⟨0, by omega⟩).property⟩,
    fun k k' hk hk' => ?_⟩
  have h : e.forward ⟨k, hk⟩ = e.forward ⟨k', hk'⟩ := Fin.ext (by
    have h₁ := (e.forward ⟨k, hk⟩).isLt
    have h₂ := (e.forward ⟨k', hk'⟩).isLt
    omega)
  exact congrArg Subtype.val (e.forward_injective h)

end Counts

/-- With no compatible pair, the selected composites of two closed tables are exactly the empty
constellation, with no `HMGU`: no correct saturated diagram discharges the cut
(`cutTableDischargedClasses_holds`). -/
private theorem selectedComposite_iff_empty_of_incompatible {b : Nat}
    {F G : List (Term signature × Term signature)} (hF : ClosedRows F) (hG : ClosedRows G)
    (h : ∀ k j, ¬ TableCompatible F G k j) (E : RawConstellation signature) :
    SelectedCompositeExecution b (rowTable F) (rowTable G) E ↔
      E = emptyConstellation signature := by
  have hrel : ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E ↔
          E = emptyConstellation signature) := fun ρ₀ ρ₁ hρ =>
    isSelectedExecution_iff_eq_empty fun δ hδ hd => by
      obtain ⟨k, j, hc, -⟩ := (cutTableDischargedClasses_holds b ρ₀ ρ₁ F G hρ hF hG δ hδ).mp hd
      exact h k j hc
  exact ⟨fun ⟨ρ₀, ρ₁, hρ, hE⟩ => (hrel ρ₀ ρ₁ hρ).mp hE,
    fun hE => ⟨_, _, compositeRelocations_root, (hrel _ _ compositeRelocations_root).mpr hE⟩⟩

/-- **The four smallest cases of two tables, read in the table category** (calibration; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `Fixtures.tableSmallestComposites`). Case 1
is the table category's theorems at `id_1`: units (`tableUnits_holds`), existence
(`tableCompositeExists_holds`), #512's nonempty conservativity, and one star for the one row of the
presented table. Cases 2–4 read the selected composites by #512's absorption
(`selectedEmptyAbsorbs_holds`) and the ordinary ones by the class counts: one class each, the
wire–`g` path, the `f`–wire path and the bare wire (`cutTableClassesFirstEmpty_holds`,
`cutTableClassesSecondEmpty_holds`, `cutTableClassesBothEmpty_holds`), so one star, with existence
by `tableExecutionExists_holds`. In case 3 a middle carrier would hold `⋆` and be empty
(`IsTableArrow.eq_nil_iff`). The empty constellation presents the empty table only
(`presentsTable_empty_iff`). -/
theorem Fixtures.tableSmallestComposites_holds : Fixtures.tableSmallestComposites := by
  intro b
  have hid : IsTableArrow tblPoint tblPoint tblIdPoint := isTableArrow_idTable tblPoint
  have hcl : ClosedRows tblIdPoint := hid.closedRows
  have hnilc : ClosedRows ([] : List (Term signature × Term signature)) :=
    fun _ h => absurd h List.not_mem_nil
  have hf := hcl.plainArrowShape
  have hn := hnilc.plainArrowShape
  have hidne : tblIdPoint ≠ [] := fun h => List.cons_ne_nil _ _ h
  have hocc : ∃ k, Occurs (rowTable tblIdPoint) k := ⟨0, occurs_rowTable.mpr Nat.one_pos⟩
  have hnocc : ∀ k, ¬ Occurs (rowTable ([] : List (Term signature × Term signature))) k :=
    fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk)
  -- an ordinary composite exists, at R00's root relocations
  have hord : ∀ F G : List (Term signature × Term signature), ClosedRows F → ClosedRows G →
      HMGU → ∃ E, CompositeExecution b (rowTable F) (rowTable G) E := fun F G hF hG hMGU => by
    obtain ⟨E, hE⟩ := tableExecutionExists_holds b _ _ F G compositeRelocations_root hF hG hMGU
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  refine ⟨⟨hid, (tableCompositeExists_holds b _ _ _ _ _ hid hid).1,
      (selectedConservativeNonempty_holds b _ _ hf hf hocc hocc).2, fun E hE => ?_⟩,
    ⟨isTableArrow_nil tblPoint, (selectedEmptyAbsorbs_holds b _ _ hn hf (.inl hnocc)).2,
      hord _ _ hnilc hcl, fun E hE => ?_⟩,
    ⟨?_, (selectedEmptyAbsorbs_holds b _ _ hf hn (.inr hnocc)).2, hord _ _ hcl hnilc,
      fun E hE => ?_⟩,
    ⟨fun Z => ⟨isTableArrow_nil emptyCarrier, isTableArrow_nil Z⟩,
      (selectedEmptyAbsorbs_holds b _ _ hn hn (.inl hnocc)).2, hord _ _ hnilc hnilc,
      fun E hE => ?_⟩,
    fun H => presentsTable_empty_iff,
    fun Z => ⟨isTableArrow_nil Z, fun h => List.cons_ne_nil _ _ (h.eq_nil_iff.mp rfl)⟩⟩
  · -- both nonempty: units, and one star for the one row
    obtain ⟨hpres, hall⟩ := ((tableUnits_holds tblPoint).2 b tblPoint tblIdPoint hid).1 E hE
    exact ⟨hpres, hall, occurs_unique_of_presentsTable hpres rfl⟩
  · -- first empty: the one class is the wire–`g` path
    obtain ⟨ρ₀, ρ₁, hρ, hE⟩ := hE
    obtain ⟨D, hD, -, hcov⟩ := cutTableClassesFirstEmpty_holds b ρ₀ ρ₁ [] tblIdPoint hρ hnilc hcl
      rfl hidne
    refine occurs_unique_of_vertexStars (l := [2, 2 * 0 + 1]) hρ hn hf
      (fun x hx y hy => cutUnion_slots_apart 0 0 x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) (fun δ hδ => ?_) ⟨D ⟨0, Nat.one_pos⟩, (hD _).1⟩ hE
    obtain ⟨⟨j, hj⟩, hiso⟩ := hcov δ hδ
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact (hiso.vertexStars_iff _).mpr (hD _).2
  · -- second empty: no middle carrier
    rintro ⟨X, Y, Z, h₁, h₂⟩
    exact hidne (h₁.eq_nil_iff.mpr (h₁.source_eq_nil (h₂.eq_nil_iff.mp rfl)))
  · -- second empty: the one class is the `f`–wire path
    obtain ⟨ρ₀, ρ₁, hρ, hE⟩ := hE
    obtain ⟨D, hD, -, hcov⟩ := cutTableClassesSecondEmpty_holds b ρ₀ ρ₁ tblIdPoint [] hρ hcl hnilc
      rfl hidne
    refine occurs_unique_of_vertexStars (l := [4 * 0, 2]) hρ hf hn
      (fun x hx y hy => cutUnion_slots_apart 0 0 x ?_ y ?_) (fun δ hδ => ?_)
      ⟨D ⟨0, Nat.one_pos⟩, (hD _).1⟩ hE
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mp hx' ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mp hy' ▸ List.mem_cons_self)
    · obtain ⟨⟨k, hk⟩, hiso⟩ := hcov δ hδ
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      exact (hiso.vertexStars_iff _).mpr (hD _).2
  · -- both empty: the one class is the bare wire
    obtain ⟨ρ₀, ρ₁, hρ, hE⟩ := hE
    obtain ⟨δ₀, hδ₀, hcov⟩ := cutTableClassesBothEmpty_holds b ρ₀ ρ₁ [] [] hρ hnilc hnilc rfl rfl
    exact occurs_unique_of_vertexStars (l := [2]) hρ hn hn
      (fun x hx y hy _ => (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm)
      (fun δ hδ => ((hcov δ hδ).vertexStars_iff _).mpr hδ₀.2) ⟨δ₀, hδ₀.1⟩ hE

/-- **Two nonempty tables with no compatible pair are table arrows through no middle carrier**
(calibration; ledger G1.comp, given S0.* and S1.wire; the statement
`Fixtures.tableIncompatiblePair`): each is a table arrow (`isTableArrow_tblToInl`,
`isTableArrow_tblFromInr`); they have no compatible pair
(`not_tableCompatible_tblToInl_tblFromInr`), and composable table arrows with a nonempty source
have one (`exists_tableCompatible_of_isTableArrow`, by the second's totality on the middle
carrier); with no compatible pair no correct saturated diagram discharges the cut, so the selected
composites are the empty constellation, and, both tables having a row, so are the composites
(#512's `selectedConservativeNonempty_holds`); and the empty constellation presents the empty table
only, no table arrow out of `{⋆}`. -/
theorem Fixtures.tableIncompatiblePair_holds : Fixtures.tableIncompatiblePair := by
  have h₁ := isTableArrow_tblToInl
  have h₂ := isTableArrow_tblFromInr
  have hsel := fun (b : Nat) (E : RawConstellation signature) =>
    selectedComposite_iff_empty_of_incompatible (b := b) h₁.closedRows h₂.closedRows
      not_tableCompatible_tblToInl_tblFromInr E
  refine ⟨h₁, h₂, not_tableCompatible_tblToInl_tblFromInr,
    fun _ _ _ _ _ hF hG hne => exists_tableCompatible_of_isTableArrow hF hG hne, ?_,
    fun X Y hF => hF.2 _ List.mem_cons_self, fun Y Z hG v => ?_, fun b E => ⟨hsel b E, ?_⟩,
    fun Z H hH hZ => ?_⟩
  · rintro ⟨X, Y, Z, hF, hG⟩
    obtain ⟨k, j, hc⟩ := exists_tableCompatible_of_isTableArrow hF hG (List.cons_ne_nil _ _)
    exact not_tableCompatible_tblToInl_tblFromInr k j hc
  · rw [← hG.1.mem_iff]
    exact List.mem_singleton
  · rw [← hsel b E]
    exact ((selectedConservativeNonempty_holds b _ _ h₁.closedRows.plainArrowShape
      h₂.closedRows.plainArrowShape ⟨0, occurs_rowTable.mpr Nat.one_pos⟩
      ⟨0, occurs_rowTable.mpr Nat.one_pos⟩).2 E).symm
  · rw [presentsTable_empty_iff.mp hH] at hZ
    exact List.cons_ne_nil _ _ (hZ.eq_nil_iff.mp rfl)

/-- **No composite through the empty carrier, unless the source is empty** (calibration; ledger
G1.comp, given S0.* and S1.wire; the statement `Fixtures.tableThroughEmpty`): a table arrow into
the empty carrier has an empty source (`IsTableArrow.source_eq_nil`), so it is the empty table
(`IsTableArrow.eq_nil_iff`), and the one-point carrier has none; from the empty source the two
empty tables are table arrows (`isTableArrow_nil`), their selected composite exists with no
`HMGU` (`tableCompositeExists_holds`) and is the empty constellation (`tableClosure_holds`), which
presents the empty table only (`presentsTable_empty_iff`). -/
theorem Fixtures.tableThroughEmpty_holds : Fixtures.tableThroughEmpty := by
  refine ⟨fun X F hF => ⟨hF.source_eq_nil rfl, hF.eq_nil_iff.mpr (hF.source_eq_nil rfl)⟩,
    fun ⟨F, hF⟩ => List.cons_ne_nil _ _ (hF.source_eq_nil rfl), fun b Z => ?_⟩
  have h₁ := isTableArrow_nil emptyCarrier
  have h₂ := isTableArrow_nil Z
  refine ⟨h₁, h₂, (tableCompositeExists_holds b _ _ _ _ _ h₁ h₂).2.1 (.inl rfl), fun E hE => ?_⟩
  obtain rfl := ((tableClosure_holds b _ _ _ _ _ h₁ h₂).2 E hE).2 rfl
  exact ⟨rfl, fun H => presentsTable_empty_iff⟩

/-- A constellation that presents a two-row table has exactly two stars. -/
private theorem occurs_two_of_presentsTable {E : RawConstellation signature}
    {H : List (Term signature × Term signature)} (hE : PresentsTable E H) (hH : H.length = 2) :
    ∃ k k', k ≠ k' ∧ Occurs E k ∧ Occurs E k' ∧ ∀ m, Occurs E m → m = k ∨ m = k' := by
  obtain ⟨e, -⟩ := hE
  refine ⟨(e.backward ⟨0, by omega⟩).val, (e.backward ⟨1, by omega⟩).val, fun h => ?_,
    (e.backward ⟨0, by omega⟩).property, (e.backward ⟨1, by omega⟩).property, fun m hm => ?_⟩
  · have h' := congrArg Fin.val (e.backward_injective (Subtype.ext h))
    exact Nat.zero_ne_one h'
  · have hlt := (e.forward ⟨m, hm⟩).isLt
    by_cases h0 : (e.forward ⟨m, hm⟩).val = 0
    · left
      have : e.forward ⟨m, hm⟩ = ⟨0, by omega⟩ := Fin.ext h0
      rw [← this, e.leftInv]
    · right
      have : e.forward ⟨m, hm⟩ = ⟨1, by omega⟩ := Fin.ext (by
        show (e.forward ⟨m, hm⟩).val = 1
        omega)
      rw [← this, e.leftInv]

/-- **A multirow, nonidentity composite with repeated outputs** (calibration; ledger G1.comp,
given S0.* and S1.wire; the statement `Fixtures.tableManyToOne`): the tables are table arrows by
inspection; the compatible pairs by `tableCompatible_tblConstInl_tblSwap_iff`; existence with no
`HMGU` by `tableCompositeExistsUnconditional_holds`; the selected composites are the composites,
both tables having a row (#512's `selectedConservativeNonempty_holds`); and what every selected
composite presents is closure (`tableClosure_holds`) at the composite's table
(`isCompositeTable_tblConstInl_tblSwap`, `isCompositeTable_tblSwap_tblConstInl`), a two-row table,
so two stars. -/
theorem Fixtures.tableManyToOne_holds : Fixtures.tableManyToOne := by
  have h₁ := isTableArrow_tblConstInl
  have h₂ := isTableArrow_tblSwap
  have h₃ := isTableArrow_tblConstInr
  have hne := tblInl_ne_tblInr
  have hocc : ∀ {K : List (Term signature × Term signature)}, K.length = 2 →
      ∃ k, Occurs (rowTable K) k := fun h => ⟨0, occurs_rowTable.mpr (by omega)⟩
  -- what a selected composite presents, from closure and a table of the composite function
  have pres : ∀ {b : Nat} {F G K : List (Term signature × Term signature)},
      IsTableArrow tblTwo tblTwo F → IsTableArrow tblTwo tblTwo G → IsTableArrow tblTwo tblTwo K →
      IsCompositeTable F G K → ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E →
        PresentsTable E K ∧ ∀ H, PresentsTable E H → TableEq H K := by
    intro b F G K hF hG hK hc E hE
    have hcl := ((tableClosure_holds b _ _ _ F G hF hG).2 E hE).1
    exact ⟨(hcl K).mpr ⟨hK, hc⟩, fun H hH x z => (((hcl H).mp hH).2 x z).trans (hc x z).symm⟩
  refine ⟨⟨h₁, h₂, h₃⟩, ⟨rfl, fun r hr => ?_, fun h => ?_, fun h => ?_⟩,
    tableCompatible_tblConstInl_tblSwap_iff, ⟨fun h => ?_, fun h => ?_⟩, fun b =>
    ⟨tableCompositeExistsUnconditional_holds b _ _ _ _ _ h₁ h₂,
      (selectedConservativeNonempty_holds b _ _ h₁.closedRows.plainArrowShape
        h₂.closedRows.plainArrowShape (hocc rfl) (hocc rfl)).2, fun E hE => ?_,
      tableCompositeExistsUnconditional_holds b _ _ _ _ _ h₂ h₁,
      fun E hE => pres h₂ h₁ h₁ isCompositeTable_tblSwap_tblConstInl E hE⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · rw [List.mem_singleton.mp hr]
  · -- the constant is not the identity: its row at `inr ⋆` has the output `inl ⋆`
    have hmem := (h (inrTerm unitTerm) (inlTerm unitTerm)).mp
      (List.mem_cons_of_mem _ List.mem_cons_self)
    exact hne (mem_idTable.mp hmem).2
  · -- the swap is not the identity
    have hmem := (h (inlTerm unitTerm) (inrTerm unitTerm)).mp List.mem_cons_self
    exact hne (mem_idTable.mp hmem).2.symm
  · -- the composite is not the first factor
    rcases tblPair_mem_iff.mp ((h (inlTerm unitTerm) (inrTerm unitTerm)).mp List.mem_cons_self) with
      ⟨-, h'⟩ | ⟨h', -⟩
    · exact hne h'.symm
    · exact hne h'
  · -- nor the second
    rcases tblPair_mem_iff.mp ((h (inrTerm unitTerm) (inrTerm unitTerm)).mp
      (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hne h'.symm
    · exact hne h'.symm
  · obtain ⟨hp, hall⟩ := pres h₁ h₂ h₃ isCompositeTable_tblConstInl_tblSwap E hE
    refine ⟨hp, fun H hH => ⟨hall H hH, ?_⟩, occurs_two_of_presentsTable hp rfl⟩
    have hcl := ((tableClosure_holds b _ _ _ _ _ h₁ h₂).2 E hE).1
    exact ((hcl H).mp hH).1.length_eq

/-- **Sparse indices, reversed rays and rows out of order on both inputs, with a second raw cut**
(calibration; ledger G1.comp, given S0.* and S1.wire; the statement
`Fixtures.tableRawRegression`): the data by `occurs_tblSparse`, `presentsTable_tblRawSwap` and
`presentsTable_tblRawConst`; existence by `tableRawCompositeExists_holds`, with no `HMGU`; the
first cut by the transport theorem (`tableRawTransport_holds`) and raw closure
(`tableRawClosure_holds`); the second raw cut by raw closure again, the first composite presenting
a table arrow; and the other bracketing by raw associativity (`tableRawAssoc_holds`). -/
theorem Fixtures.tableRawRegression_holds : Fixtures.tableRawRegression := by
  have h₁ := isTableArrow_tblConstInl
  have h₂ := isTableArrow_tblSwap
  have h₃ := isTableArrow_tblConstInr
  have hp := presentsTable_tblRawSwap
  have hq := presentsTable_tblRawConst
  -- what a selected composite of two presented table arrows presents
  have pres : ∀ {a : Nat} {F G K : List (Term signature × Term signature)}
      {f g : RawConstellation signature}, IsTableArrow tblTwo tblTwo F →
      IsTableArrow tblTwo tblTwo G → IsTableArrow tblTwo tblTwo K → IsCompositeTable F G K →
      PresentsTable f F → PresentsTable g G → ∀ E, SelectedCompositeExecution a f g E →
        PresentsTable E K ∧ ∀ H, PresentsTable E H → TableEq H K := by
    intro a F G K f g hF hG hK hc hf hg E hE
    have hcl := (tableRawClosure_holds a _ _ _ F G f g hF hG hf hg E hE).1
    exact ⟨(hcl K).mpr ⟨hK, hc⟩, fun H hH x z => (((hcl H).mp hH).2 x z).trans (hc x z).symm⟩
  have notRow : ∀ {k₁ k₂ : Nat} {s₁ s₂ : RawStar signature}
      {F : List (Term signature × Term signature)}, k₁ ≠ 0 → k₂ ≠ 0 → F ≠ [] →
      tblSparse k₁ k₂ s₁ s₂ ≠ rowTable F := fun hk₁ hk₂ hF h => by
    have h0 : Occurs (rowTable _) 0 := occurs_rowTable.mpr (List.length_pos_iff.mpr hF)
    rw [← h] at h0
    rcases occurs_tblSparse.mp h0 with h' | h'
    · exact hk₁ h'.symm
    · exact hk₂ h'.symm
  refine ⟨⟨fun k => occurs_tblSparse, fun k => occurs_tblSparse, rfl,
      notRow (by decide) (by decide) (List.cons_ne_nil _ _),
      notRow (by decide) (by decide) (List.cons_ne_nil _ _), hp, hq⟩, fun b c => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨E₁, E₂, -, -, he₁, he₂, -, -⟩ := tableRawCompositeExists_holds.2 b c tblTwo tblTwo
      tblTwo tblTwo tblSwap tblConstInl tblSwap tblRawSwap tblRawConst tblRawSwap h₂ h₁ h₂ hp hq hp
    exact ⟨E₁, E₂, he₁, he₂⟩
  · intro E₁ hE₁
    obtain ⟨hp₁, hall₁⟩ := pres h₂ h₁ h₁ isCompositeTable_tblSwap_tblConstInl hp hq E₁ hE₁
    exact ⟨((tableRawTransport_holds b _ _ _ _ _ _ h₂.closedRows h₁.closedRows hp hq hp hq).2.2
      E₁).mp hE₁, hp₁, hall₁,
      fun E₂ hE₂ => pres h₁ h₂ h₃ isCompositeTable_tblConstInl_tblSwap hp₁ hp E₂ hE₂⟩
  · intro E₃ E₄ L' hE₃ hE₄ hL'
    obtain ⟨E₁, E₂, -, -, he₁, he₂, -, -⟩ := tableRawCompositeExists_holds.2 b c tblTwo tblTwo
      tblTwo tblTwo tblSwap tblConstInl tblSwap tblRawSwap tblRawConst tblRawSwap h₂ h₁ h₂ hp hq hp
    obtain ⟨hp₁, -⟩ := pres h₂ h₁ h₁ isCompositeTable_tblSwap_tblConstInl hp hq E₁ he₁
    obtain ⟨hp₂, -⟩ := pres h₁ h₂ h₃ isCompositeTable_tblConstInl_tblSwap hp₁ hp E₂ he₂
    have hassoc := (tableRawAssoc_holds b c tblTwo tblTwo tblTwo tblTwo tblSwap tblConstInl tblSwap
      tblRawSwap tblRawConst tblRawSwap h₂ h₁ h₂ hp hq hp E₁ E₂ E₃ E₄ tblConstInr L' he₁ he₂ hp₂
      hE₃ hE₄ hL').2.2
    exact fun x z => (hassoc x z).symm

end TranscendentalSyntax.MLL.CaseTyped
