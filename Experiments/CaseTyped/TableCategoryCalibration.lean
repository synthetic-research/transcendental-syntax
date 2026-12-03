import Experiments.CaseTyped.TableCategoryProofs

/-!
# R_c⁺: the table category, calibrated at its smallest tables

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of the finite category of
total-function tables with empty carriers (`CaseTyped.TableCategory`, proved in
`CaseTyped.TableCategoryProofs`): three fixtures, each stated first, as a `Fixtures.… : Prop`, and
then proved. Each claim about selected or ordinary composites is quantified over every one, and
each existence claim is stated apart, under `HMGU` only where it needs it, so that nothing holds
by vacuity.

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

**Source contract.**
- The review of #512 (review 6149883564), item 4: "Counts (ordinary, selected): both nonempty
  (|Q|,|Q|), first empty (n,0), second empty (m,0), both empty (1,0). The last ordinary class is
  the bare wire"; and item 2: "nonempty incompatible factors can also yield an empty execution …
  for closed tables the exact criterion is absence of compatible pairs".
- The review of #517 (review 6154361203), item 5: "Add a same-sort example [(⋆,inl ⋆)] then
  [(inr ⋆,⋆)] at 1→2→1; both are nonempty well-typed per-star arrows but no common middle value".
- The review of #522 (review 6157090838), item 3: "do not confuse an empty constellation at
  inhabited sorts with a function out of an empty carrier".
- The H3c record, #58 comment 7327471280: H3c.1, l. 13 (the four cases of the class count); H3c.2,
  l. 21 ("For source 0, every selected output is empty; in particular id_1 ∘ !_{0,1} is empty.
  Through an empty intermediate sort a total first factor must itself be empty; the bare wire is
  rejected even though ordinary untyped execution includes it").

**What is not claimed.** What `CaseTyped.TableCategory` does not claim: no extension of `EquivC`
or of D1-b to empty sorts, no initial object among sequent members, no internal empty type,
nothing about the typed boundary obligations, and no justification of the supplied selection. The
ordinary composites of the incomplete cuts are read only for their number of stars; their output
stars are H3b's (`CaseTyped.EmptyTypeCalibration`). The carrier `{inr ⋆}` is a part of the values
of `2`, not a sort; nothing is claimed of a sort with those values. No Gate 0 definition, no
target and no existing statement is changed.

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

**Choice.** `Classical.choice` is used by the three fixtures' statements and proofs, through
`SelectedCompositeExecution` and `CompositeExecution` (the cut union's relocations and
`freezeRay`). Choice-free: the data (`tblPoint`, `tblIdPoint`, `tblTwo`, `tblInr`, `tblToInl`,
`tblFromInr`) and the lemmas on them (`isTableArrow_tblToInl`, `isTableArrow_tblFromInr`,
`not_tableCompatible_tblToInl_tblFromInr`, `exists_tableCompatible_of_isTableArrow`).

**Ledger** (plan §4). Scope: base. Calibration: the data (G1.comp), and the three fixtures with
their proofs (G1.comp, given S0.*, S1.wire and L.hMGU for the smallest cases, whose existence
clauses take `HMGU`; given S0.* and S1.wire for the other two), with the H3c record. Support: the
lemmas on the data (S0.sequent; the compatible pairs S0.exec). The selection is #512's
`IsSelectedExecution` (supplied, S0.exec). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.TableCategoryProofs`, for the table category's theorems
(`tableClosure_holds`, `tableCompositeExists_holds`, `tableUnits_holds`, `tableInitial_holds`,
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

end TranscendentalSyntax.MLL.CaseTyped
