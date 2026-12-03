import Experiments.CaseTyped.CentralTables
import Experiments.CaseTyped.CentralLawProofs

/-!
# R_c⁺: the central laws' tables, validated, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three statements of the
statement-first specification `CaseTyped.CentralTables`, the step that the review of #540 sets
next (review 6170157907, item 8 (a), with its item 3), each by its `_holds` theorem. The
specification was committed before any of these proofs, and its statements' code has not changed
since. No Gate 0 definition, base target, existing statement or checker changes, no statement of
#540 changes, and no proof uses `HMGU`. The fixtures are proved in
`CaseTyped.CentralTableCalibration`, with the support of this module's last two sections. Since
the consolidation after #549 (the review of #549, review 6174340533, item 8), it also holds five
of #549's lemmas on sized tables and typed unknowns, moved here from
`CaseTyped.CentralStrictMapProofs`, whose names for them are their thin wrappers.

**Four things are kept apart,** as in the specification.
- *What is supplied*: the tables, the coefficients, the coordinates, the normalisation, the seven
  generators and #530's compiler. Nothing here adds to them.
- *What the new interface checks*: sections 1 to 4. They are about the supplied lists and the
  readings: no record is tested, no constraint is read, and no pole enters.
- *What #540 derived*: used as stated, `Tables.forall_cocycleIndices` and its six companions,
  `Tables.mem_coordinates_c` and its three, `Tables.forms_zeroAt_iff`, `Tables.admitted_iff` and
  `Tables.value_eq_iff`.
- *What the pole gives*: nothing is proved about it. Section 6 reads #530's
  `constraintCompiler_emptyField_holds` once, for the members at the modulus `0`.

**What it proves,** in the order of dependence.
1. *A test decides its proposition* (`allBelow_eq_true`, `anyBelow_eq_true`, `imp_eq_true`,
   `imp₂_eq_true`, `imp₃_eq_true`, `isRow_iff`, `isTable_iff`): the bounded quantifiers, the
   guarded clauses and the shapes of lists. *(V1)* `centralTables_validate_iff_holds`, by
   `sized_iff`, `incident_iff` and `validate_iff`; and
   `centralTables_validateStrict_iff_holds`, by the six groups' lemmas and
   `validateStrict_iff`.
2. *Lookups in well-formed tables*: an entry of a list or of a table with its declared shape is
   in its range (`entry_lt`, `entry2_lt`); the seventeen ranges (`WellFormed.src1_lt`, …,
   `WellFormed.actCell_lt`), the typing tests as equations (`composable_iff`,
   `composable1_iff`, `composable2_iff`, `pointOver_iff`, `arrowOver_iff`), and the incidence of
   each lookup (`WellFormed.src_comp1`, …, `WellFormed.tgt_actCell`). Moved here from #549's
   `CaseTyped.CentralStrictMapProofs`: the identity test of a 1-cell as equations
   (`isIdent1_iff`), and the three ranges of sources that a sized table's lists give alone
   (`Sized.src_lt`, `Sized.src2_lt`, `Sized.src1_lt`).
3. *The kinds of unknown* (`mem_coordinates_iff`, `read_eq_zero_iff`): an unknown is a
   coordinate iff it is well-typed and not normalised, and reads as the zero form iff it is no
   coordinate. Of any tables. Moved here from #549's `CaseTyped.CentralStrictMapProofs`: so a
   typed unknown that is no coordinate is normalised (`normalised_of_not_mem`).
4. *What the instances read.* The unknowns of a reading (`forall_mem_unknowns_read`,
   `forall_mem_unknowns_add`, `forall_mem_unknowns_sub`); the forms of the readings
   (`map_form_readings`); at well-formed tables, each family's instance at a well-typed index
   reads well-typed unknowns (`WellFormed.cocycle_wellTyped` and its six companions), so every
   reading does (`WellFormed.readings_wellTyped`). *(V2)* `centralTables_noSilentZero_holds`.
5. *Support for the calibration: the tables' modulus.* The two tests and the generated forms do
   not read it (`validate_modulus`, `validateStrict_modulus`, `forms_modulus`).
6. *Support for the calibration: the affine device at the moduli `1` and `0`, and a constant on
   the empty scope.* At `m = 1` every congruence holds, every form is the zero form and every
   constraint is the true one on the empty scope (`eqMod_one`, `reduceTerms_one`, `normal_one`,
   `constraint_one`), so the seven laws hold of every assignment and one value is admitted
   (`laws_of_modulus_one`, `isRecord_modulus_one`, `admitted_modulus_one`). At `m = 0` a
   congruence is an equality of integers (`eqMod_modulus_zero`), a constraint with a coordinate
   in its scope holds of nothing (`not_holds_modulus_zero`), and tables with a coordinate have
   no record, no admitted value and no member (`size_modulus_zero`,
   `not_isRecord_modulus_zero`, `not_admitted_modulus_zero`, `no_member_modulus_zero`). A span
   check that passes over the integers gives the zeros at every modulus
   (`zeroAt_of_isZero_zero`, `zeroAt_of_spanCheck_zero`). A form with no coordinate left has the
   constraint on the empty scope that lists the empty tuple, or nothing, according to its
   constant (`constraint_of_terms_nil`).

**Source contract.** As in `CaseTyped.CentralTables`: the review of #540 (review 6170157907),
item 3, l. 9: "require a separate valid-table interface: declared sizes/ranges, valid
sources/targets, parallel 2-cell endpoints, in-fibre arrows and identities, typed
composition/action/component incidence, then strict category/groupoid/functor laws … Do not
equate absent/ill-typed unknowns with legitimately normalized zeros in that validated interface";
its item 2, l. 7: "Useful later regressions: nonzero constant on empty scope, composite modulus
where nonzero coefficients are nonunits, m=1 and m=0. Do not assume field rank/nullity for
arbitrary modulus"; its item 1, l. 5: "The general compiler theorem at m=0 is mathematically
valid with Int.emod semantics and zero allowed values per field, but it is NOT a finite model of
the group Z/0 ≅ Z." H8-15 (#58 record 7342327667), §b, l. 17 and ll. 18–24. And #540's and #530's
theorems, used as stated.

**What is not claimed.**
- Anything about the pole beyond #530's theorems, which are used as stated.
- That well-formed tables are a strict 2-groupoid with a strict action. No theorem of this
  module has `StrictLaws` among its hypotheses: `centralTables_validateStrict_iff_holds` decides
  it, and nothing else reads it. (V2) assumes `WellFormed`, and of it eleven of the seventeen
  shapes and nine of the twelve incidence clauses: the ranges of the objects and of the
  identities, and the three clauses on identities, are not used.
- Anything of H8-15c, of pseudofunctors, icons or weak names, of the restricted category, or of
  dependent or higher types.
- That `Z/m` is a field, or any rank or nullity argument. The lemmas at `m = 1` and `m = 0` are
  about congruences of integers. At `m = 0` they model no finite group: `Z/0` is `Z`, and a
  field with no allowed value is not a carrier of it.

**Choices made here.**
- *The tests are unfolded by `simp only`* with the lemmas of section 1 and core's lemmas on
  `Bool`; everything else is by named lemmas, with no `omega`, so that the proofs use no axiom of
  choice.
- *The incidence lemmas take the typing tests as they are*, `= true`, as #540's index lists give
  them, and return equations.
- *`WellTyped` and `Normalised` are given `Decidable` instances* here, for the proof of (V2),
  which reads whether an unknown is normalised, and for the calibration's finite checks.
- *The lemmas at the moduli `1` and `0` are stated of any tables and any form*, and are here
  rather than in the calibration; the regressions that use them are fixtures, stated there.

**Choice.** One theorem uses `Classical.choice`: `no_member_modulus_zero`, through #530's
`constraintCompiler_emptyField_holds`, which reads #520's theorems on the pole. Every other
declaration uses at most `propext` and `Quot.sound`: the three `_holds` theorems among them.

**Ledger** (plan §4). Scope: base. Generated here: the three `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given L.encoding). Support, proved: the lemmas on
the tests, the lookups, the kinds of unknown, the readings and the moduli (L.encoding), the five
moved from #549's proofs among them, `size_modulus_zero` (S0.sorts) and `no_member_modulus_zero`
(G1.rel, given S0.* and L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralTables`, for the statements and the supplied definitions;
`CaseTyped.CentralLawProofs`, for #540's lemmas on the index lists, the coordinates and the
forms, and through it the checked layer of the constraint compiler. No calibration module is
imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralTables

open CentralLaws

/-! ## 1. A test decides its proposition (V1) -/

/-- **The bounded quantifier, computed** (support; ledger L.encoding): the test passes at every
number below `n`. -/
theorem allBelow_eq_true (n : Nat) (p : Nat → Bool) :
    (allBelow n p = true) = ∀ i, i < n → p i = true := by
  apply propext
  show (List.range n).all p = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun H i hi => H i (List.mem_range.mpr hi), fun H i hi => H i (List.mem_range.mp hi)⟩

/-- **The bounded existential, computed** (support; ledger L.encoding): the test passes at some
number below `n`. -/
theorem anyBelow_eq_true (n : Nat) (p : Nat → Bool) :
    (anyBelow n p = true) = ∃ i, i < n ∧ p i = true := by
  apply propext
  show (List.range n).any p = true ↔ _
  rw [List.any_eq_true]
  exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, List.mem_range.mp hi, hp⟩,
    fun ⟨i, hi, hp⟩ => ⟨i, List.mem_range.mpr hi, hp⟩⟩

/-- **A clause under one typing test** (support; ledger L.encoding). -/
theorem imp_eq_true (a b : Bool) : ((!a || b) = true) = (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- **A clause under two typing tests** (support; ledger L.encoding). -/
theorem imp₂_eq_true (a b c : Bool) :
    ((!a || !b || c) = true) = (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- **A clause under three typing tests** (support; ledger L.encoding). -/
theorem imp₃_eq_true (a b c d : Bool) :
    ((!a || !b || !c || d) = true) = (a = true → b = true → c = true → d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **The test of a list's shape decides it** (support; ledger L.encoding). -/
theorem isRow_iff (n r : Nat) (l : List Nat) : isRow n r l = true ↔ IsRow n r l := by
  unfold isRow IsRow
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]

/-- **The test of a table's shape decides it** (support; ledger L.encoding). -/
theorem isTable_iff (n k r : Nat) (t : List (List Nat)) :
    isTable n k r t = true ↔ IsTable n k r t := by
  unfold isTable IsTable
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, isRow_iff]

/-- **The test of the lengths and ranges decides them** (support; ledger L.encoding). -/
theorem sized_iff (T : Tables) : sized T = true ↔ Sized T := by
  unfold sized Sized
  simp only [Bool.and_eq_true, isRow_iff, isTable_iff, and_assoc]

/-- **The test of the incidence decides it** (support; ledger L.encoding): clause by clause, the
bounded quantifiers by `allBelow_eq_true` and the typing tests by `imp_eq_true`. -/
theorem incident_iff (T : Tables) : incident T = true ↔ Incident T := by
  unfold incident Incident
  simp only [Bool.and_eq_true, allBelow_eq_true, imp_eq_true, beq_iff_eq, and_assoc]

/-- **The validation decides well-formedness** (support; ledger L.encoding; the review of #540,
item 3). -/
theorem validate_iff (T : Tables) : validate T = true ↔ WellFormed T := by
  unfold validate WellFormed
  rw [Bool.and_eq_true, sized_iff, incident_iff]

/-- **The test of the 1-cells' laws decides them** (support; ledger L.encoding). -/
theorem cellsStrict_iff (T : Tables) : cellsStrict T = true ↔ CellsStrict T := by
  unfold cellsStrict CellsStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, anyBelow_eq_true, imp₂_eq_true, beq_iff_eq,
    and_assoc]

/-- **The test of the vertical laws decides them** (support; ledger L.encoding). -/
theorem verticalStrict_iff (T : Tables) : verticalStrict T = true ↔ VerticalStrict T := by
  unfold verticalStrict VerticalStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, anyBelow_eq_true, imp₂_eq_true, beq_iff_eq,
    and_assoc]

/-- **The test of the horizontal laws decides them** (support; ledger L.encoding). -/
theorem horizontalStrict_iff (T : Tables) :
    horizontalStrict T = true ↔ HorizontalStrict T := by
  unfold horizontalStrict HorizontalStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, imp_eq_true, imp₂_eq_true, imp₃_eq_true,
    beq_iff_eq, and_assoc]

/-- **The test of the fibres' laws decides them** (support; ledger L.encoding). -/
theorem fibresStrict_iff (T : Tables) : fibresStrict T = true ↔ FibresStrict T := by
  unfold fibresStrict FibresStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, anyBelow_eq_true, imp₂_eq_true, beq_iff_eq,
    and_assoc]

/-- **The test of the action's laws decides them** (support; ledger L.encoding). -/
theorem actionStrict_iff (T : Tables) : actionStrict T = true ↔ ActionStrict T := by
  unfold actionStrict ActionStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, imp_eq_true, imp₂_eq_true, beq_iff_eq,
    and_assoc]

/-- **The test of the components' laws decides them** (support; ledger L.encoding). -/
theorem componentsStrict_iff (T : Tables) :
    componentsStrict T = true ↔ ComponentsStrict T := by
  unfold componentsStrict ComponentsStrict
  simp only [Bool.and_eq_true, allBelow_eq_true, imp_eq_true, imp₂_eq_true, beq_iff_eq,
    and_assoc]

/-- **The strict test decides the strict laws** (support; ledger L.encoding; the review of #540,
item 3). -/
theorem validateStrict_iff (T : Tables) : validateStrict T = true ↔ StrictLaws T := by
  unfold validateStrict StrictLaws
  simp only [Bool.and_eq_true, cellsStrict_iff, verticalStrict_iff, horizontalStrict_iff,
    fibresStrict_iff, actionStrict_iff, componentsStrict_iff, and_assoc]

end CentralTables

/-- **(V1) The validation decides well-formedness, proved** (generated; ledger G1.rel, given
L.encoding; the review of #540, review 6170157907, item 3): `centralTables_validate_iff`, by
`CentralTables.sized_iff`, `CentralTables.incident_iff` and `CentralTables.validate_iff`. No
axiom of choice. -/
theorem centralTables_validate_iff_holds : centralTables_validate_iff := fun T =>
  ⟨CentralTables.sized_iff T, CentralTables.incident_iff T, CentralTables.validate_iff T⟩

/-- **The strict test decides the strict laws, proved** (generated; ledger G1.rel, given
L.encoding; the review of #540, item 3): `centralTables_validateStrict_iff`, group by group and
then all six. No axiom of choice. -/
theorem centralTables_validateStrict_iff_holds : centralTables_validateStrict_iff := fun T =>
  ⟨CentralTables.cellsStrict_iff T, CentralTables.verticalStrict_iff T,
    CentralTables.horizontalStrict_iff T, CentralTables.fibresStrict_iff T,
    CentralTables.actionStrict_iff T, CentralTables.componentsStrict_iff T,
    CentralTables.validateStrict_iff T⟩

namespace CentralTables

open CentralLaws

/-! ## 2. Lookups in well-formed tables -/

/-- **An entry of a list with its declared shape is in range** (support; ledger L.encoding):
at an index below the length, #540's `entry` is an entry of the list, not the default `0`. -/
theorem entry_lt {n r : Nat} {l : List Nat} (h : IsRow n r l) {i : Nat} (hi : i < n) :
    entry l i < r := by
  have hlen : i < l.length := h.1.symm ▸ hi
  show l.getD i 0 < r
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  exact h.2 _ (List.getElem_mem hlen)

/-- **An entry of a table with its declared shape is in range** (support; ledger L.encoding). -/
theorem entry2_lt {n k r : Nat} {t : List (List Nat)} (h : IsTable n k r t) {i j : Nat}
    (hi : i < n) (hj : j < k) : entry2 t i j < r := by
  have hlen : i < t.length := h.1.symm ▸ hi
  show (t.getD i []).getD j 0 < r
  rw [List.getD_eq_getElem?_getD (l := t), List.getElem?_eq_getElem hlen]
  exact entry_lt (h.2 _ (List.getElem_mem hlen)) hj

/-- **Two arrows are composable iff the source of one is the target of the other** (support;
ledger L.encoding): #540's test, as an equation. -/
theorem composable_iff {T : Tables} {k h : Nat} :
    T.composable k h = true ↔ T.src k = T.tgt h := beq_iff_eq

/-- **Two 1-cells are composable iff the source of one is the target of the other** (support;
ledger L.encoding). -/
theorem composable1_iff {T : Tables} {w u : Nat} :
    T.composable1 w u = true ↔ T.src1 w = T.tgt1 u := beq_iff_eq

/-- **Two 2-cells are vertically composable iff the source of one is the target of the other**
(support; ledger L.encoding). -/
theorem composable2_iff {T : Tables} {η θ : Nat} :
    T.composable2 η θ = true ↔ T.src2 η = T.tgt2 θ := beq_iff_eq

/-- **A point is over the source of a 1-cell iff its object is that source** (support; ledger
L.encoding). -/
theorem pointOver_iff {T : Tables} {u a : Nat} :
    T.pointOver u a = true ↔ T.over a = T.src1 u := beq_iff_eq

/-- **An arrow is over the source of a 1-cell iff its source point is** (support; ledger
L.encoding). -/
theorem arrowOver_iff {T : Tables} {u h : Nat} :
    T.arrowOver u h = true ↔ T.over (T.src h) = T.src1 u := beq_iff_eq

/-- **A 1-cell is an identity iff it is a loop at an object and that object's identity**
(support; ledger L.encoding): #540's test, as equations. Moved here from #549's
`CaseTyped.CentralStrictMapProofs`, where `CentralStrictMaps.isIdent1_iff` is its thin
wrapper. -/
theorem isIdent1_iff {T : Tables} {u : Nat} :
    T.isIdent1 u = true ↔ T.src1 u = T.tgt1 u ∧ u = T.ident1 (T.src1 u) := by
  unfold Tables.isIdent1
  simp only [Bool.and_eq_true, beq_iff_eq]

/-! The lookups that the ranges alone give, at a table that is `Sized`: moved here from #549's
`CaseTyped.CentralStrictMapProofs`, whose names for them are their thin wrappers. -/

namespace Sized

variable {T : Tables}

/-- **The source of an arrow of a sized table is a point** (support; ledger L.encoding):
`WellFormed.src_lt`, from the ranges alone. `CentralStrictMaps.src_lt_of_sized` is its thin
wrapper. -/
theorem src_lt (hT : Sized T) {h : Nat} (hh : h < T.arrows) : T.src h < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := hT
  entry_lt hs hh

/-- **The source of a 2-cell of a sized table is a 1-cell** (support; ledger L.encoding):
`WellFormed.src2_lt`, from the ranges alone. `CentralStrictMaps.src2_lt_of_sized` is its thin
wrapper. -/
theorem src2_lt (hT : Sized T) {θ : Nat} (hθ : θ < T.cells2) : T.src2 θ < T.cells1 :=
  let ⟨_, _, _, _, hs, _⟩ := hT
  entry_lt hs hθ

/-- **The source of a 1-cell of a sized table is an object** (support; ledger L.encoding):
`WellFormed.src1_lt`, from the ranges alone. `CentralStrictMaps.src1_lt_of_sized` is its thin
wrapper. -/
theorem src1_lt (hT : Sized T) {u : Nat} (hu : u < T.cells1) : T.src1 u < objects T :=
  let ⟨hs, _⟩ := hT
  entry_lt hs hu

end Sized

namespace WellFormed

variable {T : Tables}

/-- **The source of a 1-cell is an object** (support; ledger L.encoding). -/
theorem src1_lt (hT : WellFormed T) {u : Nat} (hu : u < T.cells1) : T.src1 u < objects T :=
  let ⟨h, _⟩ := hT.1
  entry_lt h hu

/-- **The target of a 1-cell is an object** (support; ledger L.encoding). -/
theorem tgt1_lt (hT : WellFormed T) {u : Nat} (hu : u < T.cells1) : T.tgt1 u < objects T :=
  let ⟨_, h, _⟩ := hT.1
  entry_lt h hu

/-- **The identity of an object is a 1-cell** (support; ledger L.encoding). -/
theorem ident1_lt (hT : WellFormed T) {x : Nat} (hx : x < objects T) : T.ident1 x < T.cells1 :=
  let ⟨_, _, h, _⟩ := hT.1
  entry_lt h hx

/-- **A composite of two 1-cells is a 1-cell** (support; ledger L.encoding), composable or
not. -/
theorem comp1_lt (hT : WellFormed T) {w u : Nat} (hw : w < T.cells1) (hu : u < T.cells1) :
    T.comp1 w u < T.cells1 :=
  let ⟨_, _, _, h, _⟩ := hT.1
  entry2_lt h hw hu

/-- **The source of a 2-cell is a 1-cell** (support; ledger L.encoding). -/
theorem src2_lt (hT : WellFormed T) {θ : Nat} (hθ : θ < T.cells2) : T.src2 θ < T.cells1 :=
  let ⟨_, _, _, _, h, _⟩ := hT.1
  entry_lt h hθ

/-- **The target of a 2-cell is a 1-cell** (support; ledger L.encoding). -/
theorem tgt2_lt (hT : WellFormed T) {θ : Nat} (hθ : θ < T.cells2) : T.tgt2 θ < T.cells1 :=
  let ⟨_, _, _, _, _, h, _⟩ := hT.1
  entry_lt h hθ

/-- **The identity of a 1-cell is a 2-cell** (support; ledger L.encoding). -/
theorem ident2_lt (hT : WellFormed T) {u : Nat} (hu : u < T.cells1) : T.ident2 u < T.cells2 :=
  let ⟨_, _, _, _, _, _, h, _⟩ := hT.1
  entry_lt h hu

/-- **A vertical composite of two 2-cells is a 2-cell** (support; ledger L.encoding). -/
theorem vcomp_lt (hT : WellFormed T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2) :
    T.vcomp η θ < T.cells2 :=
  let ⟨_, _, _, _, _, _, _, h, _⟩ := hT.1
  entry2_lt h hη hθ

/-- **A horizontal composite of two 2-cells is a 2-cell** (support; ledger L.encoding). -/
theorem hcomp_lt (hT : WellFormed T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2) :
    T.hcomp η θ < T.cells2 :=
  let ⟨_, _, _, _, _, _, _, _, h, _⟩ := hT.1
  entry2_lt h hη hθ

/-- **A point lies over an object** (support; ledger L.encoding). -/
theorem over_lt (hT : WellFormed T) {a : Nat} (ha : a < T.points) : T.over a < objects T :=
  let ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hT.1
  entry_lt h ha

/-- **The source of an arrow is a point** (support; ledger L.encoding). -/
theorem src_lt (hT : WellFormed T) {h : Nat} (hh : h < T.arrows) : T.src h < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.1
  entry_lt h' hh

/-- **The target of an arrow is a point** (support; ledger L.encoding). -/
theorem tgt_lt (hT : WellFormed T) {h : Nat} (hh : h < T.arrows) : T.tgt h < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.1
  entry_lt h' hh

/-- **The identity of a point is an arrow** (support; ledger L.encoding). -/
theorem ident_lt (hT : WellFormed T) {a : Nat} (ha : a < T.points) : T.ident a < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hT.1
  entry_lt h ha

/-- **A composite of two arrows is an arrow** (support; ledger L.encoding), composable or not. -/
theorem comp_lt (hT : WellFormed T) {k h : Nat} (hk : k < T.arrows) (hh : h < T.arrows) :
    T.comp k h < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.1
  entry2_lt h' hk hh

/-- **The image of a point under a 1-cell is a point** (support; ledger L.encoding). -/
theorem actObj_lt (hT : WellFormed T) {u a : Nat} (hu : u < T.cells1) (ha : a < T.points) :
    T.actObj u a < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hT.1
  entry2_lt h hu ha

/-- **The image of an arrow under a 1-cell is an arrow** (support; ledger L.encoding). -/
theorem actArr_lt (hT : WellFormed T) {u h : Nat} (hu : u < T.cells1) (hh : h < T.arrows) :
    T.actArr u h < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.1
  entry2_lt h' hu hh

/-- **The component of a 2-cell at a point is an arrow** (support; ledger L.encoding). -/
theorem actCell_lt (hT : WellFormed T) {θ a : Nat} (hθ : θ < T.cells2) (ha : a < T.points) :
    T.actCell θ a < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hT.1
  entry2_lt h hθ ha

/-- **The composite of two composable 1-cells starts where the first does** (support; ledger
L.encoding). -/
theorem src_comp1 (hT : WellFormed T) {w u : Nat} (hw : w < T.cells1) (hu : u < T.cells1)
    (h : T.composable1 w u = true) : T.src1 (T.comp1 w u) = T.src1 u :=
  let ⟨_, h', _⟩ := hT.2
  (h' w hw u hu h).1

/-- **The composite of two composable 1-cells ends where the second does** (support; ledger
L.encoding). -/
theorem tgt_comp1 (hT : WellFormed T) {w u : Nat} (hw : w < T.cells1) (hu : u < T.cells1)
    (h : T.composable1 w u = true) : T.tgt1 (T.comp1 w u) = T.tgt1 w :=
  let ⟨_, h', _⟩ := hT.2
  (h' w hw u hu h).2

/-- **The two 1-cells of a 2-cell have one source** (support; ledger L.encoding; the review of
#540, item 3, "parallel 2-cell endpoints"). -/
theorem parallel_src (hT : WellFormed T) {θ : Nat} (hθ : θ < T.cells2) :
    T.src1 (T.src2 θ) = T.src1 (T.tgt2 θ) :=
  let ⟨_, _, h, _⟩ := hT.2
  (h θ hθ).1

/-- **The two 1-cells of a 2-cell have one target** (support; ledger L.encoding). -/
theorem parallel_tgt (hT : WellFormed T) {θ : Nat} (hθ : θ < T.cells2) :
    T.tgt1 (T.src2 θ) = T.tgt1 (T.tgt2 θ) :=
  let ⟨_, _, h, _⟩ := hT.2
  (h θ hθ).2

/-- **A vertical composite starts where its first 2-cell does** (support; ledger L.encoding). -/
theorem src_vcomp (hT : WellFormed T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2)
    (h : T.composable2 η θ = true) : T.src2 (T.vcomp η θ) = T.src2 θ :=
  let ⟨_, _, _, _, h', _⟩ := hT.2
  (h' η hη θ hθ h).1

/-- **A horizontal composite starts at the composite of the sources** (support; ledger
L.encoding). -/
theorem src_hcomp (hT : WellFormed T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2)
    (h : T.composable1 (T.src2 η) (T.src2 θ) = true) :
    T.src2 (T.hcomp η θ) = T.comp1 (T.src2 η) (T.src2 θ) :=
  let ⟨_, _, _, _, _, h', _⟩ := hT.2
  (h' η hη θ hθ h).1

/-- **The target of an arrow lies over the object of its source** (support; ledger L.encoding;
the review of #540, item 3, "in-fibre arrows"). -/
theorem over_tgt (hT : WellFormed T) {h : Nat} (hh : h < T.arrows) :
    T.over (T.tgt h) = T.over (T.src h) :=
  let ⟨_, _, _, _, _, _, h', _⟩ := hT.2
  (h' h hh).symm

/-- **The composite of two composable arrows starts where the first does** (support; ledger
L.encoding). -/
theorem src_comp (hT : WellFormed T) {k h : Nat} (hk : k < T.arrows) (hh : h < T.arrows)
    (hc : T.composable k h = true) : T.src (T.comp k h) = T.src h :=
  let ⟨_, _, _, _, _, _, _, _, h', _⟩ := hT.2
  (h' k hk h hh hc).1

/-- **The composite of two composable arrows ends where the second does** (support; ledger
L.encoding). -/
theorem tgt_comp (hT : WellFormed T) {k h : Nat} (hk : k < T.arrows) (hh : h < T.arrows)
    (hc : T.composable k h = true) : T.tgt (T.comp k h) = T.tgt k :=
  let ⟨_, _, _, _, _, _, _, _, h', _⟩ := hT.2
  (h' k hk h hh hc).2

/-- **The image of a point over the source of a 1-cell lies over its target** (support; ledger
L.encoding). -/
theorem over_actObj (hT : WellFormed T) {u a : Nat} (hu : u < T.cells1) (ha : a < T.points)
    (h : T.pointOver u a = true) : T.over (T.actObj u a) = T.tgt1 u :=
  let ⟨_, _, _, _, _, _, _, _, _, h', _⟩ := hT.2
  h' u hu a ha h

/-- **The image of an arrow starts at the image of its source** (support; ledger L.encoding). -/
theorem src_actArr (hT : WellFormed T) {u h : Nat} (hu : u < T.cells1) (hh : h < T.arrows)
    (ho : T.arrowOver u h = true) : T.src (T.actArr u h) = T.actObj u (T.src h) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.2
  (h' u hu h hh ho).1

/-- **The image of an arrow ends at the image of its target** (support; ledger L.encoding). -/
theorem tgt_actArr (hT : WellFormed T) {u h : Nat} (hu : u < T.cells1) (hh : h < T.arrows)
    (ho : T.arrowOver u h = true) : T.tgt (T.actArr u h) = T.actObj u (T.tgt h) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hT.2
  (h' u hu h hh ho).2

/-- **The component of `θ : u ⇒ u′` at `a` starts at `A_u a`** (support; ledger L.encoding). -/
theorem src_actCell (hT : WellFormed T) {θ a : Nat} (hθ : θ < T.cells2) (ha : a < T.points)
    (h : T.pointOver (T.src2 θ) a = true) : T.src (T.actCell θ a) = T.actObj (T.src2 θ) a :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h'⟩ := hT.2
  (h' θ hθ a ha h).1

/-- **The component of `θ : u ⇒ u′` at `a` ends at `A_u′ a`** (support; ledger L.encoding). -/
theorem tgt_actCell (hT : WellFormed T) {θ a : Nat} (hθ : θ < T.cells2) (ha : a < T.points)
    (h : T.pointOver (T.src2 θ) a = true) : T.tgt (T.actCell θ a) = T.actObj (T.tgt2 θ) a :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h'⟩ := hT.2
  (h' θ hθ a ha h).2

end WellFormed

/-! ## 3. The kinds of unknown -/

instance (T : Tables) : DecidablePred (WellTyped T) := fun x => by
  cases x <;> unfold WellTyped <;> exact inferInstance

instance (T : Tables) : DecidablePred (Normalised T) := fun x => by
  cases x <;> unfold Normalised <;> exact inferInstance

/-- **A well-typed `c(k, h)`** (support; ledger L.encoding). -/
theorem wellTyped_c {T : Tables} {k h : Nat} :
    WellTyped T (.c k h) ↔ k < T.arrows ∧ h < T.arrows ∧ T.composable k h = true := Iff.rfl

/-- **A well-typed `b_u(h)`** (support; ledger L.encoding). -/
theorem wellTyped_b {T : Tables} {u h : Nat} :
    WellTyped T (.b u h) ↔ u < T.cells1 ∧ h < T.arrows ∧ T.arrowOver u h = true := Iff.rfl

/-- **A well-typed `t_(w,u)(a)`** (support; ledger L.encoding). -/
theorem wellTyped_t {T : Tables} {w u a : Nat} :
    WellTyped T (.t w u a) ↔ w < T.cells1 ∧ u < T.cells1 ∧ a < T.points ∧
      T.composable1 w u = true ∧ T.pointOver u a = true := Iff.rfl

/-- **A well-typed `z_θ(a)`** (support; ledger L.encoding). -/
theorem wellTyped_z {T : Tables} {θ a : Nat} :
    WellTyped T (.z θ a) ↔ θ < T.cells2 ∧ a < T.points ∧ T.pointOver (T.src2 θ) a = true :=
  Iff.rfl

/-- **A coordinate is a well-typed unknown that the normalisation does not make zero** (support;
ledger L.encoding; H8-15b, l. 17): #540's four characterisations of the coordinates
(`Tables.mem_coordinates_c` and its three companions), read with the two predicates. Of any
tables. -/
theorem mem_coordinates_iff (T : Tables) (x : Unknown) :
    x ∈ T.coordinates ↔ WellTyped T x ∧ ¬ Normalised T x := by
  cases x with
  | c k h =>
      rw [T.mem_coordinates_c]
      show _ ↔ (k < T.arrows ∧ h < T.arrows ∧ T.composable k h = true) ∧
        ¬ (T.isIdent k = true ∨ T.isIdent h = true)
      rw [not_or, Bool.not_eq_true, Bool.not_eq_true]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩,
        fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
  | b u h =>
      rw [T.mem_coordinates_b]
      show _ ↔ (u < T.cells1 ∧ h < T.arrows ∧ T.arrowOver u h = true) ∧
        ¬ (T.isIdent1 u = true ∨ T.isIdent h = true)
      rw [not_or, Bool.not_eq_true, Bool.not_eq_true]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₄⟩, h₃, h₅⟩,
        fun ⟨⟨h₁, h₂, h₄⟩, h₃, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
  | t w u a =>
      rw [T.mem_coordinates_t]
      show _ ↔ (w < T.cells1 ∧ u < T.cells1 ∧ a < T.points ∧ T.composable1 w u = true ∧
        T.pointOver u a = true) ∧ ¬ (T.isIdent1 w = true ∨ T.isIdent1 u = true)
      rw [not_or, Bool.not_eq_true, Bool.not_eq_true]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨⟨h₁, h₂, h₃, h₄, h₇⟩, h₅, h₆⟩,
        fun ⟨⟨h₁, h₂, h₃, h₄, h₇⟩, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩
  | z θ a =>
      rw [T.mem_coordinates_z]
      show _ ↔ (θ < T.cells2 ∧ a < T.points ∧ T.pointOver (T.src2 θ) a = true) ∧
        ¬ T.isIdent2 θ = true
      rw [Bool.not_eq_true]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂, h₄⟩, h₃⟩,
        fun ⟨⟨h₁, h₂, h₄⟩, h₃⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **A typed unknown that is no coordinate is normalised** (support; ledger L.encoding; the
review of #540, item 3): `mem_coordinates_iff`, read at a typed unknown. With the decidability of
`Normalised`, and no axiom of choice. Moved here from #549's `CaseTyped.CentralStrictMapProofs`,
where `CentralStrictMaps.normalised_of_not_mem` is its thin wrapper. -/
theorem normalised_of_not_mem {T : Tables} {x : Unknown} (hx : WellTyped T x)
    (hnot : x ∉ T.coordinates) : Normalised T x :=
  Decidable.byContradiction fun hn => hnot ((mem_coordinates_iff T x).mpr ⟨hx, hn⟩)

/-- **An unknown reads as the literal zero iff it is no coordinate** (support; ledger
L.encoding): #540's device. The form of a coordinate has a term, and the zero form has none. -/
theorem read_eq_zero_iff (T : Tables) (x : Unknown) :
    T.read x = Form.zero ↔ x ∉ T.coordinates := by
  constructor
  · intro h hx
    cases hs : T.slot x with
    | none => exact position_eq_none_iff.mp hs hx
    | some i =>
        rw [T.read_of_slot_some hs] at h
        exact nomatch (congrArg Form.terms h)
  · intro hx
    exact T.read_of_slot_none (position_eq_none_iff.mpr hx)

/-! ## 4. What the instances read (V2) -/

/-- **The unknowns of one read** (support; ledger L.encoding). -/
theorem forall_mem_unknowns_read (P : Unknown → Prop) (x : Unknown) :
    (∀ y ∈ (Reading.read x).unknowns, P y) ↔ P x := List.forall_mem_singleton

/-- **The unknowns of a sum of readings** (support; ledger L.encoding). -/
theorem forall_mem_unknowns_add (P : Unknown → Prop) (r s : Reading) :
    (∀ y ∈ (r + s).unknowns, P y) ↔
      (∀ y ∈ r.unknowns, P y) ∧ (∀ y ∈ s.unknowns, P y) := List.forall_mem_append

/-- **The unknowns of a difference of readings** (support; ledger L.encoding). -/
theorem forall_mem_unknowns_sub (P : Unknown → Prop) (r s : Reading) :
    (∀ y ∈ (r - s).unknowns, P y) ↔
      (∀ y ∈ r.unknowns, P y) ∧ (∀ y ∈ s.unknowns, P y) := List.forall_mem_append

/-- **The forms of the readings are the generated forms** (support; ledger L.encoding), an
equality of lists: each family's reading has the generated form by definition. -/
theorem map_form_readings (T : Tables) : (readings T).map (Reading.form T) = T.forms := by
  unfold readings
  rw [List.map_append, List.map_append, List.map_append, List.map_append, List.map_append,
    List.map_append, List.map_map, List.map_map, List.map_map, List.map_map, List.map_map,
    List.map_map, List.map_map]
  rfl

namespace WellFormed

variable {T : Tables}

/-- **A cocycle instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 18): at well-formed tables and a composable triple of arrows, the two composites are arrows,
and each is composable where the law reads it. -/
theorem cocycle_wellTyped (hT : WellFormed T) {h k l : Nat} (hh : h < T.arrows)
    (hk : k < T.arrows) (hl : l < T.arrows) (hkh : T.composable k h = true)
    (hlk : T.composable l k = true) :
    ∀ x ∈ (cocycleReading T h k l).unknowns, WellTyped T x := by
  simp only [cocycleReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨⟨wellTyped_c.mpr ⟨hk, hh, hkh⟩,
      wellTyped_c.mpr ⟨hl, hT.comp_lt hk hh,
        composable_iff.mpr ((composable_iff.mp hlk).trans (hT.tgt_comp hk hh hkh).symm)⟩⟩,
    wellTyped_c.mpr ⟨hl, hk, hlk⟩,
    wellTyped_c.mpr ⟨hT.comp_lt hl hk, hh,
      composable_iff.mpr ((hT.src_comp hl hk hlk).trans (composable_iff.mp hkh))⟩⟩

/-- **A functor instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 19): the second arrow and the composite are over the source of the 1-cell, and the images of
two composable arrows are composable. -/
theorem functor_wellTyped (hT : WellFormed T) {u h k : Nat} (hu : u < T.cells1)
    (hh : h < T.arrows) (hk : k < T.arrows) (huh : T.arrowOver u h = true)
    (hkh : T.composable k h = true) :
    ∀ x ∈ (functorReading T u h k).unknowns, WellTyped T x := by
  have huk : T.arrowOver u k = true := arrowOver_iff.mpr (by
    rw [composable_iff.mp hkh, hT.over_tgt hh]
    exact arrowOver_iff.mp huh)
  simp only [functorReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨⟨⟨wellTyped_b.mpr ⟨hu, hk, huk⟩, wellTyped_b.mpr ⟨hu, hh, huh⟩⟩,
      wellTyped_b.mpr ⟨hu, hT.comp_lt hk hh, arrowOver_iff.mpr (by
        rw [hT.src_comp hk hh hkh]
        exact arrowOver_iff.mp huh)⟩⟩,
    wellTyped_c.mpr ⟨hk, hh, hkh⟩,
    wellTyped_c.mpr ⟨hT.actArr_lt hu hk, hT.actArr_lt hu hh, composable_iff.mpr (by
      rw [hT.src_actArr hu hk huk, hT.tgt_actArr hu hh huh, composable_iff.mp hkh])⟩⟩

/-- **A naturality instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 20): the arrow is over the source of the target 1-cell too, the two 1-cells being parallel;
and the two composites of the naturality square are composable. -/
theorem naturality_wellTyped (hT : WellFormed T) {θ h : Nat} (hθ : θ < T.cells2)
    (hh : h < T.arrows) (hθh : T.arrowOver (T.src2 θ) h = true) :
    ∀ x ∈ (naturalityReading T θ h).unknowns, WellTyped T x := by
  have hu := hT.src2_lt hθ
  have hu' := hT.tgt2_lt hθ
  have hu'h : T.arrowOver (T.tgt2 θ) h = true :=
    arrowOver_iff.mpr ((arrowOver_iff.mp hθh).trans (hT.parallel_src hθ))
  have hps : T.pointOver (T.src2 θ) (T.src h) = true :=
    pointOver_iff.mpr (arrowOver_iff.mp hθh)
  have hpt : T.pointOver (T.src2 θ) (T.tgt h) = true :=
    pointOver_iff.mpr ((hT.over_tgt hh).trans (arrowOver_iff.mp hθh))
  simp only [naturalityReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨⟨wellTyped_b.mpr ⟨hu', hh, hu'h⟩, wellTyped_b.mpr ⟨hu, hh, hθh⟩⟩,
    ⟨⟨wellTyped_z.mpr ⟨hθ, hT.tgt_lt hh, hpt⟩, wellTyped_z.mpr ⟨hθ, hT.src_lt hh, hps⟩⟩,
      wellTyped_c.mpr ⟨hT.actCell_lt hθ (hT.tgt_lt hh), hT.actArr_lt hu hh,
        composable_iff.mpr (by
          rw [hT.src_actCell hθ (hT.tgt_lt hh) hpt, hT.tgt_actArr hu hh hθh])⟩⟩,
    wellTyped_c.mpr ⟨hT.actArr_lt hu' hh, hT.actCell_lt hθ (hT.src_lt hh),
      composable_iff.mpr (by
        rw [hT.src_actArr hu' hh hu'h, hT.tgt_actCell hθ (hT.src_lt hh) hps])⟩⟩

/-- **A vertical instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 21): the point is over the source of the second 2-cell's 1-cells and of the composite's, and
the two components are composable. -/
theorem vertical_wellTyped (hT : WellFormed T) {θ η p : Nat} (hθ : θ < T.cells2)
    (hη : η < T.cells2) (hp : p < T.points) (hηθ : T.composable2 η θ = true)
    (hθp : T.pointOver (T.src2 θ) p = true) :
    ∀ x ∈ (verticalReading T θ η p).unknowns, WellTyped T x := by
  have hηp : T.pointOver (T.src2 η) p = true := pointOver_iff.mpr (by
    rw [composable2_iff.mp hηθ, ← hT.parallel_src hθ]
    exact pointOver_iff.mp hθp)
  simp only [verticalReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨wellTyped_z.mpr ⟨hT.vcomp_lt hη hθ, hp, pointOver_iff.mpr (by
      rw [hT.src_vcomp hη hθ hηθ]
      exact pointOver_iff.mp hθp)⟩,
    ⟨wellTyped_z.mpr ⟨hθ, hp, hθp⟩, wellTyped_z.mpr ⟨hη, hp, hηp⟩⟩,
    wellTyped_c.mpr ⟨hT.actCell_lt hη hp, hT.actCell_lt hθ hp, composable_iff.mpr (by
      rw [hT.src_actCell hη hp hηp, hT.tgt_actCell hθ hp hθp, composable2_iff.mp hηθ])⟩⟩

/-- **A compositor naturality instance reads well-typed unknowns** (support; ledger L.encoding;
H8-15b, l. 22): the arrow is over the source of the composite, its image is over the source of
the second 1-cell, and its two ends are over the source of the first. -/
theorem compositor_wellTyped (hT : WellFormed T) {w u h : Nat} (hw : w < T.cells1)
    (hu : u < T.cells1) (hh : h < T.arrows) (hwu : T.composable1 w u = true)
    (huh : T.arrowOver u h = true) :
    ∀ x ∈ (compositorReading T w u h).unknowns, WellTyped T x := by
  have hps : T.pointOver u (T.src h) = true := pointOver_iff.mpr (arrowOver_iff.mp huh)
  have hpt : T.pointOver u (T.tgt h) = true :=
    pointOver_iff.mpr ((hT.over_tgt hh).trans (arrowOver_iff.mp huh))
  simp only [compositorReading, forall_mem_unknowns_sub, forall_mem_unknowns_read]
  exact ⟨⟨⟨wellTyped_b.mpr ⟨hT.comp1_lt hw hu, hh, arrowOver_iff.mpr (by
        rw [hT.src_comp1 hw hu hwu]
        exact arrowOver_iff.mp huh)⟩,
      wellTyped_b.mpr ⟨hu, hh, huh⟩⟩,
      wellTyped_b.mpr ⟨hw, hT.actArr_lt hu hh, arrowOver_iff.mpr (by
        rw [hT.src_actArr hu hh huh, hT.over_actObj hu (hT.src_lt hh) hps,
          composable1_iff.mp hwu])⟩⟩,
    wellTyped_t.mpr ⟨hw, hu, hT.src_lt hh, hwu, hps⟩,
    wellTyped_t.mpr ⟨hw, hu, hT.tgt_lt hh, hwu, hpt⟩⟩

/-- **An associativity instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 23): the two composites of 1-cells are composable where the law reads them, and the image of
the point is over the source of the second 1-cell. -/
theorem associativity_wellTyped (hT : WellFormed T) {v w u p : Nat} (hv : v < T.cells1)
    (hw : w < T.cells1) (hu : u < T.cells1) (hp : p < T.points)
    (hvw : T.composable1 v w = true) (hwu : T.composable1 w u = true)
    (hup : T.pointOver u p = true) :
    ∀ x ∈ (associativityReading T v w u p).unknowns, WellTyped T x := by
  simp only [associativityReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨⟨wellTyped_t.mpr ⟨hw, hu, hp, hwu, hup⟩,
      wellTyped_t.mpr ⟨hv, hT.comp1_lt hw hu, hp, composable1_iff.mpr (by
        rw [hT.tgt_comp1 hw hu hwu]
        exact composable1_iff.mp hvw), pointOver_iff.mpr (by
        rw [hT.src_comp1 hw hu hwu]
        exact pointOver_iff.mp hup)⟩⟩,
    wellTyped_t.mpr ⟨hv, hw, hT.actObj_lt hu hp, hvw, pointOver_iff.mpr (by
      rw [hT.over_actObj hu hp hup]
      exact (composable1_iff.mp hwu).symm)⟩,
    wellTyped_t.mpr ⟨hT.comp1_lt hv hw, hu, hp, composable1_iff.mpr (by
      rw [hT.src_comp1 hv hw hvw]
      exact composable1_iff.mp hwu), hup⟩⟩

/-- **A horizontal instance reads well-typed unknowns** (support; ledger L.encoding; H8-15b,
l. 24): for `η : w ⇒ w′` and `θ : u ⇒ u′` with `w` after `u` composable and a point `a` over
the source of `u`, the point is over the source of `u′`; `A_u′ a` is over the source of `w`;
`α_a` is over the source of `w`; `β_(A_u′ a)` is composable after `A_w α_a`; `w′` after `u′` is
composable; and the point is over the source of the 1-cells of `η * θ`. These are where `b_w` and
`t(w′, u′, a)` are read. -/
theorem horizontal_wellTyped (hT : WellFormed T) {η θ p : Nat} (hη : η < T.cells2)
    (hθ : θ < T.cells2) (hp : p < T.points)
    (hc : T.composable1 (T.src2 η) (T.src2 θ) = true)
    (hθp : T.pointOver (T.src2 θ) p = true) :
    ∀ x ∈ (horizontalReading T η θ p).unknowns, WellTyped T x := by
  have hw := hT.src2_lt hη
  have hw' := hT.tgt2_lt hη
  have hu := hT.src2_lt hθ
  have hu' := hT.tgt2_lt hθ
  have hu'p : T.pointOver (T.tgt2 θ) p = true :=
    pointOver_iff.mpr ((pointOver_iff.mp hθp).trans (hT.parallel_src hθ))
  have hq := hT.actObj_lt hu' hp
  have hwq : T.pointOver (T.src2 η) (T.actObj (T.tgt2 θ) p) = true := pointOver_iff.mpr (by
    rw [hT.over_actObj hu' hp hu'p, ← hT.parallel_tgt hθ]
    exact (composable1_iff.mp hc).symm)
  have hα := hT.actCell_lt hθ hp
  have hwα : T.arrowOver (T.src2 η) (T.actCell θ p) = true := arrowOver_iff.mpr (by
    rw [hT.src_actCell hθ hp hθp, hT.over_actObj hu hp hθp]
    exact (composable1_iff.mp hc).symm)
  simp only [horizontalReading, forall_mem_unknowns_add, forall_mem_unknowns_sub,
    forall_mem_unknowns_read]
  exact ⟨⟨⟨⟨⟨wellTyped_z.mpr ⟨hη, hq, hwq⟩, wellTyped_z.mpr ⟨hθ, hp, hθp⟩⟩,
          wellTyped_b.mpr ⟨hw, hα, hwα⟩⟩,
        wellTyped_c.mpr ⟨hT.actCell_lt hη hq, hT.actArr_lt hw hα, composable_iff.mpr (by
          rw [hT.src_actCell hη hq hwq, hT.tgt_actArr hw hα hwα,
            hT.tgt_actCell hθ hp hθp])⟩⟩,
      wellTyped_t.mpr ⟨hw', hu', hp, composable1_iff.mpr (by
        rw [← hT.parallel_src hη, ← hT.parallel_tgt hθ]
        exact composable1_iff.mp hc), hu'p⟩⟩,
    wellTyped_z.mpr ⟨hT.hcomp_lt hη hθ, hp, pointOver_iff.mpr (by
      rw [hT.src_hcomp hη hθ hc, hT.src_comp1 hw hu hc]
      exact pointOver_iff.mp hθp)⟩,
    wellTyped_t.mpr ⟨hw, hu, hp, hc, hθp⟩⟩

/-- **At well-formed tables, every unknown that an instance reads is well-typed** (support;
ledger L.encoding; the review of #540, item 3): the seven families, at the indices that #540's
generators list (`Tables.forall_cocycleIndices` and its six companions). -/
theorem readings_wellTyped (hT : WellFormed T) :
    ∀ r ∈ readings T, ∀ x ∈ r.unknowns, WellTyped T x := by
  unfold readings
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_map, List.forall_mem_map, List.forall_mem_map,
    List.forall_mem_map, List.forall_mem_map, List.forall_mem_map]
  exact ⟨⟨⟨⟨⟨⟨(T.forall_cocycleIndices fun h k l =>
        ∀ x ∈ (cocycleReading T h k l).unknowns, WellTyped T x).mpr
          fun _ _ _ hh hk hl h₁ h₂ => hT.cocycle_wellTyped hh hk hl h₁ h₂,
      (T.forall_functorIndices fun u h k =>
        ∀ x ∈ (functorReading T u h k).unknowns, WellTyped T x).mpr
          fun _ _ _ hu hh hk h₁ h₂ => hT.functor_wellTyped hu hh hk h₁ h₂⟩,
      (T.forall_naturalityIndices fun θ h =>
        ∀ x ∈ (naturalityReading T θ h).unknowns, WellTyped T x).mpr
          fun _ _ hθ hh h₁ => hT.naturality_wellTyped hθ hh h₁⟩,
      (T.forall_verticalIndices fun θ η p =>
        ∀ x ∈ (verticalReading T θ η p).unknowns, WellTyped T x).mpr
          fun _ _ _ hθ hη hp h₁ h₂ => hT.vertical_wellTyped hθ hη hp h₁ h₂⟩,
      (T.forall_compositorIndices fun w u h =>
        ∀ x ∈ (compositorReading T w u h).unknowns, WellTyped T x).mpr
          fun _ _ _ hw hu hh h₁ h₂ => hT.compositor_wellTyped hw hu hh h₁ h₂⟩,
      (T.forall_associativityIndices fun v w u p =>
        ∀ x ∈ (associativityReading T v w u p).unknowns, WellTyped T x).mpr
          fun _ _ _ _ hv hw hu hp h₁ h₂ h₃ => hT.associativity_wellTyped hv hw hu hp h₁ h₂ h₃⟩,
      (T.forall_horizontalIndices fun η θ p =>
        ∀ x ∈ (horizontalReading T η θ p).unknowns, WellTyped T x).mpr
          fun _ _ _ hη hθ hp h₁ h₂ => hT.horizontal_wellTyped hη hθ hp h₁ h₂⟩

end WellFormed

end CentralTables

/-- **(V2) No silent zero at well-formed tables, proved** (generated; ledger G1.rel, given
L.encoding; the review of #540, review 6170157907, item 3): `centralTables_noSilentZero`. The
seven readings have the generated forms by definition, and so does their list
(`CentralTables.map_form_readings`); the kinds of unknown are
`CentralTables.mem_coordinates_iff` and `CentralTables.read_eq_zero_iff`, of any tables; and at
well-formed tables every unknown that an instance reads is well-typed
(`CentralTables.WellFormed.readings_wellTyped`), so it is a coordinate or the normalisation
makes it zero, and it reads as the literal zero iff the normalisation makes it zero. The last
clause uses `CentralTables.WellFormed`, its ranges and its incidence clauses on composites,
images and components, and no strict law. No axiom of choice. -/
theorem centralTables_noSilentZero_holds : centralTables_noSilentZero := fun T =>
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, CentralTables.map_form_readings T,
    CentralTables.mem_coordinates_iff T, CentralTables.read_eq_zero_iff T,
    fun hT r hr x hx =>
      have hw := hT.readings_wellTyped r hr x hx
      ⟨hw,
        if hn : CentralTables.Normalised T x then .inr hn
        else .inl ((CentralTables.mem_coordinates_iff T x).mpr ⟨hw, hn⟩),
        ⟨fun hz => Decidable.byContradiction fun hn =>
            (CentralTables.read_eq_zero_iff T x).mp hz
              ((CentralTables.mem_coordinates_iff T x).mpr ⟨hw, hn⟩),
          fun hn => (CentralTables.read_eq_zero_iff T x).mpr fun hx' =>
            ((CentralTables.mem_coordinates_iff T x).mp hx').2 hn⟩⟩⟩

namespace CentralTables

open CentralLaws

/-! ## 5. Support for the calibration: the tables' modulus -/

/-- **The validation does not read the modulus** (support; ledger L.encoding): the coefficients
are apart from the tables. -/
theorem validate_modulus (T : Tables) (m : Nat) :
    validate { T with modulus := m } = validate T := rfl

/-- **The strict test does not read the modulus** (support; ledger L.encoding). -/
theorem validateStrict_modulus (T : Tables) (m : Nat) :
    validateStrict { T with modulus := m } = validateStrict T := rfl

/-- **The generated forms do not read the modulus** (support; ledger L.encoding): the seven
generators write integer coefficients, and the modulus enters with the constraints only. -/
theorem forms_modulus (T : Tables) (m : Nat) : Tables.forms { T with modulus := m } = T.forms :=
  rfl

/-! ## 6. Support for the calibration: the affine device at the moduli `1` and `0`

The review of #540, item 2: "Useful later regressions: nonzero constant on empty scope, composite
modulus where nonzero coefficients are nonunits, m=1 and m=0." These are the general facts; the
regressions are fixtures of `CaseTyped.CentralTableCalibration`. They are about congruences of
integers: `Z/m` is treated as no field, and at `m = 0` nothing here models a finite group. -/

/-- **Every congruence holds modulo `1`** (support; ledger L.encoding). -/
theorem eqMod_one (x y : Int) : EqMod 1 x y := by
  show x % (1 : Int) = y % (1 : Int)
  rw [Int.emod_one, Int.emod_one]

/-- **At `m = 1` no term is left** (support; ledger L.encoding): every coefficient is `0` in
`Z/1`. -/
theorem reduceTerms_one : ∀ ts : List (Nat × Int), Form.reduceTerms 1 ts = []
  | [] => rfl
  | p :: ts => by
      rw [Form.reduceTerms_cons_of_eq 1 ts (Int.emod_one p.2)]
      exact reduceTerms_one ts

/-- **At `m = 1` every form is the zero form** (support; ledger L.encoding): its normal form in
`Z/1` has no term and the constant `0`. -/
theorem normal_one (f : Form) : f.normal 1 = Form.zero := by
  show (⟨Form.reduceTerms 1 (Form.mergeTerms f.terms), f.const % (1 : Int)⟩ : Form) = ⟨[], 0⟩
  rw [reduceTerms_one, Int.emod_one]

/-- **At `m = 1` every constraint is the true constraint on the empty scope** (support; ledger
L.encoding): an equality of constraints. -/
theorem constraint_one (f : Form) : f.constraint 1 = ⟨[], [[]]⟩ := by
  show (⟨(f.normal 1).terms.map (fun p => p.1),
    (tuplesBelow ((f.normal 1).terms.map fun _ => 1)).filter fun u =>
      decide (((f.normal 1).const + Form.rowValue (f.normal 1).terms u) % ((1 : Nat) : Int) = 0)⟩ :
        LocalConstraint) = _
  rw [normal_one]
  rfl

/-- **At `m = 1` the seven laws hold of every assignment** (support; ledger L.encoding): of any
tables with the modulus `1`, through #540's `Tables.forms_zeroAt_iff`. -/
theorem laws_of_modulus_one {T : Tables} (h : T.modulus = 1) (a : Nat → Nat) : T.Laws a :=
  (T.forms_zeroAt_iff a).mp fun f _ => by
    show EqMod T.modulus (f.eval a) 0
    rw [h]
    exact eqMod_one _ _

/-- **At `m = 1` a record is `0` at every coordinate** (support; ledger L.encoding). -/
theorem isRecord_modulus_one {T : Tables} (h : T.modulus = 1) (a : Nat → Nat) :
    T.IsRecord a ↔ ∀ i, i < T.coordinates.length → a i = 0 := by
  show (∀ i, i < T.coordinates.length → a i < T.modulus) ↔ _
  rw [h]
  exact forall_congr' fun i => imp_congr_right fun _ => Nat.lt_one_iff

/-- **At `m = 1` one value is admitted** (support; ledger L.encoding): of any tables with the
modulus `1`, the admitted values of the generated system are the value of the record that is `0`
everywhere, and nothing else. Through #540's `Tables.admitted_iff` and `Tables.value_eq_iff`;
admission only, with no pole and no axiom of choice. -/
theorem admitted_modulus_one {T : Tables} (h : T.modulus = 1) (v : Term signature) :
    GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔
      v = T.shape.value fun _ => 0 := by
  have h0 : T.IsRecord fun _ => 0 := (isRecord_modulus_one h _).mpr fun _ _ => rfl
  rw [T.admitted_iff]
  constructor
  · rintro ⟨a, rfl, ha, -⟩
    exact (T.value_eq_iff ha h0).mpr ((isRecord_modulus_one h a).mp ha)
  · rintro rfl
    exact ⟨fun _ => 0, rfl, h0, laws_of_modulus_one h _⟩

/-- **A congruence modulo `0` is an equality of integers** (support; ledger L.encoding; the
review of #540, item 1, "Int.emod semantics"). -/
theorem eqMod_modulus_zero (x y : Int) : EqMod 0 x y ↔ x = y := by
  show x % (0 : Int) = y % (0 : Int) ↔ x = y
  rw [Int.emod_zero, Int.emod_zero]

/-- **At `m = 0` a constraint with a coordinate in its scope holds of no assignment** (support;
ledger L.encoding): #540's `Form.constraint_holds_iff` asks a number below `0` there. -/
theorem not_holds_modulus_zero {f : Form} (hs : (f.constraint 0).scope ≠ []) (a : Nat → Nat) :
    ¬ (f.constraint 0).Holds a := fun h => by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hs
  exact Nat.not_lt_zero _ (((Form.constraint_holds_iff 0 f a).mp h).1 i hi)

/-- **At `m = 0` no coordinate has an allowed value** (support; ledger S0.sorts): every field of
the record's shape has size `0`. -/
theorem size_modulus_zero {T : Tables} (h : T.modulus = 0) {i : Nat}
    (hi : i < T.coordinates.length) : T.shape.size i = 0 :=
  (T.size_shape hi).trans h

/-- **At `m = 0` tables with a coordinate have no record** (support; ledger L.encoding). -/
theorem not_isRecord_modulus_zero {T : Tables} (h : T.modulus = 0) (hc : T.coordinates ≠ [])
    (a : Nat → Nat) : ¬ T.IsRecord a := fun ha =>
  Nat.not_lt_zero _ (h ▸ ha 0 (List.length_pos_iff.mpr hc))

/-- **At `m = 0` tables with a coordinate admit no value** (support; ledger L.encoding): #540's
`Tables.admitted_iff`, there being no record. Admission only; no axiom of choice. -/
theorem not_admitted_modulus_zero {T : Tables} (h : T.modulus = 0) (hc : T.coordinates ≠ [])
    (v : Term signature) : ¬ GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v :=
  fun hv =>
    let ⟨a, _, ha, _⟩ := (T.admitted_iff v).mp hv
    not_isRecord_modulus_zero h hc a ha

/-- **At `m = 0` the guarded behaviour of tables with a coordinate has no member** (support;
ledger G1.rel, given S0.* and L.encoding): #530's `constraintCompiler_emptyField_holds`, at the
first coordinate, whose field has no allowed value; the sort is inhabited all the same. It uses
`Classical.choice`, as #520's existence clause does. -/
theorem no_member_modulus_zero {T : Tables} (h : T.modulus = 0) (hc : T.coordinates ≠ [])
    (o : StableSite) (Φ : RawConstellation signature) :
    ¬ guardedBehaviour T.shape.sort o (T.shape.guards T.constraints) Φ :=
  have hpos : 0 < T.coordinates.length := List.length_pos_iff.mpr hc
  (constraintCompiler_emptyField_holds T.shape T.constraints 0 (T.arity_shape ▸ hpos)
    (size_modulus_zero h hpos)).2 o Φ

/-- **A form that is the zero form over the integers is zero at every assignment, in every
`Z/m`** (support; ledger L.encoding): at the modulus `0` nothing is reduced, so its value is the
integer `0`. -/
theorem zeroAt_of_isZero_zero {f : Form} (h : f.isZero 0 = true) (m : Nat) (a : Nat → Nat) :
    f.ZeroAt m a := by
  have h0 : f.eval a = 0 := (eqMod_modulus_zero _ _).mp (Form.zeroAt_of_isZero h a)
  show EqMod m (f.eval a) 0
  rw [h0]
  exact EqMod.refl m 0

/-- **A span checked over the integers gives the zeros at every modulus** (support; ledger
L.encoding): when #540's check passes at the modulus `0`, each form of `G` is an integer
combination of forms of `F`, so every assignment at which the forms of `F` are zero in `Z/m` is
one at which the forms of `G` are, for every `m`. No division is made, so nothing is asked of
`m`: `Z/m` is treated as no field. -/
theorem zeroAt_of_spanCheck_zero {m : Nat} {a : Nat → Nat} {F G : List Form}
    {certs : List (List (Int × Nat))} (h : Form.spanCheck 0 F G certs = true)
    (hF : ∀ f ∈ F, f.ZeroAt m a) : ∀ g ∈ G, g.ZeroAt m a := by
  intro g hg
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg
  have hlt : j < G.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [List.getElem?_eq_none hle] at hj
    exact nomatch hj
  have hget : G.getD j Form.zero = g := by
    rw [List.getD_eq_getElem?_getD, hj]
    rfl
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hlt)
  rw [hget] at hj'
  refine ((Form.zeroAt_sub_iff m g _ a).mp (zeroAt_of_isZero_zero hj' m a)).trans
    (Form.zeroAt_combine fun p hp => ?_)
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact Form.zeroAt_getD hF q.2

/-- **A form with no coordinate left: its constraint is on the empty scope, true or
unsatisfiable according to its constant** (support; ledger L.encoding; the review of #540,
item 2, "nonzero constant on empty scope"): when the normal form in `Z/m` has no term, the
constraint lists the empty tuple if the form's constant is zero in `Z/m`, and lists nothing
otherwise. Equalities of constraints. -/
theorem constraint_of_terms_nil {m : Nat} {f : Form} (ht : (f.normal m).terms = []) :
    (EqMod m f.const 0 → f.constraint m = ⟨[], [[]]⟩) ∧
      (¬ EqMod m f.const 0 → f.constraint m = ⟨[], []⟩) := by
  have hc : ((f.normal m).const + Form.rowValue [] []) % (m : Int) = f.const % (m : Int) := by
    show (f.const % (m : Int) + 0) % (m : Int) = f.const % (m : Int)
    rw [Int.add_zero, Int.emod_emod]
  have hform : f.constraint m = ⟨[], ([[]] : List (List Nat)).filter fun u =>
      decide (((f.normal m).const + Form.rowValue [] u) % (m : Int) = 0)⟩ := by
    show (⟨(f.normal m).terms.map (fun p => p.1),
      (tuplesBelow ((f.normal m).terms.map fun _ => m)).filter fun u =>
        decide (((f.normal m).const + Form.rowValue (f.normal m).terms u) % (m : Int) = 0)⟩ :
          LocalConstraint) = _
    rw [ht]
    rfl
  constructor
  · intro h0
    rw [hform, List.filter_cons_of_pos (by
      rw [decide_eq_true_iff, hc]
      exact eqMod_zero_iff.mp h0)]
    rfl
  · intro h0
    rw [hform, List.filter_cons_of_neg (by
      rw [decide_eq_true_iff, hc]
      exact fun e => h0 (eqMod_zero_iff.mpr e))]
    rfl

end CentralTables

end TranscendentalSyntax.MLL.CaseTyped
