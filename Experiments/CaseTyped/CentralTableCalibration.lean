import Experiments.CaseTyped.CentralTableProofs
import Experiments.CaseTyped.CentralLawCalibration

/-!
# R_c⁺: the central laws' tables, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the eight fixtures that the specification
`CaseTyped.CentralTables` states, each by its `_holds` theorem: the review of #540's example with
2-cells between different 1-cells and an action that is not trivial (review 6170157907, item
8 (a)), its tables, its counts, its naturality and horizontal instances against H8-15b's equations
written out by hand, its solved form and its admitted values; the fixtures' validity; and the
defective tables. It also states and proves, as its own, the clause on #540's tables at two
objects, the regressions for the affine device that the review's item 2 asks for, and the
example's solved form at every modulus. No module imports it but the calibration
`CaseTyped.CentralFixtureCalibration`, which reads its tables; and no Gate 0 definition, base
target, existing statement or checker changes.

**The numbers, and their standing.** Every number below is [Lean]: a theorem of this module
proves it. None is [computed]: the blind reproduction covers a `Γ` with one object whose 2-cells
are automorphisms, and has no reference for any of these tables. Where a hand analysis had the
number first it is also marked [hand].
- *The example*, at `m = 3` (`fixtureIndiscreteCounts_holds`): 10 coordinates [hand]; 16, 16, 16,
  16, 16, 16 and 32 instances, in all 128 [hand]; 2, 2, 4, 4, 2, 2 and 16 instances whose form is
  not zero [hand]; largest scope 4; 32 distinct forms that are not zero; a compiled family of
  1042 cylinders, the 10 reserve cylinders and 1032 forbidden assignments, not deduplicated.
- *The example's admitted values*: 27, `3^3` [hand] (`indiscrete_admitted_values`,
  `fixtureIndiscreteAdmitted_holds`), through the solved form with three free coordinates
  (`fixtureIndiscreteSolved_holds`).
- *The defective tables* (`fixtureDefective_holds`, `fixtureDefectiveReads_holds`): 12 of the
  672 reads at well-typed indices are of ill-typed unknowns, three of them, each read as the
  literal zero; and 7 of the 128 instances have another form than at the example.
- *The affine device*: `2x = 0` in `Z/4` has 2 rows, a unit coefficient 1; `2x + 2y = 0` in
  `Z/4` has 8 rows of 16; the tables `torsion 4` admit exactly 2 values, the solutions of
  `2z = 0` in `Z/4` [hand], which is no power of 4 (`fixtureNonUnit_holds`). At `m = 1` and at
  `m = 0` the example's compiled family is its 10 reserve cylinders (`fixtureModulusOne_holds`,
  `fixtureModulusZero_holds`). At `m = 2` the example has 26 distinct forms that are not zero,
  where `m = 3` has 32 (`fixtureIndiscreteModulusTwo_holds`).

**What it proves.**
- *(F1) The tables* (`fixtureIndiscreteTables_holds`): the lists as written are the formulas of
  the description, at every modulus.
- *(F2) The counts* (`fixtureIndiscreteCounts_holds`): computed by the kernel on the generated
  lists.
- *(F3) The two families at different 1-cells* (`fixtureIndiscreteNaturality_holds`,
  `fixtureIndiscreteHorizontal_holds`): at each row, the generator reads the unknowns that the
  note's equation names by hand, in order, and the instance's form is the hand form, in `Z/3`.
  *No generated form disagrees with H8-15b's equation*: #540's reading of the roles of `u`, `u′`,
  `w` and `w′` is the note's, on this example.
- *(F4) The solved form and the admitted values* (`fixtureIndiscreteSolved_holds`,
  `fixtureIndiscreteAdmitted_holds`): as #540's fixtures, by certificates that the kernel checks
  (`indiscreteCertificates`, `indiscrete_solved_of_forms`, `indiscrete_forms_of_solved`) and
  `Tables.admitted_classes` at the solved form.
- *(V3) The fixtures' validity* (`fixturesValid_holds`), and the clause on #540's tables at two
  objects, stated here since those tables are its calibration's (`fixtureTwoObjectsValid`,
  `fixtureTwoObjectsValid_holds`): the kernel evaluates the two tests, and (V1) reads them.
- *(V4) The defective tables* (`fixtureDefective_holds`), with a count of the erased reads stated
  here (`fixtureDefectiveReads`, `fixtureDefectiveReads_holds`).
- *The regressions for the affine device* (the review of #540, item 2), each stated here:
  `fixtureConstantOnEmptyScope`, `fixtureNonUnit`, `fixtureModulusOne` and
  `fixtureModulusZero`, with `fixtureIndiscreteModulusTwo`, why the example's modulus is `3`.
- *The example at every modulus* (`fixtureIndiscreteEveryModulus`, stated here): the seven laws
  are one solved form over the integers, read in `Z/m`, by certificates checked at the modulus
  `0`; and the tables `torsion m`, whose laws are `2z = 0` in `Z/m` at every modulus
  (`torsion_laws_iff`).
- *What the example does not exercise* (`fixtureIndiscreteLimits`, stated here): the sign of the
  difference of the two `c` of the naturality law, and the order of the arguments of a composite
  of 1-cells and of a horizontal composite.

**Findings.**
- *(F3) holds at every row.* The hand forms of the sixteen horizontal rows and of the eight
  naturality rows were derived before any evaluation, and the lists of unknowns were then written
  by hand from the same derivation; both agreed with the generators at their first comparison,
  and no row was changed. So the regression finds nothing against #540's reading of the note.
- *The example has two blind spots* (`fixtureIndiscreteLimits_holds`). At the four naturality
  rows whose arrow is no identity, the two `c` of the equation are one unknown, a pair groupoid
  on two points having one arrow between two points: the example checks that they cancel, and
  cannot tell the sign of their difference. #540's fixture 2 reads that difference, at
  2-automorphisms (`CentralLaws.fixtureTwoIncidence`). And `C2` is abelian: at every table of the
  two calibrations the composite of two 1-cells and the horizontal composite of two 2-cells do
  not depend on the order of their arguments, so no fixture exercises that order. A base that
  is not abelian would be a further regression.
- *The example's solved form has only the pivots `1` and `−1`.* It is the same at every modulus
  (`fixtureIndiscreteEveryModulus_holds`): no coefficient is divided by. This is a fact about
  this example; `torsion 4` shows that it is not general, a pivot `2` in `Z/4` giving 2 solutions
  of 4.
- *The defective tables do not only lose a term.* One wrong entry of the action makes 12 reads
  of the 672 ill-typed, in the functor, naturality and horizontal families, and changes the form
  of seven instances. One of the seven, a compositor naturality instance, reads no ill-typed
  unknown: its lookup returns a well-typed arrow, the wrong one. So the validation of the tables
  prevents more than silent zeros.
- *Two of the three ill-typed unknowns read at the defective tables have an identity among their
  indices.* `Normalised` is read on the indices alone, as H8-15b's six equations are; it is
  `WellTyped` that tells a legitimate zero from an erased lookup, and (V2) is stated with both.

**Source contract.** As in `CaseTyped.CentralTables`: the review of #540 (review 6170157907),
item 8 (a), l. 19, for the example; its item 3, l. 9, for the validation; its item 2, l. 7:
"Useful later regressions: nonzero constant on empty scope, composite modulus where nonzero
coefficients are nonunits, m=1 and m=0. Do not assume field rank/nullity for arbitrary modulus";
and its item 1, l. 5: "The general compiler theorem at m=0 is mathematically valid with Int.emod
semantics and zero allowed values per field, but it is NOT a finite model of the group Z/0 ≅ Z."
H8-15 (#58 record 7342327667), §b, ll. 17, 20, 21 and 24; §a, l. 7: "Empty scope with false
constraint generates the all-wildcard guard." #540's calibration, for `CentralLaws.twoObjects`,
`CentralLaws.solvedForms` and its lemmas on equations in `Z/3`.

**What is not claimed.**
- That any of these tables is more than what (V3) says: well-formed, with the strict laws, in
  the presentation of `CaseTyped.CentralTables`.
- Any comparison with pseudofunctors, with the reproduction's total system or with H8-13; that
  the 27 admitted values of the example, or the 2 of `torsion 4`, count anything but the records
  of which the seven supplied laws hold. The readings in brackets marked [hand] are no theorems.
- Anything of H8-15c, and nothing about dependent or higher types, identity types or univalence.
- That the example exercises every convention of the generators: `fixtureIndiscreteLimits` says
  what it does not.
- A count of the example's admitted values at a modulus other than `3`:
  `fixtureIndiscreteEveryModulus` gives the solved form at every modulus, not a list of values.
- That `Z/m` is a field, or a rank or nullity argument: the two solved forms here are read by
  integer combinations, and `torsion 4` is where such an argument would fail.
- A model of a finite group at `m = 0`.
- Minimality of anything.

**Choices made here.**
- *The kernel computes*, by `decide +kernel` or by `rfl`: every count, every equality of normal
  forms, of lists of unknowns, of constraints and of compiled families is a computation on closed
  terms, with no `native_decide` and no axiom beyond `propext` and `Quot.sound`.
- *The certificates of the solved form name instances by their places among the 128*: the
  naturality instances at `(e ⇒ s, ab)`, `(e ⇒ s, ba)` and `(s ⇒ e, ab)`, a vertical instance,
  and three horizontal ones. They were found by hand.
- *The regressions of the review's item 2 are stated in this module*, as the brief asks, and as
  #540's regression at two objects is.
- *`torsion m`*: one object with its identity 1-cell, the 2-cells `C2`, and the fibre one point
  with its identity arrow; so the one coordinate is `z` at the 2-cell that is no identity, and
  the vertical and horizontal laws read `2z = 0`.

**Choice.** Three theorems use `Classical.choice`: `fixtureIndiscreteAdmitted_holds`, through
#520's classification by way of `Tables.admitted_classes`; and the two regressions that state
that a guarded behaviour has no member, `fixtureConstantOnEmptyScope_holds` and
`fixtureModulusZero_holds`, through #530's theorems on an empty relation and on an empty field.
Every other declaration uses at most `propext` and `Quot.sound`: the counts
`indiscrete_admitted_values` and `fixtureNonUnit_holds`, the two families of (F3), (V3), (V4)
and `fixtureIndiscreteEveryModulus_holds` among them.

**Ledger** (plan §4). Scope: base. Calibration: the eight fixtures' proofs (G1.rel), each with
its statement's row, which is now proved; the fixtures stated here with their proofs (G1.rel;
proved); their lemmas (G1.rel, L.encoding; proved); and their data (L.encoding). Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.CentralTableProofs`, for (V1), the lemmas at the moduli `1` and `0` and
the span check over the integers; `CaseTyped.CentralLawCalibration`, for #540's tables at two
objects, `solvedForms` and its lemmas on equations in `Z/3`. No module imports this one but the
calibration `CaseTyped.CentralFixtureCalibration`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralTables

open CentralLaws

/-! ## 1. The example: its tables, and its counts -/

/-- **(F1) The example's tables are the described ones, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; the review of #540, item 8 (a)): `fixtureIndiscreteTables`, at every
modulus, twenty-two equalities of numbers and of lists, each by computation. No axiom. -/
theorem fixtureIndiscreteTables_holds : fixtureIndiscreteTables := fun _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- **(F2) The example, counted, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
the review of #540, item 8 (a)): `fixtureIndiscreteCounts`, each count computed by the kernel on
the generated lists. So the example's 10 coordinates, its 16, 16, 16, 16, 16, 16 and 32
instances, in all 128, of which 2, 2, 4, 4, 2, 2 and 16 have a form that is not zero, its largest
scope 4, its 32 distinct forms that are not zero and the size 1042 of its compiled family are
[Lean]. They have no reference in the reproduction. No axiom of choice. -/
theorem fixtureIndiscreteCounts_holds : fixtureIndiscreteCounts := by
  unfold fixtureIndiscreteCounts
  decide +kernel

/-! ## 2. The two families at different 1-cells -/

/-- **(F3) The naturality family at different 1-cells, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; the review of #540, item 8 (a); H8-15b, l. 20):
`fixtureIndiscreteNaturality`, computed by the kernel: at each of the eight rows the generator's
reading has the hand list of unknowns and the instance has the hand form, in `Z/3`. *The
generated forms agree with H8-15b's equation written out by hand*; nothing is found against
#540's reading. No axiom of choice. -/
theorem fixtureIndiscreteNaturality_holds : fixtureIndiscreteNaturality := by
  unfold fixtureIndiscreteNaturality
  decide +kernel

/-- **(F3) The horizontal family at different 1-cells, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; the review of #540, item 8 (a); H8-15b, l. 24):
`fixtureIndiscreteHorizontal`, computed by the kernel: at each of the sixteen rows the
generator's reading has the hand list of unknowns, `b_w(α_a)` and `t(w′, u′, a)` among them, and
the instance has the hand form, in `Z/3`. *The generated forms agree with H8-15b's equation
written out by hand*; nothing is found against #540's reading. No axiom of choice. -/
theorem fixtureIndiscreteHorizontal_holds : fixtureIndiscreteHorizontal := by
  unfold fixtureIndiscreteHorizontal
  decide +kernel

/-! ## 3. The solved form, and the admitted values -/

/-- **The example's certificates** (calibration; ledger L.encoding): each solved form of the
example as a combination of at most two generated forms, by their places among the 128. In the
order of `indiscreteSolution`: the horizontal instance at `(e ⇒ s, s ⇒ e, a)`; the vertical
instance at `(e ⇒ s, s ⇒ e, a)`; the two naturality instances at `e ⇒ s`; the horizontal
instance at the identity of `s` and `e ⇒ s`, at `a`; the horizontal instance at `e ⇒ s` and the
identity of `s`, at `b`, with the naturality instance at `(s ⇒ e, ab)`; the naturality instance
at `(e ⇒ s, ab)`; and that at `(s ⇒ e, ab)`. The multiplier `2` is `−1` in `Z/3`. Found by
hand, and checked by `indiscrete_solved_of_forms`. -/
def indiscreteCertificates : List (List (Int × Nat)) :=
  [[(1, 108)], [(2, 52)], [(1, 38), (1, 37)], [(2, 122)], [(2, 111), (1, 41)], [(2, 37)],
    [(2, 41)]]

/-- **At the example, the solved forms are combinations of the generated forms** (calibration;
ledger L.encoding): an equality of normal forms for each, computed by the kernel. -/
theorem indiscrete_solved_of_forms :
    Form.spanCheck 3 (indiscrete 3).forms (solvedForms indiscreteSolution)
      indiscreteCertificates = true := by
  decide +kernel

/-- **At the example, every generated form is a combination of the solved forms** (calibration;
ledger L.encoding): substituting the solved form in each of the 128 forms gives the zero form in
`Z/3`, computed by the kernel. -/
theorem indiscrete_forms_of_solved :
    Form.spanCheck 3 (solvedForms indiscreteSolution) (indiscrete 3).forms
      ((indiscrete 3).forms.map (Form.reduction (indiscreteSolution.map fun p => p.1))) =
        true := by
  decide +kernel

/-- **A coordinate equal to twice one coordinate plus twice another, in `Z/3`** (calibration;
ledger L.encoding): between numbers below 3, by the 27 cases. -/
theorem eqMod_three_twoDoubles : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → ∀ z : Nat, z < 3 →
    (EqMod 3 (x : Int) (0 + (2 * (y : Int) + (2 * (z : Int) + 0))) ↔
      x = (2 * y + 2 * z) % 3) := by
  decide

/-- **A coordinate equal to the sum of two others plus twice a third, in `Z/3`** (calibration;
ledger L.encoding): by the 81 cases. -/
theorem eqMod_three_sumDouble : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → ∀ z : Nat, z < 3 →
    ∀ w : Nat, w < 3 →
      (EqMod 3 (x : Int) (0 + (1 * (y : Int) + (1 * (z : Int) + (2 * (w : Int) + 0)))) ↔
        x = (y + z + 2 * w) % 3) := by
  decide +kernel

/-- **At the example, the seven laws are the solved form** (calibration; ledger G1.rel, given
S0.* and L.encoding), at every assignment, in `Z/3`: the generated forms and the solved forms are
combinations of each other, so they are zero at the same assignments
(`Form.zeroAt_of_spanCheck`), and the generated forms are zero iff the laws hold
(`Tables.forms_zeroAt_iff`). -/
theorem indiscrete_laws_iff (a : Nat → Nat) :
    (indiscrete 3).Laws a ↔ ∀ p ∈ indiscreteSolution, EqMod 3 (a p.1) (p.2.eval a) :=
  ((indiscrete 3).forms_zeroAt_iff a).symm.trans
    (Iff.trans ⟨Form.zeroAt_of_spanCheck indiscrete_solved_of_forms,
        Form.zeroAt_of_spanCheck indiscrete_forms_of_solved⟩
      (solvedForms_zeroAt_iff 3 indiscreteSolution a))

/-- **At the example, the seven laws of a record are seven equations between numbers below 3**
(calibration; ledger G1.rel, given S0.* and L.encoding). -/
theorem indiscrete_records_iff {a : Nat → Nat} (ha : (indiscrete 3).IsRecord a) :
    (indiscrete 3).Laws a ↔
      a 0 = (2 * a 6 + 2 * a 8) % 3 ∧ a 1 = (2 * a 6 + 2 * a 8) % 3 ∧ a 3 = (2 * a 2) % 3 ∧
        a 4 = (a 2 + a 6 + 2 * a 8) % 3 ∧ a 5 = (a 2 + a 6 + 2 * a 8) % 3 ∧
        a 7 = (a 2 + a 6) % 3 ∧ a 9 = (2 * a 2 + a 8) % 3 := by
  have r : ∀ i, i < 10 → a i < 3 := fun i hi =>
    ha i (by rw [fixtureIndiscreteCounts_holds.2.1]; exact hi)
  have c0 := eqMod_three_twoDoubles _ (r 0 (by decide)) _ (r 6 (by decide)) _ (r 8 (by decide))
  have c1 := eqMod_three_twoDoubles _ (r 1 (by decide)) _ (r 6 (by decide)) _ (r 8 (by decide))
  have c3 := eqMod_three_double _ (r 3 (by decide)) _ (r 2 (by decide))
  have c4 := eqMod_three_sumDouble _ (r 4 (by decide)) _ (r 2 (by decide)) _ (r 6 (by decide)) _
    (r 8 (by decide))
  have c5 := eqMod_three_sumDouble _ (r 5 (by decide)) _ (r 2 (by decide)) _ (r 6 (by decide)) _
    (r 8 (by decide))
  have c7 := eqMod_three_sum _ (r 7 (by decide)) _ (r 2 (by decide)) _ (r 6 (by decide))
  have c9 := eqMod_three_doublePlus _ (r 9 (by decide)) _ (r 2 (by decide)) _ (r 8 (by decide))
  rw [indiscrete_laws_iff]
  show (∀ p ∈ [((0 : Nat), (⟨[(6, 2), (8, 2)], 0⟩ : Form)), (1, ⟨[(6, 2), (8, 2)], 0⟩),
    (3, ⟨[(2, 2)], 0⟩), (4, ⟨[(2, 1), (6, 1), (8, 2)], 0⟩), (5, ⟨[(2, 1), (6, 1), (8, 2)], 0⟩),
    (7, ⟨[(2, 1), (6, 1)], 0⟩), (9, ⟨[(2, 2), (8, 1)], 0⟩)],
      EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun ⟨h0, h1, h3, h4, h5, h7, h9, _⟩ =>
      ⟨c0.mp h0, c1.mp h1, c3.mp h3, c4.mp h4, c5.mp h5, c7.mp h7, c9.mp h9⟩,
    fun ⟨h0, h1, h3, h4, h5, h7, h9⟩ =>
      ⟨c0.mpr h0, c1.mpr h1, c3.mpr h3, c4.mpr h4, c5.mpr h5, c7.mpr h7, c9.mpr h9,
        fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **(F4) The example, solved, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureIndiscreteSolved`. The first three clauses are computed by the kernel; the
fourth is `indiscrete_laws_iff`, and the fifth `indiscrete_records_iff`. So the solved form of
the example, with its three free coordinates, is [Lean]. No axiom of choice. -/
theorem fixtureIndiscreteSolved_holds : fixtureIndiscreteSolved := by
  unfold fixtureIndiscreteSolved
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, indiscrete_laws_iff,
    fun _ ha => indiscrete_records_iff ha⟩

/-- **The record of a choice of the three free coordinates at the example** (calibration; ledger
L.encoding): the ten coordinates that the solved form gives. -/
def indiscreteRecord (u : List Nat) : Nat → Nat := fun i =>
  [(2 * u.getD 1 0 + 2 * u.getD 2 0) % 3, (2 * u.getD 1 0 + 2 * u.getD 2 0) % 3, u.getD 0 0,
    (2 * u.getD 0 0) % 3, (u.getD 0 0 + u.getD 1 0 + 2 * u.getD 2 0) % 3,
    (u.getD 0 0 + u.getD 1 0 + 2 * u.getD 2 0) % 3, u.getD 1 0, (u.getD 0 0 + u.getD 1 0) % 3,
    u.getD 2 0, (2 * u.getD 0 0 + u.getD 2 0) % 3].getD i 0

/-- **The 27 records of the example's solved form** (calibration; ledger L.encoding): at each
choice of three numbers below 3, the record has the chosen values at the free coordinates, is in
range, and satisfies the seven equations; by the 27 cases, computed by the kernel. -/
theorem indiscreteRecord_spec : ∀ u ∈ tuplesBelow [3, 3, 3],
    indiscreteFree.map (indiscreteRecord u) = u ∧ (∀ i, i < 10 → indiscreteRecord u i < 3) ∧
      indiscreteRecord u 0 = (2 * indiscreteRecord u 6 + 2 * indiscreteRecord u 8) % 3 ∧
      indiscreteRecord u 1 = (2 * indiscreteRecord u 6 + 2 * indiscreteRecord u 8) % 3 ∧
      indiscreteRecord u 3 = (2 * indiscreteRecord u 2) % 3 ∧
      indiscreteRecord u 4 =
        (indiscreteRecord u 2 + indiscreteRecord u 6 + 2 * indiscreteRecord u 8) % 3 ∧
      indiscreteRecord u 5 =
        (indiscreteRecord u 2 + indiscreteRecord u 6 + 2 * indiscreteRecord u 8) % 3 ∧
      indiscreteRecord u 7 = (indiscreteRecord u 2 + indiscreteRecord u 6) % 3 ∧
      indiscreteRecord u 9 = (2 * indiscreteRecord u 2 + indiscreteRecord u 8) % 3 := by
  decide +kernel

/-- **The example's free coordinates are coordinates** (calibration; ledger L.encoding). -/
theorem indiscrete_free_lt : ∀ i ∈ indiscreteFree, i < (indiscrete 3).coordinates.length := by
  rw [fixtureIndiscreteCounts_holds.2.1]
  decide

/-- **The 27 records of the example's solved form satisfy the seven laws** (calibration; ledger
G1.rel, given S0.* and L.encoding): `indiscreteRecord_spec`, read through
`indiscrete_records_iff`. -/
theorem indiscrete_record_laws :
    ∀ u ∈ tuplesBelow (indiscreteFree.map fun _ => (indiscrete 3).modulus),
      indiscreteFree.map (indiscreteRecord u) = u ∧
        (indiscrete 3).IsRecord (indiscreteRecord u) ∧
        (indiscrete 3).Laws (indiscreteRecord u) := fun u hu => by
  obtain ⟨h₁, h₂, h₃⟩ := indiscreteRecord_spec u hu
  have hr : (indiscrete 3).IsRecord (indiscreteRecord u) := fun i hi =>
    h₂ i (by rw [← fixtureIndiscreteCounts_holds.2.1]; exact hi)
  exact ⟨h₁, hr, (indiscrete_records_iff hr).mpr h₃⟩

/-- **A record of which the example's laws hold is the record of its own three free
coordinates** (calibration; ledger G1.rel, given S0.* and L.encoding), at each of the ten
coordinates. -/
theorem indiscrete_record_cover : ∀ a : Nat → Nat, (indiscrete 3).IsRecord a →
    (indiscrete 3).Laws a → ∀ i, i < (indiscrete 3).coordinates.length →
      a i = indiscreteRecord (indiscreteFree.map a) i :=
  fun a ha hl i hi => by
    obtain ⟨h0, h1, h3, h4, h5, h7, h9⟩ := (indiscrete_records_iff ha).mp hl
    rw [fixtureIndiscreteCounts_holds.2.1] at hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => rfl
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => rfl
    | 7, _ => exact h7
    | 8, _ => rfl
    | 9, _ => exact h9
    | i + 10, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 10 i))

/-- **The example admits exactly 27 values** (calibration; ledger G1.rel, given S0.* and
L.encoding): the first clause of `fixtureIndiscreteAdmitted`, by `Tables.admitted_values` at the
solved form. *Admission* only: no pole, and no axiom of choice. -/
theorem indiscrete_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 27 ∧
      ∀ v, GuardAdmitted (indiscrete 3).shape.sort
        ((indiscrete 3).shape.guards (indiscrete 3).constraints) v ↔ v ∈ L :=
  have h := (indiscrete 3).admitted_values indiscreteFree indiscreteRecord indiscrete_free_lt
    indiscrete_record_laws indiscrete_record_cover
  ⟨_, h.1, (List.length_map _).trans (by decide +kernel), h.2⟩

/-- **(F4) The example's admitted records, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureIndiscreteAdmitted`, by `Tables.admitted_classes` at the solved form: the 27
records of `indiscreteRecord_spec` satisfy the laws (`indiscrete_record_laws`), and every record
of which the laws hold is the record of its own three free coordinates
(`indiscrete_record_cover`). So the example's 27 admitted values are [Lean]; no assignment is
enumerated beyond the 27 choices. The classes of members are #520's classification, through
#530, #535 and #540, and use `Classical.choice`, as it does; the count alone is
`indiscrete_admitted_values`, which does not. -/
theorem fixtureIndiscreteAdmitted_holds : fixtureIndiscreteAdmitted := by
  obtain ⟨L, hnodup, hlength, hadm, hcls⟩ := (indiscrete 3).admitted_classes indiscreteFree
    indiscreteRecord indiscrete_free_lt indiscrete_record_laws indiscrete_record_cover
  exact ⟨L, hnodup, hlength.trans (by decide +kernel), hadm, hcls⟩

/-! ## 4. The fixtures are well-formed, and satisfy the strict laws (V3) -/

/-- **(V3) The fixtures are well-formed and satisfy the strict laws, proved** (calibration;
ledger G1.rel, given L.encoding; the review of #540, item 3): `fixturesValid`. The kernel
evaluates the validation and the strict test at `CentralLaws.fixtureOne`, at
`CentralLaws.fixtureTwo` and at the example with `m = 3`; (V1) reads the two tests
(`validate_iff`, `validateStrict_iff`); and the tests do not read the modulus
(`validate_modulus`, `validateStrict_modulus`), which gives the example at every modulus. No
axiom of choice. -/
theorem fixturesValid_holds : fixturesValid := by
  have h₁ : validate fixtureOne = true ∧ validateStrict fixtureOne = true := by decide +kernel
  have h₂ : validate fixtureTwo = true ∧ validateStrict fixtureTwo = true := by decide +kernel
  have h₃ : validate (indiscrete 3) = true ∧ validateStrict (indiscrete 3) = true := by
    decide +kernel
  refine ⟨⟨(validate_iff _).mp h₁.1, (validateStrict_iff _).mp h₁.2⟩,
    ⟨(validate_iff _).mp h₂.1, (validateStrict_iff _).mp h₂.2⟩, fun m => ?_⟩
  have hv : validate (indiscrete m) = true := (validate_modulus (indiscrete 3) m).trans h₃.1
  have hs : validateStrict (indiscrete m) = true :=
    (validateStrict_modulus (indiscrete 3) m).trans h₃.2
  exact ⟨(validate_iff _).mp hv, (validateStrict_iff _).mp hs⟩

/-- **(V3) #540's tables at two objects are well-formed and satisfy the strict laws**
(calibration; ledger G1.rel, given L.encoding; the review of #540, item 3): the fourth clause of
(V3), stated here because `CentralLaws.twoObjects` is defined in #540's calibration, which the
specification cannot import. Two objects with identities only, and the fibres `BC2` and `BC3`:
the entries at pairs of cells of two fibres are fillers in range, and nothing is asked of them. -/
def fixtureTwoObjectsValid : Prop := WellFormed twoObjects ∧ StrictLaws twoObjects

/-- **(V3) #540's tables at two objects are well-formed and satisfy the strict laws, proved**
(calibration; ledger G1.rel, given L.encoding): `fixtureTwoObjectsValid`, by the kernel's
evaluation of the two tests and (V1). No axiom of choice. -/
theorem fixtureTwoObjectsValid_holds : fixtureTwoObjectsValid :=
  have h : validate twoObjects = true ∧ validateStrict twoObjects = true := by decide +kernel
  ⟨(validate_iff _).mp h.1, (validateStrict_iff _).mp h.2⟩

/-! ## 5. Defective tables (V4) -/

/-- **(V4) A defective table is rejected, and what it would erase, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding; the review of #540, item 3): `fixtureDefective`. The clauses on
lists, forms and normal forms are computed by the kernel; that the tables are not well-formed is
the validation's `false` read through (V1); and that #535's validation and checked compiler
accept the generated system is #540's (T1), `centralLaws_wellScoped_holds`, which holds of any
tables. So the record's scopes are valid where the tables are not: the two validations are
apart. No axiom of choice. -/
theorem fixtureDefective_holds : fixtureDefective := by
  have hv : validate defective = false := by decide +kernel
  have hws := centralLaws_wellScoped_holds defective
  unfold fixtureDefective
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, hv,
    fun h => Bool.noConfusion (((validate_iff _).mpr h).symm.trans hv),
    by decide +kernel, by decide +kernel, hws.2.2.2.2.2.1, hws.2.2.2.2.2.2,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **How much the defective tables change** (calibration; ledger G1.rel, given S0.* and
L.encoding; the review of #540, item 3), stated here: at `defective`, *equalities of numbers and
of lists*, each to be computed by the kernel.
- The instances read 672 unknowns at well-typed indices, and 12 of the reads are of unknowns
  that are not well-typed [Lean]; at the example none is, as `centralTables_noSilentZero` says of
  well-formed tables.
- The 12 are reads of three unknowns, `c(ab, bb)`, `c(ab, ab)` and `c(aa, ab)`, each a pair of
  arrows that is not composable. None is a coordinate, and each reads as the literal zero.
- Two of the three have an identity among their indices, and are ill-typed all the same:
  `Normalised` is read on the indices alone, and it is `WellTyped` that tells a legitimate zero
  from an erased lookup.
- Seven instances have another form than at the example, in `Z/3`, by their places among the
  128: two functor, two naturality, one compositor naturality and two horizontal instances.
- *One of the seven reads no ill-typed unknown*: the compositor naturality instance at
  `(s, s, ab)` reads `b_s(A_s ab)` as `b_s(ab)`, a coordinate, where the example reads
  `b_s(ba)`. So a malformed lookup can also return a well-typed unknown that is the wrong one;
  no zero is involved, and only the validation of the tables sees it. A defect can so strengthen
  a constraint as well as lose a term: no inclusion between the two systems' admitted values is
  stated.

New numbers [Lean], with no reference. -/
def fixtureDefectiveReads : Prop :=
  ((readings defective).flatMap Reading.unknowns).length = 672 ∧
  (((readings defective).flatMap Reading.unknowns).filter fun x =>
    !decide (WellTyped defective x)).length = 12 ∧
  (((readings (indiscrete 3)).flatMap Reading.unknowns).filter fun x =>
    !decide (WellTyped (indiscrete 3) x)).length = 0 ∧
  (((readings defective).flatMap Reading.unknowns).filter fun x =>
    !decide (WellTyped defective x)).eraseDups = [.c 1 3, .c 1 1, .c 0 1] ∧
  (∀ x ∈ [Unknown.c 1 3, .c 1 1, .c 0 1],
    x ∉ defective.coordinates ∧ defective.read x = Form.zero) ∧
  (Normalised defective (.c 1 3) ∧ ¬ Normalised defective (.c 1 1) ∧
    Normalised defective (.c 0 1)) ∧
  ((defective.forms.zip (indiscrete 3).forms).zipIdx.filter fun p =>
    decide (p.1.1.normal 3 ≠ p.1.2.normal 3)).map (fun p => p.2) =
      [26, 29, 37, 41, 77, 114, 117] ∧
  (∀ x ∈ (compositorReading defective 1 1 1).unknowns, WellTyped defective x) ∧
  (compositorReading defective 1 1 1).unknowns =
    [.b 0 1, .b 1 1, .b 1 1, .t 1 1 0, .t 1 1 1] ∧
  (compositorReading (indiscrete 3) 1 1 1).unknowns =
    [.b 0 1, .b 1 1, .b 1 2, .t 1 1 0, .t 1 1 1]

/-- **How much the defective tables change, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureDefectiveReads`, computed by the kernel. No axiom of choice. -/
theorem fixtureDefectiveReads_holds : fixtureDefectiveReads := by
  unfold fixtureDefectiveReads
  decide +kernel

/-! ## 6. Regressions for the affine device (the review of #540, item 2)

"Useful later regressions: nonzero constant on empty scope, composite modulus where nonzero
coefficients are nonunits, m=1 and m=0. Do not assume field rank/nullity for arbitrary modulus."
Each is stated here, and says which equality it proves. -/

/-- **A form with a constant and no coordinate left** (calibration; ledger L.encoding):
`x − x + 1`. Its two terms are one slot with the coefficient zero, so aliasing leaves no
coordinate, and the constant is `1`. -/
def constantForm : Form := ⟨[(0, 1), (0, -1)], 1⟩

/-- **A nonzero constant on an empty scope** (calibration; ledger G1.rel, given S0.* and
L.encoding; the review of #540, item 2, "nonzero constant on empty scope"; H8-15a, l. 7: "Empty
scope with false constraint generates the all-wildcard guard"), stated here.
- The normal form of `x − x + 1` in `Z/3` has no term and the constant `1`, and its constraint
  is the one with the empty scope and no allowed row: *equalities of forms and of constraints*.
  With the constant `3`, which is zero in `Z/3`, the constraint on the empty scope lists the
  empty tuple.
- So of every form and every modulus: with no coordinate left, the constraint is the true one or
  the unsatisfiable one on the empty scope, according to the constant in `Z/m`.
- *What it compiles to*: at every shape, added to any system, exactly the all-wildcard cylinder,
  *as lists*; on one field of `Z/3` the family is that field's reserve cylinder and the
  all-wildcard cylinder. #535's checked compiler accepts it: an empty scope is well-scoped.
- *That system, on one field of `Z/3`, admits nothing*, and at every site its guarded behaviour
  has no member, although the sort is inhabited: *admission*, then #520's existence clause. The
  equality of compiled families is at every shape; these two clauses are at that one.

The generators of the seven laws write no constant, so this is a regression of the device and
of no table. -/
def fixtureConstantOnEmptyScope : Prop :=
  constantForm.normal 3 = ⟨[], 1⟩ ∧
  constantForm.constraint 3 = ⟨[], []⟩ ∧
  (⟨[(0, 1), (0, -1)], 3⟩ : Form).constraint 3 = ⟨[], [[]]⟩ ∧
  (∀ (m : Nat) (f : Form), (f.normal m).terms = [] →
    (EqMod m f.const 0 → f.constraint m = ⟨[], [[]]⟩) ∧
    (¬ EqMod m f.const 0 → f.constraint m = ⟨[], []⟩)) ∧
  (∀ (S : RecordShape) (cs : List LocalConstraint),
    S.compile (cs ++ [constantForm.constraint 3]) = S.compile cs ++ [S.wildCylinder]) ∧
  (uniformShape 3 1).compile [constantForm.constraint 3] =
    (uniformShape 3 1).reserveCylinders ++ [(uniformShape 3 1).wildCylinder] ∧
  (uniformShape 3 1).compileChecked [constantForm.constraint 3] =
    .ok ((uniformShape 3 1).compile [constantForm.constraint 3]) ∧
  (∀ v, ¬ GuardAdmitted (uniformShape 3 1).sort
    ((uniformShape 3 1).guards [constantForm.constraint 3]) v) ∧
  ∀ (o : StableSite) (Φ : RawConstellation signature),
    ¬ guardedBehaviour (uniformShape 3 1).sort o
      ((uniformShape 3 1).guards [constantForm.constraint 3]) Φ

/-- **A nonzero constant on an empty scope, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureConstantOnEmptyScope`. The constraints are `constraint_of_terms_nil`; the
compiled family is #530's `constraintCompiler_emptyScope_holds`; and nothing is admitted by
#530's `constraintCompiler_emptyRelation_holds`, whose clause on members uses
`Classical.choice`, as #520's does. -/
theorem fixtureConstantOnEmptyScope_holds : fixtureConstantOnEmptyScope := by
  have hc : constantForm.constraint 3 = ⟨[], []⟩ :=
    (constraint_of_terms_nil (m := 3) (f := constantForm) (by decide +kernel)).2
      (by decide +kernel)
  have hws : ∀ c ∈ [constantForm.constraint 3], c.WellScoped (uniformShape 3 1) := by
    intro c hc' i hi
    rw [List.mem_singleton.mp hc', hc] at hi
    exact absurd hi List.not_mem_nil
  have hnone := constraintCompiler_emptyRelation_holds (uniformShape 3 1)
    [constantForm.constraint 3] (constantForm.constraint 3) hws (List.mem_singleton.mpr rfl)
    (by rw [hc])
  refine ⟨by decide +kernel, hc,
    (constraint_of_terms_nil (m := 3) (f := ⟨[(0, 1), (0, -1)], 3⟩) (by decide +kernel)).1
      (by decide +kernel),
    fun _ _ ht => constraint_of_terms_nil ht, fun S cs => ?_, ?_,
    (RecordShape.compileChecked_eq_ok_iff _ _ _).mpr ⟨hws, rfl⟩, hnone.2.1, hnone.2.2⟩
  · exact (constraintCompiler_emptyScope_holds S cs (constantForm.constraint 3)
      (by rw [hc])).2.1 (by rw [hc]; exact List.not_mem_nil)
  · rw [hc]
    rfl

/-- **Tables whose laws are `2z = 0`** (calibration; ledger L.encoding), at the modulus `m`: one
object and its identity 1-cell; two 2-cells, the identity `0` and `1`, composed as `C2` both
ways; and the fibre one point with its identity arrow, every component that arrow. The one
coordinate is `z_1`, and the vertical and horizontal laws at `(1, 1)` read `2 z_1 = 0`, the
composite being the identity. -/
def torsion (m : Nat) : Tables where
  modulus := m
  cells1 := 1
  cells2 := 2
  points := 1
  arrows := 1
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0, 0]
  targets2 := [0, 0]
  identities2 := [0]
  verticals := [[0, 1], [1, 0]]
  horizontals := [[0, 1], [1, 0]]
  bases := [0]
  sources := [0]
  targets := [0]
  identities := [0]
  composites := [[0]]
  pointImages := [[0]]
  arrowImages := [[0]]
  components := [[0], [0]]

/-- **At `torsion`, the form `2z` is a generated form** (calibration; ledger L.encoding): the
horizontal instance at `(1, 1)`, over the integers. -/
theorem torsion_double_of_forms :
    Form.spanCheck 0 (torsion 0).forms [⟨[(0, 2)], 0⟩] [[(1, 13)]] = true := by
  decide +kernel

/-- **At `torsion`, every generated form is an integer multiple of `2z`** (calibration; ledger
L.encoding): the multiplier is half the form's coefficient at `z`, over the integers. -/
theorem torsion_forms_of_double :
    Form.spanCheck 0 [⟨[(0, 2)], 0⟩] (torsion 0).forms
      ((torsion 0).forms.map fun g => [(g.coeff 0 / 2, 0)]) = true := by
  decide +kernel

/-- **At `torsion`, the seven laws are `2z = 0`, at every modulus** (calibration; ledger G1.rel,
given S0.* and L.encoding): in `Z/m`, of every assignment. The generated forms and `2z` are
integer combinations of each other, so no division is made
(`zeroAt_of_spanCheck_zero`). -/
theorem torsion_laws_iff (m : Nat) (a : Nat → Nat) :
    (torsion m).Laws a ↔ EqMod m (2 * (a 0 : Int)) 0 := by
  have hforms : (torsion m).forms = (torsion 0).forms := forms_modulus (torsion 0) m
  have h := (torsion m).forms_zeroAt_iff a
  rw [hforms] at h
  refine h.symm.trans (Iff.trans ⟨zeroAt_of_spanCheck_zero torsion_double_of_forms,
    zeroAt_of_spanCheck_zero torsion_forms_of_double⟩ ?_)
  rw [List.forall_mem_singleton]
  show EqMod m (0 + (2 * (a 0 : Int) + 0)) 0 ↔ _
  rw [Int.zero_add, Int.add_zero]

/-- **In `Z/4`, `2x = 0` at `0` and at `2`** (calibration; ledger L.encoding), among the numbers
below 4. -/
theorem eqMod_four_double : ∀ x : Nat, x < 4 → (EqMod 4 (2 * (x : Int)) 0 ↔ x = 0 ∨ x = 2) := by
  decide

/-- **No power of 4 is 2** (calibration; ledger L.encoding). -/
theorem four_pow_ne_two : ∀ k : Nat, 4 ^ k ≠ 2
  | 0 => by decide
  | k + 1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 4)
      (Nat.le_mul_of_pos_left 4 (Nat.pow_pos (by decide))))

/-- **A composite modulus with a coefficient that is no unit** (calibration; ledger G1.rel, given
S0.* and L.encoding; the review of #540, item 2: "composite modulus where nonzero coefficients
are nonunits … Do not assume field rank/nullity for arbitrary modulus"), stated here.
- *The device*, at `m = 4`: the constraint of `2x` keeps `x` in its scope and lists two rows,
  `0` and `2`, where those of `x` and of `3x`, whose coefficients are units, list one. *Equalities
  of constraints.* `x` and `3x` have one relation and two normal forms: a normal form is no
  least defining equation. `2x + 1` has `x` in its scope and no row: unsatisfiable, and not on
  the empty scope. `4x` has the empty scope. And `2x + 2y` lists 8 rows of the 16.
- *Tables*, `torsion 4`: one coordinate; 14 instances, two of them not the zero form, the
  vertical and the horizontal instance at `(1, 1)`, each with the normal form `2z`; a compiled
  family of 5 cylinders, the reserve cylinder and the two forbidden values of each. The tables
  are well-formed and satisfy the strict laws.
- At every modulus, the seven laws of `torsion m` are `2z = 0` in `Z/m`; of a record at `m = 4`,
  `z = 0` or `z = 2`.
- *`torsion 4` admits exactly 2 values* [Lean], listed without repetition, and 2 is no power of
  4. So the number of admitted records is not `m` to the number of free coordinates: no rank or
  nullity argument counts them. [hand: they are the elements of order dividing 2 in `Z/4`.]

*Admission* in the last clause, with no pole and no axiom of choice. -/
def fixtureNonUnit : Prop :=
  (⟨[(0, 2)], 0⟩ : Form).constraint 4 = ⟨[0], [[0], [2]]⟩ ∧
  (⟨[(0, 1)], 0⟩ : Form).constraint 4 = ⟨[0], [[0]]⟩ ∧
  (⟨[(0, 3)], 0⟩ : Form).constraint 4 = ⟨[0], [[0]]⟩ ∧
  (⟨[(0, 1)], 0⟩ : Form).normal 4 ≠ (⟨[(0, 3)], 0⟩ : Form).normal 4 ∧
  (⟨[(0, 2)], 1⟩ : Form).constraint 4 = ⟨[0], []⟩ ∧
  (⟨[(0, 4)], 0⟩ : Form).constraint 4 = ⟨[], [[]]⟩ ∧
  ((⟨[(0, 2), (1, 2)], 0⟩ : Form).constraint 4).allowed.length = 8 ∧
  (torsion 4).coordinates = [.z 1 0] ∧
  (torsion 4).instanceCounts = [1, 1, 2, 4, 1, 1, 4] ∧
  (torsion 4).nonzeroCounts = [0, 0, 0, 1, 0, 0, 1] ∧
  ((torsion 4).verticalForm 1 1 0).normal 4 = ⟨[(0, 2)], 0⟩ ∧
  ((torsion 4).horizontalForm 1 1 0).normal 4 = ⟨[(0, 2)], 0⟩ ∧
  ((torsion 4).shape.compile (torsion 4).constraints).length = 5 ∧
  (WellFormed (torsion 4) ∧ StrictLaws (torsion 4)) ∧
  (∀ (m : Nat) (a : Nat → Nat), (torsion m).Laws a ↔ EqMod m (2 * (a 0 : Int)) 0) ∧
  (∀ a : Nat → Nat, (torsion 4).IsRecord a → ((torsion 4).Laws a ↔ a 0 = 0 ∨ a 0 = 2)) ∧
  (∀ k : Nat, 4 ^ k ≠ 2) ∧
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 2 ∧
    ∀ v, GuardAdmitted (torsion 4).shape.sort
      ((torsion 4).shape.guards (torsion 4).constraints) v ↔ v ∈ L

/-- **A composite modulus with a coefficient that is no unit, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding): `fixtureNonUnit`. The constraints and the counts are
computed by the kernel; the laws are `torsion_laws_iff`; and the two admitted values are those
of the records that are `0` and `2` at the one coordinate, by #540's `Tables.admitted_iff` and
`Tables.value_eq_iff`. No axiom of choice. -/
theorem fixtureNonUnit_holds : fixtureNonUnit := by
  have hlen : (torsion 4).coordinates.length = 1 := by decide +kernel
  have hvalid : validate (torsion 4) = true ∧ validateStrict (torsion 4) = true := by
    decide +kernel
  have hrec : ∀ a : Nat → Nat, (torsion 4).IsRecord a →
      ((torsion 4).Laws a ↔ a 0 = 0 ∨ a 0 = 2) := fun a ha =>
    (torsion_laws_iff 4 a).trans (eqMod_four_double _ (ha 0 (by rw [hlen]; decide)))
  have hk : ∀ k : Nat, k < 4 → (torsion 4).IsRecord fun _ => k := fun k hk _ _ => hk
  have h0 := hk 0 (by decide)
  have h2 := hk 2 (by decide)
  have hval : ∀ (a : Nat → Nat) (k : Nat), (torsion 4).IsRecord a → k < 4 → a 0 = k →
      (torsion 4).shape.value a = (torsion 4).shape.value fun _ => k := fun a k ha hk' e =>
    ((torsion 4).value_eq_iff ha (hk k hk')).mpr fun i hi => by
      rw [hlen] at hi
      rw [Nat.lt_one_iff.mp hi]
      exact e
  refine ⟨rfl, rfl, rfl, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨(validate_iff _).mp hvalid.1, (validateStrict_iff _).mp hvalid.2⟩,
    torsion_laws_iff, hrec, four_pow_ne_two,
    [(torsion 4).shape.value fun _ => 0, (torsion 4).shape.value fun _ => 2], ?_, rfl,
    fun v => ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hmem => ?_, List.nodup_cons.mpr
      ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    have he := ((torsion 4).value_eq_iff h0 h2).mp (List.mem_singleton.mp hmem) 0
      (by rw [hlen]; decide)
    exact absurd he (by decide)
  · rw [(torsion 4).admitted_iff]
    constructor
    · rintro ⟨a, rfl, ha, hl⟩
      rcases (hrec a ha).mp hl with e | e
      · exact List.mem_cons.mpr (.inl (hval a 0 ha (by decide) e))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (hval a 2 ha (by decide) e)))
    · intro hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨fun _ => 0, rfl, h0, (hrec _ h0).mpr (.inl rfl)⟩
      · rw [List.mem_singleton.mp hv]
        exact ⟨fun _ => 2, rfl, h2, (hrec _ h2).mpr (.inr rfl)⟩

/-- **The modulus `1`** (calibration; ledger G1.rel, given S0.* and L.encoding; the review of
#540, item 2, "m=1"), stated here.
- Every congruence holds; *every form is the zero form*, an equality of forms; and *every
  constraint is the true constraint on the empty scope*, an equality of constraints: every scope
  is empty.
- Of any tables with the modulus `1`: the seven laws hold of every assignment; a record is `0`
  at every coordinate; and *exactly one value is admitted*, the value of that record. So there
  is one record, whatever the tables.
- At the example with `m = 1`: no instance has a form that is not zero, the largest scope is
  `0`, there is no distinct form, and the compiled family is the 10 reserve cylinders.

`Z/1` is the trivial group, and the reading as records over it holds. *Admission* in the
admitted value, with no pole and no axiom of choice. -/
def fixtureModulusOne : Prop :=
  (∀ x y : Int, EqMod 1 x y) ∧
  (∀ f : Form, f.normal 1 = Form.zero) ∧
  (∀ f : Form, f.constraint 1 = ⟨[], [[]]⟩) ∧
  (∀ T : Tables, T.modulus = 1 →
    (∀ a : Nat → Nat, T.Laws a) ∧
    (∀ a : Nat → Nat, T.IsRecord a ↔ ∀ i, i < T.coordinates.length → a i = 0) ∧
    ∀ v, GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔
      v = T.shape.value fun _ => 0) ∧
  (indiscrete 1).nonzeroCounts = [0, 0, 0, 0, 0, 0, 0] ∧
  (indiscrete 1).largestScope = 0 ∧
  (indiscrete 1).distinctForms = [] ∧
  ((indiscrete 1).shape.compile (indiscrete 1).constraints).length = 10

/-- **The modulus `1`, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureModulusOne`, by `eqMod_one`, `normal_one`, `constraint_one`, `laws_of_modulus_one`,
`isRecord_modulus_one` and `admitted_modulus_one`; the example's counts are computed by the
kernel. No axiom of choice. -/
theorem fixtureModulusOne_holds : fixtureModulusOne :=
  ⟨eqMod_one, normal_one, constraint_one,
    fun _ h => ⟨laws_of_modulus_one h, isRecord_modulus_one h, admitted_modulus_one h⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The modulus `0`** (calibration; ledger G1.rel, given S0.* and L.encoding; the review of
#540, item 2, "m=0"; its item 1: "The general compiler theorem at m=0 is mathematically valid
with Int.emod semantics and zero allowed values per field, but it is NOT a finite model of the
group Z/0 ≅ Z"), stated here. #540's theorems hold as stated at `m = 0`; this is what they
give.
- A congruence is an equality of integers. A normal form merges the terms and reduces nothing:
  `5x + 3y − 2x + 7` has the normal form `3x + 3y + 7`, an equality of forms.
- *No coordinate has an allowed value.* The constraint of that form has the scope `x, y` and no
  row, an equality of constraints; and a constraint with a coordinate in its scope holds of no
  assignment, by (T2), which asks a number below `0` there.
- Of any tables with the modulus `0`: every field of the record's shape has size `0`; and with
  a coordinate there is no record, no admitted value and, at every site, no member of the
  guarded behaviour, although the sort is inhabited. That is (T4): admission is being the value
  of a record of which the laws hold, and there is no record.
- At the example with `m = 0`: 10 coordinates; the instances whose form is not zero are those of
  `m = 3`; the compiled family is the 10 reserve cylinders, no assignment being enumerated; and
  the seven laws, equations between integers, hold of the assignment that is `0` everywhere,
  which is no record.

*This models no finite group*: `Z/0` is `Z`, and a field with no allowed value carries none of
it. The reading as records over the group `Z/m` is for `m > 0`. The clause on members uses
`Classical.choice`, through #530's theorem on an empty field; nothing else here does. -/
def fixtureModulusZero : Prop :=
  (∀ x y : Int, EqMod 0 x y ↔ x = y) ∧
  (⟨[(0, 5), (1, 3), (0, -2)], 7⟩ : Form).normal 0 = ⟨[(0, 3), (1, 3)], 7⟩ ∧
  (⟨[(0, 5), (1, 3), (0, -2)], 7⟩ : Form).constraint 0 = ⟨[0, 1], []⟩ ∧
  (∀ (f : Form) (a : Nat → Nat), (f.constraint 0).scope ≠ [] → ¬ (f.constraint 0).Holds a) ∧
  (∀ T : Tables, T.modulus = 0 →
    (∀ i, i < T.coordinates.length → T.shape.size i = 0) ∧
    (T.coordinates ≠ [] →
      (∀ a : Nat → Nat, ¬ T.IsRecord a) ∧
      (∀ v, ¬ GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v) ∧
      ∀ (o : StableSite) (Φ : RawConstellation signature),
        ¬ guardedBehaviour T.shape.sort o (T.shape.guards T.constraints) Φ)) ∧
  (indiscrete 0).coordinates.length = 10 ∧
  (indiscrete 0).nonzeroCounts = [2, 2, 4, 4, 2, 2, 16] ∧
  ((indiscrete 0).shape.compile (indiscrete 0).constraints).length = 10 ∧
  (indiscrete 0).Laws (fun _ => 0) ∧ ¬ (indiscrete 0).IsRecord (fun _ => 0)

/-- **The modulus `0`, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureModulusZero`, by `eqMod_modulus_zero`, `not_holds_modulus_zero`, `size_modulus_zero`,
`not_isRecord_modulus_zero`, `not_admitted_modulus_zero` and `no_member_modulus_zero`; the
forms, the constraint and the example's counts are computed by the kernel. The clause on members
uses `Classical.choice`, as `no_member_modulus_zero` does. -/
theorem fixtureModulusZero_holds : fixtureModulusZero := by
  have hne : (indiscrete 0).coordinates ≠ [] := by decide +kernel
  have hzero : ∀ f ∈ (indiscrete 0).forms, EqMod 0 (f.eval fun _ => 0) 0 := by decide +kernel
  exact ⟨eqMod_modulus_zero, by decide +kernel, rfl, fun _ a hs => not_holds_modulus_zero hs a,
    fun _ h => ⟨fun _ hi => size_modulus_zero h hi, fun hc =>
      ⟨not_isRecord_modulus_zero h hc, not_admitted_modulus_zero h hc,
        no_member_modulus_zero h hc⟩⟩,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ((indiscrete 0).forms_zeroAt_iff _).mp hzero, not_isRecord_modulus_zero rfl hne _⟩

/-- **Why the example's modulus is `3` and not `2`** (calibration; ledger G1.rel, given S0.* and
L.encoding), stated here: at the example with `m = 2`, *equalities of numbers and of normal
forms*, each computed by the kernel.
- The counts that do not see the difference: 10 coordinates, the same instances, 2, 2, 4, 4, 2, 2
  and 16 of them not the zero form, and largest scope 4.
- *A sign cannot be seen*: the two cocycle instances that are not zero are `c(ba, ab) − c(ab, ba)`
  and its negative; they have one normal form in `Z/2` and two in `Z/3`. So the example has 26
  distinct forms that are not zero at `m = 2`, where it has 32 at `m = 3`.
- *The coefficient `2` cannot be seen*: the horizontal instance at `(s ⇒ e, s ⇒ e, a)` has four
  coordinates in its scope at `m = 3` and three at `m = 2`, the slot of `z_(s⇒e)(a)`, read twice,
  having left it.
- The compiled family has 178 cylinders at `m = 2`, against 1042.

A regression at `m = 2` would not tell `b_u′ − b_u` from `b_u − b_u′`, nor two reads of one
slot from none. -/
def fixtureIndiscreteModulusTwo : Prop :=
  (indiscrete 2).coordinates = (indiscrete 3).coordinates ∧
  (indiscrete 2).instanceCounts = (indiscrete 3).instanceCounts ∧
  (indiscrete 2).nonzeroCounts = [2, 2, 4, 4, 2, 2, 16] ∧
  (indiscrete 2).largestScope = 4 ∧
  ((indiscrete 2).cocycleForm 1 2 1).normal 2 = ((indiscrete 2).cocycleForm 2 1 2).normal 2 ∧
  ((indiscrete 3).cocycleForm 1 2 1).normal 3 ≠ ((indiscrete 3).cocycleForm 2 1 2).normal 3 ∧
  ((indiscrete 3).cocycleForm 1 2 1).normal 3 =
    (-((indiscrete 3).cocycleForm 2 1 2)).normal 3 ∧
  (indiscrete 2).distinctForms.length = 26 ∧ (indiscrete 3).distinctForms.length = 32 ∧
  (((indiscrete 3).horizontalForm 2 2 0).constraint 3).scope = [1, 3, 4, 8] ∧
  (((indiscrete 2).horizontalForm 2 2 0).constraint 2).scope = [1, 3, 4] ∧
  ((indiscrete 2).shape.compile (indiscrete 2).constraints).length = 178

/-- **Why the example's modulus is `3` and not `2`, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding): `fixtureIndiscreteModulusTwo`, computed by the kernel. No axiom of
choice. -/
theorem fixtureIndiscreteModulusTwo_holds : fixtureIndiscreteModulusTwo := by
  unfold fixtureIndiscreteModulusTwo
  decide +kernel

/-! ## 7. The example at every modulus

The solved form of (F4) is read in `Z/3`. Its pivots are `1` and `−1`, so it is one solved form
over the integers, and the certificates can be checked there. -/

/-- **The example's solved form, over the integers** (calibration; ledger L.encoding): each
solved coordinate with the integer form of the free ones that it equals in every `Z/m`. With
`β = b_s(ab)`, `ζ = z_(e⇒s)(a)` and `ξ = z_(s⇒e)(a)`: `c(ab, ba) = c(ba, ab) = −ζ − ξ`;
`b_s(ba) = −β`; `t_(s,s)(a) = t_(s,s)(b) = β + ζ − ξ`; `z_(e⇒s)(b) = β + ζ`; and
`z_(s⇒e)(b) = ξ − β`. At `m = 3` it is `indiscreteSolution`. -/
def indiscreteIntegerSolution : List (Nat × Form) :=
  [(0, ⟨[(6, -1), (8, -1)], 0⟩), (1, ⟨[(6, -1), (8, -1)], 0⟩), (3, ⟨[(2, -1)], 0⟩),
    (4, ⟨[(2, 1), (6, 1), (8, -1)], 0⟩), (5, ⟨[(2, 1), (6, 1), (8, -1)], 0⟩),
    (7, ⟨[(2, 1), (6, 1)], 0⟩), (9, ⟨[(2, -1), (8, 1)], 0⟩)]

/-- **The example's certificates, over the integers** (calibration; ledger L.encoding): those of
`indiscreteCertificates`, with the multiplier `−1` where `Z/3` has `2`. -/
def indiscreteIntegerCertificates : List (List (Int × Nat)) :=
  [[(1, 108)], [(-1, 52)], [(1, 38), (1, 37)], [(-1, 122)], [(-1, 111), (1, 41)], [(-1, 37)],
    [(-1, 41)]]

/-- **Over the integers, the example's solved forms are combinations of the generated forms**
(calibration; ledger L.encoding): the check at the modulus `0`, computed by the kernel. -/
theorem indiscrete_integer_solved_of_forms :
    Form.spanCheck 0 (indiscrete 0).forms (solvedForms indiscreteIntegerSolution)
      indiscreteIntegerCertificates = true := by
  decide +kernel

/-- **Over the integers, every generated form of the example is a combination of the solved
forms** (calibration; ledger L.encoding): the check at the modulus `0`, computed by the
kernel. -/
theorem indiscrete_integer_forms_of_solved :
    Form.spanCheck 0 (solvedForms indiscreteIntegerSolution) (indiscrete 0).forms
      ((indiscrete 0).forms.map
        (Form.reduction (indiscreteIntegerSolution.map fun p => p.1))) = true := by
  decide +kernel

/-- **The example at every modulus** (calibration; ledger G1.rel, given S0.* and L.encoding; the
review of #540, item 2: "Do not assume field rank/nullity for arbitrary modulus"), stated here:
for every modulus `m` and every assignment, the seven laws at `indiscrete m` hold iff each solved
coordinate equals its integer form of the three free ones, in `Z/m`: *equations in `Z/m`* on both
sides. So the solved form is one, over the integers, at every modulus: at `m = 2` and `m = 4` as
at `m = 3`, and at `m = 0`, where it is a statement about integers and no record exists. Every
pivot being `1` or `−1`, nothing is divided by, and `Z/m` is treated as no field. *No count of
admitted values is stated* but at `m = 3`: for `m > 0` the records of which the laws hold are the
choices of the three free coordinates, `m^3` [hand]. -/
def fixtureIndiscreteEveryModulus : Prop :=
  ∀ (m : Nat) (a : Nat → Nat),
    (indiscrete m).Laws a ↔ ∀ p ∈ indiscreteIntegerSolution, EqMod m (a p.1) (p.2.eval a)

/-- **The example at every modulus, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureIndiscreteEveryModulus`. The generated forms do not read the modulus
(`forms_modulus`); they and the solved forms are integer combinations of each other, checked at
the modulus `0` (`indiscrete_integer_solved_of_forms`, `indiscrete_integer_forms_of_solved`), so
they are zero at the same assignments in every `Z/m` (`zeroAt_of_spanCheck_zero`). No axiom of
choice. -/
theorem fixtureIndiscreteEveryModulus_holds : fixtureIndiscreteEveryModulus := fun m a => by
  have hforms : (indiscrete m).forms = (indiscrete 0).forms := forms_modulus (indiscrete 0) m
  have h := (indiscrete m).forms_zeroAt_iff a
  rw [hforms] at h
  exact h.symm.trans (Iff.trans
    ⟨zeroAt_of_spanCheck_zero indiscrete_integer_solved_of_forms,
      zeroAt_of_spanCheck_zero indiscrete_integer_forms_of_solved⟩
    (solvedForms_zeroAt_iff m indiscreteIntegerSolution a))

/-! ## 8. What the example does not exercise -/

/-- **What the example does not exercise** (calibration; ledger G1.rel, given S0.* and
L.encoding; the review of #540, item 8 (a)), stated here: *equalities of unknowns and of cells*,
each to be computed by the kernel. The regression of (F3) is of the roles of `u`, `u′`, `w` and
`w′`; these are its limits.
- *The two `c` of the naturality law.* At each of the four rows of `indiscreteNaturality` whose
  arrow is no identity, the unknowns `c(α_b, A_u h)` and `c(A_u′ h, α_a)` are one unknown: in the
  pair groupoid on two points an arrow `h : a → b` between different points is the component
  `α_a`. So the example checks that the two cancel, and not the sign of their difference. That
  difference is read at #540's fixture 2, whose naturality instance at `(θ, h)` is
  `c(h, θ) − c(θ, h)` (`CentralLaws.fixtureTwoIncidence`), with `u = u′`.
- *The order of two compositions.* At each of the five tables of the two calibrations, #540's
  two fixtures, its tables at two objects, the example and `torsion 4`, the composite of two
  1-cells and the horizontal composite of two 2-cells are the same in both orders, at all the
  declared cells: their 1-cells are `C2`, one cell or identities. So no fixture exercises the
  order of the arguments of `wu` or of `η * θ`.

The order of the vertical composite and that of the composite of two arrows are exercised: the
example's two tables are not symmetric. -/
def fixtureIndiscreteLimits : Prop :=
  (∀ p ∈ indiscreteNaturality, (indiscrete 3).isIdent p.1.2 = false →
    p.2.1.getD 4 (.c 0 0) = p.2.1.getD 5 (.c 0 0)) ∧
  (indiscreteNaturality.filter fun p => !(indiscrete 3).isIdent p.1.2).length = 4 ∧
  (∀ T ∈ [fixtureOne, fixtureTwo, twoObjects, indiscrete 3, torsion 4],
    (∀ w, w < T.cells1 → ∀ u, u < T.cells1 → T.comp1 w u = T.comp1 u w) ∧
    (∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 → T.hcomp η θ = T.hcomp θ η)) ∧
  (indiscrete 3).vcomp 2 1 ≠ (indiscrete 3).vcomp 1 2 ∧
  (indiscrete 3).comp 2 1 ≠ (indiscrete 3).comp 1 2

/-- **What the example does not exercise, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureIndiscreteLimits`, computed by the kernel. No axiom of choice. -/
theorem fixtureIndiscreteLimits_holds : fixtureIndiscreteLimits := by
  unfold fixtureIndiscreteLimits
  decide +kernel

end CentralTables

end TranscendentalSyntax.MLL.CaseTyped
