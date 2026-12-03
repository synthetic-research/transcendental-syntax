import Experiments.CaseTyped.CentralLawProofs

/-!
# R_c⁺: H8-15b's central laws as generated well-scoped systems, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the eight fixtures that the specification
`CaseTyped.CentralLaws` states on H8-15d's two fixtures (#58 record 7342327667, ll. 35 and 37),
each by its `_holds` theorem: the tables, the counts (T5), the solved forms, the admitted values,
and the 67 instances against the 45 by explicit counting (T6, the review of #535, review
6166690965, item 9). It also states and proves one regression of its own, at tables with two
objects. No module imports it but two calibration modules that use its fixtures,
`CaseTyped.SelectorCalibration` and `CaseTyped.CentralTableCalibration`; and no Gate 0 definition,
base target, existing statement or checker changes.

**The numbers, and their standing.** Every number below is now [Lean]: a theorem of this module
proves it. [computed] is the blind reproduction's `reproduce.out`, which they agree with; it was
not run here. H8-15d's own numbers stay withdrawn (7343109274).
- *Fixture 1*, with every `z` that is no identity a coordinate (`fixtureOneCounts_holds`): 14
  coordinates; 16, 16, 24, 36, 16, 16 and 72 instances, in all 196; largest scope 4; 62 distinct
  forms that are not zero. All as [computed]. New: 2, 2, 8, 16, 2, 2 and 48 instances whose form
  is not zero, and a compiled family of 830 cylinders, not deduplicated.
- *Fixture 1's admitted values*: 81 (`fixtureOne_admitted_values`, `fixtureOneAdmitted_holds`), as
  [computed], through the solved form with four free coordinates (`fixtureOneSolved_holds`).
- *Fixture 2* (`fixtureTwoCounts_holds`): 6 coordinates; 27, 9, 9, 9, 3, 1 and 9 instances, in all
  67; largest scope 3; 14 distinct forms that are not zero. All as [computed]. New: 8, 0, 2, 4,
  0, 0 and 4 instances whose form is not zero, and a compiled family of 258 cylinders.
- *Fixture 2's admitted values*: 9 of 729 (`fixtureTwo_admitted_values`,
  `fixtureTwoAdmitted_holds`), as [computed], through the solved form with two free coordinates
  (`fixtureTwoSolved_holds`).
- *The 67 against the 45* (`fixtureTwoIncidence_holds`): 67 = 45 + 13 + 9, where the 45 are the
  cocycle, naturality and vertical instances, the 13 are zero forms, and the 9 horizontal
  instances are the negatives of the 9 vertical ones; so the 45 have the satisfying records of
  all 67. The brief's hand analysis holds in every clause.
- *At two objects* (`fixtureTwoObjects_holds`), this module's own tables, with no reference: 5
  coordinates; 35, 13, 5, 2, 5, 2 and 2 instances, in all 64; and 27 admitted values, 3 times 9,
  the numbers of normalised 2-cocycles of `C2` and of `C3` with values in `Z/3` [hand].

**What it proves.**
- *The tables* (`fixtureTables_holds`): the lists as written are the formulas of the two
  descriptions, equalities of lists computed by the kernel.
- *The counts* (`fixtureOneCounts_holds`, `fixtureTwoCounts_holds`): the coordinates as lists, and
  each count, computed by the kernel on the generated lists.
- *The solved forms* (`fixtureOneSolved_holds`, `fixtureTwoSolved_holds`): at every assignment the
  seven laws hold iff each solved coordinate equals its affine form of the free ones, in `Z/3`
  (`fixtureOne_laws_iff`, `fixtureTwo_laws_iff`); and of a record, iff ten, or four, equations
  between numbers below 3 hold (`fixtureOne_records_iff`, `fixtureTwo_records_iff`). Both
  directions go through (T3): the laws hold iff the generated forms are zero
  (`Tables.forms_zeroAt_iff`), each solved form is a combination of at most two generated forms,
  by certificates (`fixtureOneCertificates`, `fixtureTwoCertificates`,
  `fixtureOne_solved_of_forms`, `fixtureTwo_solved_of_forms`), and each generated form reduces to
  the zero form when the solved form is substituted (`fixtureOne_forms_of_solved`,
  `fixtureTwo_forms_of_solved`).
- *The admitted values* (`fixtureOneAdmitted_holds`, `fixtureTwoAdmitted_holds`): by
  `Tables.admitted_classes` at the solved form. The records of the choices of the free coordinates
  satisfy the laws (`fixtureOneRecord_spec`, `fixtureOne_record_laws`, and the same at fixture 2),
  and every record of which the laws hold is the record of its own free coordinates
  (`fixtureOne_record_cover`, `fixtureTwo_record_cover`). The counts alone, with no axiom of
  choice, are `fixtureOne_admitted_values` and `fixtureTwo_admitted_values`.
- *The 67 against the 45* (`fixtureTwoIncidence_holds`): the clauses on counts and normal forms
  are computed by the kernel; that the cocycle, naturality and vertical laws have the satisfying
  assignments of the seven is `fixtureTwo_laws_iff_three`, by the brief's route; and that the
  vertical law alone has them is `fixtureTwo_laws_iff_vertical`.
- *A regression at two objects* (`fixtureTwoObjects_holds`), stated here: at `twoObjects`, two
  objects with identities only and the fibres `BC2` and `BC3`, each law's instances are listed
  fibre by fibre, the cocycle family having `2³ + 3³` instances and not `5³`; and the compiled
  family admits 27 values, 3 for one fibre times 9 for the other, through the solved form. It
  exercises the typing tests beyond one object; it has no 2-cell between different 1-cells.

**Findings.**
- *The brief's hand analysis of fixture 2 is right in every clause.* One reason is to be read
  with care: the functor instances are zero forms by normalisation *and* by aliasing. Every `b`
  is a literal zero, and the two `c` that remain, `c(k, h)` and `c(A_e k, A_e h)`, are one slot
  with the coefficient zero, the 1-cell acting as the identity.
- *At fixture 2 the vertical law alone has the satisfying assignments of all seven* [Lean,
  `fixtureTwo_laws_iff_vertical`]; this is not in the brief. Read as
  `c(η, θ) = z_(η+θ) − z_θ − z_η`, it makes `c` a function of `z`, which is the solved form. So
  the 9 vertical instances, 4 of them with a form that is not zero, already have the satisfying
  records of the 67. It is a fact about this fixture, and no minimality is claimed.
- *That the 45 are H8-15d's 45 is a reading of the note*, not a theorem: the note does not say
  which families it counted, and its count is withdrawn.

**Source contract.** As in `CaseTyped.CentralLaws`: H8-15 (#58 record 7342327667), §d, ll. 35 and
37, for the fixtures' descriptions, and §b for the laws; the correction (7343109274): "none of the
following is evidence"; the blind reproduction (7343331874; `evidence/h8-15` on
`research/h8-evidence`), its `reproduce.py`, ll. 324–342, for the fixtures, and `reproduce.out`,
ll. 11–16 and 25–30, for the reference numbers; its README, ll. 47 and 51: "Fixture 2's '45 local
instances' is reached only by counting three families (cocycle 27, naturality 9 and vertical 9).
Counting all seven gives 67." The review of #535 (review 6166690965), item 9: "independently
verify the 67/45 discrepancy with explicit incidence/normalization counting".

**What is not claimed.**
- That either fixture is a strict 2-groupoid with a strict action: `fixtureTables_holds` says that
  the lists are the formulas of the descriptions, and no more.
- Anything beyond the eight fixtures: no other tables, no comparison with pseudofunctors, with the
  reproduction's total system or with H8-13, nothing of H8-15c, and nothing about dependent or
  higher types.
- The reproduction's form of fixture 1 with ten coordinates, where `z` at one 2-cell is derived:
  the device does not express a derived unknown, so its 228 distinct cylinders have no counterpart
  here, and the form with fourteen coordinates has no reference count of cylinders. The sizes 830
  and 258 count the reserve cylinders and every forbidden assignment of every instance, with
  nothing deduplicated: another convention than the 228, and no discrepancy with it.
- Minimality: the certificates show that the laws imply the solved form and conversely, not that
  any family or instance is needed.

**Choices made here.**
- *The kernel computes*, by `decide +kernel`: every count, every equality of normal forms and
  every finite case is a computation on closed terms, checked by the kernel, with no
  `native_decide` and no axiom beyond `propext` and `Quot.sound`.
- *No record is enumerated to count the admitted values*: the 81 and the 9 are the choices of the
  free coordinates, and that there are no others is the solved form, proved from the laws by
  certificates. The certificates of fixture 1 were found by a search outside Lean's kernel, and
  are data that the kernel checks.
- *Equations in `Z/3` between numbers below 3 are read by the nine or 27 cases*
  (`eqMod_three_coord` and its three companions).
- *The free coordinates of fixture 2 are `z_1` and `z_2`*: `c(1, 1)` and `z_1` would do as well.
- *The regression at two objects is stated in this module*, not in the specification, as the
  constraint compiler's regressions are: it is a check of the typing tests, added after the
  specification was committed, and nothing is to be proved about it elsewhere.

**Choice.** `Classical.choice` is used by the two theorems that state the classes of members,
`fixtureOneAdmitted_holds` and `fixtureTwoAdmitted_holds`, through #520's classification by way of
`Tables.admitted_classes`. Every other declaration uses at most `propext` and `Quot.sound`: the
six other fixtures' proofs, the counts `fixtureOne_admitted_values` and
`fixtureTwo_admitted_values`, and the regression `fixtureTwoObjects_holds` among them.

**Ledger** (plan §4). Scope: base. Calibration: the eight fixtures' proofs (G1.rel, given S0.* and
L.encoding), each with its statement's row, which is now proved; their lemmas (G1.rel, L.encoding;
proved); their data, the certificates, the solved forms' forms and the two records (L.encoding);
and the regression at two objects, stated and proved here (G1.rel, given S0.* and L.encoding;
proved), with its data and its lemmas. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.CentralLawProofs`, for (T3)'s `Tables.forms_zeroAt_iff` and its
companions, the span check and `Tables.admitted_values` and `Tables.admitted_classes`; through it
`CaseTyped.CentralLaws`, for the fixtures' statements and data, and the checked layer of the
constraint compiler. No calibration module is imported, and no module imports this one but
`CaseTyped.SelectorCalibration` and `CaseTyped.CentralTableCalibration`, for their fixtures.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralLaws

/-! ## 1. The tables, and the counts -/

/-- **The fixtures' tables are the described ones, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; H8-15d, ll. 35 and 37): `fixtureTables`, eighteen equalities of lists, each
computed by the kernel. No axiom. -/
theorem fixtureTables_holds : fixtureTables := by
  unfold fixtureTables
  decide +kernel

/-- **Fixture 1, counted, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
H8-15d, l. 35; `reproduce.out`, ll. 11–16): `fixtureOneCounts`, each count computed by the kernel
on the generated lists. So fixture 1's 14 coordinates, its 16, 16, 24, 36, 16, 16 and 72
instances, in all 196, its largest scope 4 and its 62 distinct forms are [Lean], and agree with
the reproduction's [computed] numbers; the instances whose form is not zero, 2, 2, 8, 16, 2, 2
and 48, and the size 830 of the compiled family are [Lean] too. No axiom of choice. -/
theorem fixtureOneCounts_holds : fixtureOneCounts := by
  unfold fixtureOneCounts
  decide +kernel

/-- **Fixture 2, counted, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
H8-15d, l. 37; `reproduce.out`, ll. 25–30): `fixtureTwoCounts`, each count computed by the kernel
on the generated lists. So fixture 2's 6 coordinates, its 27, 9, 9, 9, 3, 1 and 9 instances, in
all 67, its largest scope 3 and its 14 distinct forms are [Lean], and agree with the
reproduction's [computed] numbers; the instances whose form is not zero, 8, 0, 2, 4, 0, 0 and 4,
and the size 258 of the compiled family are [Lean] too. No axiom of choice. -/
theorem fixtureTwoCounts_holds : fixtureTwoCounts := by
  unfold fixtureTwoCounts
  decide +kernel

/-! ## 2. The solved forms -/

/-- **The forms of a solved form** (calibration; ledger L.encoding): for each solved coordinate,
the coordinate less its affine form of the free ones. They are zero at an assignment, in `Z/m`,
iff the solved form holds of it. -/
def solvedForms (sol : List (Nat × Form)) : List Form := sol.map fun p => Form.coord p.1 - p.2

/-- **The forms of a solved form are zero iff the solved equations hold** (calibration; ledger
L.encoding), in `Z/m`, at every assignment. -/
theorem solvedForms_zeroAt_iff (m : Nat) (sol : List (Nat × Form)) (a : Nat → Nat) :
    (∀ g ∈ solvedForms sol, g.ZeroAt m a) ↔ ∀ p ∈ sol, EqMod m (a p.1) (p.2.eval a) :=
  (List.forall_mem_map (P := fun g : Form => g.ZeroAt m a)).trans
    (forall_congr' fun p => imp_congr_right fun _ => by
      rw [Form.zeroAt_sub_iff, Form.eval_coord])

/-- **Fixture 2's certificates** (calibration; ledger L.encoding): each solved form of fixture 2
as a multiple of one generated form, by its place among the 67. The four are vertical instances,
at the indices `(θ, η)` that are `(1, 1)`, `(2, 1)`, `(1, 2)` and `(2, 2)`, each with the
multiplier `2`, which is `−1` in `Z/3`. -/
def fixtureTwoCertificates : List (List (Int × Nat)) := [[(2, 49)], [(2, 52)], [(2, 50)], [(2, 53)]]

/-- **Fixture 2's certificates in the vertical family** (calibration; ledger L.encoding): the same
four instances, by their places among the 9 vertical forms. -/
def fixtureTwoVerticalCertificates : List (List (Int × Nat)) :=
  [[(2, 4)], [(2, 7)], [(2, 5)], [(2, 8)]]

/-- **Fixture 1's certificates** (calibration; ledger L.encoding): each solved form of fixture 1
as a combination of at most two generated forms, by their places among the 196. They were found
by a search, and are checked by `fixtureOne_solved_of_forms`. -/
def fixtureOneCertificates : List (List (Int × Nat)) :=
  [[(1, 5)], [(1, 5), (1, 26)], [(2, 122)], [(2, 37)], [(1, 64)], [(1, 37), (1, 65)], [(2, 162)],
    [(2, 143)], [(1, 186)], [(1, 147)]]

/-- **At fixture 2, the solved forms are combinations of the generated forms** (calibration;
ledger L.encoding): an equality of normal forms for each, computed by the kernel. -/
theorem fixtureTwo_solved_of_forms :
    Form.spanCheck 3 fixtureTwo.forms (solvedForms fixtureTwoSolution) fixtureTwoCertificates =
      true := by
  decide +kernel

/-- **At fixture 2, the solved forms are combinations of the vertical forms** (calibration; ledger
L.encoding). -/
theorem fixtureTwo_solved_of_vertical :
    Form.spanCheck 3 fixtureTwo.verticalForms (solvedForms fixtureTwoSolution)
      fixtureTwoVerticalCertificates = true := by
  decide +kernel

/-- **At fixture 2, every generated form is a combination of the solved forms** (calibration;
ledger L.encoding): substituting the solved form in each of the 67 forms gives the zero form in
`Z/3`, computed by the kernel. -/
theorem fixtureTwo_forms_of_solved :
    Form.spanCheck 3 (solvedForms fixtureTwoSolution) fixtureTwo.forms
      (fixtureTwo.forms.map (Form.reduction (fixtureTwoSolution.map fun p => p.1))) = true := by
  decide +kernel

/-- **At fixture 1, the solved forms are combinations of the generated forms** (calibration;
ledger L.encoding): an equality of normal forms for each, computed by the kernel. -/
theorem fixtureOne_solved_of_forms :
    Form.spanCheck 3 fixtureOne.forms (solvedForms fixtureOneSolution) fixtureOneCertificates =
      true := by
  decide +kernel

/-- **At fixture 1, every generated form is a combination of the solved forms** (calibration;
ledger L.encoding): substituting the solved form in each of the 196 forms gives the zero form in
`Z/3`, computed by the kernel. -/
theorem fixtureOne_forms_of_solved :
    Form.spanCheck 3 (solvedForms fixtureOneSolution) fixtureOne.forms
      (fixtureOne.forms.map (Form.reduction (fixtureOneSolution.map fun p => p.1))) = true := by
  decide +kernel

/-! ### Equations in `Z/3` between numbers below 3 -/

/-- **A coordinate equal to another, in `Z/3`** (calibration; ledger L.encoding): between numbers
below 3 it is equality, by the nine cases. -/
theorem eqMod_three_coord : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 →
    (EqMod 3 (x : Int) (0 + (1 * (y : Int) + 0)) ↔ x = y) := by
  decide

/-- **A coordinate equal to twice another, in `Z/3`** (calibration; ledger L.encoding). -/
theorem eqMod_three_double : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 →
    (EqMod 3 (x : Int) (0 + (2 * (y : Int) + 0)) ↔ x = (2 * y) % 3) := by
  decide

/-- **A coordinate equal to the sum of two others, in `Z/3`** (calibration; ledger
L.encoding). -/
theorem eqMod_three_sum : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → ∀ z : Nat, z < 3 →
    (EqMod 3 (x : Int) (0 + (1 * (y : Int) + (1 * (z : Int) + 0))) ↔ x = (y + z) % 3) := by
  decide

/-- **A coordinate equal to twice the sum of two others, in `Z/3`** (calibration; ledger
L.encoding). -/
theorem eqMod_three_doubleSum : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → ∀ z : Nat, z < 3 →
    (EqMod 3 (x : Int) (0 + (2 * (y : Int) + (2 * (z : Int) + 0))) ↔ x = (2 * (y + z)) % 3) := by
  decide

/-! ### Fixture 2 -/

/-- **At fixture 2, the seven laws are the solved form** (calibration; ledger G1.rel, given S0.*
and L.encoding), at every assignment, in `Z/3`: the generated forms and the solved forms are
combinations of each other (`fixtureTwo_solved_of_forms`, `fixtureTwo_forms_of_solved`), so they
are zero at the same assignments (`Form.zeroAt_of_spanCheck`), and the generated forms are zero
iff the laws hold (`Tables.forms_zeroAt_iff`). -/
theorem fixtureTwo_laws_iff (a : Nat → Nat) :
    fixtureTwo.Laws a ↔ ∀ p ∈ fixtureTwoSolution, EqMod 3 (a p.1) (p.2.eval a) :=
  (fixtureTwo.forms_zeroAt_iff a).symm.trans
    (Iff.trans ⟨Form.zeroAt_of_spanCheck fixtureTwo_solved_of_forms,
        Form.zeroAt_of_spanCheck fixtureTwo_forms_of_solved⟩
      (solvedForms_zeroAt_iff 3 fixtureTwoSolution a))

/-- **At fixture 2, the seven laws of a record are four equations between numbers below 3**
(calibration; ledger G1.rel, given S0.* and L.encoding). -/
theorem fixtureTwo_records_iff {a : Nat → Nat} (ha : fixtureTwo.IsRecord a) :
    fixtureTwo.Laws a ↔
      a 0 = (a 4 + a 5) % 3 ∧ a 1 = (2 * (a 4 + a 5)) % 3 ∧ a 2 = (2 * (a 4 + a 5)) % 3 ∧
        a 3 = (a 4 + a 5) % 3 := by
  have r : ∀ i, i < 6 → a i < 3 := fun i hi => ha i (by rw [fixtureTwoCounts_holds.2.1]; exact hi)
  have c0 := eqMod_three_sum _ (r 0 (by decide)) _ (r 4 (by decide)) _ (r 5 (by decide))
  have c1 := eqMod_three_doubleSum _ (r 1 (by decide)) _ (r 4 (by decide)) _ (r 5 (by decide))
  have c2 := eqMod_three_doubleSum _ (r 2 (by decide)) _ (r 4 (by decide)) _ (r 5 (by decide))
  have c3 := eqMod_three_sum _ (r 3 (by decide)) _ (r 4 (by decide)) _ (r 5 (by decide))
  rw [fixtureTwo_laws_iff]
  show (∀ p ∈ [((0 : Nat), (⟨[(4, 1), (5, 1)], 0⟩ : Form)), (1, ⟨[(4, 2), (5, 2)], 0⟩),
    (2, ⟨[(4, 2), (5, 2)], 0⟩), (3, ⟨[(4, 1), (5, 1)], 0⟩)], EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun ⟨h0, h1, h2, h3, _⟩ => ⟨c0.mp h0, c1.mp h1, c2.mp h2, c3.mp h3⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨c0.mpr h0, c1.mpr h1, c2.mpr h2, c3.mpr h3,
      fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **Fixture 2, solved, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureTwoSolved`. The first three clauses are computed by the kernel; the fourth is
`fixtureTwo_laws_iff`, and the fifth `fixtureTwo_records_iff`. So the solved form of fixture 2,
`c(1, 1) = c(2, 2) = z_1 + z_2` and `c(1, 2) = c(2, 1) = 2(z_1 + z_2)`, is [Lean]. No axiom of
choice. -/
theorem fixtureTwoSolved_holds : fixtureTwoSolved := by
  unfold fixtureTwoSolved
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, fixtureTwo_laws_iff,
    fun _ ha => fixtureTwo_records_iff ha⟩

/-- **The record of a choice of `z_1` and `z_2` at fixture 2** (calibration; ledger L.encoding):
the six coordinates that the solved form gives. -/
def fixtureTwoRecord (u : List Nat) : Nat → Nat := fun i =>
  [(u.getD 0 0 + u.getD 1 0) % 3, (2 * (u.getD 0 0 + u.getD 1 0)) % 3,
    (2 * (u.getD 0 0 + u.getD 1 0)) % 3, (u.getD 0 0 + u.getD 1 0) % 3, u.getD 0 0,
    u.getD 1 0].getD i 0

/-- **The nine records of fixture 2's solved form** (calibration; ledger L.encoding): at each
choice of two numbers below 3, the record has the chosen values at the free coordinates, is in
range, and satisfies the four equations; by the nine cases, computed by the kernel. -/
theorem fixtureTwoRecord_spec : ∀ u ∈ tuplesBelow [3, 3],
    fixtureTwoFree.map (fixtureTwoRecord u) = u ∧ (∀ i, i < 6 → fixtureTwoRecord u i < 3) ∧
      fixtureTwoRecord u 0 = (fixtureTwoRecord u 4 + fixtureTwoRecord u 5) % 3 ∧
      fixtureTwoRecord u 1 = (2 * (fixtureTwoRecord u 4 + fixtureTwoRecord u 5)) % 3 ∧
      fixtureTwoRecord u 2 = (2 * (fixtureTwoRecord u 4 + fixtureTwoRecord u 5)) % 3 ∧
      fixtureTwoRecord u 3 = (fixtureTwoRecord u 4 + fixtureTwoRecord u 5) % 3 := by
  decide +kernel

/-- **Fixture 2's free coordinates are coordinates** (calibration; ledger L.encoding). -/
theorem fixtureTwo_free_lt : ∀ i ∈ fixtureTwoFree, i < fixtureTwo.coordinates.length := by
  rw [fixtureTwoCounts_holds.2.1]
  decide

/-- **The nine records of fixture 2's solved form satisfy the seven laws** (calibration; ledger
G1.rel, given S0.* and L.encoding): `fixtureTwoRecord_spec`, read through
`fixtureTwo_records_iff`. -/
theorem fixtureTwo_record_laws :
    ∀ u ∈ tuplesBelow (fixtureTwoFree.map fun _ => fixtureTwo.modulus),
      fixtureTwoFree.map (fixtureTwoRecord u) = u ∧ fixtureTwo.IsRecord (fixtureTwoRecord u) ∧
        fixtureTwo.Laws (fixtureTwoRecord u) := fun u hu => by
  obtain ⟨h₁, h₂, h₃⟩ := fixtureTwoRecord_spec u hu
  have hr : fixtureTwo.IsRecord (fixtureTwoRecord u) := fun i hi =>
    h₂ i (by rw [← fixtureTwoCounts_holds.2.1]; exact hi)
  exact ⟨h₁, hr, (fixtureTwo_records_iff hr).mpr h₃⟩

/-- **A record of which fixture 2's laws hold is the record of its own `z_1` and `z_2`**
(calibration; ledger G1.rel, given S0.* and L.encoding), at each of the six coordinates. -/
theorem fixtureTwo_record_cover : ∀ a : Nat → Nat, fixtureTwo.IsRecord a → fixtureTwo.Laws a →
    ∀ i, i < fixtureTwo.coordinates.length → a i = fixtureTwoRecord (fixtureTwoFree.map a) i :=
  fun a ha hl i hi => by
    obtain ⟨h0, h1, h2, h3⟩ := (fixtureTwo_records_iff ha).mp hl
    rw [fixtureTwoCounts_holds.2.1] at hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => rfl
    | 5, _ => rfl
    | i + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 i))

/-- **Fixture 2 admits exactly 9 values** (calibration; ledger G1.rel, given S0.* and L.encoding;
`reproduce.out`, l. 30): the first clause of `fixtureTwoAdmitted`, by `Tables.admitted_values`
at the solved form. *Admission* only: no pole, and no axiom of choice. -/
theorem fixtureTwo_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
      ∀ v, GuardAdmitted fixtureTwo.shape.sort (fixtureTwo.shape.guards fixtureTwo.constraints)
        v ↔ v ∈ L :=
  have h := fixtureTwo.admitted_values fixtureTwoFree fixtureTwoRecord fixtureTwo_free_lt
    fixtureTwo_record_laws fixtureTwo_record_cover
  ⟨_, h.1, (List.length_map _).trans (by decide +kernel), h.2⟩

/-- **Fixture 2's admitted records, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; H8-15d, l. 37; `reproduce.out`, l. 30): `fixtureTwoAdmitted`, by
`Tables.admitted_classes` at the solved form: the nine records of `fixtureTwoRecord_spec` satisfy
the laws (`fixtureTwo_record_laws`), and every record of which the laws hold is the record of its
own `z_1` and `z_2` (`fixtureTwo_record_cover`). So fixture 2's 9 admitted values are [Lean], and
agree with the reproduction's [computed] 9 of 729. The classes of members are #520's
classification, through #530 and #535, and use `Classical.choice`, as it does; the count alone is
`fixtureTwo_admitted_values`, which does not. -/
theorem fixtureTwoAdmitted_holds : fixtureTwoAdmitted := by
  obtain ⟨L, hnodup, hlength, hadm, hcls⟩ := fixtureTwo.admitted_classes fixtureTwoFree
    fixtureTwoRecord fixtureTwo_free_lt fixtureTwo_record_laws fixtureTwo_record_cover
  exact ⟨L, hnodup, hlength.trans (by decide +kernel), hadm, hcls⟩

/-! ### Fixture 2: the 67 instances against the 45 (T6) -/

/-- **At fixture 2, the vertical law alone has the satisfying assignments of the seven laws**
(calibration; ledger G1.rel, given S0.* and L.encoding): the solved forms are combinations of
vertical forms (`fixtureTwo_solved_of_vertical`), and every generated form is a combination of
the solved forms (`fixtureTwo_forms_of_solved`). -/
theorem fixtureTwo_laws_iff_vertical (a : Nat → Nat) :
    fixtureTwo.Laws a ↔ fixtureTwo.VerticalLaw a :=
  ⟨fun h => h.2.2.2.1, fun h =>
    (fixtureTwo.forms_zeroAt_iff a).mp
      (Form.zeroAt_of_spanCheck fixtureTwo_forms_of_solved
        (Form.zeroAt_of_spanCheck fixtureTwo_solved_of_vertical
          ((fixtureTwo.verticalForms_zeroAt_iff a).mpr h)))⟩

/-- **At fixture 2, the cocycle, naturality and vertical laws have the satisfying assignments of
the seven laws** (calibration; ledger G1.rel, given S0.* and L.encoding), by the brief's hand
analysis: every functor, compositor naturality and associativity form is the zero form in `Z/3`,
so those three laws hold of every assignment (`Form.zeroAt_of_isZero`); and each horizontal form
has the normal form of the negative of a vertical form, so it is zero where that one is
(`Form.zeroAt_congr`, `Form.zeroAt_neg_iff`). -/
theorem fixtureTwo_laws_iff_three (a : Nat → Nat) :
    fixtureTwo.Laws a ↔
      fixtureTwo.CocycleLaw a ∧ fixtureTwo.NaturalityLaw a ∧ fixtureTwo.VerticalLaw a := by
  have hzero : ∀ f ∈ fixtureTwo.functorForms ++ fixtureTwo.compositorForms ++
      fixtureTwo.associativityForms, f.isZero 3 = true := by
    decide +kernel
  have hneg : ∀ i ∈ fixtureTwo.horizontalIndices,
      (i.2.1, i.1, i.2.2) ∈ fixtureTwo.verticalIndices ∧
        (fixtureTwo.horizontalForm i.1 i.2.1 i.2.2).normal 3 =
          (-(fixtureTwo.verticalForm i.2.1 i.1 i.2.2)).normal 3 := by
    decide +kernel
  constructor
  · exact fun h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨hc, hn, hv⟩
    have hV := (fixtureTwo.verticalForms_zeroAt_iff a).mpr hv
    have hz : ∀ f ∈ fixtureTwo.functorForms ++ fixtureTwo.compositorForms ++
        fixtureTwo.associativityForms, f.ZeroAt 3 a := fun f hf =>
      Form.zeroAt_of_isZero (hzero f hf) a
    rw [List.forall_mem_append, List.forall_mem_append] at hz
    refine ⟨hc, (fixtureTwo.functorForms_zeroAt_iff a).mp hz.1.1, hn, hv,
      (fixtureTwo.compositorForms_zeroAt_iff a).mp hz.1.2,
      (fixtureTwo.associativityForms_zeroAt_iff a).mp hz.2,
      (fixtureTwo.horizontalForms_zeroAt_iff a).mp fun f hf => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hmem, hnorm⟩ := hneg i hi
    exact (Form.zeroAt_congr hnorm a).mpr ((Form.zeroAt_neg_iff 3 _ a).mpr
      (hV _ (List.mem_map.mpr ⟨(i.2.1, i.1, i.2.2), hmem, rfl⟩)))

/-- **(T6) Fixture 2: the 67 against the 45, by explicit counting, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 9; the reproduction's README, ll. 47
and 51): `fixtureTwoIncidence`. The nine clauses on counts and normal forms are computed by the
kernel; the three on satisfying assignments are `fixtureTwo_laws_iff_three`, its reading on the
constraints through `Tables.constraints_hold_iff` and `Tables.holds_constraintsOf_iff`, and
`fixtureTwo_laws_iff_vertical`. So the brief's hand analysis is [Lean], clause by clause:
67 = 45 + 13 + 9, the 13 are zero forms, 19 of the 27 cocycle instances are zero forms, a
naturality instance is `c(h, θ) − c(θ, h)`, a horizontal instance is the negative of a vertical
one, and the 45 instances of the cocycle, naturality and vertical families have the satisfying
records of all 67. That the 45 are H8-15d's stays a reading of the note. No axiom of choice. -/
theorem fixtureTwoIncidence_holds : fixtureTwoIncidence := by
  unfold fixtureTwoIncidence
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fixtureTwo_laws_iff_three, fun a ha => ?_, fixtureTwo_laws_iff_vertical⟩
  have hw : ∀ f ∈ fixtureTwo.cocycleForms ++ fixtureTwo.naturalityForms ++
      fixtureTwo.verticalForms, f.Within fixtureTwo.coordinates.length := by
    rw [List.forall_mem_append, List.forall_mem_append]
    exact ⟨⟨fixtureTwo.families_within.1, fixtureTwo.families_within.2.2.1⟩,
      fixtureTwo.families_within.2.2.2.1⟩
  refine (fixtureTwo.constraints_hold_iff ha).trans (Iff.trans ?_
    (fixtureTwo.holds_constraintsOf_iff hw ha).symm)
  rw [List.forall_mem_append, List.forall_mem_append]
  exact (fixtureTwo_laws_iff_three a).trans
    ⟨fun ⟨hc, hn, hv⟩ => ⟨⟨(fixtureTwo.cocycleForms_zeroAt_iff a).mpr hc,
        (fixtureTwo.naturalityForms_zeroAt_iff a).mpr hn⟩,
        (fixtureTwo.verticalForms_zeroAt_iff a).mpr hv⟩,
      fun ⟨⟨hc, hn⟩, hv⟩ => ⟨(fixtureTwo.cocycleForms_zeroAt_iff a).mp hc,
        (fixtureTwo.naturalityForms_zeroAt_iff a).mp hn,
        (fixtureTwo.verticalForms_zeroAt_iff a).mp hv⟩⟩

/-! ### Fixture 1 -/

/-- **At fixture 1, the seven laws are the solved form** (calibration; ledger G1.rel, given S0.*
and L.encoding), at every assignment, in `Z/3`: as `fixtureTwo_laws_iff`, by
`fixtureOne_solved_of_forms` and `fixtureOne_forms_of_solved`. -/
theorem fixtureOne_laws_iff (a : Nat → Nat) :
    fixtureOne.Laws a ↔ ∀ p ∈ fixtureOneSolution, EqMod 3 (a p.1) (p.2.eval a) :=
  (fixtureOne.forms_zeroAt_iff a).symm.trans
    (Iff.trans ⟨Form.zeroAt_of_spanCheck fixtureOne_solved_of_forms,
        Form.zeroAt_of_spanCheck fixtureOne_forms_of_solved⟩
      (solvedForms_zeroAt_iff 3 fixtureOneSolution a))

/-- **At fixture 1, the seven laws of a record are ten equations between numbers below 3**
(calibration; ledger G1.rel, given S0.* and L.encoding). -/
theorem fixtureOne_records_iff {a : Nat → Nat} (ha : fixtureOne.IsRecord a) :
    fixtureOne.Laws a ↔
      a 1 = a 0 ∧ a 3 = (2 * a 2) % 3 ∧ a 5 = a 4 ∧ a 7 = a 6 ∧ a 8 = (2 * a 6) % 3 ∧
        a 9 = (2 * a 6) % 3 ∧ a 10 = a 6 ∧ a 11 = a 6 ∧ a 12 = (2 * a 6) % 3 ∧
        a 13 = (2 * a 6) % 3 := by
  have r : ∀ i, i < 14 → a i < 3 := fun i hi =>
    ha i (by rw [fixtureOneCounts_holds.2.1]; exact hi)
  have c1 := eqMod_three_coord _ (r 1 (by decide)) _ (r 0 (by decide))
  have c3 := eqMod_three_double _ (r 3 (by decide)) _ (r 2 (by decide))
  have c5 := eqMod_three_coord _ (r 5 (by decide)) _ (r 4 (by decide))
  have c7 := eqMod_three_coord _ (r 7 (by decide)) _ (r 6 (by decide))
  have c8 := eqMod_three_double _ (r 8 (by decide)) _ (r 6 (by decide))
  have c9 := eqMod_three_double _ (r 9 (by decide)) _ (r 6 (by decide))
  have c10 := eqMod_three_coord _ (r 10 (by decide)) _ (r 6 (by decide))
  have c11 := eqMod_three_coord _ (r 11 (by decide)) _ (r 6 (by decide))
  have c12 := eqMod_three_double _ (r 12 (by decide)) _ (r 6 (by decide))
  have c13 := eqMod_three_double _ (r 13 (by decide)) _ (r 6 (by decide))
  rw [fixtureOne_laws_iff]
  show (∀ p ∈ [((1 : Nat), Form.coord 0), (3, ⟨[(2, 2)], 0⟩), (5, Form.coord 4),
    (7, Form.coord 6), (8, ⟨[(6, 2)], 0⟩), (9, ⟨[(6, 2)], 0⟩), (10, Form.coord 6),
    (11, Form.coord 6), (12, ⟨[(6, 2)], 0⟩), (13, ⟨[(6, 2)], 0⟩)],
      EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun ⟨h1, h3, h5, h7, h8, h9, h10, h11, h12, h13, _⟩ =>
      ⟨c1.mp h1, c3.mp h3, c5.mp h5, c7.mp h7, c8.mp h8, c9.mp h9, c10.mp h10, c11.mp h11,
        c12.mp h12, c13.mp h13⟩,
    fun ⟨h1, h3, h5, h7, h8, h9, h10, h11, h12, h13⟩ =>
      ⟨c1.mpr h1, c3.mpr h3, c5.mpr h5, c7.mpr h7, c8.mpr h8, c9.mpr h9, c10.mpr h10,
        c11.mpr h11, c12.mpr h12, c13.mpr h13, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **Fixture 1, solved, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureOneSolved`. The first three clauses are computed by the kernel; the fourth is
`fixtureOne_laws_iff`, and the fifth `fixtureOne_records_iff`. So the solved form of fixture 1,
with its four free coordinates, is [Lean]. No axiom of choice. -/
theorem fixtureOneSolved_holds : fixtureOneSolved := by
  unfold fixtureOneSolved
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, fixtureOne_laws_iff,
    fun _ ha => fixtureOne_records_iff ha⟩

/-- **The record of a choice of the four free coordinates at fixture 1** (calibration; ledger
L.encoding): the fourteen coordinates that the solved form gives. -/
def fixtureOneRecord (u : List Nat) : Nat → Nat := fun i =>
  [u.getD 0 0, u.getD 0 0, u.getD 1 0, (2 * u.getD 1 0) % 3, u.getD 2 0, u.getD 2 0, u.getD 3 0,
    u.getD 3 0, (2 * u.getD 3 0) % 3, (2 * u.getD 3 0) % 3, u.getD 3 0, u.getD 3 0,
    (2 * u.getD 3 0) % 3, (2 * u.getD 3 0) % 3].getD i 0

/-- **The 81 records of fixture 1's solved form** (calibration; ledger L.encoding): at each
choice of four numbers below 3, the record has the chosen values at the free coordinates, is in
range, and satisfies the ten equations; by the 81 cases, computed by the kernel. -/
theorem fixtureOneRecord_spec : ∀ u ∈ tuplesBelow [3, 3, 3, 3],
    fixtureOneFree.map (fixtureOneRecord u) = u ∧ (∀ i, i < 14 → fixtureOneRecord u i < 3) ∧
      fixtureOneRecord u 1 = fixtureOneRecord u 0 ∧
      fixtureOneRecord u 3 = (2 * fixtureOneRecord u 2) % 3 ∧
      fixtureOneRecord u 5 = fixtureOneRecord u 4 ∧
      fixtureOneRecord u 7 = fixtureOneRecord u 6 ∧
      fixtureOneRecord u 8 = (2 * fixtureOneRecord u 6) % 3 ∧
      fixtureOneRecord u 9 = (2 * fixtureOneRecord u 6) % 3 ∧
      fixtureOneRecord u 10 = fixtureOneRecord u 6 ∧
      fixtureOneRecord u 11 = fixtureOneRecord u 6 ∧
      fixtureOneRecord u 12 = (2 * fixtureOneRecord u 6) % 3 ∧
      fixtureOneRecord u 13 = (2 * fixtureOneRecord u 6) % 3 := by
  decide +kernel

/-- **Fixture 1's free coordinates are coordinates** (calibration; ledger L.encoding). -/
theorem fixtureOne_free_lt : ∀ i ∈ fixtureOneFree, i < fixtureOne.coordinates.length := by
  rw [fixtureOneCounts_holds.2.1]
  decide

/-- **The 81 records of fixture 1's solved form satisfy the seven laws** (calibration; ledger
G1.rel, given S0.* and L.encoding): `fixtureOneRecord_spec`, read through
`fixtureOne_records_iff`. -/
theorem fixtureOne_record_laws :
    ∀ u ∈ tuplesBelow (fixtureOneFree.map fun _ => fixtureOne.modulus),
      fixtureOneFree.map (fixtureOneRecord u) = u ∧ fixtureOne.IsRecord (fixtureOneRecord u) ∧
        fixtureOne.Laws (fixtureOneRecord u) := fun u hu => by
  obtain ⟨h₁, h₂, h₃⟩ := fixtureOneRecord_spec u hu
  have hr : fixtureOne.IsRecord (fixtureOneRecord u) := fun i hi =>
    h₂ i (by rw [← fixtureOneCounts_holds.2.1]; exact hi)
  exact ⟨h₁, hr, (fixtureOne_records_iff hr).mpr h₃⟩

/-- **A record of which fixture 1's laws hold is the record of its own four free coordinates**
(calibration; ledger G1.rel, given S0.* and L.encoding), at each of the fourteen coordinates. -/
theorem fixtureOne_record_cover : ∀ a : Nat → Nat, fixtureOne.IsRecord a → fixtureOne.Laws a →
    ∀ i, i < fixtureOne.coordinates.length → a i = fixtureOneRecord (fixtureOneFree.map a) i :=
  fun a ha hl i hi => by
    obtain ⟨h1, h3, h5, h7, h8, h9, h10, h11, h12, h13⟩ := (fixtureOne_records_iff ha).mp hl
    rw [fixtureOneCounts_holds.2.1] at hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact h1
    | 2, _ => rfl
    | 3, _ => exact h3
    | 4, _ => rfl
    | 5, _ => exact h5
    | 6, _ => rfl
    | 7, _ => exact h7
    | 8, _ => exact h8
    | 9, _ => exact h9
    | 10, _ => exact h10
    | 11, _ => exact h11
    | 12, _ => exact h12
    | 13, _ => exact h13
    | i + 14, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 14 i))

/-- **Fixture 1 admits exactly 81 values** (calibration; ledger G1.rel, given S0.* and
L.encoding; `reproduce.out`, l. 16): the first clause of `fixtureOneAdmitted`, by
`Tables.admitted_values` at the solved form. *Admission* only: no pole, and no axiom of
choice. -/
theorem fixtureOne_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 81 ∧
      ∀ v, GuardAdmitted fixtureOne.shape.sort (fixtureOne.shape.guards fixtureOne.constraints)
        v ↔ v ∈ L :=
  have h := fixtureOne.admitted_values fixtureOneFree fixtureOneRecord fixtureOne_free_lt
    fixtureOne_record_laws fixtureOne_record_cover
  ⟨_, h.1, (List.length_map _).trans (by decide +kernel), h.2⟩

/-- **Fixture 1's admitted records, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; H8-15d, l. 35; `reproduce.out`, l. 16): `fixtureOneAdmitted`, by
`Tables.admitted_classes` at the solved form: the 81 records of `fixtureOneRecord_spec` satisfy
the laws (`fixtureOne_record_laws`), and every record of which the laws hold is the record of its
own four free coordinates (`fixtureOne_record_cover`). So fixture 1's 81 admitted values are
[Lean], and agree with the reproduction's [computed] 81; no assignment is enumerated beyond the
81 choices. The classes of members are #520's classification, through #530 and #535, and use
`Classical.choice`, as it does; the count alone is `fixtureOne_admitted_values`, which does
not. -/
theorem fixtureOneAdmitted_holds : fixtureOneAdmitted := by
  obtain ⟨L, hnodup, hlength, hadm, hcls⟩ := fixtureOne.admitted_classes fixtureOneFree
    fixtureOneRecord fixtureOne_free_lt fixtureOne_record_laws fixtureOne_record_cover
  exact ⟨L, hnodup, hlength.trans (by decide +kernel), hadm, hcls⟩

/-! ## 3. A regression at two objects

The two fixtures of H8-15d have one object, and their 2-cells are automorphisms. This regression,
stated and proved here, exercises the typing tests at tables with two objects: each law's
instances are listed fibre by fibre. It is this module's own, with no reference count. -/

/-- **Tables with two objects** (calibration; ledger L.encoding): two objects `x` and `y` with
their identity 1-cells and identity 2-cells only; the fibre over `x` is one point with the two
arrows of `C2`, the numbers `0` and `1`, and the fibre over `y` one point with the three arrows of
`C3`, the numbers `2`, `3` and `4`; the 1-cells act as the identity. `m = 3`. Entries at pairs
that are not well-typed are `0`, or the identity's, and no law reads them. -/
def twoObjects : Tables where
  modulus := 3
  cells1 := 2
  cells2 := 2
  points := 2
  arrows := 5
  sources1 := [0, 1]
  targets1 := [0, 1]
  identities1 := [0, 1]
  composites1 := [[0, 0], [0, 1]]
  sources2 := [0, 1]
  targets2 := [0, 1]
  identities2 := [0, 1]
  verticals := [[0, 0], [0, 1]]
  horizontals := [[0, 0], [0, 1]]
  bases := [0, 1]
  sources := [0, 0, 1, 1, 1]
  targets := [0, 0, 1, 1, 1]
  identities := [0, 2]
  composites := [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 2, 3, 4], [0, 0, 3, 4, 2],
    [0, 0, 4, 2, 3]]
  pointImages := [[0, 1], [0, 1]]
  arrowImages := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4]]
  components := [[0, 2], [0, 2]]

/-- **The free coordinates at two objects** (calibration; ledger L.encoding): `c(1, 1)` over `x`,
and `c(3, 3)` and `c(3, 4)` over `y`. -/
def twoObjectsFree : List Nat := [0, 1, 2]

/-- **The solved form at two objects** (calibration; ledger L.encoding): `c(4, 3) = c(3, 4)` and
`c(4, 4) = c(3, 4) − c(3, 3)`, in `Z/3`; the cocycle over `x` is free. -/
def twoObjectsSolution : List (Nat × Form) := [(3, .coord 2), (4, ⟨[(1, 2), (2, 1)], 0⟩)]

/-- **The certificates at two objects** (calibration; ledger L.encoding): each solved form as a
multiple of one cocycle instance, by its place among the 64 generated forms. -/
def twoObjectsCertificates : List (List (Int × Nat)) := [[(2, 21)], [(2, 30)]]

/-- **At two objects, the instances are listed fibre by fibre, and the system is the two fibres'**
(calibration; ledger G1.rel, given S0.* and L.encoding; H8-15b, l. 17, "Enumerate all well-typed
indices of each law"): at `twoObjects`, *equalities of lists and of numbers*, each computed by the
kernel, and one count of admitted values.
- The coordinates are `c(1, 1)` in the fibre over `x`, and `c(3, 3)`, `c(3, 4)`, `c(4, 3)` and
  `c(4, 4)` in the fibre over `y`: 5. No `c` pairs arrows of two fibres, and there is no `b`, `t`
  or `z`, every 1-cell and 2-cell being an identity.
- The instances by family are 35, 13, 5, 2, 5, 2 and 2, in all 64: the cocycle family has
  `2³ + 3³` instances and not `5³`, the functor family `2² + 3²`, the naturality and compositor
  naturality families `2 + 3`, and the vertical, associativity and horizontal families one for
  each object. So the typing tests keep an index in one fibre, over the right object.
- 8 instances have a form that is not zero, all in the cocycle family and in the fibre over `y`;
  the largest scope is 3.
- The compiled family admits exactly 27 values: 3 for the fibre over `x` times 9 for the fibre
  over `y`. These are the numbers of normalised 2-cocycles of `C2` and of `C3` with values in
  `Z/3` [hand, by this module's author: a normalised 2-cochain of `C2` is one value and is a
  cocycle; those of `C3` are the 3 coboundaries times `H²(C3; Z/3)`, of order 3].

New numbers [Lean], with no reference in the reproduction, which has no table with two objects;
*admission* in the last clause, with no pole and no axiom of choice. -/
def fixtureTwoObjects : Prop :=
  twoObjects.coordinates = [.c 1 1, .c 3 3, .c 3 4, .c 4 3, .c 4 4] ∧
  twoObjects.instanceCounts = [35, 13, 5, 2, 5, 2, 2] ∧
  twoObjects.instanceCounts = [2 ^ 3 + 3 ^ 3, 2 ^ 2 + 3 ^ 2, 2 + 3, 2, 2 + 3, 2, 2] ∧
  twoObjects.constraints.length = 64 ∧
  twoObjects.nonzeroCounts = [8, 0, 0, 0, 0, 0, 0] ∧
  twoObjects.largestScope = 3 ∧
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 27 ∧ 27 = 3 * 9 ∧
    ∀ v, GuardAdmitted twoObjects.shape.sort (twoObjects.shape.guards twoObjects.constraints)
      v ↔ v ∈ L

/-- **At two objects, the solved forms are combinations of the generated forms** (calibration;
ledger L.encoding), computed by the kernel. -/
theorem twoObjects_solved_of_forms :
    Form.spanCheck 3 twoObjects.forms (solvedForms twoObjectsSolution) twoObjectsCertificates =
      true := by
  decide +kernel

/-- **At two objects, every generated form is a combination of the solved forms** (calibration;
ledger L.encoding), computed by the kernel. -/
theorem twoObjects_forms_of_solved :
    Form.spanCheck 3 (solvedForms twoObjectsSolution) twoObjects.forms
      (twoObjects.forms.map (Form.reduction (twoObjectsSolution.map fun p => p.1))) = true := by
  decide +kernel

/-- **A coordinate equal to twice one coordinate plus another, in `Z/3`** (calibration; ledger
L.encoding). -/
theorem eqMod_three_doublePlus : ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → ∀ z : Nat, z < 3 →
    (EqMod 3 (x : Int) (0 + (2 * (y : Int) + (1 * (z : Int) + 0))) ↔ x = (2 * y + z) % 3) := by
  decide

/-- **At two objects, the seven laws of a record are two equations between numbers below 3**
(calibration; ledger G1.rel, given S0.* and L.encoding): through the solved form, as at the two
fixtures. -/
theorem twoObjects_records_iff {a : Nat → Nat} (ha : twoObjects.IsRecord a) :
    twoObjects.Laws a ↔ a 3 = a 2 ∧ a 4 = (2 * a 1 + a 2) % 3 := by
  have hlen : twoObjects.coordinates.length = 5 := by decide +kernel
  have r : ∀ i, i < 5 → a i < 3 := fun i hi => ha i (by rw [hlen]; exact hi)
  have c3 := eqMod_three_coord _ (r 3 (by decide)) _ (r 2 (by decide))
  have c4 := eqMod_three_doublePlus _ (r 4 (by decide)) _ (r 1 (by decide)) _ (r 2 (by decide))
  have hlaws : twoObjects.Laws a ↔
      ∀ p ∈ twoObjectsSolution, EqMod 3 (a p.1) (p.2.eval a) :=
    (twoObjects.forms_zeroAt_iff a).symm.trans
      (Iff.trans ⟨Form.zeroAt_of_spanCheck twoObjects_solved_of_forms,
          Form.zeroAt_of_spanCheck twoObjects_forms_of_solved⟩
        (solvedForms_zeroAt_iff 3 twoObjectsSolution a))
  rw [hlaws]
  show (∀ p ∈ [((3 : Nat), Form.coord 2), (4, ⟨[(1, 2), (2, 1)], 0⟩)],
    EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun ⟨h3, h4, _⟩ => ⟨c3.mp h3, c4.mp h4⟩,
    fun ⟨h3, h4⟩ => ⟨c3.mpr h3, c4.mpr h4, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **The record of a choice of the three free coordinates at two objects** (calibration; ledger
L.encoding). -/
def twoObjectsRecord (u : List Nat) : Nat → Nat := fun i =>
  [u.getD 0 0, u.getD 1 0, u.getD 2 0, u.getD 2 0, (2 * u.getD 1 0 + u.getD 2 0) % 3].getD i 0

/-- **The 27 records of the solved form at two objects** (calibration; ledger L.encoding): by the
27 cases, computed by the kernel. -/
theorem twoObjectsRecord_spec : ∀ u ∈ tuplesBelow [3, 3, 3],
    twoObjectsFree.map (twoObjectsRecord u) = u ∧ (∀ i, i < 5 → twoObjectsRecord u i < 3) ∧
      twoObjectsRecord u 3 = twoObjectsRecord u 2 ∧
      twoObjectsRecord u 4 = (2 * twoObjectsRecord u 1 + twoObjectsRecord u 2) % 3 := by
  decide +kernel

/-- **At two objects, the instances are listed fibre by fibre, and the system is the two fibres',
proved** (calibration; ledger G1.rel, given S0.* and L.encoding): `fixtureTwoObjects`. The counts
are computed by the kernel; the 27 admitted values are counted by `Tables.admitted_values` at the
solved form (`twoObjects_records_iff`, `twoObjectsRecord_spec`), as at the two fixtures. No axiom
of choice. -/
theorem fixtureTwoObjects_holds : fixtureTwoObjects := by
  have hlen : twoObjects.coordinates.length = 5 := by decide +kernel
  have h := twoObjects.admitted_values twoObjectsFree twoObjectsRecord
    (by rw [hlen]; decide)
    (fun u hu => by
      obtain ⟨h₁, h₂, h₃⟩ := twoObjectsRecord_spec u hu
      have hr : twoObjects.IsRecord (twoObjectsRecord u) := fun i hi =>
        h₂ i (by rw [← hlen]; exact hi)
      exact ⟨h₁, hr, (twoObjects_records_iff hr).mpr h₃⟩)
    (fun a ha hl i hi => by
      obtain ⟨h3, h4⟩ := (twoObjects_records_iff ha).mp hl
      rw [hlen] at hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => exact h3
      | 4, _ => exact h4
      | i + 5, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 5 i)))
  unfold fixtureTwoObjects
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    _, h.1, (List.length_map _).trans (by decide +kernel), by decide, h.2⟩

end CentralLaws

end TranscendentalSyntax.MLL.CaseTyped
