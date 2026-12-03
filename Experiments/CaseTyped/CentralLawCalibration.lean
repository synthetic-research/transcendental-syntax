import Experiments.CaseTyped.CentralLawProofs

/-!
# R_c⁺: H8-15b's central laws as generated well-scoped systems, calibrated

DRAFT HEADER (replaced before this module's last commit).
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

set_option maxHeartbeats 2000000 in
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
at the pairs `(1, 1)`, `(2, 1)`, `(1, 2)` and `(2, 2)` of 2-cells, each with the multiplier `2`,
which is `−1` in `Z/3`. -/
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

set_option maxHeartbeats 2000000 in
/-- **At fixture 1, every generated form is a combination of the solved forms** (calibration;
ledger L.encoding): substituting the solved form in each of the 196 forms gives the zero form in
`Z/3`, computed by the kernel. -/
theorem fixtureOne_forms_of_solved :
    Form.spanCheck 3 (solvedForms fixtureOneSolution) fixtureOne.forms
      (fixtureOne.forms.map (Form.reduction (fixtureOneSolution.map fun p => p.1))) = true := by
  decide +kernel

end CentralLaws

end TranscendentalSyntax.MLL.CaseTyped
