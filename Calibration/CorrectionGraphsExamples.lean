import Calibration.ProofStructureTestExamples
import Calibration.SequentTestsExamples
import TranscendentalSyntax.CorrectionGraphs

/-!
# Correction graphs and the structural realisation of tests

A calibration of `SwitchingGraphWalks` and `CorrectionGraphs` (ES2022 Defs 4.23–4.24 and
Lemma 4.28) on two cut-free structures, `⊢ X⊥ ⅋ X` and ES2022 Figure 29's incorrect one.

- **`⊢ X⊥ ⅋ X`** (`ProofStructureTestExecutionExamples.parAxiom`: the axiom `(0, 1)` and the par
  `2 = 0 ⅋ 1`) is MLL- and MLL+MIX-correct (`parAxiom_correctMLL`, `parAxiom_correctMIX`): both
  switching graphs are forests and connected, so neither has a cycle (`parAxiom_not_hasCycle`).
  By Lemma 4.28, for both switchings the dependency graph of the test beside the vehicle is
  acyclic and connected (`parAxiom_dependency`), and through the criterion
  (`correctMLL_iff_dependency`) the same follows from `CorrectMLL` with nothing computed on the
  constellations (`parAxiom_dependency_of_correctMLL`).
- **Figure 29** (`ProofStructureTestExamples.figure29`: the axiom `(1, 2)` and the tensor
  `3 = 1 ⊗ 2`) is not MLL-correct (`figure29_not_correctMLL`): its one switching graph is
  connected (`figure29_connected`) but has the cycle `1 → 2 → 3 → 1` along the axiom and the
  tensor's two edges (`figure29_hasCycle`). By Lemma 4.28 the cycle lifts to a closed
  non-backtracking walk of the dependency graph of the test beside the vehicle
  (`figure29_dependencyCycle`), Figure 29's "computational cycle (a loop in a program)", so the
  dependency graph is not acyclic (`figure29_not_dependencyAcyclic`), though it is connected
  (`figure29_linkConnected`).
-/

namespace TranscendentalSyntax.MLL.CorrectionGraphsExamples

open SourceStellar ProofStructure

/-! ## `⊢ X⊥ ⅋ X` -/

open ProofStructureTestExecutionExamples in
/-- **`⊢ X⊥ ⅋ X` is correct for MLL.** -/
theorem parAxiom_correctMLL : parAxiom.CorrectMLL = true := by decide

open ProofStructureTestExecutionExamples in
/-- **And for MLL+MIX.** -/
theorem parAxiom_correctMIX : parAxiom.CorrectMIX = true := by decide

open ProofStructureTestExecutionExamples in
/-- Both switching graphs are forests. -/
theorem parAxiom_forest (b : Bool) : (parAxiom.switching [b]).forest = true := by
  cases b <;> decide

open ProofStructureTestExecutionExamples in
/-- Both switching graphs are connected. -/
theorem parAxiom_connected (b : Bool) : (parAxiom.switching [b]).connected = true := by
  cases b <;> decide

open ProofStructureTestExecutionExamples in
/-- **Neither switching graph has a cycle.** -/
theorem parAxiom_not_hasCycle (b : Bool) : ¬ (parAxiom.switching [b]).HasCycle :=
  ((parAxiom.switching [b]).forest_eq_true_iff.mp (parAxiom_forest b)).2

open ProofStructureTestExecutionExamples in
/-- **Lemma 4.28 for `⊢ X⊥ ⅋ X`**: for both switchings, the dependency graph of the test beside
the vehicle is acyclic and connected. -/
theorem parAxiom_dependency (b : Bool) {R V : RawConstellation signature}
    (hR : parAxiom.test? [b] = some R) (hV : parAxiom.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ∧
      (R.disjointUnion V).LinkConnected selectCT :=
  ⟨(dependencyAcyclic_iff_forest SequentTestsExamples.parAxiom_wellFormed rfl hR hV).mpr
      (parAxiom_forest b),
    (linkConnected_iff_connected SequentTestsExamples.parAxiom_wellFormed rfl hR hV).mpr
      (parAxiom_connected b)⟩

open ProofStructureTestExecutionExamples in
/-- **The same through the criterion**, from `CorrectMLL` alone. -/
theorem parAxiom_dependency_of_correctMLL :
    ∀ (choices : List Bool) (R V : RawConstellation signature),
      parAxiom.test? choices = some R → parAxiom.testVehicle? = some V →
        DependencyAcyclic (R.disjointUnion V) selectCT ∧
          (R.disjointUnion V).LinkConnected selectCT :=
  ((correctMLL_iff_dependency SequentTestsExamples.parAxiom_wellFormed rfl
    SequentTestsExamples.parAxiom_wellTyped.1).mp parAxiom_correctMLL).2

/-! ## Figure 29 -/

open ProofStructureTestExamples in
theorem figure29_wellFormed : figure29.WellFormed = true := by decide

open ProofStructureTestExamples in
/-- **Figure 29's structure is not correct for MLL.** -/
theorem figure29_not_correctMLL : figure29.CorrectMLL = false := by decide

open ProofStructureTestExamples in
/-- Its switching graph is connected. -/
theorem figure29_connected : (figure29.switching []).connected = true := by decide

open ProofStructureTestExamples in
/-- But it is not a forest. -/
theorem figure29_not_forest : (figure29.switching []).forest = false := by decide

open ProofStructureTestExamples in
/-- **The cycle of Figure 29's switching graph**: along the axiom from `1` to `2`, back along
the tensor's edge from `2` to `3`, and along its edge from `3` to `1`. Its edges are the axiom
`(1, 2)` and the tensor's `(3, 1)` and `(3, 2)`. -/
theorem figure29_hasCycle : (figure29.switching []).HasCycle :=
  ⟨(⟨0, by decide⟩, false), (⟨1, by decide⟩, false),
    .cons (d' := (⟨2, by decide⟩, true)) (by decide) (by decide)
      (.cons (by decide) (by decide) (.single _)), by decide⟩

open ProofStructureTestExamples in
/-- **Lemma 4.28 turns the cycle into a cycle of the dependency graph** of Figure 29's test beside
its vehicle: a closed non-backtracking walk. -/
theorem figure29_dependencyCycle :
    ∃ t l : DependencyDart ((RawConstellation.ofList
        [binaryStar (colouredWith .t false (located (3 : Fin 4) (pathTerm [.left])))
            (coloured true (located (1 : Fin 4) gX)),
          binaryStar (colouredWith .t false (located (3 : Fin 4) (pathTerm [.right])))
            (coloured true (located (2 : Fin 4) gX)),
          ternaryStar (coloured false (located (1 : Fin 4) gX))
            (coloured false (located (2 : Fin 4) gX)) (coloured true (located (3 : Fin 4) gX)),
          binaryStar (coloured false (located (3 : Fin 4) gX))
            (located (3 : Fin 4) X)]).disjointUnion
        (RawConstellation.ofList
          [binaryStar (colouredWith .t true (located (3 : Fin 4) (pathTerm [.left])))
            (colouredWith .t true (located (3 : Fin 4) (pathTerm [.right])))])) selectCT,
      DependencyWalk t l ∧ l.head = t.tail :=
  exists_dependencyCycle_of_hasCycle figure29_wellFormed rfl figure29_test figure29_testVehicle
    figure29_hasCycle

open ProofStructureTestExamples in
/-- **So its dependency graph is not acyclic.** -/
theorem figure29_not_dependencyAcyclic {R V : RawConstellation signature}
    (hR : figure29.test? [] = some R) (hV : figure29.testVehicle? = some V) :
    ¬ DependencyAcyclic (R.disjointUnion V) selectCT := by
  rw [dependencyAcyclic_iff_forest figure29_wellFormed rfl hR hV, figure29_not_forest]
  exact Bool.false_ne_true

open ProofStructureTestExamples in
/-- **It is connected**, as the switching graph is. -/
theorem figure29_linkConnected {R V : RawConstellation signature}
    (hR : figure29.test? [] = some R) (hV : figure29.testVehicle? = some V) :
    (R.disjointUnion V).LinkConnected selectCT :=
  (linkConnected_iff_connected figure29_wellFormed rfl hR hV).mpr figure29_connected

end TranscendentalSyntax.MLL.CorrectionGraphsExamples
