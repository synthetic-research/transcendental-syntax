import Calibration.SequentTestCorrespondenceExamples
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# Lemma 5.2 and Lemma 5.12 counting classes: `⊢ X⊥ ⅋ X`

A calibration of `ProofStructureTestClasses` (#135, comment 6361688848, PR (c)), on #201's
`parAxiom`, the axiom `(0, 1)` under the par `2 = 0 ⅋ 1`, whose conclusion is labelled by the
sequent `⊢ X⊥ ⅋ X` (`SequentTestsExamples`), against its vehicle `+t.Φ^ax_S`.

- **Lemma 5.2's instance (ii), counting classes** (`parAxiom_instance_ii`): for each switching,
  with `Φ` the test, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent presentations,
  multiplicities included.
- **Orthogonality counting classes** (`parAxiom_orthogonalClasses`): for each switching, the
  test is `⊥^fin`, and `⊥^1`, to the vehicle, counting classes, exactly when its execution is.
- **Lemma 5.12 counting classes** (`parAxiom_lemma5_12_classes`): for each switching, the
  behaviour `{Ψ}^⊥` of the vehicle contains the test exactly when it contains its execution,
  for `⊥^fin` and `⊥^1` counting classes.
- **Instance (i) against instance (ii), counting classes** (`parAxiom_instances_classes`): for
  each switching, `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters` is orthogonal to the vehicle, counting
  classes, exactly when the structure's test is.

No execution is computed: the hypotheses are checked by `decide` and `rfl`, and the general
theorems do the rest. Not every constellation has this behaviour: in #192's constellation the
class reading of Lemma 3.17 fails, and its component for the executed colours is a loop, not a
tree (`PartialExecutionTreesExamples.multiplicity_not_trees`); the components of a test are
trees (#221).
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestClassesExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples SequentTestsExamples
  SequentTestCorrespondenceExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's instance (ii), counting classes, for `⊢ X⊥ ⅋ X`**: for each switching, with
`Φ` the test and `Ψ` the vehicle, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent presentations,
multiplicities included. -/
theorem parAxiom_instance_ii (b : Bool) :
    ∃ Φ, parAxiom.test? [b] = some Φ ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion parAxiomVehicle)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion parAxiomVehicle) selectCT) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, hΦ, test_vehicle_executionRaw_presentationEquivalent hMGU parAxiom_wellFormed
    parAxiom_cutFree hΦ parAxiom_testVehicle⟩

/-- **Orthogonality counting classes, for `⊢ X⊥ ⅋ X`**: for each switching, the test is
`⊥^fin`, and `⊥^1`, to the vehicle, counting classes, exactly when its execution is. -/
theorem parAxiom_orthogonalClasses (b : Bool) :
    ∃ Φ, parAxiom.test? [b] = some Φ ∧
      (OrthogonalFinClasses selectCT Φ parAxiomVehicle ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT)
          parAxiomVehicle) ∧
      (OrthogonalOneClasses selectCT Φ parAxiomVehicle ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT)
          parAxiomVehicle) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, hΦ,
    test_vehicle_orthogonalFinClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle,
    test_vehicle_orthogonalOneClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle⟩

/-- **Lemma 5.12 counting classes, for `⊢ X⊥ ⅋ X`**: for each switching, the behaviour `{Ψ}^⊥`
of the vehicle contains the test exactly when it contains its execution, for `⊥^fin` and
`⊥^1` counting classes. -/
theorem parAxiom_lemma5_12_classes (b : Bool) :
    ∃ Φ, parAxiom.test? [b] = some Φ ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT)
          (fun Φ' => Φ' = parAxiomVehicle) Φ ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT)
          (fun Φ' => Φ' = parAxiomVehicle) (rayInjectiveExecutionRaw hMGU Φ selectCT)) ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT)
          (fun Φ' => Φ' = parAxiomVehicle) Φ ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT)
          (fun Φ' => Φ' = parAxiomVehicle) (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, hΦ,
    test_lemma5_12_orthogonalFinClasses hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle,
    test_lemma5_12_orthogonalOneClasses hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle⟩

/-- **Instance (i) against instance (ii), counting classes, for `⊢ X⊥ ⅋ X`**: for each
switching, `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters` is `⊥^fin`, and `⊥^1`, to the vehicle, counting
classes, exactly when the structure's test is. -/
theorem parAxiom_instances_classes (b : Bool) :
    ∃ R, parAxiom.test? [b] = some R ∧
      (OrthogonalFinClasses selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
          parAxiomAdapters) parAxiomVehicle ↔ OrthogonalFinClasses selectCT R parAxiomVehicle) ∧
      (OrthogonalOneClasses selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
          parAxiomAdapters) parAxiomVehicle ↔ OrthogonalOneClasses selectCT R parAxiomVehicle) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨R, hR,
    sequentTest_test_orthogonalFinClasses_iff parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    sequentTest_test_orthogonalOneClasses_iff parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle⟩

end TranscendentalSyntax.MLL.ProofStructureTestClassesExamples
