import Calibration.ProofStructureTestExistenceExamples
import Calibration.SequentTestCorrespondenceExamples
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# Lemma 5.2 and Lemma 5.12 counting classes: `⊢ X⊥ ⅋ X`, and a nested fixture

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
- **A nested fixture with two conclusions** (#224's review): `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, a tensor
  under a par (`ProofStructureTestExistenceExamples.tensorUnderPar`). Instance (ii) counting
  classes holds for it (`tensorUnderPar_instance_ii`), and so does the comparison of the two
  instances counting classes (`tensorUnderPar_instances_classes`). Its typing is checked by
  `decide`, and its test, adapters and vehicle come from #222's existence theorems.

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

/-! ## A nested fixture with two conclusions: `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` -/

section TensorPar

open ProofStructureTestExistenceExamples

/-- **Lemma 5.2's instance (ii), counting classes, for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`**: for each
switching, with `Φ` the test and `Ψ` the vehicle, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are
equivalent presentations, multiplicities included. -/
theorem tensorUnderPar_instance_ii (b : Bool) :
    ∃ Φ Ψ : RawConstellation signature, tensorUnderPar.test? [b] = some Φ ∧
      tensorUnderPar.testVehicle? = some Ψ ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp
    (test?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1 (choices := [b]) rfl)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp
    (testVehicle?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_vehicle_executionRaw_presentationEquivalent hMGU
    tensorUnderPar_facts.1 tensorUnderPar_cutFree hΦ hΨ⟩

/-- **Instance (i) against instance (ii), counting classes, for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`**:
for each switching `ϕ` of the sequent, `Test(⊢ Y⊥, X⊥ ⅋ (X ⊗ Y))^ϕ ⊎ Φ_adapters` is
`⊥^fin`, and `⊥^1`, to the vehicle, counting classes, exactly when the structure's test
is. -/
theorem tensorUnderPar_instances_classes (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature,
      tensorUnderPar.test? (tensorUnderPar.switchingOf ϕ) = some R ∧
      tensorUnderPar.adapters? = some A ∧ tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT R V) ∧
      (OrthogonalOneClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT R V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (test?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1 (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp
    (adapters?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (testVehicle?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1)
  exact ⟨R, A, V, hR, hA, hV,
    sequentTest_test_orthogonalFinClasses_iff tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV,
    sequentTest_test_orthogonalOneClasses_iff tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV⟩

end TensorPar

end TranscendentalSyntax.MLL.ProofStructureTestClassesExamples
