import Calibration.SequentTestCorrespondenceExamples
import TranscendentalSyntax.SequentTestClasses

/-!
# Lemma 5.2's instance (i) counting classes: `⊢ X⊥ ⅋ X`

A calibration of `SequentTestClasses` (#135, the follow-ups to #224's review), on #201's
`parAxiom`, the axiom `(0, 1)` under the par `2 = 0 ⅋ 1`, whose conclusion is labelled by the
sequent `⊢ X⊥ ⅋ X` (`SequentTestsExamples`), against its vehicle `Ψ = +t.Φ^ax_S`, for both
switchings.

- **The renamed test is acyclic** (`parAxiom_renamedTest_acyclic`): for each switching, #217's
  renaming of the test has an acyclic dependency graph for `{±c}`.
- **Lemma 5.2's instance (i), counting classes** (`parAxiom_instance_i_classes`): for each
  switching, with `T = Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters` (`parAxiomSequentTest`), `Ex(Ex(T) ⊎ Ψ)`
  and `Ex(T ⊎ Ψ)` are equivalent presentations, multiplicities included. So `T` is `⊥^fin`,
  and `⊥^1`, to the vehicle, counting classes, exactly when `Ex(T)` is, either way round
  (`parAxiom_instance_i_orthogonalClasses`), and the behaviour `{Ψ}^⊥` contains `T` exactly
  when it contains `Ex(T)` (`parAxiom_instance_i_lemma5_12_classes`).
- **With nothing assumed constructed.** Only well-formedness, cut-freeness and the typing are
  checked; the test, the adapters and the vehicle are then given by #222's existence lemmas.
  - Instance (ii), for each switching (`parAxiom_instance_ii_classes_of_wellTyped`,
    `parAxiom_test_lemma5_12_classes_of_wellTyped`).
  - Instance (i) against instance (ii), for every switching of the sequent
    (`parAxiom_instances_classes_of_wellTyped`).
  - Instance (i), for every switching of the sequent
    (`parAxiom_instance_i_classes_of_wellTyped`,
    `parAxiom_sequentTest_lemma5_12_classes_of_wellTyped`).

No execution is computed: the hypotheses are checked by `decide` and `rfl`, and the general
theorems do the rest.
-/

namespace TranscendentalSyntax.MLL.SequentTestClassesExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples SequentTestsExamples
  SequentTestCorrespondenceExamples

/-- `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters`, for the switching `ϕ` that is `b` everywhere. -/
abbrev parAxiomSequentTest (b : Bool) : RawConstellation signature :=
  (sequentTest parAxiomSequent fun _ => b).disjointUnion parAxiomAdapters

/-- **The renamed test of `⊢ X⊥ ⅋ X` is acyclic**: for each switching, the test renamed by
`μ` has an acyclic dependency graph for `{±c}`. -/
theorem parAxiom_renamedTest_acyclic (b : Bool) :
    ∃ R, parAxiom.test? [b] = some R ∧ DependencyAcyclic (R.mapRays (testRename μ)) selectC := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨R, hR, renamedTest_dependencyAcyclic parAxiom_wellFormed parAxiom_cutFree
    parAxiom_wellTyped.1 hR⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's instance (i), counting classes, for `⊢ X⊥ ⅋ X`**: for each switching, with
`T = Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters`, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are equivalent
presentations, multiplicities included. -/
theorem parAxiom_instance_i_classes (b : Bool) :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b) selectCT).disjointUnion
          parAxiomVehicle) selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU ((parAxiomSequentTest b).disjointUnion parAxiomVehicle)
        selectCT) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact sequentTest_vehicle_executionRaw_presentationEquivalent hMGU parAxiom_wellFormed
    parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
    parAxiom_testVehicle

/-- **Orthogonality counting classes in instance (i), for `⊢ X⊥ ⅋ X`**: for each switching,
`T` is `⊥^fin`, and `⊥^1`, to the vehicle, counting classes, exactly when `Ex(T)` is, either
way round. -/
theorem parAxiom_instance_i_orthogonalClasses (b : Bool) :
    (OrthogonalFinClasses selectCT (parAxiomSequentTest b) parAxiomVehicle ↔
      OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b)
        selectCT) parAxiomVehicle) ∧
    (OrthogonalOneClasses selectCT (parAxiomSequentTest b) parAxiomVehicle ↔
      OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b)
        selectCT) parAxiomVehicle) ∧
    (OrthogonalFinClasses selectCT parAxiomVehicle (parAxiomSequentTest b) ↔
      OrthogonalFinClasses selectCT parAxiomVehicle
        (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b) selectCT)) ∧
    (OrthogonalOneClasses selectCT parAxiomVehicle (parAxiomSequentTest b) ↔
      OrthogonalOneClasses selectCT parAxiomVehicle
        (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b) selectCT)) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨sequentTest_vehicle_orthogonalFinClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    sequentTest_vehicle_orthogonalOneClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    vehicle_sequentTest_orthogonalFinClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    vehicle_sequentTest_orthogonalOneClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle⟩

/-- **Lemma 5.12 counting classes in instance (i), for `⊢ X⊥ ⅋ X`**: for each switching, the
behaviour `{Ψ}^⊥` of the vehicle contains `T` exactly when it contains `Ex(T)`, for `⊥^fin` and
`⊥^1` counting classes. -/
theorem parAxiom_instance_i_lemma5_12_classes (b : Bool) :
    (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (parAxiomSequentTest b) ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b) selectCT)) ∧
    (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (parAxiomSequentTest b) ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU (parAxiomSequentTest b) selectCT)) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨sequentTest_lemma5_12_orthogonalFinClasses hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    sequentTest_lemma5_12_orthogonalOneClasses hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle⟩

/-- **Lemma 5.2's instance (ii), counting classes, for `⊢ X⊥ ⅋ X`, with nothing assumed
constructed**: for each switching, the test `Φ` and the vehicle `Ψ` exist, `Ex(Ex(Φ) ⊎ Ψ)` and
`Ex(Φ ⊎ Ψ)` are equivalent presentations, and `Φ` is `⊥^fin`, and `⊥^1`, to `Ψ`, counting
classes, exactly when `Ex(Φ)` is. -/
theorem parAxiom_instance_ii_classes_of_wellTyped (b : Bool) :
    (∃ Φ Ψ : RawConstellation signature, parAxiom.test? [b] = some Φ ∧
      parAxiom.testVehicle? = some Ψ ∧
      (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT)) ∧
    (∃ Φ Ψ : RawConstellation signature, parAxiom.test? [b] = some Φ ∧
      parAxiom.testVehicle? = some Ψ ∧
      (OrthogonalFinClasses selectCT Φ Ψ ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ)) ∧
    (∃ Φ Ψ : RawConstellation signature, parAxiom.test? [b] = some Φ ∧
      parAxiom.testVehicle? = some Ψ ∧
      (OrthogonalOneClasses selectCT Φ Ψ ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ)) :=
  ⟨test_vehicle_executionRaw_presentationEquivalent_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 rfl,
    test_vehicle_orthogonalFinClasses_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 rfl,
    test_vehicle_orthogonalOneClasses_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 rfl⟩

/-- **Lemma 5.12 counting classes for the tests of `⊢ X⊥ ⅋ X`, with nothing assumed
constructed**: for each switching, the behaviour `{Ψ}^⊥` of the vehicle contains the test `Φ`
exactly when it contains `Ex(Φ)`, for `⊥^fin` and `⊥^1` counting classes. -/
theorem parAxiom_test_lemma5_12_classes_of_wellTyped (b : Bool) :
    (∃ Φ Ψ : RawConstellation signature, parAxiom.test? [b] = some Φ ∧
      parAxiom.testVehicle? = some Ψ ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT))) ∧
    (∃ Φ Ψ : RawConstellation signature, parAxiom.test? [b] = some Φ ∧
      parAxiom.testVehicle? = some Ψ ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT))) :=
  ⟨test_lemma5_12_orthogonalFinClasses_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 rfl,
    test_lemma5_12_orthogonalOneClasses_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 rfl⟩

/-- **Instance (i) against instance (ii), counting classes, for `⊢ X⊥ ⅋ X`, with nothing
assumed constructed**: for every switching `ϕ` of the sequent, the structure's test, the
adapters and the vehicle exist, and `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters` is `⊥^fin`, and `⊥^1`, to
the vehicle, counting classes, exactly when the structure's test is. -/
theorem parAxiom_instances_classes_of_wellTyped (ϕ : SequentVertex → Bool) :
    (∃ R A V : RawConstellation signature, parAxiom.test? (parAxiom.switchingOf ϕ) = some R ∧
      parAxiom.adapters? = some A ∧ parAxiom.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT R V)) ∧
    (∃ R A V : RawConstellation signature, parAxiom.test? (parAxiom.switchingOf ϕ) = some R ∧
      parAxiom.adapters? = some A ∧ parAxiom.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT R V)) :=
  ⟨sequentTest_test_orthogonalFinClasses_of_wellTyped parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_test_orthogonalOneClasses_of_wellTyped parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ⟩

/-- **Lemma 5.2's instance (i), counting classes, for `⊢ X⊥ ⅋ X`, with nothing assumed
constructed**: for every switching `ϕ` of the sequent, the adapters `Φ` and the vehicle `Ψ`
exist, and with `T = Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ`, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are equivalent
presentations, and `T` is `⊥^fin`, and `⊥^1`, to `Ψ`, counting classes, exactly when `Ex(T)`
is. -/
theorem parAxiom_instance_i_classes_of_wellTyped (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU
          (((sequentTest parAxiomSequent ϕ).disjointUnion A).disjointUnion V) selectCT)) ∧
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT) V)) ∧
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT) V)) :=
  ⟨sequentTest_vehicle_executionRaw_presentationEquivalent_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_vehicle_orthogonalFinClasses_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_vehicle_orthogonalOneClasses_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ⟩

/-- **Lemma 5.12 counting classes in instance (i), for `⊢ X⊥ ⅋ X`, with nothing assumed
constructed**: for every switching `ϕ` of the sequent, the adapters `Φ` and the vehicle `Ψ`
exist, and the behaviour `{Ψ}^⊥` contains `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ` exactly when it contains its
execution, for `⊥^fin` and `⊥^1` counting classes. -/
theorem parAxiom_sequentTest_lemma5_12_classes_of_wellTyped (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest parAxiomSequent ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT))) ∧
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest parAxiomSequent ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT))) :=
  ⟨sequentTest_lemma5_12_orthogonalFinClasses_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_lemma5_12_orthogonalOneClasses_of_wellTyped hMGU parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ⟩

end TranscendentalSyntax.MLL.SequentTestClassesExamples
