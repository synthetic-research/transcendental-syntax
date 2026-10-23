import Calibration.ProofStructureTestExistenceExamples
import Calibration.SequentTestCorrespondenceExamples
import Calibration.TestMembershipExamples
import TranscendentalSyntax.SequentTestClasses

/-!
# Lemma 5.2's instance (i) counting classes: `⊢ X⊥ ⅋ X`, and a nested fixture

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
- **The sequent's test passes against the vehicle** (#228's review). #225 computed the one
  class of the structure's test beside the vehicle; #224's correspondence carries it to the
  sequent's test with its adapters, and #228's staged identity to that test's execution. So for
  every switching of the sequent, `T` and `Ex(T)` are `⊥^fin` and `⊥^1` to the vehicle,
  counting classes (`parAxiom_sequentTest_orthogonalClasses`) and on sets of entries
  (`parAxiom_sequentTest_orthogonal`), and the behaviour `{Ψ}^⊥` contains both
  (`parAxiom_sequentTest_mem_classes`, `parAxiom_sequentTest_mem`): both sides of the
  equivalences above hold, not only the equivalences.
- **The nested fixture** (#230's review): `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, a tensor under a par
  (`ProofStructureTestExistenceExamples.tensorUnderPar`), has instance (i) counting classes
  (`tensorUnderPar_instance_i_classes`, `tensorUnderPar_sequentTest_lemma5_12_classes`). So the
  sequent's test with its adapters, its execution, the structure's test and that test's
  execution are `⊥^fin`, and `⊥^1`, to the vehicle together or not at all
  (`tensorUnderPar_instances_agree`).

No execution is computed here: the hypotheses are checked by `decide` and `rfl`, the general
theorems do the rest, and the sequent's test passes through #225's census of the structure's
test. `⊥^R` is not carried to the sequent's test: its roots are those of the structure's test
renamed (#217), and `Roots` depends on the presentation (#223).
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

/-! ## The sequent's test passes against the vehicle (#228's review)

#225 computed the one class of the structure's test beside the vehicle. #224's correspondence
carries it to the sequent's test with its adapters, and #228's staged identity to that test's
execution. -/

section Passes

/-- #225's vehicle is `parAxiomVehicle`. -/
private theorem membership_vehicle : TestMembershipExamples.Ψ = parAxiomVehicle :=
  Option.some.inj (TestMembershipExamples.parAxiom_vehicle.symm.trans parAxiom_testVehicle)

/-- Each switching of the sequent gives one of the structure's two switchings. -/
private theorem switchingOf_single (ϕ : SequentVertex → Bool) :
    ∃ b, parAxiom.switchingOf ϕ = [b] := by
  have h : (parAxiom.switchingOf ϕ).length = 1 := switchingOf_length ϕ
  match parAxiom.switchingOf ϕ, h with
  | [b], _ => exact ⟨b, rfl⟩

/-- The structure's test for the switching that `ϕ` gives is #225's. -/
private theorem test_of_switchingOf (ϕ : SequentVertex → Bool) :
    ∃ b, parAxiom.test? (parAxiom.switchingOf ϕ) = some (TestMembershipExamples.Φ b) := by
  obtain ⟨b, hb⟩ := switchingOf_single ϕ
  exact ⟨b, hb ▸ TestMembershipExamples.parAxiom_test b⟩

/-- **The sequent's test passes against the vehicle, counting classes** (#228's review): for
every switching `ϕ` of the sequent, `T = Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ_adapters` is `⊥^fin` and `⊥^1`
to the vehicle, counting classes, and so is `Ex(T)`. #225's census gives the structure's test,
#224's correspondence the sequent's test, and #228's staged identity its execution. -/
theorem parAxiom_sequentTest_orthogonalClasses (ϕ : SequentVertex → Bool) :
    OrthogonalFinClasses selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters)
        parAxiomVehicle ∧
      OrthogonalOneClasses selectCT
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) parAxiomVehicle ∧
      OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle ∧
      OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle := by
  obtain ⟨b, hR⟩ := test_of_switchingOf ϕ
  have hfin : OrthogonalFinClasses selectCT (TestMembershipExamples.Φ b) parAxiomVehicle := by
    have h := TestMembershipExamples.orthogonalFinClasses b
    rwa [membership_vehicle] at h
  have hone : OrthogonalOneClasses selectCT (TestMembershipExamples.Φ b) parAxiomVehicle := by
    have h := TestMembershipExamples.orthogonalOneClasses b
    rwa [membership_vehicle] at h
  have hTfin := (sequentTest_test_orthogonalFinClasses_iff parAxiom_wellFormed parAxiom_cutFree
    parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ hR parAxiom_adapters parAxiom_testVehicle).mpr hfin
  have hTone := (sequentTest_test_orthogonalOneClasses_iff parAxiom_wellFormed parAxiom_cutFree
    parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ hR parAxiom_adapters parAxiom_testVehicle).mpr hone
  exact ⟨hTfin, hTone,
    (sequentTest_vehicle_orthogonalFinClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ hR parAxiom_adapters parAxiom_testVehicle).mp
      hTfin,
    (sequentTest_vehicle_orthogonalOneClasses_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ hR parAxiom_adapters parAxiom_testVehicle).mp
      hTone⟩

/-- **And on sets of entries**, since counting classes implies counting entries (#204). -/
theorem parAxiom_sequentTest_orthogonal (ϕ : SequentVertex → Bool) :
    OrthogonalFin hMGU selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters)
        parAxiomVehicle ∧
      OrthogonalOne hMGU selectCT
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) parAxiomVehicle ∧
      OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle ∧
      OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parAxiom_sequentTest_orthogonalClasses hMGU ϕ
  exact ⟨OrthogonalFinClasses.orthogonalFin hMGU selectCT h₁,
    OrthogonalOneClasses.orthogonalOne hMGU selectCT h₂,
    OrthogonalFinClasses.orthogonalFin hMGU selectCT h₃,
    OrthogonalOneClasses.orthogonalOne hMGU selectCT h₄⟩

/-- **So the behaviour `{Ψ}^⊥` of the vehicle contains the sequent's test and its execution**,
for `⊥^fin` and `⊥^1` counting classes, for every switching of the sequent: both memberships of
#228's equivalence hold. -/
theorem parAxiom_sequentTest_mem_classes (ϕ : SequentVertex → Bool) :
    PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) ∧
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) ∧
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU
          ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT) ∧
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU
          ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parAxiom_sequentTest_orthogonalClasses hMGU ϕ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFinClasses_comm selectCT _ _).mp h₁
  · exact (orthogonalOneClasses_comm selectCT _ _).mp h₂
  · exact (orthogonalFinClasses_comm selectCT _ _).mp h₃
  · exact (orthogonalOneClasses_comm selectCT _ _).mp h₄

/-- **The same on sets of entries.** -/
theorem parAxiom_sequentTest_mem (ϕ : SequentVertex → Bool) :
    PreBehaviour.orthogonal (OrthogonalFin hMGU selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) ∧
      PreBehaviour.orthogonal (OrthogonalOne hMGU selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) ∧
      PreBehaviour.orthogonal (OrthogonalFin hMGU selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU
          ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT) ∧
      PreBehaviour.orthogonal (OrthogonalOne hMGU selectCT) (fun Φ' => Φ' = parAxiomVehicle)
        (rayInjectiveExecutionRaw hMGU
          ((sequentTest parAxiomSequent ϕ).disjointUnion parAxiomAdapters) selectCT) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parAxiom_sequentTest_orthogonal hMGU ϕ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFin_comm hMGU selectCT _ _).mp h₁
  · exact (orthogonalOne_comm hMGU selectCT _ _).mp h₂
  · exact (orthogonalFin_comm hMGU selectCT _ _).mp h₃
  · exact (orthogonalOne_comm hMGU selectCT _ _).mp h₄

end Passes

/-! ## `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`: instance (i) counting classes (#230's review)

#230's nested fixture, a tensor under a par with two conclusions, has instance (ii) counting
classes and the comparison of the two instances (`ProofStructureTestClassesExamples`). With
#228's wrappers it has instance (i) counting classes too, so its four constellations agree. -/

section TensorPar

open ProofStructureTestExistenceExamples

/-- **Lemma 5.2's instance (i), counting classes, for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, with nothing
assumed constructed**: for every switching `ϕ` of the sequent, the adapters `Φ` and the vehicle
`Ψ` exist, and with `T = Test(⊢ Y⊥, X⊥ ⅋ (X ⊗ Y))^ϕ ⊎ Φ`, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are
equivalent presentations, and `T` is `⊥^fin`, and `⊥^1`, to `Ψ`, counting classes, exactly when
`Ex(T)` is. -/
theorem tensorUnderPar_instance_i_classes (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU
            ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT).disjointUnion V)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU
          (((sequentTest tensorUnderParSequent ϕ).disjointUnion A).disjointUnion V)
          selectCT)) ∧
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT) V)) ∧
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT) V)) :=
  ⟨sequentTest_vehicle_executionRaw_presentationEquivalent_of_wellTyped hMGU
      tensorUnderPar_facts.1 tensorUnderPar_cutFree tensorUnderPar_facts.2.1
      tensorUnderPar_facts.2.2 ϕ,
    sequentTest_vehicle_orthogonalFinClasses_of_wellTyped hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ,
    sequentTest_vehicle_orthogonalOneClasses_of_wellTyped hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ⟩

/-- **Lemma 5.12 counting classes in instance (i), for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, with nothing
assumed constructed**: for every switching `ϕ` of the sequent, the behaviour `{Ψ}^⊥` of the
vehicle contains `Test(⊢ Y⊥, X⊥ ⅋ (X ⊗ Y))^ϕ ⊎ Φ_adapters` exactly when it contains its
execution, for `⊥^fin` and `⊥^1` counting classes. -/
theorem tensorUnderPar_sequentTest_lemma5_12_classes (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU
            ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT))) ∧
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU
            ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT))) :=
  ⟨sequentTest_lemma5_12_orthogonalFinClasses_of_wellTyped hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ,
    sequentTest_lemma5_12_orthogonalOneClasses_of_wellTyped hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ⟩

/-- **The two instances agree, counting classes, for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`**: for every
switching `ϕ` of the sequent, the sequent's test with its adapters `T`, its execution, the
structure's test `R` for the switching that `ϕ` gives, and `R`'s execution are all `⊥^fin` to
the vehicle, or none is; and the same for `⊥^1`. Instance (i) (#228), the comparison of the
instances (#224) and instance (ii) (#224), chained. -/
theorem tensorUnderPar_instances_agree (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature,
      tensorUnderPar.test? (tensorUnderPar.switchingOf ϕ) = some R ∧
      tensorUnderPar.adapters? = some A ∧ tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT) V) ∧
      (OrthogonalFinClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔ OrthogonalFinClasses selectCT R V) ∧
      (OrthogonalFinClasses selectCT R V ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU R selectCT) V) ∧
      (OrthogonalOneClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT) V) ∧
      (OrthogonalOneClasses selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
          V ↔ OrthogonalOneClasses selectCT R V) ∧
      (OrthogonalOneClasses selectCT R V ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU R selectCT) V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (test?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1 (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp
    (adapters?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (testVehicle?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1)
  exact ⟨R, A, V, hR, hA, hV,
    sequentTest_vehicle_orthogonalFinClasses_iff hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV,
    sequentTest_test_orthogonalFinClasses_iff tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV,
    test_vehicle_orthogonalFinClasses_iff hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree hR
      hV,
    sequentTest_vehicle_orthogonalOneClasses_iff hMGU tensorUnderPar_facts.1
      tensorUnderPar_cutFree tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV,
    sequentTest_test_orthogonalOneClasses_iff tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ hR hA hV,
    test_vehicle_orthogonalOneClasses_iff hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree hR
      hV⟩

end TensorPar

end TranscendentalSyntax.MLL.SequentTestClassesExamples
