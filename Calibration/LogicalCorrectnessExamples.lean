import Calibration.CorrectionGraphsExamples
import Calibration.ProofStructureTestExamples
import Calibration.ProofStructureTestExecutionExamples
import Calibration.ProofStructureTestExistenceExamples
import Calibration.ProofStructureTestUnionExamples
import Calibration.SequentTestsExamples
import Calibration.StellarCorrectnessExamples
import TranscendentalSyntax.LogicalCorrectness

/-!
# Logical correctness through sequent types, on four structures, and its literal reading

Calibrations of `LogicalCorrectness` (#135: ES2022 Prop 5.9), each from the structure's
well-formedness, typing and correctness checked by `decide`, with no execution computed.

- **With the structure's own sequent and adapters:**
  - `⊢ X⊥ ⅋ X` (#201's `parAxiom`) is typed by its sequent, for `⊥^1` and `⊥^R`, counting
    classes and on sets of entries (`parAxiom_typed`);
  - so is #230's `tensorUnderPar`, `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` (`tensorUnderPar_typed`);
  - ES2022 Figure 29, the axiom `(1, 2)` under the tensor `3 = 1 ⊗ 2`, is not typed by its sequent
    `⊢ X ⊗ X⊥` (`figure29_not_typed`), as it is not MLL-correct;
  - #237's `mix`, two axioms side by side, is typed for `⊥^fin` and not for `⊥^1`
    (`mix_typed_fin`, `mix_not_typed_one`).
- **Prop 5.9's literal reading fails** (`prop5_9_literal_fails`). Figure 29's twin with a par,
  `figure29Par` (the axiom `(1, 2)` under the par `3 = 1 ⅋ 2`, `⊢ X⊥ ⅋ X`), is MLL-correct
  (`figure29Par_facts`). The twins have one vehicle and the same adapters
  (`figure29Par_vehicle`, `figure29Par_adapters`), since an address records the branches above a
  conclusion and not whether a link is a tensor or a par. So Figure 29's vehicle, with its own
  adapters, adapters in Def 5.6's sense for it beside every test of `⊢ X⊥ ⅋ X`, has the type
  `⊢ X⊥ ⅋ X` for `⊥^1`, `⊥^R` and `⊥^fin`, counting classes and on sets of entries, while Figure
  29 is neither MLL- nor MLL+MIX-correct. So both the MLL statement and the MLL+MIX one fail.
  Prop 5.9's (⇐) needs the sequent of the structure's conclusions, which its proof takes from
  Prop 5.7.

Scope: the ray-injective reconstruction of ES2022's execution, with entries under `hMGU`, and
`SequentTests`' reading of Def 5.4 (#216).
-/

namespace TranscendentalSyntax.MLL.LogicalCorrectnessExamples

open SourceStellar ProofStructure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The structures' own sequents -/

open ProofStructureTestExecutionExamples SequentTestsExamples in
/-- **`⊢ X⊥ ⅋ X`'s vehicle has the type `⊢ X⊥ ⅋ X`** with its adapters, for `⊥^1` and for
`⊥^R`, counting classes and on sets of entries, since it is MLL-correct. -/
theorem parAxiom_typed {A V : RawConstellation signature} (hA : parAxiom.adapters? = some A)
    (hV : parAxiom.testVehicle? = some V) :
    sequentType (OrthogonalOneClasses selectCT) parAxiomSequent A V ∧
      sequentType (OrthogonalOne hMGU selectCT) parAxiomSequent A V ∧
      sequentType (OrthogonalRootsClasses hMGU selectCT) parAxiomSequent A V ∧
      sequentType (OrthogonalRoots hMGU selectCT) parAxiomSequent A V :=
  ⟨((correctMLL_iff_sequentType_orthogonalOneClasses SequentTestsExamples.parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 hA hV).mp
      CorrectionGraphsExamples.parAxiom_correctMLL).2,
    (correctMLL_iff_sequentType_orthogonalOne hMGU SequentTestsExamples.parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 (by decide) hA hV).mp
      CorrectionGraphsExamples.parAxiom_correctMLL,
    ((correctMLL_iff_sequentType_orthogonalRootsClasses hMGU
      SequentTestsExamples.parAxiom_wellFormed parAxiom_cutFree parAxiom_wellTyped.1
      parAxiom_wellTyped.2 hA hV).mp
      CorrectionGraphsExamples.parAxiom_correctMLL).2,
    (correctMLL_iff_sequentType_orthogonalRoots hMGU SequentTestsExamples.parAxiom_wellFormed
      parAxiom_cutFree parAxiom_wellTyped.1 parAxiom_wellTyped.2 (by decide) hA hV).mp
      CorrectionGraphsExamples.parAxiom_correctMLL⟩

open ProofStructureTestExistenceExamples in
/-- **`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`'s vehicle has the type `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`** with its adapters, for
`⊥^1` counting classes and on sets of entries. -/
theorem tensorUnderPar_typed {A V : RawConstellation signature}
    (hA : tensorUnderPar.adapters? = some A) (hV : tensorUnderPar.testVehicle? = some V) :
    sequentType (OrthogonalOneClasses selectCT) tensorUnderParSequent A V ∧
      sequentType (OrthogonalOne hMGU selectCT) tensorUnderParSequent A V :=
  ⟨((correctMLL_iff_sequentType_orthogonalOneClasses tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 hA hV).mp
      StellarCorrectnessExamples.tensorUnderPar_correctMLL).2,
    (correctMLL_iff_sequentType_orthogonalOne hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 (by decide) hA hV).mp
      StellarCorrectnessExamples.tensorUnderPar_correctMLL⟩

open ProofStructureTestExamples StellarCorrectnessExamples in
/-- **ES2022 Figure 29's vehicle does not have the type of its sequent `⊢ X ⊗ X⊥`** with its
adapters, for `⊥^1`, counting classes or on sets of entries: Figure 29 is not MLL-correct. -/
theorem figure29_not_typed {A V : RawConstellation signature} (hA : figure29.adapters? = some A)
    (hV : figure29.testVehicle? = some V) :
    ¬ sequentType (OrthogonalOneClasses selectCT) (figure29.conclusions.map figure29Label) A V ∧
      ¬ sequentType (OrthogonalOne hMGU selectCT) (figure29.conclusions.map figure29Label) A V := by
  have hno : figure29.CorrectMLL ≠ true := by
    rw [CorrectionGraphsExamples.figure29_not_correctMLL]; exact Bool.false_ne_true
  refine ⟨fun h => hno ?_, fun h => hno ?_⟩
  · exact (correctMLL_iff_sequentType_orthogonalOneClasses
      CorrectionGraphsExamples.figure29_wellFormed rfl figure29_wellTyped rfl hA hV).mpr
      ⟨by decide, h⟩
  · exact (correctMLL_iff_sequentType_orthogonalOne hMGU
      CorrectionGraphsExamples.figure29_wellFormed rfl figure29_wellTyped rfl (by decide) hA hV).mpr
      h

open ProofStructureTestUnionExamples StellarCorrectnessExamples in
/-- **`mix`'s vehicle has the type of its sequent `⊢ X⊥, X, Y⊥, Y` for `⊥^fin`**, counting
classes and on sets of entries: it is MLL+MIX-correct. -/
theorem mix_typed_fin {A V : RawConstellation signature} (hA : mix.adapters? = some A)
    (hV : mix.testVehicle? = some V) :
    sequentType (OrthogonalFinClasses selectCT) (mix.conclusions.map mixLabel) A V ∧
      sequentType (OrthogonalFin hMGU selectCT) (mix.conclusions.map mixLabel) A V :=
  ⟨(correctMIX_iff_sequentType_orthogonalFinClasses mix_wellFormed mix_cutFree mix_wellTyped rfl hA
      hV).mp mix_correctMIX,
    (correctMIX_iff_sequentType_orthogonalFin hMGU mix_wellFormed mix_cutFree mix_wellTyped rfl hA
      hV).mp mix_correctMIX⟩

open ProofStructureTestUnionExamples StellarCorrectnessExamples in
/-- **`mix`'s vehicle does not have that type for `⊥^1`**, counting classes or on sets of
entries: it is not MLL-correct. -/
theorem mix_not_typed_one {A V : RawConstellation signature} (hA : mix.adapters? = some A)
    (hV : mix.testVehicle? = some V) :
    ¬ sequentType (OrthogonalOneClasses selectCT) (mix.conclusions.map mixLabel) A V ∧
      ¬ sequentType (OrthogonalOne hMGU selectCT) (mix.conclusions.map mixLabel) A V := by
  have hno : mix.CorrectMLL ≠ true := by rw [mix_not_correctMLL]; exact Bool.false_ne_true
  refine ⟨fun h => hno ?_, fun h => hno ?_⟩
  · exact (correctMLL_iff_sequentType_orthogonalOneClasses mix_wellFormed mix_cutFree mix_wellTyped
      rfl hA hV).mpr ⟨by decide, h⟩
  · exact (correctMLL_iff_sequentType_orthogonalOne hMGU mix_wellFormed mix_cutFree mix_wellTyped
      rfl (by decide) hA hV).mpr h

/-! ## Prop 5.9's literal reading: Figure 29 and its twin with a par -/

/-- **Figure 29's twin with a par**: the axiom `(1, 2)` under the par `3 = 1 ⅋ 2`, where
Figure 29 has the tensor `3 = 1 ⊗ 2`. -/
def figure29Par : ProofStructure 4 where
  live := [1, 2, 3]
  axioms := [(1, 2)]
  tensors := []
  pars := [⟨3, 1, 2⟩]
  cuts := []

/-- The labels `X⊥`, `X` and `X⊥ ⅋ X`. -/
def figure29ParLabel (v : Fin 4) : Formula :=
  if v.val = 1 then .negAtom 0 else if v.val = 2 then .atom 0 else .par (.negAtom 0) (.atom 0)

/-- **The twin is well formed, typed by `⊢ X⊥ ⅋ X`, and MLL- and MLL+MIX-correct.** -/
theorem figure29Par_facts :
    figure29Par.WellFormed = true ∧ figure29Par.WellTyped figure29ParLabel = true ∧
      figure29Par.conclusions.map figure29ParLabel = SequentTestsExamples.parAxiomSequent ∧
      figure29Par.CorrectMLL = true ∧ figure29Par.CorrectMIX = true := by
  decide

/-- **The twins have one vehicle**: an axiom's star records its ends' addresses, the branches
above the conclusion `3`, which do not say whether the link at `3` is a tensor or a par. -/
theorem figure29Par_vehicle :
    figure29Par.testVehicle? = ProofStructureTestExamples.figure29.testVehicle? :=
  rfl

/-- **And the same adapters**, which also see only addresses. -/
theorem figure29Par_adapters :
    figure29Par.adapters? = ProofStructureTestExamples.figure29.adapters? :=
  rfl

open ProofStructureTestExamples SequentTestsExamples in
/-- **ES2022 Prop 5.9's (⇐), read literally, fails**, for MLL and for MLL+MIX. Figure 29 is
neither MLL- nor MLL+MIX-correct, yet its vehicle, with its own adapters, adapters in Def 5.6's sense for it beside every test of
`⊢ X⊥ ⅋ X`, has the type `⊢ X⊥ ⅋ X` for `⊥^1`, for `⊥^R` and for `⊥^fin`, counting classes and on
sets of entries: these are its twin's vehicle and adapters, and the twin is MLL-correct. -/
theorem prop5_9_literal_fails :
    figure29.CorrectMLL = false ∧ figure29.CorrectMIX = false ∧
      ∃ A V : RawConstellation signature, figure29.adapters? = some A ∧
        figure29.testVehicle? = some V ∧
        (∀ (ϕ : SequentVertex → Bool) {i : Nat} {s : RawStar signature}, A i = some s →
          (V.disjointUnion (sequentTest parAxiomSequent ϕ)).IsAdapter s) ∧
        sequentType (OrthogonalOneClasses selectCT) parAxiomSequent A V ∧
        sequentType (OrthogonalOne hMGU selectCT) parAxiomSequent A V ∧
        sequentType (OrthogonalRootsClasses hMGU selectCT) parAxiomSequent A V ∧
        sequentType (OrthogonalRoots hMGU selectCT) parAxiomSequent A V ∧
        sequentType (OrthogonalFinClasses selectCT) parAxiomSequent A V ∧
        sequentType (OrthogonalFin hMGU selectCT) parAxiomSequent A V := by
  obtain ⟨hwf, hty, hΓ, hmll, hmix⟩ := figure29Par_facts
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  refine ⟨CorrectionGraphsExamples.figure29_not_correctMLL,
    ProofStructureTestExamples.figure29_not_correctMIX, A, V,
    figure29Par_adapters.symm.trans hA, figure29Par_vehicle.symm.trans hV,
    fun ϕ _ _ hs => adapters_isAdapter_of_typed hwf rfl hty hΓ hV hA ϕ hs,
    ((correctMLL_iff_sequentType_orthogonalOneClasses hwf rfl hty hΓ hA hV).mp hmll).2,
    (correctMLL_iff_sequentType_orthogonalOne hMGU hwf rfl hty hΓ (by decide) hA hV).mp hmll,
    ((correctMLL_iff_sequentType_orthogonalRootsClasses hMGU hwf rfl hty hΓ hA hV).mp hmll).2,
    (correctMLL_iff_sequentType_orthogonalRoots hMGU hwf rfl hty hΓ (by decide) hA hV).mp hmll,
    (correctMIX_iff_sequentType_orthogonalFinClasses hwf rfl hty hΓ hA hV).mp hmix,
    (correctMIX_iff_sequentType_orthogonalFin hMGU hwf rfl hty hΓ hA hV).mp hmix⟩

end TranscendentalSyntax.MLL.LogicalCorrectnessExamples
