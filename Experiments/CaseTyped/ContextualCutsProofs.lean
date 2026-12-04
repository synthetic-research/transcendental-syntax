import Experiments.CaseTyped.ContextualCuts
import Experiments.CaseTyped.ContextualSufficiencyFullProofs

/-!
# R_c⁺: B1.5's interfaces under actual cut, the proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the generated statements of
`CaseTyped.ContextualCuts`. Every declaration is in the namespace `ContextualCuts`, and no statement
or definition of any module is changed here.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCuts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualSufficiencyKernels

/-! ## 1. The contract and the kernel, for multiplicity -/

section Multiplicity

/-- **#564's test class is nonempty at every generated type** (support; ledger S0.sequent): the
closed point of `genValue A` with the empty co-point. No choice. -/
theorem testClass_nonempty (A : CaseSort genSignature.Base) : ∃ X, TestClass A X :=
  ⟨inputTest (genValue A) false, genValue A, false, isValue_genValue A, rfl⟩

/-- **An interface meets the contract for class multiplicity exactly when it refines the star
count, proved** (generated; ledger G1.eqc, given S0.*; the statement `multiplicityContract`): the
contract gives agreement at one test of the class (`testClass_nonempty`), which forces equal star
counts (`multiplicityKernel_holds`); conversely equal star counts give agreement at every test of
the class. Choice: through the class carrier. -/
theorem multiplicityContract_holds : multiplicityContract := by
  refine ⟨testClass_nonempty, fun A B Asel hA ι I => ⟨fun h l l' hl hl' hI => ?_,
    fun h l l' hl hl' hI X hX => ?_⟩⟩
  · obtain ⟨X, hX⟩ := testClass_nonempty A
    exact (multiplicityKernel_holds A B Asel hA l l' hl hl' X hX).mp (h l l' hl hl' hI X hX)
  · exact (multiplicityKernel_holds A B Asel hA l l' hl hl' X hX).mpr (h l l' hl hl' hI)

end Multiplicity

end ContextualCuts

end TranscendentalSyntax.MLL.CaseTyped
