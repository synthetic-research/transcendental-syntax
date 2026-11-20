import Calibration.LocatedStructuralCompletenessExamples
import TranscendentalSyntax.LocatedSwitchingBridge

/-!
# Example 6.10's wrong linking, rejected through the bridge

A calibration of `LocatedSwitchingBridge` (#58, C3), in #292's linear base at the stable sites
(counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for. A reconstruction (#58's evidence label 6), not an instance of a printed result.

#310's `wrong_not_mem` rejects the vehicle of ES2022 Example 6.10's wrong linking by exhibiting a
two-star cycle by hand. Here the same rejection follows from the general bridge
(`LocatedBasis.not_mem_of_not_correctMIX`), from the decided fact that the structure is not
`CorrectMIX`, with no cycle written out.

- **The wrong linking is well typed under other atoms** (`wrong₆_typed`): it joins `0` to `1` and
  `2` to `3`, so it is a well-typed cut-free structure on `⊢ X₁^⊥ ⅋ X₁, X₂ ⊗ X₂^⊥` (`Δ₆`), whose
  skeleton is that of `Γ₆` (`Γ₆_skeleton`). Under #310's labels (`label₆`) it is not well typed.
- **Rejected** (`wrong_not_mem_bridge`): over every located basis with the atomic test condition,
  its stable vehicle is not in `⟦⊢ Γ₆⟧`, because the bridge is blind to labels.

That the correct linking's computed stable vehicle is in an interpretation is #313's
(`EtaStructureCorrectnessExamples.right₆_presentationEquivalent`,
`EtaStructureCorrectnessExamples.right₆_mem_oneRayBasis`, over `oneRayBasis`).

**What is not claimed.** Thm 6.11 as printed.
-/

namespace TranscendentalSyntax.MLL.LocatedSwitchingBridgeExamples

open LocatedStructuralCompletenessExamples

/-- **Labels under which the wrong linking is well typed**: `0 : X₁^⊥`, `1 : X₁`, `2 : X₂`,
`3 : X₂^⊥`, the par `4` and the tensor `5`. -/
def labelWrong (v : Fin 6) : Formula :=
  if v.val = 0 then .negAtom 1 else if v.val = 1 then .atom 1 else if v.val = 2 then .atom 2
  else if v.val = 3 then .negAtom 2 else if v.val = 4 then .par (.negAtom 1) (.atom 1)
  else .tensor (.atom 2) (.negAtom 2)

/-- **The sequent it then proves a structure of**: `⊢ X₁^⊥ ⅋ X₁, X₂ ⊗ X₂^⊥`. -/
def Δ₆ : List Formula := [.par (.negAtom 1) (.atom 1), .tensor (.atom 2) (.negAtom 2)]

theorem wrong₆_typed :
    wrong₆.cuts = [] ∧ wrong₆.WellTyped labelWrong = true ∧
      wrong₆.conclusions.map labelWrong = Δ₆ := by
  decide

/-- **`Γ₆` and `Δ₆` have one skeleton.** -/
theorem Γ₆_skeleton : Γ₆.map Formula.skeleton = Δ₆.map Formula.skeleton := rfl

/-- **The wrong linking's vehicle is in no interpretation of `⊢ Γ₆`**, over a basis with the
atomic test condition: from the bridge, since the structure is not `CorrectMIX`. -/
theorem wrong_not_mem_bridge (Ω : LocatedBasis linearBase) (hΩ : Ω.AtomicTestCondition) :
    ¬ (Ω.sequent Γ₆).carrier wrongVehicle :=
  Ω.not_mem_of_not_correctMIX hΩ wrong₆_right₆.1 wrong₆_typed.1 wrong₆_typed.2.1 wrong₆_typed.2.2
    Γ₆_skeleton wrong₆_stableVehicle wrong₆_right₆.2.2.2.1

end TranscendentalSyntax.MLL.LocatedSwitchingBridgeExamples
