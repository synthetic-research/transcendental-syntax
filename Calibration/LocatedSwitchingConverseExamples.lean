import Calibration.LocatedSwitchingBridgeExamples
import TranscendentalSyntax.LocatedSwitchingConverse

/-!
# Example 6.10 through the converse bridge

A calibration of `LocatedSwitchingConverse` (#58, C3), at the stable sites, on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for. A reconstruction (#58's evidence
label 6), not an instance of a printed result. It concerns the dependency graphs of
`V ⊎ Test(⊢ Γ₆)^ϕ` only: no basis, interpretation or class count is involved.

- **The correct linking passes every located test** (`right_switchingTest_acyclic`): `right₆` is
  well formed, well typed, cut-free and `CorrectMIX` (#310's `wrong₆_right₆`), so by
  `ProofStructure.switchingTest_acyclic_of_correctMIX` its stable vehicle is acyclic with
  `Test(⊢ Γ₆)^ϕ` for every switching `ϕ`. No cycle check is written out: it is an instance of the
  converse.
- **The wrong linking fails one** (`wrong_not_all_switchingTests`): under the labels that type it
  (`labelWrong`, on `Δ₆`, with the skeleton of `Γ₆`), `ProofStructure.correctMIX_iff_switchingTests`
  and the decided fact that it is not `CorrectMIX` give a switching `ϕ` with a cycle. #310's
  `wrong_cyclic` exhibits the cycle by hand, for every `ϕ`.

**What is not claimed.** That the correct linking's vehicle lies in an interpretation (that is
#310's `right_mem_oneRayBasis`, for one basis, and soundness, ES2022 Thm 6.7, in general), and
Thm 6.11 as printed.
-/

namespace TranscendentalSyntax.MLL.LocatedSwitchingConverseExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedSwitchingBridgeExamples

/-- **The correct linking's stable vehicle.** -/
def rightVehicle : RawConstellation signature :=
  RawConstellation.ofList [linkStar (1, [.left]) (0, [.left]), linkStar (1, [.right]) (0, [.right])]

theorem right₆_cuts : right₆.cuts = [] := rfl

/-- **The correct linking passes every located switching test**: acyclic with `Test(⊢ Γ₆)^ϕ` for
every `ϕ`, by the converse bridge. -/
theorem right_switchingTest_acyclic (ϕ : Switching) :
    DependencyAcyclic (rightVehicle.disjointUnion (switchingTest Γ₆ ϕ)) selectStable :=
  ProofStructure.switchingTest_acyclic_of_correctMIX wrong₆_right₆.2.2.2.2.1 right₆_cuts
    wrong₆_right₆.2.2.2.2.2.2.1 wrong₆_right₆.2.2.2.2.2.1 right₆_stableVehicle
    wrong₆_right₆.2.2.2.2.2.2.2 ϕ

/-- **The wrong linking fails some located switching test**, by the converse bridge read
backwards: it is not `CorrectMIX`. -/
theorem wrong_not_all_switchingTests :
    ∃ ϕ : Switching,
      ¬ DependencyAcyclic (wrongVehicle.disjointUnion (switchingTest Γ₆ ϕ)) selectStable := by
  refine Classical.byContradiction fun h => ?_
  have hall : ∀ ϕ : Switching,
      DependencyAcyclic (wrongVehicle.disjointUnion (switchingTest Δ₆ ϕ)) selectStable :=
    fun ϕ => switchingTest_skeleton ϕ Γ₆_skeleton ▸
      Classical.byContradiction fun h' => h ⟨ϕ, h'⟩
  have hc := (ProofStructure.correctMIX_iff_switchingTests wrong₆_right₆.1 wrong₆_typed.1
    wrong₆_typed.2.1 wrong₆_typed.2.2 wrong₆_stableVehicle).mpr hall
  rw [wrong₆_right₆.2.2.2.1] at hc
  cases hc

end TranscendentalSyntax.MLL.LocatedSwitchingConverseExamples
