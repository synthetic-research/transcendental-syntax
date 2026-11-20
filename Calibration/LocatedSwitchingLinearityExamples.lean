import Calibration.LocatedSwitchingConverseExamples
import Calibration.ProofLikeCompletenessExamples
import TranscendentalSyntax.LocatedSwitchingLinearity

/-!
# Example 6.10's two linkings, orthogonal or not to the located switching tests

A calibration of `LocatedSwitchingLinearity` (#58, C3), at the stable sites, in #292's linear base
(counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for. A reconstruction (#58's evidence label 6), not an instance of a printed result. No basis or
interpretation is involved: `O_L` is #292's relation at the leaf sites `L` of `⊢ Γ₆`
(`leafSites Γ₆`), and the tests are #307's located switching tests.

- **The correct linking is orthogonal to every located switching test**
  (`right_orthogonal`): `right₆` is `CorrectMIX` (#310's `wrong₆_right₆`), so its stable vehicle
  `V` has `V ⊎ Test(⊢ Γ₆)^ϕ ∈ 𝒰_L` for every `ϕ`, by
  `ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites`, with no hypothesis left.
- **The wrong linking is not orthogonal to one** (`wrong_not_orthogonal`), by the same iff under the
  labels that type it (#314's `labelWrong`, on `Δ₆`, with `Γ₆`'s skeleton, so the same leaf sites
  and tests). It meets the three linearity conditions all the same
  (`wrong_vehicle_linearAt`, `wrong_union_atMostOnePartner`): what fails is acyclicity only.
- **Through #315's linkings** (`rightL_orthogonal`, `wrongL_not_orthogonal`): the same two
  answers for the linkings' vehicles, by `correctMIX_iff_orthogonalLinearAt_of_linking`, from the
  structures `structureOf Γ₆ rightL` and `structureOf Γ₆ wrongL` (#315's `right_accepted`,
  `wrongStructure_facts`).

**What is not claimed.** Membership of either vehicle in an interpretation `⟦⊢ Γ₆⟧`, whose
orthogonal holds far more tests than the switching tests (#310's and #313's results over
`oneRayBasis` are separate), soundness (ES2022 Thm 6.7), and Thm 6.11 as printed.
-/

namespace TranscendentalSyntax.MLL.LocatedSwitchingLinearityExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedSwitchingBridgeExamples
  LocatedSwitchingConverseExamples

/-- **The correct linking's stable vehicle is orthogonal to every located switching test**, at the
leaf sites of `Γ₆`. -/
theorem right_orthogonal (ϕ : Switching) :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆) rightVehicle
      (switchingTest Γ₆ ϕ) :=
  (ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites wrong₆_right₆.2.2.2.2.1 right₆_cuts
    wrong₆_right₆.2.2.2.2.2.2.1 wrong₆_right₆.2.2.2.2.2.1 right₆_stableVehicle).mp
    wrong₆_right₆.2.2.2.2.2.2.2 ϕ

/-- **The wrong linking's vehicle lies in `𝒰_L`**, at the leaf sites of `Γ₆`. -/
theorem wrong_vehicle_linearAt :
    stableLocations.LinearAt selectStable (leafSites Γ₆) wrongVehicle :=
  leafSites_eq_of_skeleton Γ₆_skeleton ▸ ProofStructure.stableVehicle_linearAt wrong₆_right₆.1
    wrong₆_typed.1 wrong₆_typed.2.1 wrong₆_typed.2.2 wrong₆_stableVehicle

/-- **Beside every located switching test, it has at most one partner for each ray.** -/
theorem wrong_union_atMostOnePartner (ϕ : Switching) :
    (wrongVehicle.disjointUnion (switchingTest Γ₆ ϕ)).AtMostOnePartner selectStable :=
  switchingTest_skeleton ϕ Γ₆_skeleton ▸ ProofStructure.union_atMostOnePartner wrong₆_right₆.1
    wrong₆_typed.1 wrong₆_typed.2.1 wrong₆_typed.2.2 wrong₆_stableVehicle ϕ

/-- **The wrong linking's vehicle is not orthogonal to some located switching test**: it is not
`CorrectMIX`. -/
theorem wrong_not_orthogonal :
    ∃ ϕ : Switching, ¬ stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆) wrongVehicle
      (switchingTest Γ₆ ϕ) := by
  refine Classical.byContradiction fun h => ?_
  have hall : ∀ ϕ : Switching, stableLocations.OrthogonalLinearAt selectStable (leafSites Δ₆)
      wrongVehicle (switchingTest Δ₆ ϕ) := fun ϕ => by
    rw [← leafSites_eq_of_skeleton Γ₆_skeleton, ← switchingTest_skeleton ϕ Γ₆_skeleton]
    exact Classical.byContradiction fun h' => h ⟨ϕ, h'⟩
  have hc := (ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites wrong₆_right₆.1
    wrong₆_typed.1 wrong₆_typed.2.1 wrong₆_typed.2.2 wrong₆_stableVehicle).mpr hall
  rw [wrong₆_right₆.2.2.2.1] at hc
  cases hc

/-- **Through #315's right linking**: its vehicle is orthogonal to every located switching test. -/
theorem rightL_orthogonal (ϕ : Switching) :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆)
      (linkingVehicle ProofLikeCompletenessExamples.rightL) (switchingTest Γ₆ ϕ) :=
  (correctMIX_iff_orthogonalLinearAt_of_linking ProofLikeCompletenessExamples.rightL_linking
    ⟨.refl _⟩).mp ProofLikeCompletenessExamples.right_accepted.2.2.1 ϕ

/-- **Through #315's wrong linking**: its vehicle is not orthogonal to some located switching
test. -/
theorem wrongL_not_orthogonal :
    ∃ ϕ : Switching, ¬ stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆)
      (linkingVehicle ProofLikeCompletenessExamples.wrongL) (switchingTest Γ₆ ϕ) := by
  refine Classical.byContradiction fun h => ?_
  have hc := (correctMIX_iff_orthogonalLinearAt_of_linking
    ProofLikeCompletenessExamples.wrongL_linking ⟨.refl _⟩).mpr
    fun ϕ => Classical.byContradiction fun h' => h ⟨ϕ, h'⟩
  rw [ProofLikeCompletenessExamples.wrongStructure_facts.2.1] at hc
  cases hc

end TranscendentalSyntax.MLL.LocatedSwitchingLinearityExamples
