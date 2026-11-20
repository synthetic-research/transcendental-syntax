import Calibration.LocatedSwitchingConverseExamples
import TranscendentalSyntax.SwitchingTestBridge

/-!
# Example 6.10's two linkings: the source-faithful test and the located test agree per switching

A calibration of `SwitchingTestBridge` (#58, C3): ES2022 Example 6.10's two linkings of
`⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂` (`Γ₆`), checked at each switching against both tests. The source-faithful
test is #240's reading of ES2022 Def 4.27 and Cor 4.32's first point (`test?` beside
`testVehicle?`, `⊥^fin` counting classes); the located one is #307's `switchingTest Γ₆ ϕ` beside
the stable vehicle, for #292's `O_L` at the leaf sites of `Γ₆`. Counting classes, on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for; through dependency graphs, with no
execution correspondence between the two tests. A reconstruction (#58's evidence label 6), not an
instance of a printed result.

- **The wrong linking fails both tests at the same switching** (`wrong_fails_both`), and at every
  one: its only par has two switchings, and both switching graphs keep the cycle through the
  tensor, whose premises the wrong linking joins (`wrong_switching_forest`, decided). So the
  source-faithful test fails at `wrong₆.switchingOf ϕ` (#240's `forest_iff_orthogonalFinClasses`),
  and so does the located test at `ϕ`, by `ProofStructure.orthogonalFinClasses_iff_orthogonalLinearAt`
  under the labels that type the wrong linking (#314's `labelWrong` on `Δ₆`, whose skeleton, and so
  leaf sites and located tests, are `Γ₆`'s).
- **The correct linking passes both at every switching** (`right_passes_both`): both switching
  graphs are forests (`right_switching_forest`, decided), so the source-faithful test passes, and
  so does the located one by the same iff.

In both, the located verdict is derived from the source one through the per-switching bridge, not
by a separate cycle check (#310's `wrong_cyclic` and #319's `right_orthogonal` check it apart).

**What is not claimed.** Sets of entries, on which the per-switching first point of Cor 4.32 fails
(`StellarCorrectnessExamples.cor4_32_first_point_fails_on_sets`); an execution relation between
the two tests; Thm 4.31's roots; membership of either vehicle in an interpretation `⟦⊢ Γ₆⟧`.
-/

namespace TranscendentalSyntax.MLL.SwitchingTestBridgeExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedSwitchingBridgeExamples
  LocatedSwitchingConverseExamples

/-- **Both switching graphs of the wrong linking have a cycle**: the axiom `(2, 3)` and the
tensor `5` on `2` and `3`. -/
theorem wrong_switching_forest : ∀ b : Bool, (wrong₆.switching [b]).forest = false := by
  decide

/-- **Both switching graphs of the correct linking are forests.** -/
theorem right_switching_forest : ∀ b : Bool, (right₆.switching [b]).forest = true := by
  decide

theorem wrong₆_switchingOf (ϕ : Switching) :
    wrong₆.switchingOf ϕ = [ϕ (wrong₆.nameOf 4)] := rfl

theorem right₆_switchingOf (ϕ : Switching) :
    right₆.switchingOf ϕ = [ϕ (right₆.nameOf 4)] := rfl

/-- **The wrong linking fails both tests at the same switching**: for every located switching
`ϕ`, the source-faithful test at `wrong₆.switchingOf ϕ` has infinitely many classes beside the
vehicle, and the stable vehicle is not orthogonal to `Test(⊢ Γ₆)^ϕ` at the leaf sites of `Γ₆`. -/
theorem wrong_fails_both (ϕ : Switching) :
    ∃ R Ψ : RawConstellation signature, wrong₆.test? (wrong₆.switchingOf ϕ) = some R ∧
      wrong₆.testVehicle? = some Ψ ∧ ¬ OrthogonalFinClasses selectCT R Ψ ∧
      ¬ stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆) wrongVehicle
        (switchingTest Γ₆ ϕ) := by
  obtain ⟨hcut, hty, hΓ⟩ := wrong₆_typed
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (ProofStructure.test?_isSome wrong₆_right₆.1 hty (ProofStructure.switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp
    (ProofStructure.testVehicle?_isSome wrong₆_right₆.1 hty)
  have hsource : ¬ OrthogonalFinClasses selectCT R Ψ := by
    rw [← ProofStructure.forest_iff_orthogonalFinClasses wrong₆_right₆.1 hcut hR hΨ,
      wrong₆_switchingOf, wrong_switching_forest]
    exact Bool.false_ne_true
  refine ⟨R, Ψ, hR, hΨ, hsource, ?_⟩
  rw [leafSites_eq_of_skeleton Γ₆_skeleton, switchingTest_skeleton ϕ Γ₆_skeleton]
  exact fun h => hsource ((ProofStructure.orthogonalFinClasses_iff_orthogonalLinearAt
    wrong₆_right₆.1 hcut hty hΓ wrong₆_stableVehicle ϕ hR hΨ).mpr h)

/-- **The correct linking passes both tests at every switching**: the source-faithful test at
`right₆.switchingOf ϕ` has finitely many classes beside the vehicle, and the stable vehicle is
orthogonal to `Test(⊢ Γ₆)^ϕ` at the leaf sites of `Γ₆`. -/
theorem right_passes_both (ϕ : Switching) :
    ∃ R Ψ : RawConstellation signature, right₆.test? (right₆.switchingOf ϕ) = some R ∧
      right₆.testVehicle? = some Ψ ∧ OrthogonalFinClasses selectCT R Ψ ∧
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₆) rightVehicle
        (switchingTest Γ₆ ϕ) := by
  have hwf := wrong₆_right₆.2.2.2.2.1
  have hty := wrong₆_right₆.2.2.2.2.2.2.1
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (ProofStructure.test?_isSome hwf hty (ProofStructure.switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (ProofStructure.testVehicle?_isSome hwf hty)
  have hsource : OrthogonalFinClasses selectCT R Ψ := by
    rw [← ProofStructure.forest_iff_orthogonalFinClasses hwf right₆_cuts hR hΨ,
      right₆_switchingOf, right_switching_forest]
  exact ⟨R, Ψ, hR, hΨ, hsource, (ProofStructure.orthogonalFinClasses_iff_orthogonalLinearAt hwf
    right₆_cuts hty wrong₆_right₆.2.2.2.2.2.1 right₆_stableVehicle ϕ hR hΨ).mp hsource⟩

end TranscendentalSyntax.MLL.SwitchingTestBridgeExamples
