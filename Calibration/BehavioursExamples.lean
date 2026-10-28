import Calibration.OrthogonalityExamples
import TranscendentalSyntax.Behaviours

/-!
# Behaviours: Lemma 5.12, failing and holding

Calibrations of `Behaviours` (ES2022 Defs 5.10–5.11, Prop 5.13 and Lemma 5.12; #135):
- **ES2022's Lemma 5.12 fails on sets of entries**, its literal set reading; counting
  classes, `BehavioursClassesExamples` refutes it too. #194's `Φ = [+c] + [−c]` and
  `Φ′ = [−c]`, with every colour selected. The behaviour `{Φ′}^⊥` for `⊥^1`
  (`sharedRayBehaviour`) contains `Φ`, but not `Ex(Φ)` (`sharedRay_lemma5_12_fails`).
  This is #194's failure of Lemma 5.2 (`OrthogonalityExamples.sharedRay_lemma5_2_fails`):
  `Ex(Φ ⊎ Φ′)` has one entry, `[]`, and `Ex(Ex(Φ) ⊎ Φ′)` has two, `[]` and `[−c]`.
  Lemma 5.12's proof applies Lemma 5.2 to every test of the behaviour, here `Φ′`. The
  thesis's §69.31 assumes no shared ray between `Φ` and each test (§64.7), which excludes
  this fixture, since `+c` is shared (see `Behaviours`).
- **An equivalence for `⊢ X⊥ ⅋ X`'s tests.** For #201's cut-free `parAxiom`, its test
  `Φ` for either switching and its vehicle `Ψ`, the behaviour `{Ψ}^⊥` contains `Φ` exactly
  when it contains `Ex(Φ)`, for `⊥^fin` and `⊥^1` (`parAxiom_lemma5_12`): #203 gives the
  one test `Ψ` Lemma 5.2's identity, with no hypothesis left. This is an equivalence of the
  two memberships; neither membership is computed here.

Scope: as in `Behaviours`: the ray-injective reconstruction of ES2022's execution, under
`hMGU`; `⊥^fin` and `⊥^1` read on sets of entries.
-/

namespace TranscendentalSyntax.SourceStellar.BehavioursExamples

/-! ## Lemma 5.12 fails on sets of entries -/

section SharedRay

open SharedRayCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists SharedRayCounterexample.σ (Fin n))

/-- **The behaviour `{Φ′}^⊥` for `⊥^1`**, `Φ′ = [−c]` with every colour selected: the
constellations whose union with `[−c]` has exactly one entry. -/
def sharedRayBehaviour : PreBehaviour SharedRayCounterexample.σ :=
  PreBehaviour.orthogonal (OrthogonalOne hMGU S) (fun Ψ => Ψ = Φ')

/-- **ES2022 Lemma 5.12 fails for `⊥^1`, on sets of entries**: `{[−c]}^⊥` is a behaviour,
and it contains #194's `Φ = [+c] + [−c]` but not `Ex(Φ)`. -/
theorem sharedRay_lemma5_12_fails :
    PreBehaviour.IsBehaviour (OrthogonalOne hMGU S) (sharedRayBehaviour hMGU) ∧
      sharedRayBehaviour hMGU Φ ∧
        ¬ sharedRayBehaviour hMGU (rayInjectiveExecutionRaw hMGU Φ S) := by
  obtain ⟨hΦ, hEx⟩ := OrthogonalityExamples.sharedRay_lemma5_2_fails hMGU
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · rintro _ rfl
    exact (orthogonalOne_comm hMGU S Φ Φ').mp hΦ
  · intro h
    exact hEx ((orthogonalOne_comm hMGU S Φ' (rayInjectiveExecutionRaw hMGU Φ S)).mp (h Φ' rfl))

end SharedRay

/-! ## Lemma 5.12 for `⊢ X⊥ ⅋ X`'s tests -/

section ParAxiom

open MLL MLL.ProofStructure MLL.ProofStructureTestExecutionExamples
  MLL.ProofStructureTestNormalisationExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists MLL.signature (Fin n))

/-- **An equivalence calibration of ES2022 Lemma 5.12 for the tests of `⊢ X⊥ ⅋ X`**, with no
hypothesis left: for either switching, the behaviour `{Ψ}^⊥` of the vehicle `Ψ` contains the
test `Φ` exactly when it contains `Ex(Φ)`, for `⊥^fin` and `⊥^1` read on sets of entries.
Whether either membership holds is not computed here. -/
theorem parAxiom_lemma5_12 (b : Bool) :
    ∃ Φ Ψ : RawConstellation MLL.signature,
      parAxiom.test? [b] = some Φ ∧ parAxiom.testVehicle? = some Ψ ∧
        (PreBehaviour.orthogonal (OrthogonalFin hMGU selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
          PreBehaviour.orthogonal (OrthogonalFin hMGU selectCT) (fun Φ' => Φ' = Ψ)
            (rayInjectiveExecutionRaw hMGU Φ selectCT)) ∧
        (PreBehaviour.orthogonal (OrthogonalOne hMGU selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
          PreBehaviour.orthogonal (OrthogonalOne hMGU selectCT) (fun Φ' => Φ' = Ψ)
            (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, parAxiom.testVehicle? = some Ψ := ⟨_, parAxiom_testVehicle⟩
  have h : ∀ Φ', Φ' = Ψ →
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Φ') selectCT =
        rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') selectCT := by
    rintro _ rfl
    exact test_vehicle_entries_of_wellFormed hMGU parAxiom_wellFormed parAxiom_cutFree hΦ hΨ
  exact ⟨Φ, Ψ, hΦ, hΨ, lemma5_12_orthogonalFin_of_entries hMGU h,
    lemma5_12_orthogonalOne_of_entries hMGU h⟩

end ParAxiom

end TranscendentalSyntax.SourceStellar.BehavioursExamples
