import TranscendentalSyntax.SwitchingTestObservation
import TranscendentalSyntax.EtaStructureCorrectness

/-!
# A nested par: the stable test's execution, its displayed stars, and the verdicts

A calibration of #335's `SwitchingTestExecution` and of `SwitchingTestObservation` (#58, C3), on
#311's η-expanded structure `etaStructure A₃` of `⊢ A₃, A₃^⊥`, where `A₃ = (X₀ ⅋ X₁) ⅋ X₂` nests
one par in another. A reconstruction (#58's evidence label 6) following thesis v2 §68.6's
pre-executed tests, not ES2022 Prop 5.7 (which uses adapters) or Lemma 5.2 as printed; on the
library's ray-injective execution, under `hMGU`, counting classes, up to equivalence of
presentations, and not about sets of entries.

- **Four stars of the rooted test, displayed** (`rootedTest₃_stars`). At the switching `ϕ₃` that keeps
  every right premise, the switched syntax forest of `A₃` has three components: the root's, with
  the leaf `(0, r)` and the root `q_{(0, ε)}(X)`; the cut-off inner par's, with the leaf `(0, l r)`;
  and the cut-off `X₀`, the leaf `(0, l l)`. The tensors of `A₃^⊥` make one more, with its three
  leaves and its root. The theorem displays these four stars at their indices; it does not prove
  that the test has no other occurrence.
- **The execution, instantiated** (`eta_execution`, `eta_keepSites_execution`): #335's
  `exists_stableTest_execution` for this structure and switching, and its form with the roots
  erased, which presents `switchingTest Γ₃ ϕ₃`.
- **The verdicts, instantiated** (`eta_observation`): the structure is `CorrectMLL` (#313), so `V`
  beside the stable test, and beside its execution, passes `O_L` and has one class.

**Not claimed.** A computation of the execution itself (the theorem gives it up to presentation);
sets of entries; a structure that fails.
-/

namespace TranscendentalSyntax.MLL.SwitchingTestExecutionExamples

open SourceStellar

/-- **`(X₀ ⅋ X₁) ⅋ X₂`**: one par nested in another. -/
def A₃ : Formula := .par (.par (.atom 0) (.atom 1)) (.atom 2)

/-- **The sequent `⊢ A₃, A₃^⊥`.** -/
def Γ₃ : List Formula := [A₃, A₃.dual]

/-- **The switching that keeps every right premise.** -/
def ϕ₃ : Switching := fun _ => true

/-- **Four stars of the rooted test, at the indices shown** (not an exhaustive census): the root star of `A₃`, with its kept leaf and its root;
the cut-off inner par's star; the cut-off `X₀`; and the star of `A₃^⊥`, whose tensors keep its three
leaves together, with its root. -/
theorem rootedTest₃_stars :
    rootedTest Γ₃ ϕ₃ 0 = some (listStar [leafRay (0, [.right]), rootRay (0, [])]) ∧
      rootedTest Γ₃ ϕ₃ 1 = some (listStar [leafRay (1, [.left, .left]),
        leafRay (1, [.left, .right]), leafRay (1, [.right]), rootRay (1, [])]) ∧
      rootedTest Γ₃ ϕ₃ 2 = some (listStar [leafRay (0, [.left, .right])]) ∧
      rootedTest Γ₃ ϕ₃ 10 = some (listStar [leafRay (0, [.left, .left])]) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **#335's execution, instantiated**: the stable test of `etaStructure A₃` at `ϕ₃` exists, and
its execution along the position-site colours presents the rooted test. -/
theorem eta_execution :
    ∃ Φ', (etaStructure A₃).stableTest? ((etaStructure A₃).switchingOf ϕ₃) = some Φ' ∧
      (rayInjectiveExecutionRaw hMGU Φ' selectPosition).PresentationEquivalent
        (rootedTest Γ₃ ϕ₃) :=
  ProofStructure.exists_stableTest_execution hMGU EtaStructure.wellFormed rfl
    EtaStructure.wellTyped EtaStructure.conclusions_label ϕ₃

/-- **With the roots erased, the execution presents the located test.** -/
theorem eta_keepSites_execution :
    ∃ Φ', (etaStructure A₃).stableTest? ((etaStructure A₃).switchingOf ϕ₃) = some Φ' ∧
      (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).PresentationEquivalent
        (switchingTest Γ₃ ϕ₃) :=
  ProofStructure.exists_keepSites_execution hMGU EtaStructure.wellFormed rfl
    EtaStructure.wellTyped EtaStructure.conclusions_label ϕ₃

/-- **The verdicts, instantiated**: `etaStructure A₃` is `CorrectMLL` (#313), so its stable vehicle
passes `O_L` and has one class beside the located test (#319, #337), hence beside the stable source
test and beside its execution, roots kept. -/
theorem eta_observation :
    ∃ V Φ', (etaStructure A₃).stableVehicle? = some V ∧
      (etaStructure A₃).stableTest? ((etaStructure A₃).switchingOf ϕ₃) = some Φ' ∧
      stableLocations.OrthogonalLinearAt selectStable (etaStructure A₃).UsesSite V Φ' ∧
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₃) V
        (rayInjectiveExecutionRaw hMGU Φ' selectPosition) ∧
      (V.disjointUnion Φ').SingleClass selectStable ∧
      (V.disjointUnion (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).SingleClass
        selectStable := by
  have hwf := EtaStructure.wellFormed (A := A₃)
  have hty := EtaStructure.wellTyped (A := A₃)
  have hΓ : (etaStructure A₃).conclusions.map (etaLabel A₃) = Γ₃ := EtaStructure.conclusions_label
  obtain ⟨V, hV, -⟩ := EtaStructure.stableVehicle_etaVehicle (A := A₃)
  obtain ⟨Φ', hΦ', -⟩ := eta_execution hMGU
  have hO :
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ₃) V (switchingTest Γ₃ ϕ₃) :=
    (ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites hwf rfl hty hΓ hV).mp
      EtaStructure.correctMIX ϕ₃
  have h1 : (V.disjointUnion (switchingTest Γ₃ ϕ₃)).SingleClass selectStable :=
    ((ProofStructure.correctMLL_iff_strictOne hwf rfl hty hΓ hV).mp EtaStructure.correctMLL).2 ϕ₃
  exact ⟨V, Φ', hV, hΦ',
    (ProofStructure.orthogonalLinearAt_stableTest_iff hwf rfl hty hΓ hV ϕ₃ hΦ').mpr hO,
    (ProofStructure.orthogonalLinearAt_execution_iff hMGU hwf rfl hty hΓ ϕ₃ hΦ').mpr hO,
    (ProofStructure.singleClass_stableTest_iff hwf rfl hty hΓ hV ϕ₃ hΦ').mpr h1,
    (ProofStructure.singleClass_execution_iff hMGU hwf rfl hty hΓ hV ϕ₃ hΦ').mpr h1⟩

end TranscendentalSyntax.MLL.SwitchingTestExecutionExamples
