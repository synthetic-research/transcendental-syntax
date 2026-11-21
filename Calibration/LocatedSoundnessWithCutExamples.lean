import Calibration.LocatedCutEliminationExamples
import TranscendentalSyntax.LocatedSoundnessWithCut

/-!
# Located soundness with cut on an axiom cut, a ⊗/⅋ cut and a cycle

A calibration of `LocatedSoundnessWithCut` (#58, C3). A reconstruction of ES2022 Thm 6.7 with cut,
for linking-vehicle inputs, on the library's ray-injective execution under `hMGU`, at #294's
stable sites, in #292's linear base, counting classes, up to equivalence of presentations.

- **#312's axiom cut.** `Γ = X₀`, `Δ = X₀^⊥`, `A = X₀^⊥`. #347's linkings `L₁ = (0, ε)–(2, ε)` and
  `L₂ = (3, ε)–(1, ε)` are the links of the axiom derivations `d₁ : ⊢ X₀^⊥, X₀` (an exchange of
  the axiom) and `d₂ : ⊢ X₀, X₀^⊥` at #330's placements (`axiom_left`, `axiom_right`). So the
  composite has finitely many classes from correctness alone (`axiom_finiteClasses`), where #347
  took them from #312's hand computation; the composed linking is `CorrectMIX`
  (`axiom_correct`); and `Ex(V₁ ⊎ K_A ⊎ V₂) ∈ ⟦⊢ X₀, X₀^⊥⟧` over every located basis realising
  the atomic axioms (`axiom_mem`).
- **#324's ⊗/⅋ cut**, `A = (X₀^⊥ ⊗ X₀) ⅋ (X₁^⊥ ⊗ X₁)`, `Γ = A^⊥`, `Δ` empty. The left input is
  `dP : ⊢ A, A^⊥` placed with `A` at `1` and `A^⊥` at `0` (#347 placed `A` at `0`), the right one
  `dQ : ⊢ A^⊥` at `(2, ε)`, #347's `M₂`. Finitely many classes (`tensorPar_finiteClasses'`), a
  `CorrectMIX` composed linking (`tensorPar_correct`), and membership in `⟦⊢ A^⊥⟧`
  (`tensorPar_mem`) follow from the derivations.
- **A pair that is not correct, with a cycle.** #347's `N₁ = (0, l)–(0, r)` on `X₀ ⊗ X₀^⊥` and
  `N₂ = (1, l)–(1, r)` on `X₀^⊥ ⅋ X₀`, at #330's placements for `Γ`, `Δ` empty. `N₁` is not
  `CorrectMIX` (`N₁_not_correctMIX`, by `decide`: its axiom closes a cycle through the tensor);
  `N₂` is. The composite contracts to the 2-cycle and has infinitely many classes (#347), so the
  pair is not correct at these placements (`cycle_not_correct`), the contrapositive of
  `finiteClasses_cut`.

**What is not claimed.** Not the printed ES2022 Thms 6.7 and 6.12, not sets of entries, not
`⊥^R` or thesis §70.5, and not arbitrary members of `⟦⊢ Γ, A⟧`.
-/

namespace TranscendentalSyntax.MLL.LocatedSoundnessWithCutExamples

open SourceStellar LocatedCutEliminationExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## An axiom cut (#312) -/

section AxiomCut

/-- `⊢ X₀^⊥, X₀`: the axiom, exchanged. -/
def d₁ : Derivation [.negAtom 0, .atom 0] :=
  Derivation.exch [] (A := .atom 0) (B := .negAtom 0) (Δ := []) (.ax 0)

/-- `⊢ X₀, X₀^⊥`: the axiom. -/
def d₂ : Derivation [(Formula.negAtom 0).dual, .negAtom 0] := .ax 0

/-- **#347's `L₁` is the links of `d₁` at #330's left placement.** -/
theorem axiom_left : d₁.links (cutLeft [.atom 0] [.negAtom 0] (.negAtom 0)) = L₁ := rfl

/-- **#347's `L₂` is the links of `d₂` at #330's right placement.** -/
theorem axiom_right : d₂.links (cutRight [.atom 0] [.negAtom 0] (.negAtom 0)) = L₂ := rfl

/-- **Finitely many classes from correctness**, with no hand computation. -/
theorem axiom_finiteClasses : (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
    (linkingVehicle L₂)).FiniteClasses selectStable := by
  rw [← axiom_left, ← axiom_right]
  exact finiteClasses_cut_of_derivations d₁ d₂

/-- **The composed linking is `CorrectMIX`**, and the composite executes to its vehicle. -/
theorem axiom_correct : ∃ L, ComposesThrough L₁ (.negAtom 0) 2 3 L₂ L ∧
    (structureOf [.atom 0, .negAtom 0] L).CorrectMIX = true ∧
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
      (linkingVehicle L₂)) selectStable).PresentationEquivalent (linkingVehicle L) := by
  obtain ⟨L, hL, -, -, hc, hex⟩ := exists_correct_composition
    (Γ := [.atom 0]) (Δ := [.negAtom 0]) d₁.placedCorrect_left d₂.placedCorrect_right hMGU
  exact ⟨L, hL, hc, hex⟩

/-- **Located Thm 6.7 with cut, instantiated**: `Ex(V₁ ⊎ K_A ⊎ V₂) ∈ ⟦⊢ X₀, X₀^⊥⟧`. -/
theorem axiom_mem (Ω : LocatedBasis linearBase)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) :
    (Ω.sequent [.atom 0, .negAtom 0]).carrier (rayInjectiveExecutionRaw hMGU
      (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3) (linkingVehicle L₂))
      selectStable) := by
  rw [← axiom_left, ← axiom_right]
  exact LocatedBasis.cut_execution_mem (Γ := [.atom 0]) (Δ := [.negAtom 0])
    d₁.placedCorrect_left d₂.placedCorrect_right hMGU Ω hax (by simp)

end AxiomCut

/-! ## A ⊗/⅋ cut (#324) -/

section TensorPar

open DerivationCutExamples

/-- **The right input is #347's `M₂`.** -/
theorem tensorPar_right : dQ.links (cutRight [A.dual] [] A) = M₂ := rfl

theorem tensorPar_finiteClasses' :
    (compose (linkingVehicle (dP.links (cutLeft [A.dual] [] A))) (cutWiring A 1 2)
      (linkingVehicle M₂)).FiniteClasses selectStable := by
  rw [← tensorPar_right]
  exact finiteClasses_cut_of_derivations dP dQ

theorem tensorPar_correct : ∃ L, ComposesThrough (dP.links (cutLeft [A.dual] [] A)) A 1 2 M₂ L ∧
    (structureOf [A.dual] L).CorrectMIX = true ∧
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle (dP.links (cutLeft [A.dual] [] A)))
      (cutWiring A 1 2) (linkingVehicle M₂)) selectStable).PresentationEquivalent
      (linkingVehicle L) := by
  rw [← tensorPar_right]
  obtain ⟨L, hL, -, -, hc, hex⟩ := exists_correct_composition
    (Γ := [A.dual]) (Δ := []) dP.placedCorrect_left dQ.placedCorrect_right hMGU
  exact ⟨L, hL, hc, hex⟩

theorem tensorPar_mem (Ω : LocatedBasis linearBase)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) :
    (Ω.sequent [A.dual]).carrier (rayInjectiveExecutionRaw hMGU
      (compose (linkingVehicle (dP.links (cutLeft [A.dual] [] A))) (cutWiring A 1 2)
        (linkingVehicle M₂)) selectStable) := by
  rw [← tensorPar_right]
  exact LocatedBasis.cut_execution_mem (Γ := [A.dual]) (Δ := [])
    dP.placedCorrect_left dQ.placedCorrect_right hMGU Ω hax (by simp)

end TensorPar

/-! ## A pair that is not correct, with a cycle -/

section Cycle

/-- **`N₁` is not `CorrectMIX`**: its axiom joins the two premises of the tensor. -/
theorem N₁_not_correctMIX : (structureOf [B] N₁).CorrectMIX = false := by decide +kernel

/-- **`N₂` is `CorrectMIX`**: an axiom under a par. -/
theorem N₂_correctMIX :
    (structureOf [B.dual] [((0, [.left]), (0, [.right]))]).CorrectMIX = true := by
  decide +kernel

include hMGU in
/-- **The pair is not correct at #330's placements**: its composite has infinitely many classes
(#347's `cycle_not_finiteClasses`), which `finiteClasses_cut` excludes for correct pairs. -/
theorem cycle_not_correct :
    ¬ (PlacedCorrect (cutLeft [] [] B) N₁ ∧ PlacedCorrect (cutRight [] [] B) N₂) :=
  fun ⟨h₁, h₂⟩ => by
    have h := finiteClasses_cut h₁ h₂
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at h
    exact cycle_not_finiteClasses hMGU h

end Cycle

end TranscendentalSyntax.MLL.LocatedSoundnessWithCutExamples
