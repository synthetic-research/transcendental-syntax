import Calibration.LocatedStructuralCompletenessExamples
import Calibration.ProofLikeCompletenessExamples
import TranscendentalSyntax.SplittingTensor

/-!
# Sequentialisation with a ⅋ under a ⊗, and a cyclic linking

A calibration of `SplittingTensor` (#58, C3). The sequentialisation is syntax: #321's cut-free
MLL+MIX derivations (`Derivation`) against the library's `ProofStructure.CorrectMIX` on #315's
structures (`structureOf`), now for all formulas. The membership statements are a reconstruction
(#58's evidence label 6), in #292's linear base at the stable sites (counting classes), on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, over #310's one-ray
basis (`oneRayBasis`). Not ES2022 Thms 4.25, 4.26 or 6.7, and not Figure 24's translation.

- **A ⅋ under a ⊗** (`Γs`, `⊢ (X₀ ⅋ X₁) ⊗ X₂, X₀^⊥ ⊗ X₁^⊥, X₂^⊥`), outside #323's class
  (`Γs_not_class`): its linking `Ls` is `CorrectMIX`, checked by kernel computation (`decide +kernel`) on the switching graphs
  (`Ls_correctMIX`), so some derivation has it (`Ls_derivation`) and its vehicle lies in `⟦⊢ Γs⟧`
  over `oneRayBasis` (`Ls_mem`). Informally, and not checked here: the second ⊗ does not split (its
  premises are joined through the ⅋ of the first entry), the first does.
- **The task's sequent** (`Γt`, `⊢ (X₀ ⅋ X₁^⊥) ⊗ X₂, X₀^⊥, X₁, X₂^⊥`): its linking is `CorrectMIX`,
  so derivable (`Lt_derivation`).
- **A cyclic linking** (`Γc`, `⊢ X₀ ⊗ X₁, X₀^⊥ ⊗ X₁^⊥`): not `CorrectMIX` (`Lc_not_correctMIX`), so no
  derivation has it (`Lc_not_derivable`), on the syntax alone, and its vehicle is not in `⟦⊢ Γc⟧`
  over `oneRayBasis` (`Lc_not_mem`).
- **Over `oneRayBasis`, for all formulas**, membership of a typed linking's vehicle is
  derivability (`oneRayBasis_mem_iff_derivable`).
-/

namespace TranscendentalSyntax.MLL.SplittingTensorExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  ProofLikeCompletenessExamples

/-- `⊢ (X₀ ⅋ X₁) ⊗ X₂, X₀^⊥ ⊗ X₁^⊥, X₂^⊥`. -/
def Γs : List Formula :=
  [.tensor (.par (.atom 0) (.atom 1)) (.atom 2), .tensor (.negAtom 0) (.negAtom 1), .negAtom 2]

/-- Its linking: each atom with its dual. -/
def Ls : Links :=
  [((0, [.left, .left]), (1, [.left])), ((0, [.left, .right]), (1, [.right])),
    ((0, [.right]), (2, []))]

theorem Ls_linking : IsLinking Γs Ls := by
  unfold IsLinking
  decide

theorem Ls_joinsDual : JoinsDual Γs Ls := by
  intro e he
  simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 2, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

/-- **Outside #323's class**: the first formula has a ⅋ under a ⊗. -/
theorem Γs_not_class : ¬ ∀ A ∈ Γs, A.ParsBelowTensors := fun h =>
  (h _ List.mem_cons_self).1

/-- **Its structure is `CorrectMIX`**, by computation on the switching graphs. -/
theorem Ls_correctMIX : (structureOf Γs Ls).CorrectMIX = true := by
  decide +kernel

/-- **So some cut-free MLL+MIX derivation has the linking `Ls`**, up to orientation and order. -/
theorem Ls_derivation : ∃ d : Derivation Γs, LinkEquiv d.linking Ls :=
  exists_derivation_of_correctMIX (by simp [Γs]) Ls_linking Ls_joinsDual Ls_correctMIX

/-- **And its vehicle lies in `⟦⊢ Γs⟧` over `oneRayBasis`** (a reconstruction, linear base,
counting classes). -/
theorem Ls_mem : (oneRayBasis.sequent Γs).carrier (linkingVehicle Ls) :=
  oneRayBasis.linkingVehicle_mem_of_correctMIX oneRayBasis_axiom (by simp [Γs]) Ls_linking
    Ls_joinsDual Ls_correctMIX

/-- `⊢ (X₀ ⅋ X₁^⊥) ⊗ X₂, X₀^⊥, X₁, X₂^⊥`. -/
def Γt : List Formula :=
  [.tensor (.par (.atom 0) (.negAtom 1)) (.atom 2), .negAtom 0, .atom 1, .negAtom 2]

/-- Its linking. -/
def Lt : Links :=
  [((0, [.left, .left]), (1, [])), ((2, []), (0, [.left, .right])), ((0, [.right]), (3, []))]

theorem Lt_linking : IsLinking Γt Lt := by
  unfold IsLinking
  decide

theorem Lt_joinsDual : JoinsDual Γt Lt := by
  intro e he
  simp only [Lt, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 2, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem Lt_correctMIX : (structureOf Γt Lt).CorrectMIX = true := by
  decide +kernel

/-- **The task's sequent is derivable from its correctness.** -/
theorem Lt_derivation : ∃ d : Derivation Γt, LinkEquiv d.linking Lt :=
  exists_derivation_of_correctMIX (by simp [Γt]) Lt_linking Lt_joinsDual Lt_correctMIX

/-- `⊢ X₀ ⊗ X₁, X₀^⊥ ⊗ X₁^⊥`. -/
def Γc : List Formula := [.tensor (.atom 0) (.atom 1), .tensor (.negAtom 0) (.negAtom 1)]

/-- Its linking, which closes a cycle through both ⊗s. -/
def Lc : Links := [((0, [.left]), (1, [.left])), ((0, [.right]), (1, [.right]))]

theorem Lc_linking : IsLinking Γc Lc := by
  unfold IsLinking
  decide

theorem Lc_joinsDual : JoinsDual Γc Lc := by
  intro e he
  simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem Lc_not_correctMIX : (structureOf Γc Lc).CorrectMIX = false := by decide

/-- **No derivation has the cyclic linking**, on the syntax alone. -/
theorem Lc_not_derivable : ¬ ∃ d : Derivation Γc, LinkEquiv d.linking Lc := fun h => by
  have := (correctMIX_iff_derivable (by simp [Γc]) Lc_linking Lc_joinsDual).mpr h
  rw [Lc_not_correctMIX] at this
  cases this

/-- **Over `oneRayBasis`, membership is derivability, for all formulas** (a reconstruction,
linear base, counting classes). -/
theorem oneRayBasis_mem_iff_derivable {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (oneRayBasis.sequent Γ).carrier (linkingVehicle L) ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  oneRayBasis.linkingVehicle_mem_iff_derivable oneRayBasis_condition oneRayBasis_axiom hne hL hd

/-- **The cyclic linking's vehicle is not in `⟦⊢ Γc⟧` over `oneRayBasis`.** -/
theorem Lc_not_mem : ¬ (oneRayBasis.sequent Γc).carrier (linkingVehicle Lc) := fun h =>
  Lc_not_derivable ((oneRayBasis_mem_iff_derivable (by simp [Γc]) Lc_linking Lc_joinsDual).mp h)

end TranscendentalSyntax.MLL.SplittingTensorExamples
