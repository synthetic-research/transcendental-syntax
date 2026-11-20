import Calibration.LocatedStructuralCompletenessExamples
import Calibration.ProofLikeCompletenessExamples
import TranscendentalSyntax.Sequentialisation

/-!
# Sequentialisation on two sequents, and over the one-ray basis

A calibration of `Sequentialisation` (#58, C3). The sequentialisation itself is syntax: #321's
cut-free MLL+MIX derivations (`Derivation`) against the library's `ProofStructure.CorrectMIX` on
#315's structures (`structureOf`), for sequents whose ⅋s lie below their ⊗s. The membership
corollaries are a reconstruction (#58's evidence label 6), in #292's linear base at the stable
sites (counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does
not ask for, over #310's one-ray basis (`oneRayBasis`). Not ES2022 Thms 4.25, 4.26 or 6.7, and
not Figure 24's translation.

- **A sequent that needs MIX and a splitting tensor** (`Γm`, `⊢ X₁ ⊗ X₂, X₁^⊥, X₂^⊥, X₃, X₃^⊥`):
  its linking `Lm` is `CorrectMIX`, checked by `decide` on the switching graphs, independently of
  the semantics (`Lm_correctMIX`); so some derivation has it (`Lm_derivation`), and its vehicle
  lies in `⟦⊢ Γm⟧` over `oneRayBasis` (`Lm_mem`).
- **Example 6.10** (`Γ₆`): #315's right linking is the linking of a derivation, obtained from its
  correctness (`rightL_derivation`), not from #321's explicit `d₆`.
- **Over `oneRayBasis`**, for sequents whose ⅋s lie below their ⊗s, membership of a typed
  linking's vehicle is `CorrectMIX`, and `CorrectMIX` is derivability
  (`oneRayBasis_mem_iff`, `oneRayBasis_correctMIX_iff`).
-/

namespace TranscendentalSyntax.MLL.SequentialisationExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  ProofLikeCompletenessExamples

/-- `⊢ X₁ ⊗ X₂, X₁^⊥, X₂^⊥, X₃, X₃^⊥`. -/
def Γm : List Formula := [.tensor (.atom 1) (.atom 2), .negAtom 1, .negAtom 2, .atom 3, .negAtom 3]

/-- Its linking: `X₁` and `X₂` with their duals, and `X₃` with `X₃^⊥`. -/
def Lm : Links := [((0, [.left]), (1, [])), ((0, [.right]), (2, [])), ((3, []), (4, []))]

theorem Lm_linking : IsLinking Γm Lm := by
  unfold IsLinking
  decide

theorem Lm_joinsDual : JoinsDual Γm Lm := by
  intro e he
  simp only [Lm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 2, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 3, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem Γm_class : ∀ A ∈ Γm, A.ParsBelowTensors := by
  intro A hA
  simp only [Γm, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> simp [Formula.ParsBelowTensors, Formula.ParFree]

/-- **Its structure is `CorrectMIX`**, by computation on the switching graphs. -/
theorem Lm_correctMIX : (structureOf Γm Lm).CorrectMIX = true := by decide

/-- **So some cut-free MLL+MIX derivation has the linking `Lm`**, up to orientation and order. -/
theorem Lm_derivation : ∃ d : Derivation Γm, LinkEquiv d.linking Lm :=
  exists_derivation (by simp [Γm]) Γm_class Lm_linking Lm_joinsDual Lm_correctMIX

/-- **And its vehicle lies in `⟦⊢ Γm⟧` over `oneRayBasis`** (a reconstruction, linear base,
counting classes). -/
theorem Lm_mem : (oneRayBasis.sequent Γm).carrier (linkingVehicle Lm) :=
  oneRayBasis.linkingVehicle_mem oneRayBasis_axiom (by simp [Γm]) Γm_class Lm_linking
    Lm_joinsDual Lm_correctMIX

theorem Γ₆_class : ∀ A ∈ Γ₆, A.ParsBelowTensors := by
  intro A hA
  simp only [Γ₆, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl <;> simp [Formula.ParsBelowTensors, Formula.ParFree]

/-- **Example 6.10's right linking is the linking of a derivation**, by sequentialisation from
its correctness (#315's `right_typed`). -/
theorem rightL_derivation : ∃ d : Derivation Γ₆, LinkEquiv d.linking rightL :=
  exists_derivation (by simp [Γ₆]) Γ₆_class rightL_linking right_joinsDual right_typed.2.2

/-- **Over `oneRayBasis`, membership is correctness** for sequents whose ⅋s lie below their ⊗s (a
reconstruction, linear base, counting classes). -/
theorem oneRayBasis_mem_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (oneRayBasis.sequent Γ).carrier (linkingVehicle L) ↔ (structureOf Γ L).CorrectMIX = true :=
  oneRayBasis.linkingVehicle_mem_iff oneRayBasis_condition oneRayBasis_axiom hne hΓ hL hd

/-- **Over `oneRayBasis`, `CorrectMIX` is derivability** for sequents whose ⅋s lie below their
⊗s. -/
theorem oneRayBasis_correctMIX_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  oneRayBasis.correctMIX_iff_exists_derivation oneRayBasis_condition oneRayBasis_axiom hne hΓ hL
    hd

end TranscendentalSyntax.MLL.SequentialisationExamples
