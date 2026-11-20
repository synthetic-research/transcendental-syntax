import Calibration.ProofLikeCompletenessExamples
import TranscendentalSyntax.LocatedSoundness

/-!
# Located soundness over the one-ray basis, and Example 6.10's derivation

A calibration of `LocatedSoundness` (#58, C3). A reconstruction (#58's evidence label 6), in
#292's linear base at the stable sites (counting classes), on the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, over #310's one-ray basis
`R = {∅, [+s(X)], [−s(X)]}^⊥⊥` (`oneRayBasis`), which realises every atomic axiom and has #307's
atomic test condition. Not ES2022 Thm 6.7 as printed (unrestricted `⊥^fin`, Def 6.1's bases, cut).

- **Soundness over `R`** (`oneRayBasis_sound`): the vehicle of every cut-free MLL+MIX derivation
  of `⊢ Γ` lies in `⟦⊢ Γ⟧`.
- **Correctness through the semantics** (`oneRayBasis_correctMIX`): the structure of every
  derivation (#315's `structureOf Γ d.linking`) is `CorrectMIX`, and its vehicle is orthogonal to
  every located switching test (#319).
- **Example 6.10's sequent** `⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂` (`Γ₆`) has a derivation `d₆` (two axioms,
  the tensor, two exchanges and the par) whose computed linking is #315's right linking `rightL`
  (`d₆_linking`, by `decide`), so soundness gives that linking's vehicle in `⟦⊢ Γ₆⟧` over `R`
  (`d₆_mem`), as #310 and #315 found by direct computation. The wrong linking, rejected over `R`
  (#310, #315), is the linking of no derivation of `⊢ Γ₆` (`wrongL_not_linking`), by soundness.
-/

namespace TranscendentalSyntax.MLL.LocatedSoundnessExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  ProofLikeCompletenessExamples

/-- **Soundness over `oneRayBasis`** (a reconstruction, linear base, counting classes): the vehicle of every cut-free MLL+MIX derivation of `⊢ Γ`
lies in `⟦⊢ Γ⟧`. -/
theorem oneRayBasis_sound {Γ : List Formula} (d : Derivation Γ) :
    (oneRayBasis.sequent Γ).carrier d.vehicle :=
  oneRayBasis.vehicle_mem oneRayBasis_axiom d

/-- **Every derivation's structure is `CorrectMIX`, through the semantics over `oneRayBasis`**,
and its vehicle is orthogonal to every located switching test. -/
theorem oneRayBasis_correctMIX {Γ : List Formula} (d : Derivation Γ) :
    (structureOf Γ d.linking).CorrectMIX = true ∧ ∀ ϕ : Switching,
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) d.vehicle
        (switchingTest Γ ϕ) :=
  oneRayBasis.correctMIX_of_derivation oneRayBasis_condition oneRayBasis_axiom d

/-- **A derivation of Example 6.10's sequent** `⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂`: two axioms, the tensor,
two exchanges and the par. -/
def d₆ : Derivation Γ₆ :=
  .par (Derivation.exch [.negAtom 1] (A := .tensor (.atom 1) (.atom 2)) (B := .negAtom 2) (Δ := [])
    (Derivation.exch [] (A := .tensor (.atom 1) (.atom 2)) (B := .negAtom 1) (Δ := [.negAtom 2])
      (Derivation.tensor (Γ := [.negAtom 1]) (Δ := [.negAtom 2]) (.ax 1) (.ax 2))))

/-- **Its linking is Example 6.10's right linking** (#315's `rightL`), computed. -/
theorem d₆_linking : d₆.linking = rightL := by decide

/-- **So its vehicle is the right linking's**, and lies in `⟦⊢ Γ₆⟧` over `oneRayBasis` by
soundness, agreeing with #315's `right_mem`, proved there through #310's direct computation. -/
theorem d₆_mem : (oneRayBasis.sequent Γ₆).carrier (linkingVehicle rightL) := by
  have h := oneRayBasis_sound d₆
  rwa [Derivation.vehicle, d₆_linking] at h

/-- **The wrong linking is the linking of no derivation**: soundness over `oneRayBasis` would put
its vehicle in `⟦⊢ Γ₆⟧`, which #315's `wrong_not_mem_of_condition` excludes. -/
theorem wrongL_not_linking (d : Derivation Γ₆) : d.linking ≠ wrongL := fun e => by
  have h := oneRayBasis_sound d
  rw [Derivation.vehicle, e] at h
  exact wrong_not_mem_of_condition oneRayBasis oneRayBasis_condition ⟨.refl _⟩ h

end TranscendentalSyntax.MLL.LocatedSoundnessExamples
