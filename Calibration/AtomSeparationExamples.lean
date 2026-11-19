import Calibration.AxiomRealisationExamples
import TranscendentalSyntax.AtomSeparation

/-!
# Separating atoms: payloads at a stable site, and `P` again

A calibration of `AtomSeparation` (#58, C3), in #292's linear base at the stable sites, on the
library's ray-injective reconstruction (#58's evidence label 6), with #303's connector-adequacy
reading of the axiom case.

- **The library's links see payloads** (`constRay`, `constRay_not_dual`, `constRay_dual`). For
  the rays `±s(l)` and `±s(r)` at a site's colour, with the constants `l` and `r` of ES2022's
  signature as payloads, `+s(l)` and `−s(r)` are not dual (`Dual` asks for a unifier, and `l`, `r`
  have none), while `+s(l)` and `−s(l)` are. So in the dependency graph, rays with non-unifiable
  payloads are not linked.
- **But no located constellation has such a ray** (`constRay_not_at`): `+s(l)` is at no stable
  site, since a ray at a stable site carries a variable (`underlying_of_stableAt`). So a basis
  cannot give `Ωᵢ` atom-specific payloads such as `[−s(cᵢ)]`: those stars are not in the located
  universe at `s`, and the behaviours are sets of members of it.
- **`P`'s mismatch is an instance of the no-go** (`posBasis_mismatched_of_axiom`): #303's
  `posBasis_mismatched` follows from `posBasis_axiom` by `LocatedBasis.not_separates`, with no
  use of the fact that `P` ignores the atom index.

**What is not claimed.** That a basis in another base, or over other locations whose patterns carry
atom-specific terms, cannot separate atoms; nor that atomic denotations coincide (the no-go is
about membership of the fixed vehicle `ξ`). Whether `posBasis`'s axiom success involves a selected
link is answered by #303 (none: `AxiomRealisationExamples.Signed`); with no separating basis in this
base, the question of a separating basis with real links does not arise here.
-/

namespace TranscendentalSyntax.MLL.AtomSeparationExamples

open SourceStellar AxiomRealisationExamples

/-- **The ray `±ℓ(k)`**, the constant `k` (`l` or `r`) under the colour of the site `ℓ`. -/
def constRay (b : Bool) (ℓ : StableSite) (k : Branch) : Term signature :=
  colouredBy ℓ.colour ℓ.colour_colourable b (branchTerm k)

/-- A site's colour is unary. -/
theorem arity_colour (ℓ : StableSite) : signature.arity ℓ.colour = 1 := by
  simp only [signature, StableSite.colour, cutColour]
  split
  · omega
  · split
    · omega
    · rfl

/-- **`±ℓ(k)` is at no stable site**: a ray at one carries a variable, and `k` has none. -/
theorem constRay_not_at (b : Bool) (ℓ ℓ' : StableSite) (k : Branch) :
    ¬ stableLocations.At ℓ' (constRay b ℓ k) := by
  intro h
  obtain ⟨x, hx⟩ := underlying_of_stableAt h
  have hv : (Term.app (.plain ℓ'.colour) (fun _ => .var x) : Term signature).HasVar x :=
    ⟨⟨0, by show 0 < signature.arity ℓ'.colour; rw [arity_colour]; decide⟩, rfl⟩
  rw [← hx] at hv
  obtain ⟨_, hv⟩ := hv
  cases k <;> exact (hv.elim fun i _ => i.elim0)

/-- **`+ℓ(l)` and `−ℓ(r)` are not linked**: their payloads do not unify. -/
theorem constRay_not_dual (ℓ : StableSite) :
    ¬ Dual selectStable (constRay true ℓ .left) (constRay false ℓ .right) := by
  rw [constRay, constRay, dual_colouredBy_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)]
  rintro ⟨-, -, -, -, θ, hθ⟩
  injection hθ with h
  simp [Head.opposite] at h

/-- **`+ℓ(l)` and `−ℓ(l)` are linked.** -/
theorem constRay_dual (ℓ : StableSite) :
    Dual selectStable (constRay true ℓ .left) (constRay false ℓ .left) := by
  rw [constRay, constRay, dual_colouredBy_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)]
  exact ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, rfl, rfl,
    unify_self (plainTerm_branchTerm _) fun _ ⟨i, _⟩ => i.elim0⟩

/-- **`P`'s mismatch from the no-go**: `posBasis` realises every atom's axiom
(`posBasis_axiom`), so it realises every mismatched one, by `LocatedBasis.not_separates` alone. -/
theorem posBasis_mismatched_of_axiom (i j : Nat) :
    (posBasis.sequent [.atom i, .negAtom j]).carrier axiomVehicle :=
  posBasis.not_separates posBasis_axiom i j

end TranscendentalSyntax.MLL.AtomSeparationExamples
