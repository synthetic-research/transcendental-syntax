import TranscendentalSyntax.Composition.Hiding.SymmetricPrincipal
import TranscendentalSyntax.Composition.Hiding.SymmetricSolutions
import TranscendentalSyntax.Interactions.PortTuple

/-!
# Principal residual equivariance of symmetric presentations

Factorization uses pullback of the entire scoped tuple, not a choice
of a permutation of residual positions. Joint alpha-equivalence follows
from the same generic mutual-substitution theorem used for ordinary
interactions. Labels are transported independently by the template action.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol} {D E : Presentation X}

/-- The labelled residual of an actual unlinked occurrence. Scoping and
instantiation affect the value, not the original structural label. -/
def residualItem (D : Presentation X) (μ : Nat → Term Symbol)
    (p : Boundary D) : LabelledItem Symbol :=
  ((X.item (D.family.template p.val.1) p.val.2).instantiate
    (fun x => .var (slot p.val.1.val x))).instantiate μ

theorem residualItem_value (D : Presentation X) (μ : Nat → Term Symbol)
    (p : Boundary D) : (D.residualItem μ p).value = D.valueWith μ p.val := rfl

theorem residualItem_label (D : Presentation X) (μ : Nat → Term Symbol)
    (p : Boundary D) : (D.residualItem μ p).label = D.label p.val := rfl

namespace Iso

/-- Principality factors a transported solution by a single substitution
on the whole tuple of values, including all unlinked ports. -/
theorem valueWith_factor (f : Iso D E) {μ ν : Nat → Term Symbol}
    (hμ : D.Principal μ) (hν : E.Solves ν) :
    ∃ θ : Nat → Term Symbol, ∀ p : Family.Ports X D.family,
      E.valueWith ν (Family.Map.portMap X f.familyIso.forward p) =
        (D.valueWith μ p).subst θ := by
  obtain ⟨σ, hσ, hp⟩ := f.solves_pullback hν
  obtain ⟨θ, hθ⟩ := hμ.2 σ hσ
  refine ⟨θ, fun p => ?_⟩
  have he : σ = fun x => (μ x).subst θ := funext hθ
  calc
    E.valueWith ν (Family.Map.portMap X f.familyIso.forward p) =
        D.valueWith σ p := (hp p).symm
    _ = (D.valueWith μ p).subst θ := by
      unfold valueWith
      rw [Item.subst_comp, ← he]

/-- Both residuals are instances of each other at the specified ports. -/
theorem residual_mutual (f : Iso D E) {μ ν : Nat → Term Symbol}
    (hμ : D.Principal μ) (hν : E.Principal ν) :
    ∃ θ τ : Nat → Term Symbol, ∀ p : Boundary D,
      (E.residualItem ν (f.boundaryMap p)).value =
        ((D.residualItem μ p).value).subst θ ∧
      (D.residualItem μ p).value =
        ((E.residualItem ν (f.boundaryMap p)).value).subst τ := by
  obtain ⟨θ, hθ⟩ := f.valueWith_factor hμ hν.1
  obtain ⟨τ, hτ⟩ := f.symm.valueWith_factor hν hμ.1
  refine ⟨θ, τ, fun p => ⟨hθ p.val, ?_⟩⟩
  have h := hτ (f.boundaryMap p).val
  change D.valueWith μ (f.symm.boundaryMap (f.boundaryMap p)).val =
    (E.valueWith ν (f.boundaryMap p).val).subst τ at h
  rw [f.boundaryMap_symm_apply p] at h
  exact h

theorem residual_alpha (f : Iso D E) {μ ν : Nat → Term Symbol}
    (hμ : D.Principal μ) (hν : E.Principal ν) :
    PortTuple.Alpha (fun p : Boundary D => some (D.residualItem μ p).value)
      (fun p => some (E.residualItem ν (f.boundaryMap p)).value) := by
  obtain ⟨θ, τ, h⟩ := f.residual_mutual hμ hν
  have hm : ∀ p : Boundary D,
      some (E.residualItem ν (f.boundaryMap p)).value =
        (some (D.residualItem μ p).value).map (Item.subst θ) ∧
      some (D.residualItem μ p).value =
        (some (E.residualItem ν (f.boundaryMap p)).value).map (Item.subst τ) :=
    fun p => ⟨congrArg some (h p).1, congrArg some (h p).2⟩
  obtain ⟨r, s, hr⟩ := PortTuple.rename_of_mutual_subst
    (t := fun p : Boundary D => some (D.residualItem μ p).value)
    (t' := fun p => some (E.residualItem ν (f.boundaryMap p)).value) hm
  refine ⟨r, s, ?_, ?_⟩
  · funext p
    exact (hr p).1.symm
  · funext p
    exact (hr p).2.symm

theorem residual_label_alpha (f : Iso D E) (μ ν : Nat → Term Symbol)
    (p : Boundary D) :
    Item.Alpha (D.residualItem μ p).label
      (E.residualItem ν (f.boundaryMap p)).label :=
  f.label_alpha p.val

end Iso

end Symmetric.Presentation

end TranscendentalSyntax
