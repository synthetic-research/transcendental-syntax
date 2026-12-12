import TranscendentalSyntax.Composition.Hiding.SymmetricResidual
import TranscendentalSyntax.Composition.Hiding.SymmetricFiniteness

/-!
# Closure under symmetric hiding

Accepted presentations, with their original matching isomorphisms,
form the template groupoid of hiding. The boundary consists of actual
unlinked ports. A principal solution is chosen for each presentation;
joint alpha-equivalence of residuals makes this choice irrelevant to
the preservation conditions. Obligations are retained exactly.

No skeleton or quotient by connected components is taken, and no
expansion or compositionality theorem is used. The construction is
noncomputable for arbitrary propositionally finite input data.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric

namespace Groupoid

/-- Full subgroupoid on a predicate. The hom types are unchanged. -/
def restrict {C : Type u} (G : Groupoid.{u, w} C) (P : C → Prop) :
    Groupoid.{u, w} {c : C // P c} where
  hom c d := G.hom c.val d.val
  id c := G.id c.val
  comp := G.comp
  inv := G.inv
  id_comp := G.id_comp
  comp_id := G.comp_id
  assoc := G.assoc
  comp_inv := G.comp_inv
  inv_comp := G.inv_comp
  finite_hom c d := G.finite_hom c.val d.val

end Groupoid

variable {C : Type u} {Symbol : Type v}

namespace Presentation

variable (X : Object.{u, v, w, z} C Symbol) (A : Symbol → Prop)

/-- The unskeletonised type of accepted presentations. -/
abbrev AcceptedTemplate := {D : Presentation X // D.Accepted A}

/-- The full groupoid of accepted presentations. Acceptance is invariant
under ambient arrows by Iso.accepted_iff. -/
def acceptedGroupoid : Groupoid (AcceptedTemplate X A) :=
  (groupoid X).restrict (fun D => D.Accepted A)

variable {X A}

/-- Choose a principal solution using the certified existence theorem. -/
noncomputable def principalSolution (D : AcceptedTemplate X A) :
    Nat → Term Symbol :=
  Classical.choose (exists_principal D.property.solvable)

theorem principalSolution_principal (D : AcceptedTemplate X A) :
    D.val.Principal (principalSolution D) :=
  Classical.choose_spec (exists_principal D.property.solvable)

end Presentation

namespace Object

/-- Hiding retains the full groupoid of accepted presentations as its
template groupoid. In particular a closed residual retains its homs,
even though its boundary action is on an empty set. -/
noncomputable def hide (X : Object.{u, v, w, z} C Symbol) (A : Symbol → Prop) :
    Object (Presentation.AcceptedTemplate X A) Symbol where
  groupoid := Presentation.acceptedGroupoid X A
  port D := Presentation.Boundary D.val
  finite_port D := Presentation.finite_boundary D.val
  portMap f := Presentation.Iso.boundaryMap f
  port_id _ p := Presentation.Iso.boundaryMap_refl p
  port_comp f g p := Presentation.Iso.boundaryMap_trans f g p
  item D p := D.val.residualItem (Presentation.principalSolution D) p
  value_alpha := by
    intro D E f
    exact Presentation.Iso.residual_alpha f
      (Presentation.principalSolution_principal D)
      (Presentation.principalSolution_principal E)
  label_alpha := by
    intro D E f p
    exact Presentation.Iso.residual_label_alpha f
      (Presentation.principalSolution D) (Presentation.principalSolution E) p
  obligation := X.obligation
  obligation_alpha := X.obligation_alpha
  label_obligation D p := X.label_obligation (D.val.family.template p.val.1) p.val.2

/-- Retain all obligations, including ones with no surviving port. -/
theorem hide_obligation (X : Object.{u, v, w, z} C Symbol) (A : Symbol → Prop) :
    (X.hide A).obligation = X.obligation := rfl

/-- Principal representatives are interchangeable by joint alpha-equivalence
at the very same boundary. -/
theorem hide_value_alpha_of_principal (X : Object.{u, v, w, z} C Symbol)
    (A : Symbol → Prop) (D : Presentation.AcceptedTemplate X A)
    {μ : Nat → Term Symbol} (hμ : D.val.Principal μ) :
    PortTuple.Alpha (fun p : (X.hide A).port D => some ((X.hide A).item D p).value)
      (fun p => some (D.val.residualItem μ p).value) := by
  change PortTuple.Alpha
    (fun p : Presentation.Boundary D.val =>
      some (D.val.residualItem (Presentation.principalSolution D) p).value)
    (fun p => some (D.val.residualItem μ p).value)
  have h := Presentation.Iso.residual_alpha
    (Presentation.Iso.refl D.val) (Presentation.principalSolution_principal D) hμ
  have he : (fun p : Presentation.Boundary D.val =>
      some (D.val.residualItem μ ((Presentation.Iso.refl D.val).boundaryMap p)).value) =
      (fun p => some (D.val.residualItem μ p).value) := by
    funext p
    rw [Presentation.Iso.boundaryMap_refl]
  rw [he] at h
  exact h

end Object

end Symmetric

end TranscendentalSyntax
