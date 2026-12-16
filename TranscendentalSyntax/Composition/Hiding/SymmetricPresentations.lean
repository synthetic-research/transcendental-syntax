import TranscendentalSyntax.Composition.Hiding.SymmetricFamilies

/-!
# Symmetric matching presentations

An undirected matching is a symmetric, irreflexive relation with at most
one partner at each occurrence. The occurrence set is dependent on the
instance family. Matching arrows retain the actual family isomorphism,
not merely its action on ports. This combinatorial layer allows empty and
disconnected presentations; acceptance will restrict it by nonemptiness,
connectivity, selected complementary labels, solvability and completion.

No definition uses expansion or the existing ordinary interaction quotient.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric

variable {C : Type u} {Symbol : Type v}

/-- An independent matching on a finite instance family. -/
structure Presentation (X : Object.{u, v, w, z} C Symbol) where
  family : Family C
  linked : Family.Ports X family → Family.Ports X family → Prop
  symmetric : ∀ {p q}, linked p q → linked q p
  irreflexive : ∀ p, ¬ linked p p
  unique_partner : ∀ {p q r}, linked p q → linked p r → q = r

namespace Presentation

variable {X : Object.{u, v, w, z} C Symbol}

/-- Unlinked occurrences, including term ports. -/
abbrev Boundary (D : Presentation X) :=
  {p : Family.Ports X D.family // ∀ q, ¬ D.linked p q}

/-- Matching isomorphisms: independently defined local template arrows
and an instance isomorphism transporting the matching in both directions. -/
structure Iso (D E : Presentation X) where
  familyIso : Family.Iso X.groupoid D.family E.family
  linked_iff : ∀ p q, D.linked p q ↔
    E.linked (Family.Map.portMap X familyIso.forward p)
      (Family.Map.portMap X familyIso.forward q)

namespace Iso

variable {D E J K : Presentation X}

theorem eq_of_familyIso {f g : Iso D E} (h : f.familyIso = g.familyIso) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

def refl (D : Presentation X) : Iso D D where
  familyIso := Family.Iso.refl X.groupoid D.family
  linked_iff p q := by
    change D.linked p q ↔
      D.linked (Family.Map.portMap X (Family.Map.id X.groupoid D.family) p)
        (Family.Map.portMap X (Family.Map.id X.groupoid D.family) q)
    rw [Family.Map.portMap_id, Family.Map.portMap_id]

def trans (f : Iso D E) (g : Iso E J) : Iso D J where
  familyIso := f.familyIso.trans g.familyIso
  linked_iff p q := by
    change D.linked p q ↔
      J.linked (Family.Map.portMap X (f.familyIso.forward.comp g.familyIso.forward) p)
        (Family.Map.portMap X (f.familyIso.forward.comp g.familyIso.forward) q)
    rw [Family.Map.portMap_comp, Family.Map.portMap_comp]
    exact (f.linked_iff p q).trans (g.linked_iff _ _)

def symm (f : Iso D E) : Iso E D where
  familyIso := f.familyIso.symm
  linked_iff p q := by
    have h := f.linked_iff (Family.Map.portMap X f.familyIso.backward p)
      (Family.Map.portMap X f.familyIso.backward q)
    rw [f.familyIso.portMap_right_inv X, f.familyIso.portMap_right_inv X] at h
    exact h.symm

theorem refl_trans (f : Iso D E) : (refl D).trans f = f :=
  eq_of_familyIso (Family.Iso.refl_trans _)

theorem trans_refl (f : Iso D E) : f.trans (refl E) = f :=
  eq_of_familyIso (Family.Iso.trans_refl _)

theorem trans_assoc (f : Iso D E) (g : Iso E J) (h : Iso J K) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  eq_of_familyIso (Family.Iso.trans_assoc _ _ _)

theorem trans_symm (f : Iso D E) : f.trans f.symm = refl D :=
  eq_of_familyIso (Family.Iso.trans_symm _)

theorem symm_trans (f : Iso D E) : f.symm.trans f = refl E :=
  eq_of_familyIso (Family.Iso.symm_trans _)

/-- Restrict the occurrence transport to unlinked ports. -/
def boundaryMap (f : Iso D E) (p : Boundary D) : Boundary E :=
  ⟨Family.Map.portMap X f.familyIso.forward p.val, by
    intro q h
    apply p.property (Family.Map.portMap X f.familyIso.backward q)
    apply (f.linked_iff p.val _).mpr
    rw [f.familyIso.portMap_right_inv X]
    exact h⟩

theorem boundaryMap_refl (p : Boundary D) : (refl D).boundaryMap p = p := by
  apply Subtype.ext
  exact Family.Map.portMap_id X p.val

theorem boundaryMap_trans (f : Iso D E) (g : Iso E J) (p : Boundary D) :
    (f.trans g).boundaryMap p = g.boundaryMap (f.boundaryMap p) := by
  apply Subtype.ext
  exact Family.Map.portMap_comp X f.familyIso.forward g.familyIso.forward p.val

theorem boundaryMap_symm_apply (f : Iso D E) (p : Boundary D) :
    f.symm.boundaryMap (f.boundaryMap p) = p := by
  rw [← boundaryMap_trans, trans_symm, boundaryMap_refl]

theorem boundaryMap_apply_symm (f : Iso D E) (p : Boundary E) :
    f.boundaryMap (f.symm.boundaryMap p) = p := by
  rw [← boundaryMap_trans, symm_trans, boundaryMap_refl]

end Iso

end Presentation

end Symmetric

end TranscendentalSyntax
