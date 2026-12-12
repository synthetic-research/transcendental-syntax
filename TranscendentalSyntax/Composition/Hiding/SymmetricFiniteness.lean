import TranscendentalSyntax.Composition.Hiding.SymmetricPresentations

/-!
# Finiteness of independent symmetric arrows and boundaries

Finiteness means existence of a covering list, not a chosen list or
decidable enumeration algorithm. Repetitions in a witness list do not
alter the identity of a port or an arrow. These results are needed
when accepted presentations themselves become templates.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric

/-- Cover a dependent product over a finite ordinal by a finite list. -/
private theorem finitePi (n : Nat) (A : Fin n → Type u)
    (h : ∀ i, ∃ L : List (A i), ∀ x, x ∈ L) :
    ∃ L : List ((i : Fin n) → A i), ∀ f, f ∈ L := by
  induction n with
  | zero =>
      refine ⟨[fun i => Fin.elim0 i], fun f => List.mem_singleton.mpr ?_⟩
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨L, hL⟩ := h 0
      obtain ⟨M, hM⟩ := ih (fun i => A i.succ) (fun i => h i.succ)
      refine ⟨L.flatMap (fun x => M.map (fun g => Fin.cases x g)), fun f => ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨f 0, hL _, List.mem_map.mpr ⟨fun i => f i.succ, hM _, ?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl

/-- Transfer a finite cover along an injection, by choosing a preimage
when there is one. No decidability assumptions on the objects are needed. -/
private theorem finiteOfInjection {A : Type u} {B : Type v}
    (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    (h : ∃ L : List B, ∀ b, b ∈ L) :
    ∃ L : List A, ∀ a, a ∈ L := by
  classical
  obtain ⟨L, hL⟩ := h
  let pre : B → Option A := fun b =>
    if hb : ∃ a, f a = b then some (Classical.choose hb) else none
  refine ⟨L.filterMap pre, fun a => List.mem_filterMap.mpr ⟨f a, hL _, ?_⟩⟩
  have ha : ∃ a', f a' = f a := ⟨a, rfl⟩
  have he : Classical.choose ha = a := inj _ _ (Classical.choose_spec ha)
  simp [pre, ha, he]

namespace Family

variable {C : Type u} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)

theorem finite_ports (D : Family C) :
    ∃ L : List (Ports X D), ∀ p, p ∈ L := by
  classical
  let M := fun i : Fin D.size => Classical.choose (X.finite_port (D.template i))
  refine ⟨(List.finRange D.size).flatMap (fun i => (M i).map (fun p => Sigma.mk i p)), ?_⟩
  rintro ⟨i, p⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, List.mem_map.mpr ⟨p, Classical.choose_spec
    (X.finite_port (D.template i)) p, rfl⟩⟩

namespace Map

variable (G : Groupoid.{u, w} C) (D E : Family C)

theorem finite_hom : ∃ L : List (Map G D E), ∀ f, f ∈ L := by
  classical
  obtain ⟨V, hV⟩ := finitePi D.size (fun _ => Fin E.size)
    (fun _ => ⟨List.finRange E.size, fun i => by simp⟩)
  have hLocal (f : Fin D.size → Fin E.size) :
      ∃ L : List ((i : Fin D.size) → G.hom (D.template i) (E.template (f i))),
        ∀ h, h ∈ L :=
    finitePi D.size _ (fun i => G.finite_hom (D.template i) (E.template (f i)))
  let M := fun f => Classical.choose (hLocal f)
  refine ⟨V.flatMap (fun f => (M f).map (fun h => Map.mk f h)), ?_⟩
  rintro ⟨f, h⟩
  apply List.mem_flatMap.mpr
  exact ⟨f, hV f, List.mem_map.mpr ⟨h, Classical.choose_spec (hLocal f) h, rfl⟩⟩

end Map

namespace Iso

theorem finite_hom (G : Groupoid.{u, w} C) (D E : Family C) :
    ∃ L : List (Iso G D E), ∀ f, f ∈ L :=
  finiteOfInjection (fun f : Iso G D E => f.forward)
    (fun _ _ h => eq_of_forward h) (Map.finite_hom G D E)

end Iso

end Family

namespace Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}

theorem finite_boundary (D : Presentation X) :
    ∃ L : List (Boundary D), ∀ p, p ∈ L :=
  finiteOfInjection (fun p : Boundary D => p.val)
    (fun _ _ h => Subtype.ext h) (Family.finite_ports X D.family)

namespace Iso

theorem finite_hom (D E : Presentation X) :
    ∃ L : List (Iso D E), ∀ f, f ∈ L :=
  finiteOfInjection (fun f : Iso D E => f.familyIso)
    (fun _ _ h => eq_of_familyIso h) (Family.Iso.finite_hom X.groupoid D.family E.family)

end Iso

/-- The independently defined matching groupoid, before restricting to
accepted presentations. -/
def groupoid (X : Object.{u, v, w, z} C Symbol) :
    Groupoid (Presentation X) where
  hom := Iso
  id := Iso.refl
  comp := Iso.trans
  inv := Iso.symm
  id_comp := Iso.refl_trans
  comp_id := Iso.trans_refl
  assoc := Iso.trans_assoc
  comp_inv := Iso.trans_symm
  inv_comp := Iso.symm_trans
  finite_hom := Iso.finite_hom

end Presentation

end Symmetric

end TranscendentalSyntax
