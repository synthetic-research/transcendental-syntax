import TranscendentalSyntax.Composition.Hiding.SymmetricTemplates

/-!
# Tagged sums of symmetric objects

The sum is disjoint on template objects and arrows, with unchanged
ports, decorations and the union of obligations. There are no cross-tag
arrows, even if two templates have identical decorations.

Both operands may have different object, hom and port universes.
ULift on the same-side hom and port types puts them in the common
universe. This is a representational lift, not an effective quotient.
-/

namespace TranscendentalSyntax

universe u u' v w w' z z'

namespace Symmetric

namespace Groupoid

variable {C : Type u} {D : Type u'}
variable (G : Groupoid.{u, w} C) (K : Groupoid.{u', w'} D)

/-- Sum homs have exactly the original same-side arrows, and no mixed
arrows. -/
def sumHom : C ⊕ D → C ⊕ D → Type (max w w')
  | .inl c, .inl d => ULift.{w'} (G.hom c d)
  | .inr c, .inr d => ULift.{w} (K.hom c d)
  | _, _ => PEmpty

def sumId (c : C ⊕ D) : sumHom G K c c :=
  match c with
  | .inl c => ⟨G.id c⟩
  | .inr c => ⟨K.id c⟩

def sumComp {a b c : C ⊕ D} :
    sumHom G K a b → sumHom G K b c → sumHom G K a c := by
  cases a <;> cases b <;> cases c <;> intro f g
  all_goals first
    | exact ⟨G.comp f.down g.down⟩
    | exact ⟨K.comp f.down g.down⟩
    | exact PEmpty.elim f
    | exact PEmpty.elim g

def sumInv {a b : C ⊕ D} : sumHom G K a b → sumHom G K b a := by
  cases a <;> cases b <;> intro f
  all_goals first
    | exact ⟨G.inv f.down⟩
    | exact ⟨K.inv f.down⟩
    | exact PEmpty.elim f

/-- Disjoint union of the two groupoids. -/
def sum : Groupoid (C ⊕ D) where
  hom := sumHom G K
  id := sumId G K
  comp := sumComp G K
  inv := sumInv G K
  id_comp := by
    intro a b f
    cases a <;> cases b
    all_goals first
      | exact congrArg ULift.up (G.id_comp f.down)
      | exact congrArg ULift.up (K.id_comp f.down)
      | exact PEmpty.elim f
  comp_id := by
    intro a b f
    cases a <;> cases b
    all_goals first
      | exact congrArg ULift.up (G.comp_id f.down)
      | exact congrArg ULift.up (K.comp_id f.down)
      | exact PEmpty.elim f
  assoc := by
    intro a b c d f g h
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | exact congrArg ULift.up (G.assoc f.down g.down h.down)
      | exact congrArg ULift.up (K.assoc f.down g.down h.down)
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
  comp_inv := by
    intro a b f
    cases a <;> cases b
    all_goals first
      | exact congrArg ULift.up (G.comp_inv f.down)
      | exact congrArg ULift.up (K.comp_inv f.down)
      | exact PEmpty.elim f
  inv_comp := by
    intro a b f
    cases a <;> cases b
    all_goals first
      | exact congrArg ULift.up (G.inv_comp f.down)
      | exact congrArg ULift.up (K.inv_comp f.down)
      | exact PEmpty.elim f
  finite_hom := by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        obtain ⟨L, hL⟩ := G.finite_hom a b
        exact ⟨L.map ULift.up, fun f => List.mem_map.mpr ⟨f.down, hL _, rfl⟩⟩
      | inr b => exact ⟨[], fun f => PEmpty.elim f⟩
    | inr a =>
      cases b with
      | inl b => exact ⟨[], fun f => PEmpty.elim f⟩
      | inr b =>
        obtain ⟨L, hL⟩ := K.finite_hom a b
        exact ⟨L.map ULift.up, fun f => List.mem_map.mpr ⟨f.down, hL _, rfl⟩⟩

end Groupoid

namespace Object

variable {C : Type u} {D : Type u'} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)
variable (Y : Object.{u', v, w', z'} D Symbol)

def sumPort : C ⊕ D → Type (max z z')
  | .inl c => ULift.{z'} (X.port c)
  | .inr d => ULift.{z} (Y.port d)

def sumPortMap {a b : C ⊕ D}
    (f : (X.groupoid.sum Y.groupoid).hom a b) :
    sumPort X Y a → sumPort X Y b := by
  cases a <;> cases b <;> intro p
  all_goals first
    | exact ⟨X.portMap f.down p.down⟩
    | exact ⟨Y.portMap f.down p.down⟩
    | exact PEmpty.elim f

def sumItem (a : C ⊕ D) : sumPort X Y a → LabelledItem Symbol :=
  match a with
  | .inl c => fun p => X.item c p.down
  | .inr d => fun p => Y.item d p.down

/-- Tagged sum of decorated symmetric objects. -/
def sum : Object (C ⊕ D) Symbol where
  groupoid := X.groupoid.sum Y.groupoid
  port := sumPort X Y
  finite_port := by
    intro c
    cases c with
    | inl c =>
      obtain ⟨L, hL⟩ := X.finite_port c
      exact ⟨L.map ULift.up, fun p => List.mem_map.mpr ⟨p.down, hL _, rfl⟩⟩
    | inr c =>
      obtain ⟨L, hL⟩ := Y.finite_port c
      exact ⟨L.map ULift.up, fun p => List.mem_map.mpr ⟨p.down, hL _, rfl⟩⟩
  portMap := sumPortMap X Y
  port_id := by
    intro c p
    cases c
    · exact congrArg ULift.up (X.port_id _ p.down)
    · exact congrArg ULift.up (Y.port_id _ p.down)
  port_comp := by
    intro a b c f g p
    cases a <;> cases b <;> cases c
    all_goals first
      | exact congrArg ULift.up (X.port_comp f.down g.down p.down)
      | exact congrArg ULift.up (Y.port_comp f.down g.down p.down)
      | exact PEmpty.elim f
      | exact PEmpty.elim g
  item := sumItem X Y
  value_alpha := by
    intro a b f
    cases a <;> cases b
    all_goals first
      | exact (X.value_alpha f.down).reindex ULift.down
      | exact (Y.value_alpha f.down).reindex ULift.down
      | exact PEmpty.elim f
  label_alpha := by
    intro a b f p
    cases a <;> cases b
    all_goals first
      | exact X.label_alpha f.down p.down
      | exact Y.label_alpha f.down p.down
      | exact PEmpty.elim f
  obligation a := X.obligation a ∨ Y.obligation a
  obligation_alpha := by
    intro a b h ho
    exact ho.elim (fun hx => Or.inl (X.obligation_alpha h hx))
      (fun hy => Or.inr (Y.obligation_alpha h hy))
  label_obligation := by
    intro c p
    cases c
    · exact Or.inl (X.label_obligation _ p.down)
    · exact Or.inr (Y.label_obligation _ p.down)

theorem sum_obligation (a : Item Symbol) :
    (X.sum Y).obligation a ↔ X.obligation a ∨ Y.obligation a := Iff.rfl

theorem sum_locallyFree (hx : X.LocallyFree) (hy : Y.LocallyFree) :
    (X.sum Y).LocallyFree := by
  intro c f p h
  cases c
  · exact congrArg ULift.up (hx _ f.down p.down (congrArg ULift.down h))
  · exact congrArg ULift.up (hy _ f.down p.down (congrArg ULift.down h))

end Object

end Symmetric

end TranscendentalSyntax
