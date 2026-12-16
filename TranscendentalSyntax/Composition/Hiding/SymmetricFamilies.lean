import TranscendentalSyntax.Composition.Hiding.SymmetricTemplates

/-!
# Independent arrows of finite instance families

A map consists of an instance function and one actual local template arrow
per source instance. Composition is the dependent reindexing formula,
independently of any matching, unification, or flattening construction.
We first construct the category of such maps, then its isomorphisms.
The inverse map in an isomorphism is determined by its forward map;
it is not extra identity information. The converse construction of an
inverse from a bijective instance function and local arrows is a separate
next lemma.

The induced occurrence map acts on dependent pairs, preserving the actual
local arrows in the map record even if their port actions coincide.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric

/-- A finite family of uses of templates. Distinct uses remain distinct,
even when they carry the same template. Empty families are allowed at
this combinatorial layer; accepted interactions must be nonempty. -/
structure Family (C : Type u) where
  size : Nat
  template : Fin size → C

namespace Family

variable {C : Type u}

/-- A map of instance families over the template groupoid. -/
structure Map (G : Groupoid.{u, w} C) (D E : Family C) where
  vertex : Fin D.size → Fin E.size
  atVertex : (i : Fin D.size) → G.hom (D.template i) (E.template (vertex i))

namespace Map

variable {G : Groupoid.{u, w} C} {D E J K : Family C}

/-- Forward maps and their actual local arrows determine map equality. -/
theorem eq_of_parts {f g : Map G D E} (h : f.vertex = g.vertex)
    (hl : ∀ i, HEq (f.atVertex i) (g.atVertex i)) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases h
      have he : hf = hg := funext fun i => eq_of_heq (hl i)
      cases he
      rfl

def id (G : Groupoid.{u, w} C) (D : Family C) : Map G D D where
  vertex i := i
  atVertex i := G.id (D.template i)

/-- First f, then g. -/
def comp (f : Map G D E) (g : Map G E J) : Map G D J where
  vertex i := g.vertex (f.vertex i)
  atVertex i := G.comp (f.atVertex i) (g.atVertex (f.vertex i))

theorem id_comp (f : Map G D E) : (id G D).comp f = f := by
  apply eq_of_parts
  · rfl
  · intro i
    exact heq_of_eq (G.id_comp (f.atVertex i))

theorem comp_id (f : Map G D E) : f.comp (id G E) = f := by
  apply eq_of_parts
  · rfl
  · intro i
    exact heq_of_eq (G.comp_id (f.atVertex i))

theorem comp_assoc (f : Map G D E) (g : Map G E J) (h : Map G J K) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply eq_of_parts
  · rfl
  · intro i
    exact heq_of_eq (G.assoc (f.atVertex i) (g.atVertex (f.vertex i))
      (h.atVertex (g.vertex (f.vertex i))))

end Map

/-- An invertible family map. Inverse witnesses are uniquely determined
by the forward map, as proved below. -/
structure Iso (G : Groupoid.{u, w} C) (D E : Family C) where
  forward : Map G D E
  backward : Map G E D
  forward_backward : forward.comp backward = Map.id G D
  backward_forward : backward.comp forward = Map.id G E

namespace Iso

variable {G : Groupoid.{u, w} C} {D E J K : Family C}

theorem eq_of_forward {f g : Iso G D E} (h : f.forward = g.forward) : f = g := by
  have hb : f.backward = g.backward := by
    calc
      f.backward = f.backward.comp (Map.id G D) := (Map.comp_id _).symm
      _ = f.backward.comp (g.forward.comp g.backward) := by rw [g.forward_backward]
      _ = (f.backward.comp g.forward).comp g.backward := (Map.comp_assoc _ _ _).symm
      _ = (Map.id G E).comp g.backward := by rw [← h, f.backward_forward]
      _ = g.backward := Map.id_comp _
  cases f
  cases g
  cases h
  cases hb
  rfl

def refl (G : Groupoid.{u, w} C) (D : Family C) : Iso G D D where
  forward := Map.id G D
  backward := Map.id G D
  forward_backward := Map.id_comp _
  backward_forward := Map.id_comp _

def symm (f : Iso G D E) : Iso G E D where
  forward := f.backward
  backward := f.forward
  forward_backward := f.backward_forward
  backward_forward := f.forward_backward

def trans (f : Iso G D E) (g : Iso G E J) : Iso G D J where
  forward := f.forward.comp g.forward
  backward := g.backward.comp f.backward
  forward_backward := by
    rw [Map.comp_assoc, ← Map.comp_assoc g.forward, g.forward_backward,
      Map.id_comp, f.forward_backward]
  backward_forward := by
    rw [Map.comp_assoc, ← Map.comp_assoc f.backward, f.backward_forward,
      Map.id_comp, g.backward_forward]

theorem refl_trans (f : Iso G D E) : (refl G D).trans f = f :=
  eq_of_forward (Map.id_comp _)

theorem trans_refl (f : Iso G D E) : f.trans (refl G E) = f :=
  eq_of_forward (Map.comp_id _)

theorem trans_assoc (f : Iso G D E) (g : Iso G E J) (h : Iso G J K) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  eq_of_forward (Map.comp_assoc _ _ _)

theorem trans_symm (f : Iso G D E) : f.trans f.symm = refl G D :=
  eq_of_forward f.forward_backward

theorem symm_trans (f : Iso G D E) : f.symm.trans f = refl G E :=
  eq_of_forward f.backward_forward

theorem vertex_left_inv (f : Iso G D E) (i : Fin D.size) :
    f.backward.vertex (f.forward.vertex i) = i :=
  congrArg (fun m : Map G D D => m.vertex i) f.forward_backward

theorem vertex_right_inv (f : Iso G D E) (j : Fin E.size) :
    f.forward.vertex (f.backward.vertex j) = j :=
  congrArg (fun m : Map G E E => m.vertex j) f.backward_forward

end Iso

variable {Symbol : Type v} (X : Object.{u, v, w, z} C Symbol)

/-- The actual occurrences of a family, with the port type depending on
the template at the instance. -/
abbrev Ports (D : Family C) := (i : Fin D.size) × X.port (D.template i)

namespace Map

variable {D E J : Family C}

/-- Transport occurrences by the instance map and its actual local arrows. -/
def portMap (f : Map X.groupoid D E) (p : Ports X D) : Ports X E :=
  ⟨f.vertex p.1, X.portMap (f.atVertex p.1) p.2⟩

theorem portMap_id (p : Ports X D) : portMap X (id X.groupoid D) p = p := by
  cases p with
  | mk i p =>
    exact congrArg (fun q => Sigma.mk i q) (X.port_id (D.template i) p)

theorem portMap_comp (f : Map X.groupoid D E) (g : Map X.groupoid E J)
    (p : Ports X D) :
    portMap X (f.comp g) p = portMap X g (portMap X f p) :=
  congrArg (fun q => Sigma.mk (g.vertex (f.vertex p.1)) q)
    (X.port_comp (f.atVertex p.1) (g.atVertex (f.vertex p.1)) p.2)

end Map

namespace Iso

variable {D E : Family C}

theorem portMap_left_inv (f : Iso X.groupoid D E) (p : Ports X D) :
    Map.portMap X f.backward (Map.portMap X f.forward p) = p := by
  rw [← Map.portMap_comp, f.forward_backward, Map.portMap_id]

theorem portMap_right_inv (f : Iso X.groupoid D E) (q : Ports X E) :
    Map.portMap X f.forward (Map.portMap X f.backward q) = q := by
  rw [← Map.portMap_comp, f.backward_forward, Map.portMap_id]

end Iso

end Family

end Symmetric

end TranscendentalSyntax
