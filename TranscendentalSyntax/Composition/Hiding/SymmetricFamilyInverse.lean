import TranscendentalSyntax.Composition.Hiding.SymmetricFamilies

/-!
# Inverting family maps

Every instance bijection with actual local template arrows gives a family
isomorphism. The dependent transports in the inverse are bookkeeping,
not new arrow data. This closes the converse left open by Family.Iso.
-/

namespace TranscendentalSyntax

universe u w

namespace Symmetric.Family

variable {C : Type u} {G : Groupoid.{u, w} C} {D E : Family C}

namespace Map

/-- Invert a local arrow and transport its source along the given
instance equality. -/
def inverseAt (f : Map G D E) (i : Fin D.size) (j : Fin E.size)
    (h : f.vertex i = j) : G.hom (E.template j) (D.template i) :=
  cast (congrArg (fun k => G.hom (E.template k) (D.template i)) h)
    (G.inv (f.atVertex i))

private theorem inverseAt_left (f : Map G D E) (i k : Fin D.size)
    (h : k = i) (e : f.vertex k = f.vertex i) :
    HEq (G.comp (f.atVertex i) (f.inverseAt k (f.vertex i) e))
      (G.id (D.template i)) := by
  subst k
  have he : e = rfl := Subsingleton.elim _ _
  cases he
  exact heq_of_eq (G.comp_inv (f.atVertex i))

private theorem inverseAt_right (f : Map G D E) (i : Fin D.size)
    (j : Fin E.size) (e : f.vertex i = j) :
    HEq (G.comp (f.inverseAt i j e) (f.atVertex i))
      (G.id (E.template j)) := by
  subst j
  exact heq_of_eq (G.inv_comp (f.atVertex i))

/-- Construct the inverse family map using an inverse instance function. -/
def inverseWith (f : Map G D E) (b : Fin E.size → Fin D.size)
    (right : ∀ j, f.vertex (b j) = j) : Map G E D where
  vertex := b
  atVertex j := f.inverseAt (b j) j (right j)

theorem comp_inverseWith (f : Map G D E) (b : Fin E.size → Fin D.size)
    (left : ∀ i, b (f.vertex i) = i) (right : ∀ j, f.vertex (b j) = j) :
    f.comp (f.inverseWith b right) = id G D := by
  apply eq_of_parts
  · exact funext left
  · intro i
    exact inverseAt_left f i (b (f.vertex i)) (left i) (right (f.vertex i))

theorem inverseWith_comp (f : Map G D E) (b : Fin E.size → Fin D.size)
    (right : ∀ j, f.vertex (b j) = j) :
    (f.inverseWith b right).comp f = id G E := by
  apply eq_of_parts
  · exact funext right
  · intro j
    exact inverseAt_right f (b j) j (right j)

end Map

namespace Iso

/-- Build an isomorphism from a forward family map and inverse instance
function, with no requirement on a separately supplied local inverse. -/
def ofVertexInverse (f : Map G D E) (b : Fin E.size → Fin D.size)
    (left : ∀ i, b (f.vertex i) = i) (right : ∀ j, f.vertex (b j) = j) :
    Iso G D E where
  forward := f
  backward := f.inverseWith b right
  forward_backward := f.comp_inverseWith b left right
  backward_forward := f.inverseWith_comp b right

/-- The abstract condition of a bijective instance function suffices. -/
noncomputable def ofBijective (f : Map G D E)
    (inj : ∀ i j, f.vertex i = f.vertex j → i = j)
    (surj : ∀ j, ∃ i, f.vertex i = j) : Iso G D E :=
  ofVertexInverse f (fun j => Classical.choose (surj j))
    (fun i => inj _ i (Classical.choose_spec (surj (f.vertex i))))
    (fun j => Classical.choose_spec (surj j))

theorem vertex_bijective (f : Iso G D E) :
    (∀ i j, f.forward.vertex i = f.forward.vertex j → i = j) ∧
      ∀ j, ∃ i, f.forward.vertex i = j := by
  constructor
  · intro i j h
    have he := congrArg f.backward.vertex h
    rwa [f.vertex_left_inv, f.vertex_left_inv] at he
  · intro j
    exact ⟨f.backward.vertex j, f.vertex_right_inv j⟩

end Iso

end Symmetric.Family

end TranscendentalSyntax
