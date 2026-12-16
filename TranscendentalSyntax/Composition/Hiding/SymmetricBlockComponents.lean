import TranscendentalSyntax.Composition.Hiding.SymmetricBlockMaps
import TranscendentalSyntax.Composition.Hiding.SymmetricAcceptance

/-!
# Recovering blocks from inner connectivity

The inner graph on tagged leaves has exactly the original blocks as
connected components, assuming every block is connected and nonempty.
A map preserving inner adjacency therefore determines an outer block
assignment. The theorem uses the actual decoded vertex map, so it
can be combined with block-isomorphism restriction.

Identifying this inner adjacency with A-selected edges of a flattened
staged matching is a separate semantic step.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation.Blocks

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol} {n m : Nat}

abbrev Leaf (B : Fin n → Presentation X) :=
  Family.Leaves (fun i => (B i).family)

/-- Adjacency entirely inside a block. Outer edges are not used. -/
def InnerAdjacent (B : Fin n → Presentation X) (p q : Leaf B) : Prop :=
  ∃ (i : Fin n) (a b : Fin (B i).family.size), p = ⟨i, a⟩ ∧ q = ⟨i, b⟩ ∧
    (B i).Adjacent a b

theorem innerAdjacent_same_block {B : Fin n → Presentation X}
    {p q : Leaf B} (h : InnerAdjacent B p q) : p.1 = q.1 := by
  obtain ⟨i, a, b, rfl, rfl, _⟩ := h
  rfl

inductive InnerReaches (B : Fin n → Presentation X) : Leaf B → Leaf B → Prop
  | refl (p) : InnerReaches B p p
  | tail {p q r} : InnerReaches B p q → InnerAdjacent B q r → InnerReaches B p r

theorem innerReaches_same_block {B : Fin n → Presentation X}
    {p q : Leaf B} (h : InnerReaches B p q) : p.1 = q.1 := by
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (innerAdjacent_same_block ha)

theorem local_reaches {B : Fin n → Presentation X}
    (i : Fin n) {a b : Fin (B i).family.size} (h : (B i).Reaches a b) :
    InnerReaches B ⟨i, a⟩ ⟨i, b⟩ := by
  induction h with
  | refl => exact .refl _
  | tail _ ha ih => exact .tail ih ⟨i, _, _, rfl, rfl, ha⟩

/-- Within connected blocks, inner reachability is exactly equality
of the block index. Empty blocks have no leaves and are not observed. -/
theorem innerReaches_iff {B : Fin n → Presentation X}
    (hc : ∀ i, (B i).Connected) (p q : Leaf B) :
    InnerReaches B p q ↔ p.1 = q.1 := by
  constructor
  · exact innerReaches_same_block
  · rintro h
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    change i = j at h
    subst j
    exact local_reaches i (hc i a b)

variable {B : Fin n → Presentation X} {D : Fin m → Presentation X}

/-- Transport inner paths by any map preserving inner edges. -/
theorem innerReaches_map (f : Leaf B → Leaf D)
    (hf : ∀ p q, InnerAdjacent B p q → InnerAdjacent D (f p) (f q))
    {p q : Leaf B} (h : InnerReaches B p q) :
    InnerReaches D (f p) (f q) := by
  induction h with
  | refl => exact .refl _
  | tail _ ha ih => exact .tail ih (hf _ _ ha)

/-- The block function can be read from any leaf in a nonempty block. -/
def inducedBlock (f : Leaf B → Leaf D)
    (hn : ∀ i, 0 < (B i).family.size) (i : Fin n) : Fin m :=
  (f ⟨i, ⟨0, hn i⟩⟩).1

theorem inducedBlock_spec (f : Leaf B → Leaf D)
    (hn : ∀ i, 0 < (B i).family.size) (hc : ∀ i, (B i).Connected)
    (hf : ∀ p q, InnerAdjacent B p q → InnerAdjacent D (f p) (f q))
    (p : Leaf B) : (f p).1 = inducedBlock f hn p.1 := by
  have h : InnerReaches B p ⟨p.1, ⟨0, hn p.1⟩⟩ :=
    (innerReaches_iff hc _ _).mpr rfl
  exact innerReaches_same_block (innerReaches_map f hf h)

/-- A block assignment is forced by the decoded flat map, with no
choice of block partition on the target beyond its given inner graph. -/
theorem preservesBlocks_of_innerAdjacent
    (f : Family.Map X.groupoid (Family.flatten (fun i => (B i).family))
      (Family.flatten (fun i => (D i).family)))
    (hn : ∀ i, 0 < (B i).family.size) (hc : ∀ i, (B i).Connected)
    (hf : ∀ p q, InnerAdjacent B p q →
      InnerAdjacent D (Family.BlockMap.decodedVertex f p)
        (Family.BlockMap.decodedVertex f q)) :
    Family.BlockMap.PreservesBlocks f
      (inducedBlock (B := B) (D := D) (Family.BlockMap.decodedVertex f) hn) :=
  inducedBlock_spec _ hn hc hf

end Symmetric.Presentation.Blocks

end TranscendentalSyntax
