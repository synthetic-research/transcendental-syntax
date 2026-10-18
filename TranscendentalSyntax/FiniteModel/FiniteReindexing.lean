import TranscendentalSyntax.FiniteModel.RayTrace

/-!
# Explicit finite discovery-order reindexing (Study 20)

A complete finite ray trace records OLD occurrence indices. The actual
stellar extension grammar allocates NEW indices consecutively.

This module defines a computable partial inverse to the discovery list.
It proves that an old index found in that list has a new position whose
lookup returns the old index. The positional template inventory is then
reconstructed from the original one, and port readdressing preserves
source-template indices and ray numbers.

We do not assume that every original graph can already be generated.
The results here are about the index transfer, not yet the inductive
CertifiedTree proof or complete chord reconstruction.
-/

namespace TranscendentalSyntax
namespace FiniteReindexing

/-- Locate the first occurrence of an original index in a discovery list.
    Unlike a default-valued index, absence is represented explicitly. -/
def position : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, old =>
      if old = x then some 0 else (position xs old).map Nat.succ

/-- If an old occurrence is at a computed new index, reading the discovery
    list at that new index recovers the old occurrence. -/
theorem position_sound (order : List Nat) (old new : Nat)
    (h : position order old = some new) :
    order[new]? = some old := by
  induction order generalizing new with
  | nil =>
      simp [position] at h
  | cons x xs ih =>
      by_cases heq : old = x
      · subst old
        simp [position] at h
        subst new
        rfl
      · cases htail : position xs old with
        | none =>
            simp [position, heq, htail] at h
        | some k =>
            have hnew : new = k + 1 := by
              simpa [position, heq, htail] using h.symm
            subst new
            simpa using ih k htail

/-- Every member of the finite discovery list has some computed
    new index. This theorem does not assume the list is injective. -/
theorem position_complete (order : List Nat) (old : Nat)
    (h : old ∈ order) :
    ∃ new, position order old = some new := by
  induction order with
  | nil =>
      cases h
  | cons x xs ih =>
      by_cases heq : old = x
      · exact ⟨0, by simp [position, heq]⟩
      · have htail : old ∈ xs := by
          simpa [heq] using h
        obtain ⟨new, hnew⟩ := ih htail
        exact ⟨new + 1, by simp [position, heq, hnew]⟩

/-- Finite reordering of a source-template inventory.
    `getD 0` is only a fallback for malformed discovery indices;
    proofs of genuine discovery use the original-index bound. -/
def instancesInOrder (d : OccurrenceDiagram)
    (order : List Nat) : List Nat :=
  order.map (fun old => (d.instances[old]?).getD 0)

/-- Element-wise map and partial indexed lookup commute. -/
theorem indexed_map (order : List Nat) (f : Nat → Nat) (new : Nat) :
    (order.map f)[new]? = (order[new]?).map f := by
  induction order generalizing new with
  | nil =>
      cases new <;> rfl
  | cons x xs ih =>
      cases new with
      | zero => rfl
      | succ k => exact ih k

/-- Reordering the inventory does not change the template of an
    occurrence when the old and new indices correspond. -/
theorem template_at_new_index
    (d : OccurrenceDiagram) (order : List Nat)
    (old new template : Nat)
    (hpos : order[new]? = some old)
    (hsource : d.instances[old]? = some template) :
    (instancesInOrder d order)[new]? = some template := by
  rw [instancesInOrder, indexed_map, hpos]
  simp [hsource]

/-- Explicit port relabeling follows the discovery position, retaining
    the source ray's own index unchanged. -/
def movePort (order : List Nat) (p : Port) : Option Port :=
  (position order p.occurrence).map
    (fun new => ⟨new, p.ray⟩)

/-- Every original port whose occurrence is discovered gets a renamed port
    with the same ray position and recovered source template. -/
theorem port_reindexing
    (d : OccurrenceDiagram) (order : List Nat)
    (p : Port) (template : Nat)
    (hmem : p.occurrence ∈ order)
    (hsource : d.instances[p.occurrence]? = some template) :
    ∃ new,
      movePort order p = some ⟨new, p.ray⟩ ∧
      (instancesInOrder d order)[new]? = some template := by
  obtain ⟨new, hpos⟩ :=
    position_complete order p.occurrence hmem
  have hread := position_sound order p.occurrence new hpos
  refine ⟨new, ?_, ?_⟩
  · simp [movePort, hpos]
  · exact template_at_new_index d order p.occurrence new template
      hread hsource

/-- A complete discovery order is sufficient to reindex *every* in-bounds
    source occurrence; no other graph assumptions are required here. -/
theorem complete_port_reindexing
    (d : OccurrenceDiagram) (order : List Nat)
    (hcomplete : ∀ i, i < d.instances.length → i ∈ order)
    (p : Port) (template : Nat)
    (hsource : d.instances[p.occurrence]? = some template)
    (hbound : p.occurrence < d.instances.length) :
    ∃ new,
      movePort order p = some ⟨new, p.ray⟩ ∧
      (instancesInOrder d order)[new]? = some template := by
  exact port_reindexing d order p template
    (hcomplete p.occurrence hbound) hsource

end FiniteReindexing
end TranscendentalSyntax
