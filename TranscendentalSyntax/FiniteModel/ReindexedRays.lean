import TranscendentalSyntax.FiniteModel.FiniteReindexing

/-!
# Bijection on discovered indices and source-ray lookup invariance

A complete, duplicate-free discovery order is a finite reindexing:
- each discovered old occurrence has a first new position;
- each new position recovers its old occurrence;
- and no two old occurrences can occupy the same new position.

These results require no new axioms, and do not presuppose that the
reindexed diagram is already a valid stellar generation.

We also define the source-template inventory in discovery order and
prove that actual source rays at transported ports are unchanged.
This transports the *syntax*, not a global unification judgment.
-/

namespace TranscendentalSyntax
namespace FiniteReindexing

/-- Recovered old indices identify the index passed into `position`. -/
theorem position_injective
    (order : List Nat) (a b new : Nat)
    (ha : position order a = some new)
    (hb : position order b = some new) : a = b := by
  have hreadA := position_sound order a new ha
  have hreadB := position_sound order b new hb
  exact Option.some.inj (hreadA.symm.trans hreadB)

/-- Each indexed element of a duplicate-free order is returned to the
    same position by `position`. This is the missing reverse round trip. -/
theorem position_at_index (order : List Nat)
    (hn : order.Nodup) (new : Nat)
    (hnew : new < order.length) :
    position order (order[new]) = some new := by
  induction order generalizing new with
  | nil =>
      cases hnew
  | cons head tail ih =>
      have hnodup := List.nodup_cons.mp hn
      cases new with
      | zero =>
          simp [position]
      | succ k =>
          have hk : k < tail.length := by
            simpa using hnew
          have hneq : (tail[k]'hk) ≠ head := by
            intro heq
            exact hnodup.1 (heq ▸ List.getElem_mem hk)
          have hrec := ih hnodup.2 k hk
          simpa [position, hneq] using hrec

/-- A total correspondence on the finite original occurrence inventory.
    This is not a bijection of *all* natural numbers, only the indices of
    the two finite inventories. -/
theorem complete_index_correspondence
    (d : OccurrenceDiagram) (order : List Nat)
    (hn : order.Nodup)
    (hbounded : ∀ i ∈ order, i < d.instances.length)
    (hcomplete : ∀ i, i < d.instances.length → i ∈ order) :
    (∀ old, old < d.instances.length →
      ∃ new, position order old = some new ∧ order[new]? = some old) ∧
    (∀ (new : Nat) (hnew : new < order.length),
      position order (order[new]'hnew) = some new) := by
  constructor
  · intro old hbound
    obtain ⟨new, hpos⟩ := position_complete order old (hcomplete old hbound)
    exact ⟨new, hpos, position_sound order old new hpos⟩
  · intro new hnew
    exact position_at_index order hn new hnew

/-- Inventory rebuilt in the order of discovery, with no links installed.
    The empty wiring is intentional: it supplies only the source ray lookup. -/
def reorderedSource (d : OccurrenceDiagram)
    (order : List Nat) : OccurrenceDiagram :=
  { instances := instancesInOrder d order, wiring := [] }

/-- Every source ray retains its literal colour, polarity and term after
    transporting the occurrence address to its new discovery index. -/
theorem ray_at_new_index {Symbol : Type}
    (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (order : List Nat)
    (old new template ray : Nat)
    (hpos : order[new]? = some old)
    (hsource : d.instances[old]? = some template) :
    occurrenceRay catalog (reorderedSource d order) ⟨new, ray⟩ =
      occurrenceRay catalog d ⟨old, ray⟩ := by
  have hreindexed := template_at_new_index d order old new template
    hpos hsource
  simp [occurrenceRay, reorderedSource, hreindexed, hsource]

/-- The explicit partial port reindexing preserves semantic source-ray
    lookup whenever its old occurrence belongs to the discovery order. -/
theorem port_ray_preserved {Symbol : Type}
    (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (order : List Nat)
    (p : Port) (template : Nat)
    (hmem : p.occurrence ∈ order)
    (hsource : d.instances[p.occurrence]? = some template) :
    ∃ new,
      movePort order p = some ⟨new, p.ray⟩ ∧
      occurrenceRay catalog (reorderedSource d order)
        ⟨new, p.ray⟩ = occurrenceRay catalog d p := by
  obtain ⟨new, hpos⟩ := position_complete order p.occurrence hmem
  refine ⟨new, ?_, ?_⟩
  · simp [movePort, hpos]
  · exact ray_at_new_index catalog d order p.occurrence new template
      p.ray (position_sound order p.occurrence new hpos) hsource

end FiniteReindexing
end TranscendentalSyntax
