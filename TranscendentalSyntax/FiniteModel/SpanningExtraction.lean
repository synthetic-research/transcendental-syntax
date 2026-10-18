import TranscendentalSyntax.FiniteModel.OccurrenceLinearity

/-!
# Connected-graph cut lemma for spanning-tree extraction (Study 20)

This is the *existence* step needed by the constructive spanning-tree
argument. A set of explored occurrence indices containing the root
cannot be both proper (omit an existing vertex) and closed under every
adjacent edge of a connected graph.

We derive a crossing edge from independent walk-based connectedness.
With index-validity, both endpoints of the crossing link are known
to belong to the current finite occurrence inventory.

These claims do NOT presuppose a spanning-tree certificate or operational
reachability. A finite iteration/ordering construction is still required.
-/

namespace TranscendentalSyntax
namespace SpanningExtraction

/-- A predicate of vertices is closed under graph adjacency. -/
def EdgeClosed (d : OccurrenceDiagram) (visited : Nat → Prop) : Prop :=
  ∀ i j, visited i → OccurrenceGraph.Adjacent d i j → visited j

/-- Any undirected path starting in an edge-closed set stays inside it. -/
theorem closed_along_walk
    (d : OccurrenceDiagram) (visited : Nat → Prop)
    (hclosed : EdgeClosed d visited)
    {i j : Nat} (walk : OccurrenceGraph.Walk d i j) :
    visited i → visited j := by
  induction walk with
  | refl i =>
      intro hi
      exact hi
  | cons i j k edge tail ih =>
      intro hi
      exact ih (hclosed i j hi edge)

/-- If an explored set includes the root and misses a vertex in a
    connected graph, there must exist an edge crossing its boundary.
    No finiteness or certificate assumption is used here. -/
theorem crossing_edge_of_connected
    (d : OccurrenceDiagram) (visited : Nat → Prop)
    (hconnected : OccurrenceGraph.Connected d)
    (hroot : visited 0)
    (j : Nat) (hj : j < d.instances.length) (hmiss : ¬ visited j) :
    ∃ i k, visited i ∧ ¬ visited k ∧
      OccurrenceGraph.Adjacent d i k := by
  classical
  by_cases hcross : ∃ i k, visited i ∧ ¬ visited k ∧
    OccurrenceGraph.Adjacent d i k
  · exact hcross
  · have hclosed : EdgeClosed d visited := by
      intro a b ha hadj
      by_cases hb : visited b
      · exact hb
      · exact False.elim (hcross ⟨a, b, ha, hb, hadj⟩)
    have hwalk : OccurrenceGraph.Walk d 0 j :=
      hconnected.2 j hj
    exact False.elim (hmiss
      (closed_along_walk d visited hclosed hwalk hroot))

/-- An edge of a valid occurrence graph cannot connect to a phantom
    occurrence beyond the end of the source-template inventory. -/
theorem adjacent_indices_valid
    (d : OccurrenceDiagram)
    (hv : OccurrenceBounds.ValidIndices d)
    {i j : Nat}
    (h : OccurrenceGraph.Adjacent d i j) :
    i < d.instances.length ∧ j < d.instances.length := by
  obtain ⟨edge, he, hor⟩ := h
  obtain ⟨hl, hr⟩ := hv edge he
  rcases hor with hab | hba
  · rcases hab with ⟨hi, hj⟩
    constructor
    · simpa [hi] using hl
    · simpa [hj] using hr
  · rcases hba with ⟨hi, hj⟩
    constructor
    · simpa [hj] using hr
    · simpa [hi] using hl

/-- A connected, well-indexed graph admits a *valid* next discovery
    edge whenever an existing occurrence remains unexplored. -/
theorem valid_crossing_edge
    (d : OccurrenceDiagram) (visited : Nat → Prop)
    (hc : OccurrenceGraph.Connected d)
    (hv : OccurrenceBounds.ValidIndices d)
    (hroot : visited 0)
    (j : Nat) (hj : j < d.instances.length) (hmiss : ¬ visited j) :
    ∃ i k,
      visited i ∧ ¬ visited k ∧
      i < d.instances.length ∧ k < d.instances.length ∧
      OccurrenceGraph.Adjacent d i k := by
  obtain ⟨i, k, hi, hk, hadj⟩ :=
    crossing_edge_of_connected d visited hc hroot j hj hmiss
  obtain ⟨hbi, hbk⟩ := adjacent_indices_valid d hv hadj
  exact ⟨i, k, hi, hk, hbi, hbk, hadj⟩

/-- The crossing edge joins distinct vertices; hence it can serve as
    a candidate external tree branch rather than a self-loop. -/
theorem crossing_vertices_distinct
    (visited : Nat → Prop) {i k : Nat}
    (hi : visited i) (hk : ¬ visited k) : i ≠ k := by
  intro heq
  exact hk (heq ▸ hi)

end SpanningExtraction
end TranscendentalSyntax
