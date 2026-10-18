import TranscendentalSyntax.FiniteModel.CompatibleCrossing

/-!
# Complete finite discovery histories from independent graph connectivity

Study 20's spanning-tree argument needs an ordered exploration starting at
occurrence 0. We build this WITHOUT assuming a tree or a generation certificate.

A discovery history starts at [0]; each permitted step appends one previously
absent occurrence connected by an edge to an already visited occurrence.
The edge is part of the independent graph, not an already generated link.

For every finite, index-valid, walk-connected occurrence graph, a complete
history exists. The proof traverses existing walks, skipping already visited
vertices, and applies this process to every vertex in List.range n.

The history uses only existing vertices and has no duplicate occurrences.
This is a finite *graph-theoretic* discovery result, not yet a source-template
permutation or a stellar ray-level spanning-certificate construction.
-/

namespace TranscendentalSyntax
namespace DiscoveryOrder

/-- A finite history of discovering new occurrence indices in an independently
    given graph. `append` has a genuine freshness premise. -/
inductive Growth (d : OccurrenceDiagram) :
    List Nat → List Nat → Prop where
  | refl (xs : List Nat) : Growth d xs xs
  | append {xs ys : List Nat} (earlier : Growth d xs ys)
      (parent child : Nat) (hparent : parent ∈ ys)
      (hfresh : child ∉ ys)
      (hlink : OccurrenceGraph.Adjacent d parent child)
      (hchild : child < d.instances.length) :
      Growth d xs (ys ++ [child])

theorem mem_of_growth (d : OccurrenceDiagram)
    {xs ys : List Nat} (h : Growth d xs ys)
    {v : Nat} (hv : v ∈ xs) : v ∈ ys := by
  induction h with
  | refl => exact hv
  | append earlier parent child hparent hfresh hlink hchild ih =>
      exact List.mem_append.mpr (Or.inl ih)

/-- Growth histories can be concatenated without revisiting a vertex. -/
theorem growth_trans (d : OccurrenceDiagram)
    {xs ys zs : List Nat}
    (hxy : Growth d xs ys) (hyz : Growth d ys zs) :
    Growth d xs zs := by
  induction hyz with
  | refl => exact hxy
  | append earlier parent child hparent hfresh hlink hchild ih =>
      exact Growth.append ih parent child hparent hfresh hlink hchild

/-- Starting from any list containing the starting vertex, a finite graph
    walk can be followed until its endpoint is discovered. Vertices already
    present in the list are skipped; new ones are appended just once. -/
theorem cover_walk (d : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices d)
    {i j : Nat} (walk : OccurrenceGraph.Walk d i j) :
    ∀ xs : List Nat, i ∈ xs →
      ∃ ys : List Nat, Growth d xs ys ∧ j ∈ ys := by
  induction walk with
  | refl i =>
      intro xs hi
      exact ⟨xs, Growth.refl xs, hi⟩
  | cons i j k edge tail ih =>
      intro xs hi
      by_cases hj : j ∈ xs
      · exact ih xs hj
      · have hjbound : j < d.instances.length :=
          (SpanningExtraction.adjacent_indices_valid d hvalid edge).2
        have step : Growth d xs (xs ++ [j]) :=
          Growth.append (Growth.refl xs) i j hi hj edge hjbound
        obtain ⟨zs, htail, hz⟩ := ih (xs ++ [j])
          (List.mem_append.mpr (Or.inr (by simp)))
        exact ⟨zs, growth_trans d step htail, hz⟩

/-- Traverse a finite list of target occurrences, extending the same
    discovery history until all targets have appeared. -/
theorem cover_targets (d : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hconnected : OccurrenceGraph.Connected d)
    (targets : List Nat) :
    ∀ xs : List Nat,
      (∀ v ∈ targets, v < d.instances.length) →
      0 ∈ xs →
      ∃ ys : List Nat,
        Growth d xs ys ∧ ∀ v ∈ targets, v ∈ ys := by
  induction targets with
  | nil =>
      intro xs _ _
      exact ⟨xs, Growth.refl xs, by intro v hv; cases hv⟩
  | cons target others ih =>
      intro xs hbounds hroot
      have htarget : target < d.instances.length :=
        hbounds target (by simp)
      have hother : ∀ v ∈ others, v < d.instances.length := by
        intro v hv
        exact hbounds v (by simp [hv])
      obtain ⟨ys, hxy, htargetMem⟩ :=
        cover_walk d hvalid (hconnected.2 target htarget) xs hroot
      obtain ⟨zs, hyz, hrest⟩ :=
        ih ys hother (mem_of_growth d hxy hroot)
      refine ⟨zs, growth_trans d hxy hyz, ?_⟩
      intro v hv
      have hcases : v = target ∨ v ∈ others := by
        simpa using hv
      rcases hcases with rfl | hmem
      · exact mem_of_growth d hyz htargetMem
      · exact hrest v hmem

/-- Every finite connected, occurrence-index-valid graph admits a
    discovery history from the root that eventually visits every existing
    occurrence. There is no spanning-tree certificate in the hypotheses. -/
theorem exists_complete_order
    (d : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hconnected : OccurrenceGraph.Connected d) :
    ∃ order : List Nat,
      Growth d [0] order ∧
      (∀ v, v < d.instances.length → v ∈ order) := by
  have hbounds : ∀ v ∈ List.range d.instances.length,
      v < d.instances.length := by
    intro v hv
    exact List.mem_range.mp hv
  obtain ⟨order, hhistory, hcomplete⟩ :=
    cover_targets d hvalid hconnected
      (List.range d.instances.length) [0] hbounds (by simp)
  exact ⟨order, hhistory,
    fun v hv => hcomplete v (List.mem_range.mpr hv)⟩

end DiscoveryOrder
end TranscendentalSyntax
