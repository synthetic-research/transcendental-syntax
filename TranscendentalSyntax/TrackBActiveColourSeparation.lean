import TranscendentalSyntax.TrackBActiveSelectedValue
import TranscendentalSyntax.TemplateOneLinkSaturation

/-!
# No connected 2022 diagram can cross the two selected colour components

The first-order source duality equation preserves the *base colour*
of two selected ground rays, even though it flips their polarity.
This is proved for all raw alpha representatives via the selected
ray value theorem, then lifted through connected walks.

It does not yet show the stronger oriented template-ray PAIR census.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private def activeRootBase : Term activeSignature → Option Nat
  | .var _ => none
  | .app (.plain _) _ => none
  | .app (.colour _ f _) _ => some f

private theorem active_selected_root_base
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    {i : Nat} (r : IndexedRay δ.raw i)
    (hsel : HasSelectedColour activeColours r.value) :
    activeRootBase r.value =
      some (if i = 0 ∨ i = 1 then 0 else 1) := by
  rw [active_selected_value δ r hsel]
  by_cases h0 : i = 0
  · simp_all [activePositiveZero, activeRootBase]
  · by_cases h1 : i = 1
    · simp_all [activeNegativeZero, activeRootBase]
    · by_cases h2 : i = 2
      · simp_all [activePositiveOne, activeRootBase]
      · simp_all [activeNegativeOne, activeRootBase]

private theorem active_selected_base_subst_rename
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    {i : Nat} (r : IndexedRay δ.raw i)
    (hsel : HasSelectedColour activeColours r.value)
    (θ : Nat → Term activeSignature) (ρ : Nat → Nat) :
    activeRootBase (Term.subst θ (Term.rename ρ r.value)) =
      activeRootBase r.value := by
  rw [active_selected_value δ r hsel]
  by_cases h0 : i = 0
  · simp only [if_pos h0]
    rfl
  · by_cases h1 : i = 1
    · simp only [if_neg h0, if_pos h1]
      rfl
    · by_cases h2 : i = 2
      · simp only [if_neg h0, if_neg h1, if_pos h2]
        rfl
      · simp only [if_neg h0, if_neg h1, if_neg h2]
        rfl

private theorem active_selected_base_subst_opposite
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    {i : Nat} (r : IndexedRay δ.raw i)
    (hsel : HasSelectedColour activeColours r.value)
    (θ : Nat → Term activeSignature) (ρ : Nat → Nat) :
    activeRootBase
      (Term.subst θ (Term.opposite (Term.rename ρ r.value))) =
      activeRootBase r.value := by
  rw [active_selected_value δ r hsel]
  by_cases h0 : i = 0
  · simp only [if_pos h0]
    rfl
  · by_cases h1 : i = 1
    · simp only [if_neg h0, if_pos h1]
      rfl
    · by_cases h2 : i = 2
      · simp only [if_neg h0, if_neg h1, if_pos h2]
        rfl
      · simp only [if_neg h0, if_neg h1, if_neg h2]
        rfl

/-- Source-dual endpoint rays can only have their originating
star labels within the same one of the two disconnected colour
components {0,1} and {2,3}; this holds for EVERY edge of ANY
presentation over the source quotient. -/
theorem active_edge_preserves_colour_pair
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ((δ.diagram.presentation.map.edge e).source = 0 ∨
      (δ.diagram.presentation.map.edge e).source = 1) ↔
    ((δ.diagram.presentation.map.edge e).target = 0 ∨
      (δ.diagram.presentation.map.edge e).target = 1) := by
  let d := δ.diagram.presentation.map.edge e
  obtain ⟨hl, hr, θ, hdual⟩ := d.dual
  have hbase : activeRootBase d.left.value =
      activeRootBase d.right.value := by
    calc
      activeRootBase d.left.value =
        activeRootBase
          (Term.subst θ (Term.rename (fun x => 2 * x) d.left.value)) :=
            (active_selected_base_subst_rename δ d.left hl θ
              (fun x => 2 * x)).symm
      _ = activeRootBase
          (Term.subst θ (Term.opposite
            (Term.rename (fun x => 2 * x + 1) d.right.value))) :=
              congrArg activeRootBase hdual
      _ = activeRootBase d.right.value :=
            active_selected_base_subst_opposite δ d.right hr θ
              (fun x => 2 * x + 1)
  have hindex : (if d.source = 0 ∨ d.source = 1 then 0 else 1) =
      (if d.target = 0 ∨ d.target = 1 then 0 else 1) :=
    Option.some.inj
      ((active_selected_root_base δ d.left hl).symm.trans
        (hbase.trans (active_selected_root_base δ d.right hr)))
  constructor
  · intro hs
    by_cases ht : d.target = 0 ∨ d.target = 1
    · exact ht
    · have hl : (if d.source = 0 ∨ d.source = 1
          then 0 else 1) = 0 := if_pos hs
      have hr : (if d.target = 0 ∨ d.target = 1
          then 0 else 1) = 1 := if_neg ht
      have hn : (0 : Nat) = 1 :=
        hl.symm.trans (hindex.trans hr)
      cases hn
  · intro ht
    by_cases hs : d.source = 0 ∨ d.source = 1
    · exact hs
    · have hl : (if d.source = 0 ∨ d.source = 1
          then 0 else 1) = 1 := if_neg hs
      have hr : (if d.target = 0 ∨ d.target = 1
          then 0 else 1) = 0 := if_pos ht
      have hn : (1 : Nat) = 0 :=
        hl.symm.trans (hindex.trans hr)
      cases hn

/-- Colour-family membership is invariant under every source graph
edge, including reversed edge orientations and repeated vertex
occurrences. -/
theorem active_graph_edge_preserves_colour_pair
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e) = 0 ∨
     δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e) = 1) ↔
    (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.target e) = 0 ∨
     δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.target e) = 1) := by
  simpa only [(δ.diagram.presentation.map.preservesSource e).symm,
    (δ.diagram.presentation.map.preservesTarget e).symm]
    using active_edge_preserves_colour_pair δ e

/-- A connected diagram cannot mention a source vertex from colour
component c₀ and another from c₁. There is no graph-size bound. -/
theorem active_connected_diagram_same_colour_pair
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (u v : Fin δ.diagram.presentation.graph.vertexCount) :
    (δ.diagram.presentation.map.vertex u = 0 ∨
      δ.diagram.presentation.map.vertex u = 1) ↔
    (δ.diagram.presentation.map.vertex v = 0 ∨
      δ.diagram.presentation.map.vertex v = 1) := by
  exact connected_partition_invariant
    δ.diagram.presentation.graph δ.diagram.connected
    (fun w => δ.diagram.presentation.map.vertex w = 0 ∨
      δ.diagram.presentation.map.vertex w = 1)
    (active_graph_edge_preserves_colour_pair δ) u v

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
