import TranscendentalSyntax.TrackBExactCensus
import TranscendentalSyntax.RayLinkInterpretations

/-!
# Track B1.0 — all allowed template-port link pairs in the ground fixture

Unlike the preceding ray-injective census, these statements do NOT
assume ray-injectivity. For every source diagram over the ground
constellation, its dependency edges use one of exactly two possible
unordered *template-indexed* ray-port pairs:

    {(0,1), (1,0)}  or  {(0,1), (2,0)}.

This source-level classification is the necessary next step for a
future proof (or refutation) of 2022-style template-simple saturation.
It does not itself claim any exact 2022 execution cardinality.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem nonzero_ground_vertex_label
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hne : δ.diagram.presentation.map.vertex v ≠ 0) :
    δ.diagram.presentation.map.vertex v = 1 ∨
      δ.diagram.presentation.map.vertex v = 2 := by
  rcases ground_vertex_label_three δ v with h0 | h1 | h2
  · exact False.elim (hne h0)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Link left endpoint as an explicit selected template ray port,
    independent of the occurrence vertex and edge orientation. -/
theorem ground_left_template_port
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.leftTemplatePort e =
      ⟨(δ.diagram.presentation.map.edge e).source,
        if (δ.diagram.presentation.map.edge e).source = 0
        then 1 else 0⟩ := by
  have hs := (δ.diagram.presentation.map.preservesSource e).symm
  have hi := selected_ray_position δ
    (δ.diagram.presentation.map.edge e).left
    (δ.diagram.presentation.map.edge e).dual.1
  change
    (⟨δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e),
      (δ.diagram.presentation.map.edge e).left.index.val⟩ :
      TemplateRayPort) = _
  rw [hs, hi]

/-- Right-hand counterpart of the source-indexed template port. -/
theorem ground_right_template_port
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.rightTemplatePort e =
      ⟨(δ.diagram.presentation.map.edge e).target,
        if (δ.diagram.presentation.map.edge e).target = 0
        then 1 else 0⟩ := by
  have hs := (δ.diagram.presentation.map.preservesTarget e).symm
  have hi := selected_ray_position δ
    (δ.diagram.presentation.map.edge e).right
    (δ.diagram.presentation.map.edge e).dual.2.1
  change
    (⟨δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e),
      (δ.diagram.presentation.map.edge e).right.index.val⟩ :
      TemplateRayPort) = _
  rw [hs, hi]

/-- The entire ground dependency graph has exactly *two possible*
    unoriented source-template ray links, even without 2020-style
    ray-injectivity. This is a source-judgment theorem, not an
    enumerator bound or a graph-degree hypothesis. -/
theorem ground_template_link_two_pairs
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink
      (⟨0, 1⟩ : TemplateRayPort) ⟨1, 0⟩
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e) ∨
    SameUndirectedLink
      (⟨0, 1⟩ : TemplateRayPort) ⟨2, 0⟩
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e) := by
  have hl := ground_left_template_port δ e
  have hr := ground_right_template_port δ e
  let d := δ.diagram.presentation.map.edge e
  rcases edge_has_positive_and_negative δ e with h | h
  · have htarget : d.target =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e) :=
      δ.diagram.presentation.map.preservesTarget e
    have hne : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) ≠ 0 := by
      intro hz
      exact h.2 (htarget.trans hz)
    rcases nonzero_ground_vertex_label δ _ hne with hn1 | hn2
    · left
      left
      have ht : d.target = 1 := htarget.trans hn1
      constructor
      · rw [hl, h.1]
        rfl
      · rw [hr, ht]
        rfl
    · right
      left
      have ht : d.target = 2 := htarget.trans hn2
      constructor
      · rw [hl, h.1]
        rfl
      · rw [hr, ht]
        rfl
  · have hsource : d.source =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e) :=
      δ.diagram.presentation.map.preservesSource e
    have hne : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) ≠ 0 := by
      intro hz
      exact h.1 (hsource.trans hz)
    rcases nonzero_ground_vertex_label δ _ hne with hn1 | hn2
    · left
      right
      have hs : d.source = 1 := hsource.trans hn1
      constructor
      · rw [hr, h.2]
        rfl
      · rw [hl, hs]
        rfl
    · right
      right
      have hs : d.source = 2 := hsource.trans hn2
      constructor
      · rw [hr, h.2]
        rfl
      · rw [hl, hs]
        rfl

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
