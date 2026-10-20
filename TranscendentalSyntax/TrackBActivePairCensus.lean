import TranscendentalSyntax.TrackBActiveColourSeparation

/-!
# Exact two-template-link census for every 2022 active diagram

For the selected two-colour ground source, every dependency graph
edge is one of two unordered template port pairs: source 0/1 or
source 2/3. This uses the full source duality judgement,
alpha-rigidity, selected positions and the *literal template-simple*
no-loop condition. No graph enumeration or incidence injectivity.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem active_left_template_port
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.leftTemplatePort e =
      ⟨δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e),
       if δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e) = 0 ∨
          δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e) = 2 then 1 else 0⟩ := by
  have hp := (active_edge_selected_positions δ e).1
  change (⟨δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e),
      (δ.diagram.presentation.leftPort e).position⟩ : TemplateRayPort) = _
  rw [hp]

private theorem active_right_template_port
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.rightTemplatePort e =
      ⟨δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e),
       if δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e) = 0 ∨
          δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e) = 2 then 1 else 0⟩ := by
  have hp := (active_edge_selected_positions δ e).2
  change (⟨δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.target e),
      (δ.diagram.presentation.rightPort e).position⟩ : TemplateRayPort) = _
  rw [hp]

/-- Every edge of any template-simple active source presentation
must use exactly one of two possible unoriented source-template
port pairs: (0,1)–(1,0) or (2,1)–(3,0). The theorem is universal
over diagram size, repetitions, orientations, alpha presentations. -/
theorem active_every_edge_two_template_pairs
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (ht : TemplateSimpleRayLinks δ.diagram.presentation)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink (⟨0, 1⟩ : TemplateRayPort) ⟨1, 0⟩
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e) ∨
    SameUndirectedLink (⟨2, 1⟩ : TemplateRayPort) ⟨3, 0⟩
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e) := by
  let g := δ.diagram.presentation.graph
  let m := δ.diagram.presentation.map.vertex
  have hl := active_left_template_port δ e
  have hr := active_right_template_port δ e
  have hc := active_graph_edge_preserves_colour_pair δ e
  by_cases hs : m (g.source e) = 0 ∨ m (g.source e) = 1
  · have hd : m (g.target e) = 0 ∨ m (g.target e) = 1 :=
      hc.mp hs
    rcases hs with h0 | h1
    · rcases hd with h0' | h1'
      · have heq : δ.diagram.presentation.leftTemplatePort e =
          δ.diagram.presentation.rightTemplatePort e := by
          rw [hl, hr]
          simp [m, g, h0, h0']
        exact False.elim (ht.1 e heq)
      · left
        left
        constructor
        · rw [hl]
          simp [m, g, h0]
        · rw [hr]
          simp [m, g, h1']
    · rcases hd with h0' | h1'
      · left
        right
        constructor
        · rw [hr]
          simp [m, g, h0']
        · rw [hl]
          simp [m, g, h1]
      · have heq : δ.diagram.presentation.leftTemplatePort e =
          δ.diagram.presentation.rightTemplatePort e := by
          rw [hl, hr]
          simp [m, g, h1, h1']
        exact False.elim (ht.1 e heq)
  · have hd : ¬ (m (g.target e) = 0 ∨ m (g.target e) = 1) :=
      fun h => hs (hc.mpr h)
    have hs' : m (g.source e) = 2 ∨ m (g.source e) = 3 := by
      rcases active_vertex_label_four δ (g.source e) with
        h0 | h1 | h2 | h3
      · exact False.elim (hs (Or.inl h0))
      · exact False.elim (hs (Or.inr h1))
      · exact Or.inl h2
      · exact Or.inr h3
    have hd' : m (g.target e) = 2 ∨ m (g.target e) = 3 := by
      rcases active_vertex_label_four δ (g.target e) with
        h0 | h1 | h2 | h3
      · exact False.elim (hd (Or.inl h0))
      · exact False.elim (hd (Or.inr h1))
      · exact Or.inl h2
      · exact Or.inr h3
    rcases hs' with h2 | h3
    · rcases hd' with h2' | h3'
      · have heq : δ.diagram.presentation.leftTemplatePort e =
          δ.diagram.presentation.rightTemplatePort e := by
          rw [hl, hr]
          simp [m, g, h2, h2']
        exact False.elim (ht.1 e heq)
      · right
        left
        constructor
        · rw [hl]
          simp [m, g, h2]
        · rw [hr]
          simp [m, g, h3']
    · rcases hd' with h2' | h3'
      · right
        right
        constructor
        · rw [hr]
          simp [m, g, h2']
        · rw [hl]
          simp [m, g, h3]
      · have heq : δ.diagram.presentation.leftTemplatePort e =
          δ.diagram.presentation.rightTemplatePort e := by
          rw [hl, hr]
          simp [m, g, h3, h3']
        exact False.elim (ht.1 e heq)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
