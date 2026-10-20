import TranscendentalSyntax.TrackBTemplateFanIso
import TranscendentalSyntax.TrackBExactCensus

/-!
# Track B — occurrence-level certificates for each ground dependency link

A template port identifies the source-star index; a ray port identifies
the particular diagram occurrence. We reconstruct both here, without
silently treating template-indexed simplicity as ray-injectivity.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every linked source pair has a positive (index 0) endpoint and a
    negative (index 1 or 2) endpoint. Both ports carry their genuine
    occurrence index, and the source graph may present the link in
    either orientation. -/
theorem ground_edge_occurrence_certificate
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ∃ (pos neg : Fin δ.diagram.presentation.graph.vertexCount),
      δ.diagram.presentation.map.vertex pos = 0 ∧
      (δ.diagram.presentation.map.vertex neg = 1 ∨
       δ.diagram.presentation.map.vertex neg = 2) ∧
      SameUndirectedLink pos neg
        (δ.diagram.presentation.graph.source e)
        (δ.diagram.presentation.graph.target e) ∧
      SameUndirectedLink
        (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨neg, 0⟩
        (δ.diagram.presentation.leftPort e)
        (δ.diagram.presentation.rightPort e) := by
  let g := δ.diagram.presentation.graph
  let m := δ.diagram.presentation.map
  rcases edge_has_positive_and_negative δ e with h | h
  · have hp : m.vertex (g.source e) = 0 := by
      exact (m.preservesSource e).symm.trans h.1
    have hn : m.vertex (g.target e) ≠ 0 := by
      intro hz
      exact h.2 ((m.preservesTarget e).trans hz)
    have hnegative : m.vertex (g.target e) = 1 ∨
        m.vertex (g.target e) = 2 := by
      rcases ground_vertex_label_three δ (g.target e) with h0 | h1 | h2
      · exact False.elim (hn h0)
      · exact Or.inl h1
      · exact Or.inr h2
    exact ⟨g.source e, g.target e, hp, hnegative,
      SameUndirectedLink.refl _ _,
      ports_of_positive_source δ e hp hn⟩
  · have hp : m.vertex (g.target e) = 0 := by
      exact (m.preservesTarget e).symm.trans h.2
    have hn : m.vertex (g.source e) ≠ 0 := by
      intro hz
      exact h.1 ((m.preservesSource e).trans hz)
    have hnegative : m.vertex (g.source e) = 1 ∨
        m.vertex (g.source e) = 2 := by
      rcases ground_vertex_label_three δ (g.source e) with h0 | h1 | h2
      · exact False.elim (hn h0)
      · exact Or.inl h1
      · exact Or.inr h2
    exact ⟨g.target e, g.source e, hp, hnegative,
      Or.inr ⟨rfl,rfl⟩,
      ports_of_positive_target δ e hn hp⟩

/-- Relabelling occurrence ports with their source-template indices
    preserves the unoriented link, even when two occurrences share a
    source template. -/
theorem occurrence_link_to_template
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (pos neg : Fin δ.diagram.presentation.graph.vertexCount)
    (hpos : δ.diagram.presentation.map.vertex pos = 0)
    (hlink : SameUndirectedLink
      (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨neg, 0⟩
      (δ.diagram.presentation.leftPort e)
      (δ.diagram.presentation.rightPort e)) :
    SameUndirectedLink
      (⟨0, 1⟩ : TemplateRayPort)
      ⟨δ.diagram.presentation.map.vertex neg, 0⟩
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e) := by
  have hm := SameUndirectedLink.map
    δ.diagram.presentation.mapTemplatePort hlink
  change SameUndirectedLink
    (⟨δ.diagram.presentation.map.vertex pos, 1⟩ : TemplateRayPort)
    ⟨δ.diagram.presentation.map.vertex neg, 0⟩
    (δ.diagram.presentation.leftTemplatePort e)
    (δ.diagram.presentation.rightTemplatePort e) at hm
  rw [hpos] at hm
  exact hm

/-- Two distinct template-simple source edges cannot use the same
    negative source-template index, whether or not their positive
    ray *occurrences* coincide. -/
theorem ground_distinct_edges_distinct_negative_labels
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₀ ≠ e₁)
    (p₀ n₀ p₁ n₁ : Fin δ.diagram.presentation.graph.vertexCount)
    (hp₀ : δ.diagram.presentation.map.vertex p₀ = 0)
    (hp₁ : δ.diagram.presentation.map.vertex p₁ = 0)
    (hl₀ : SameUndirectedLink
      (⟨p₀, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨n₀, 0⟩
      (δ.diagram.presentation.leftPort e₀)
      (δ.diagram.presentation.rightPort e₀))
    (hl₁ : SameUndirectedLink
      (⟨p₁, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨n₁, 0⟩
      (δ.diagram.presentation.leftPort e₁)
      (δ.diagram.presentation.rightPort e₁)) :
    δ.diagram.presentation.map.vertex n₀ ≠
      δ.diagram.presentation.map.vertex n₁ := by
  intro hneg
  have h₀ := occurrence_link_to_template δ e₀ p₀ n₀ hp₀ hl₀
  have h₁ := occurrence_link_to_template δ e₁ p₁ n₁ hp₁ hl₁
  rw [hneg] at h₀
  have hsame := SameUndirectedLink.trans
    (SameUndirectedLink.symm h₀) h₁
  exact (hs.2 e₀ e₁ hne) hsame

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
