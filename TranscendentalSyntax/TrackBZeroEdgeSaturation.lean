import TranscendentalSyntax.TrackBZeroEdgeGraph
import TranscendentalSyntax.TrackBEndpointClassification

/-!
# Track B1.0 — no zero-edge ray-injective source diagram is saturated

An arbitrary connected zero-edge presentation is a singleton, whose
source-template label must be 0, 1, or 2. The first two embed into
the checked positive/source-1 one-edge diagram; source 2 embeds into
the positive/source-2 diagram. The reverse embedding is impossible
because it would map Fin 1 edges into Fin 0.

The statement is on the source-labelled quotient-level extension
preorder. It does not assume a finite diagram enumerator.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every zero-edge connected diagram embeds in any chosen target
    vertex bearing its unique template label. -/
private def zeroEdgeEmbedding
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0)
    (root : Fin δ.diagram.presentation.graph.vertexCount)
    (first : Bool) (target : Fin 2)
    (hlabel : δ.diagram.presentation.map.vertex root =
      (diagram first).diagram.presentation.map.vertex target) :
    DiagramEmbedding δ (diagram first) where
  vertex := {
    forward := fun _ => target
    injective := by
      intro v w _
      exact connected_zero_edge_vertices_equal
        δ.diagram.presentation.graph δ.diagram.connected hz v w
  }
  edge := {
    forward := fun e => Fin.elim0 (hz ▸ e)
    injective := by
      intro e f _
      exact Fin.elim0 (hz ▸ e)
  }
  starLabel := by
    intro v
    calc
      δ.diagram.presentation.map.vertex v =
          δ.diagram.presentation.map.vertex root :=
        congrArg δ.diagram.presentation.map.vertex
          (connected_zero_edge_vertices_equal
            δ.diagram.presentation.graph δ.diagram.connected hz v root)
      _ = (diagram first).diagram.presentation.map.vertex target := hlabel
  rayLink := by
    intro e
    exact Fin.elim0 (hz ▸ e)

/-- Every arbitrary connected zero-edge source presentation is a
    proper subdiagram of one of the existing source-verified one-edge
    examples. -/
theorem zeroEdge_embeds_in_chosen
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0) :
    ∃ first : Bool,
      SourceExtension (sourceDiagramOf δ) (chosenDiagram first) := by
  let root : Fin δ.diagram.presentation.graph.vertexCount :=
    ⟨0, δ.diagram.connected.1⟩
  let i := δ.diagram.presentation.map.vertex root
  have hocc : Occurs Φ i := by
    have hv : Occurs δ.raw i :=
      δ.diagram.presentation.map.vertexDefined root
    have eq : Occurs δ.raw i = Occurs Φ i :=
      congrArg (fun f : RawConstellation σ => Occurs f i) (raw_eq_phi δ)
    exact eq ▸ hv
  by_cases h0 : i = 0
  · refine ⟨true, δ, diagram true, rfl, rfl, ⟨?_⟩⟩
    apply zeroEdgeEmbedding δ hz root true (0 : Fin 2)
    simpa [i, diagram, presented, graphMap] using h0
  · by_cases h1 : i = 1
    · refine ⟨true, δ, diagram true, rfl, rfl, ⟨?_⟩⟩
      apply zeroEdgeEmbedding δ hz root true (1 : Fin 2)
      change i = 1
      exact h1
    · have h2 : i = 2 := by
        by_cases h2 : i = 2
        · exact h2
        · have hn : Φ i = none := by
            simp [Φ, h0, h1, h2]
          have hh : ¬ Occurs Φ i := by
            simp [Occurs, hn]
          exact False.elim (hh hocc)
      refine ⟨false, δ, diagram false, rfl, rfl, ⟨?_⟩⟩
      apply zeroEdgeEmbedding δ hz root false (1 : Fin 2)
      change i = 2
      exact h2

/-- A source reverse embedding into a zero-edge diagram would inject
    the canonical one-edge graph's unique edge into Fin 0. -/
theorem zeroEdge_no_reverse
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0)
    (first : Bool) :
    ¬ SourceExtension (chosenDiagram first) (sourceDiagramOf δ) := by
  intro hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hext
    (diagram first) δ rfl rfl
  have e : Fin δ.diagram.presentation.graph.edgeCount :=
    f.edge.forward (0 : Fin 1)
  exact Fin.elim0 (hz ▸ e)

/-- Maximality excludes *every* zero-edge source class in the
    ray-injective subtheory, including all graph presentations. -/
theorem zeroEdge_not_rayInjective_saturated
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (hz : δ.diagram.presentation.graph.edgeCount = 0) :
    ¬ RayInjectiveSaturated
        (⟨sourceDiagramOf δ, hi⟩ :
          RayInjectiveDiagram (quotientOfRaw Φ) C) := by
  intro hs
  obtain ⟨first, hext⟩ := zeroEdge_embeds_in_chosen δ hz
  have hback := hs
    (⟨chosenDiagram first, rayInjective first⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) C) hext
  exact zeroEdge_no_reverse δ hz first hback

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
