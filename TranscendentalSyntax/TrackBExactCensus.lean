import TranscendentalSyntax.TrackBGroundSourceNormalization
import TranscendentalSyntax.TrackBEndpointClassification
import TranscendentalSyntax.TrackBIsoNormalization

/-!
# Track B1.0 — exact labelled diagram census for a ground star family

This file performs the final source-specific classification. It builds
actual graph isomorphisms for any nonempty connected ray-injective
source diagram over [a,+c]+[-c]+[-c], including arbitrary vertex/edge
enumerations, source orientation and alpha presentations.

No bounded witness catalogue is assumed, and no non-source
FiniteModel approximation is imported.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every vertex of any source diagram over this alpha-quotient
    constellation has one of precisely the three raw source labels. -/
theorem ground_vertex_label_three
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v = 0 ∨
    δ.diagram.presentation.map.vertex v = 1 ∨
    δ.diagram.presentation.map.vertex v = 2 := by
  let i := δ.diagram.presentation.map.vertex v
  have hv : Occurs δ.raw i := δ.diagram.presentation.map.vertexDefined v
  have heq : Occurs δ.raw i = Occurs Φ i :=
    congrArg (fun f : RawConstellation σ => Occurs f i) (raw_eq_phi δ)
  have hocc : Occurs Φ i := heq ▸ hv
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : i = 2
      · exact Or.inr (Or.inr h2)
      · have hn : Φ i = none := by
          simp [Φ, h0, h1, h2]
        have hh : ¬ Occurs Φ i := by
          simp [Occurs, hn]
        exact False.elim (hh hocc)

/-- Normalized unoriented ray-port pair for an edge directed from
    the positive occurrence to a negative one. -/
theorem ports_of_positive_source
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hpos : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) = 0)
    (hneg : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) ≠ 0) :
    SameUndirectedLink
      (⟨δ.diagram.presentation.graph.source e, 1⟩ :
        RayPort δ.diagram.presentation.graph)
      (⟨δ.diagram.presentation.graph.target e, 0⟩ :
        RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e)
      (δ.diagram.presentation.rightPort e) := by
  have hl : (δ.diagram.presentation.leftPort e).position = 1 := by
    calc
      (δ.diagram.presentation.leftPort e).position =
          chosenPosition δ (δ.diagram.presentation.graph.source e) :=
        (linked_positions_unique δ e).1
      _ = 1 := by simp [chosenPosition, hpos]
  have hr : (δ.diagram.presentation.rightPort e).position = 0 := by
    calc
      (δ.diagram.presentation.rightPort e).position =
          chosenPosition δ (δ.diagram.presentation.graph.target e) :=
        (linked_positions_unique δ e).2
      _ = 0 := by simp [chosenPosition, hneg]
  apply Or.inl
  constructor
  · change (⟨δ.diagram.presentation.graph.source e, 1⟩ :
      RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.source e,
        (δ.diagram.presentation.leftPort e).position⟩
    exact congrArg
      (fun pos => (⟨δ.diagram.presentation.graph.source e, pos⟩ :
        RayPort δ.diagram.presentation.graph)) hl.symm
  · change (⟨δ.diagram.presentation.graph.target e, 0⟩ :
      RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e,
        (δ.diagram.presentation.rightPort e).position⟩
    exact congrArg
      (fun pos => (⟨δ.diagram.presentation.graph.target e, pos⟩ :
        RayPort δ.diagram.presentation.graph)) hr.symm

/-- Symmetric normalization when the source graph orients the edge
    from a negative occurrence to the positive one. -/
theorem ports_of_positive_target
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hneg : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) ≠ 0)
    (hpos : δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) = 0) :
    SameUndirectedLink
      (⟨δ.diagram.presentation.graph.target e, 1⟩ :
        RayPort δ.diagram.presentation.graph)
      (⟨δ.diagram.presentation.graph.source e, 0⟩ :
        RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e)
      (δ.diagram.presentation.rightPort e) := by
  have hl : (δ.diagram.presentation.leftPort e).position = 0 := by
    calc
      (δ.diagram.presentation.leftPort e).position =
          chosenPosition δ (δ.diagram.presentation.graph.source e) :=
        (linked_positions_unique δ e).1
      _ = 0 := by simp [chosenPosition, hneg]
  have hr : (δ.diagram.presentation.rightPort e).position = 1 := by
    calc
      (δ.diagram.presentation.rightPort e).position =
          chosenPosition δ (δ.diagram.presentation.graph.target e) :=
        (linked_positions_unique δ e).2
      _ = 1 := by simp [chosenPosition, hpos]
  apply Or.inr
  constructor
  · change (⟨δ.diagram.presentation.graph.target e, 1⟩ :
      RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e,
        (δ.diagram.presentation.rightPort e).position⟩
    exact congrArg
      (fun pos => (⟨δ.diagram.presentation.graph.target e, pos⟩ :
        RayPort δ.diagram.presentation.graph)) hr.symm
  · change (⟨δ.diagram.presentation.graph.source e, 0⟩ :
      RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.source e,
        (δ.diagram.presentation.leftPort e).position⟩
    exact congrArg
      (fun pos => (⟨δ.diagram.presentation.graph.source e, pos⟩ :
        RayPort δ.diagram.presentation.graph)) hl.symm

/-- Every source-labelled diagram containing an edge is a member of
    exactly one of the two canonical *diagram classes*. The statement
    allows any graph presentation, any source-star repetition in the
    input construction, and either edge orientation; it uses only
    ray-injectivity and source duality. -/
theorem any_nonempty_rayInjective_is_chosen
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    sourceDiagramOf δ = chosenDiagram true ∨
      sourceDiagramOf δ = chosenDiagram false := by
  let g := δ.diagram.presentation.graph
  let src := g.source e₀
  let dst := g.target e₀
  have hdiff : src ≠ dst :=
    rayInjective_edge_has_distinct_vertices δ e₀
  have hcover : ∀ v : Fin g.vertexCount, v = src ∨ v = dst :=
    nonempty_rayInjective_has_only_two_endpoints δ hi e₀
  have hleftLabel :
      (δ.diagram.presentation.map.edge e₀).source =
        δ.diagram.presentation.map.vertex src :=
    δ.diagram.presentation.map.preservesSource e₀
  have hrightLabel :
      (δ.diagram.presentation.map.edge e₀).target =
        δ.diagram.presentation.map.vertex dst :=
    δ.diagram.presentation.map.preservesTarget e₀
  rcases edge_has_positive_and_negative δ e₀ with h | h
  · have hpos : δ.diagram.presentation.map.vertex src = 0 :=
      hleftLabel.symm.trans h.1
    have hneg : δ.diagram.presentation.map.vertex dst ≠ 0 := by
      intro hz
      exact h.2 (hrightLabel.trans hz)
    have hp := ports_of_positive_source δ e₀ hpos hneg
    rcases ground_vertex_label_three δ dst with hz | h1 | h2
    · exact False.elim (hneg hz)
    · left
      obtain ⟨iso⟩ := iso_of_labelled_ground_link δ hi e₀ true src dst
        hdiff hcover hpos (by simpa using h1) hp
      exact (sourceDiagram_eq_of_iso iso).symm
    · right
      obtain ⟨iso⟩ := iso_of_labelled_ground_link δ hi e₀ false src dst
        hdiff hcover hpos (by simpa using h2) hp
      exact (sourceDiagram_eq_of_iso iso).symm
  · have hpos : δ.diagram.presentation.map.vertex dst = 0 :=
      hrightLabel.symm.trans h.2
    have hneg : δ.diagram.presentation.map.vertex src ≠ 0 := by
      intro hz
      exact h.1 (hleftLabel.trans hz)
    have hp := ports_of_positive_target δ e₀ hneg hpos
    have hdiff' : dst ≠ src := Ne.symm hdiff
    have hcover' : ∀ v : Fin g.vertexCount, v = dst ∨ v = src := by
      intro v
      rcases hcover v with hv | hv
      · exact Or.inr hv
      · exact Or.inl hv
    rcases ground_vertex_label_three δ src with hz | h1 | h2
    · exact False.elim (hneg hz)
    · left
      obtain ⟨iso⟩ := iso_of_labelled_ground_link δ hi e₀ true dst src
        hdiff' hcover' hpos (by simpa using h1) hp
      exact (sourceDiagram_eq_of_iso iso).symm
    · right
      obtain ⟨iso⟩ := iso_of_labelled_ground_link δ hi e₀ false dst src
        hdiff' hcover' hpos (by simpa using h2) hp
      exact (sourceDiagram_eq_of_iso iso).symm

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
