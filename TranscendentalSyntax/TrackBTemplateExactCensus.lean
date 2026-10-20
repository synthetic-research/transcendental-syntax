import TranscendentalSyntax.TrackBTwoEdgeConnectivity
import TranscendentalSyntax.TrackBLinkIncidence
import TranscendentalSyntax.TrackBTemplateSaturationEdgeCount
import TranscendentalSyntax.TrackBTemplateFanIso

/-!
# Track B — exact template-simple structural census for the ground source

A connected two-edge diagram over [a,+c]+[-c]+[-c] contains the two
different template-ray link kinds. Since these are source pairs 0-1
and 0-2, connectivity forces the same positive occurrence to anchor
both links. From the occurrence-port witnesses we then construct the
actual labelled, unoriented graph isomorphism to the canonical fan.

This is a theorem of the *chosen* source-domain and quotient.
It is not a definition or full adequacy proof of published execution.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem member_of_undirected_pair {α : Type}
    {p n s t x : α}
    (h : SameUndirectedLink p n s t)
    (hx : x = s ∨ x = t) :
    x = p ∨ x = n := by
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rcases hx with hx | hx
    · exact Or.inl (hx.trans hs.symm)
    · exact Or.inr (hx.trans ht.symm)
  · rcases hx with hx | hx
    · exact Or.inr (hx.trans ht.symm)
    · exact Or.inl (hx.trans hs.symm)

/-- Two distinct edges of a connected two-edge graph meet. -/
private theorem two_edge_common_vertex
    (g : FiniteMultigraph)
    (hc : g.Connected) (hn : g.edgeCount = 2)
    (e₀ e₁ : Fin g.edgeCount) (hne : e₀ ≠ e₁) :
    ∃ v : Fin g.vertexCount,
      (v = g.source e₀ ∨ v = g.target e₀) ∧
      (v = g.source e₁ ∨ v = g.target e₁) := by
  rcases connected_two_edges_share_endpoint g hc hn e₀ e₁ hne with
    h | h | h | h
  · exact ⟨g.source e₀, Or.inl rfl, Or.inl h⟩
  · exact ⟨g.source e₀, Or.inl rfl, Or.inr h⟩
  · exact ⟨g.target e₀, Or.inr rfl, Or.inl h⟩
  · exact ⟨g.target e₀, Or.inr rfl, Or.inr h⟩

/-- If the two negative source labels differ, the common graph vertex
    must be positive. This uses genuine occurrence-level incidence;
    source-template equality alone would not prove it. -/
theorem ground_two_edge_positive_coincidence
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hn : δ.diagram.presentation.graph.edgeCount = 2)
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₀ ≠ e₁)
    (p₀ n₀ p₁ n₁ : Fin δ.diagram.presentation.graph.vertexCount)
    (hp₀ : δ.diagram.presentation.map.vertex p₀ = 0)
    (hp₁ : δ.diagram.presentation.map.vertex p₁ = 0)
    (hn₀ : δ.diagram.presentation.map.vertex n₀ = 1 ∨
      δ.diagram.presentation.map.vertex n₀ = 2)
    (hn₁ : δ.diagram.presentation.map.vertex n₁ = 1 ∨
      δ.diagram.presentation.map.vertex n₁ = 2)
    (hndiff : δ.diagram.presentation.map.vertex n₀ ≠
      δ.diagram.presentation.map.vertex n₁)
    (hor₀ : SameUndirectedLink p₀ n₀
      (δ.diagram.presentation.graph.source e₀)
      (δ.diagram.presentation.graph.target e₀))
    (hor₁ : SameUndirectedLink p₁ n₁
      (δ.diagram.presentation.graph.source e₁)
      (δ.diagram.presentation.graph.target e₁)) :
    p₀ = p₁ := by
  let m := δ.diagram.presentation.map.vertex
  have hposNeg₁ : p₀ ≠ n₁ := by
    intro heq
    have hval := congrArg m heq
    change δ.diagram.presentation.map.vertex p₀ =
      δ.diagram.presentation.map.vertex n₁ at hval
    rcases hn₁ with h1 | h2 <;> omega
  have hnegPos₀ : n₀ ≠ p₁ := by
    intro heq
    have hval := congrArg m heq
    change δ.diagram.presentation.map.vertex n₀ =
      δ.diagram.presentation.map.vertex p₁ at hval
    rcases hn₀ with h1 | h2 <;> omega
  obtain ⟨v, hv₀, hv₁⟩ := two_edge_common_vertex
    δ.diagram.presentation.graph δ.diagram.connected hn e₀ e₁ hne
  have hm₀ := member_of_undirected_pair hor₀ hv₀
  have hm₁ := member_of_undirected_pair hor₁ hv₁
  rcases hm₀ with hp | hneg
  · rcases hm₁ with hp' | hneg'
    · exact hp.symm.trans hp'
    · exact False.elim (hposNeg₁ (hp.symm.trans hneg'))
  · rcases hm₁ with hp' | hneg'
    · exact False.elim (hnegPos₀ (hneg.symm.trans hp'))
    · exact False.elim (hndiff
        (congrArg m (hneg.symm.trans hneg')))

/-- The full occurrence-port certificate for a connected template-simple
    ground diagram with exactly two edges. No a priori graph-size bound
    is imposed on the target's vertex inventory. -/
theorem ground_two_edge_fan_certificate
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (hn : δ.diagram.presentation.graph.edgeCount = 2) :
    ∃ (pos neg1 neg2 : Fin δ.diagram.presentation.graph.vertexCount)
      (edge1 edge2 : Fin δ.diagram.presentation.graph.edgeCount),
      δ.diagram.presentation.map.vertex pos = 0 ∧
      δ.diagram.presentation.map.vertex neg1 = 1 ∧
      δ.diagram.presentation.map.vertex neg2 = 2 ∧
      edge1 ≠ edge2 ∧
      SameUndirectedLink
        (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨neg1, 0⟩
        (δ.diagram.presentation.leftPort edge1)
        (δ.diagram.presentation.rightPort edge1) ∧
      SameUndirectedLink
        (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨neg2, 0⟩
        (δ.diagram.presentation.leftPort edge2)
        (δ.diagram.presentation.rightPort edge2) := by
  let e₀ : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  let e₁ : Fin δ.diagram.presentation.graph.edgeCount := ⟨1, by omega⟩
  have hne : e₀ ≠ e₁ := by
    intro h
    have he := congrArg Fin.val h
    simp [e₀, e₁] at he
  obtain ⟨p₀, n₀, hp₀, hn₀, hor₀, hl₀⟩ :=
    ground_edge_occurrence_certificate δ e₀
  obtain ⟨p₁, n₁, hp₁, hn₁, hor₁, hl₁⟩ :=
    ground_edge_occurrence_certificate δ e₁
  have hndiff := ground_distinct_edges_distinct_negative_labels
    δ hs e₀ e₁ hne p₀ n₀ p₁ n₁ hp₀ hp₁ hl₀ hl₁
  have hpos := ground_two_edge_positive_coincidence δ hn e₀ e₁ hne
    p₀ n₀ p₁ n₁ hp₀ hp₁ hn₀ hn₁ hndiff hor₀ hor₁
  subst p₁
  rcases hn₀ with h01 | h02
  · have h12 : δ.diagram.presentation.map.vertex n₁ = 2 := by
      rcases hn₁ with h11 | h12
      · exact False.elim (hndiff (h01.trans h11.symm))
      · exact h12
    exact ⟨p₀, n₀, n₁, e₀, e₁,
      hp₀, h01, h12, hne, hl₀, hl₁⟩
  · have h11 : δ.diagram.presentation.map.vertex n₁ = 1 := by
      rcases hn₁ with h11 | h12
      · exact h11
      · exact False.elim (hndiff (h02.trans h12.symm))
    exact ⟨p₀, n₁, n₀, e₁, e₀,
      hp₀, h11, h02, Ne.symm hne, hl₁, hl₀⟩

/-- Global, unbounded source-labelled isomorphism classification:
    every connected two-edge template-simple ground source diagram is
    the canonical fan, including all vertex/edge reorderings and
    reversals of the two underlying undirected edges. -/
theorem ground_two_edge_templateSimple_is_fan
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (hn : δ.diagram.presentation.graph.edgeCount = 2) :
    sourceDiagramOf δ = sourceDiagramOf templateFan := by
  obtain ⟨pos, neg1, neg2, edge1, edge2, hpos, hn1, hn2, hne,
      hport1, hport2⟩ :=
    ground_two_edge_fan_certificate δ hs hn
  obtain ⟨iso⟩ := templateFan_iso_of_ports
    δ hs pos neg1 neg2 edge1 edge2
    hpos hn1 hn2 hne hport1 hport2
  exact (sourceDiagram_eq_of_iso iso).symm

/-- Exactly one saturated source-diagram class in the *selected*
    template-simple ground domain, independent of the representative.
    Published Ex counting and its output-occurrence quotient are
    separate questions. -/
theorem ground_templateSimple_saturated_iff_fan
    (d : SourceDiagram (quotientOfRaw Φ) C) :
    TemplateSimpleGroundSaturated d ↔
      d = sourceDiagramOf templateFan := by
  constructor
  · intro hsat
    obtain ⟨δ, hd, hs⟩ := hsat.1
    have hsδ : TemplateSimpleGroundSaturated (sourceDiagramOf δ) := by
      rw [hd]
      exact hsat
    have hcount := ground_templateSimple_saturated_edgeCount_two δ hs hsδ
    exact hd.symm.trans (ground_two_edge_templateSimple_is_fan δ hs hcount)
  · intro h
    rw [h]
    exact templateFan_templateSimpleGroundSaturated

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
