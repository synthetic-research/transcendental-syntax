import TranscendentalSyntax.TrackBTemplateFanSaturation
import TranscendentalSyntax.TrackBZeroEdgeSaturation
import TranscendentalSyntax.TrackBExactCensus

/-!
# Track B1.0 — template-simple saturated diagrams use both source links

Over the ground constellation [a,+c]+[-c]+[-c], a 2022-style
template-simple source diagram has at most two edges. We show that no
connected diagram with zero or one edge is saturated in the chosen
template-simple source-class domain: both extend to the already
constructed two-edge fan, and the fan cannot embed back.

Consequently every saturated admissible ground diagram has exactly
two edges. This is only an edge-count theorem, NOT a source-labelled
graph-isomorphism classification or an execution-output count.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- One graph edge automatically satisfies the one-edge-per-port
    incidence restriction, irrespective of which source edition is used. -/
theorem ground_oneEdge_rayInjective
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (h : δ.diagram.presentation.graph.edgeCount = 1) :
    DiagramRayInjective δ := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  omega

/-- The single edge of any ground source diagram is one of the two
    canonical source-labelled one-edge classes. -/
theorem ground_oneEdge_is_chosen
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (h : δ.diagram.presentation.graph.edgeCount = 1) :
    sourceDiagramOf δ = chosenDiagram true ∨
      sourceDiagramOf δ = chosenDiagram false := by
  let e : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  exact any_nonempty_rayInjective_is_chosen δ
    (ground_oneEdge_rayInjective δ h) e

/-- Every zero-edge connected ground source diagram properly extends
    to the common fan, including arbitrary representative numberings. -/
theorem ground_zeroEdge_proper_templateFan_extension
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0) :
    SourceExtension (sourceDiagramOf δ) (sourceDiagramOf templateFan) ∧
      ¬ SourceExtension (sourceDiagramOf templateFan) (sourceDiagramOf δ) := by
  obtain ⟨first, hfirst⟩ := zeroEdge_embeds_in_chosen δ hz
  have hcanon := either_candidate_extends_to_template_fan first
  constructor
  · exact sourceExtension_trans hfirst hcanon
  · intro hback
    exact zeroEdge_no_reverse δ hz first
      (sourceExtension_trans hcanon hback)

/-- Likewise, every connected one-edge ground diagram has a proper
    template-simple extension, regardless of its orientation or labels. -/
theorem ground_oneEdge_proper_templateFan_extension
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (h : δ.diagram.presentation.graph.edgeCount = 1) :
    SourceExtension (sourceDiagramOf δ) (sourceDiagramOf templateFan) ∧
      ¬ SourceExtension (sourceDiagramOf templateFan) (sourceDiagramOf δ) := by
  rcases ground_oneEdge_is_chosen δ h with hf | hf
  · constructor
    · rw [hf]
      exact either_candidate_extends_to_template_fan true
    · rw [hf]
      exact template_fan_not_extension_back true
  · constructor
    · rw [hf]
      exact either_candidate_extends_to_template_fan false
    · rw [hf]
      exact template_fan_not_extension_back false

/-- The complete saturation predicate of the specifically chosen
    2022-style ground source-class domain; no claim of published Ex
    or output-occurrence identity is implicit in this definition. -/
def TemplateSimpleGroundSaturated
    (d : SourceDiagram (quotientOfRaw Φ) C) : Prop :=
  TemplateSimpleGroundClass d ∧
    ∀ e : SourceDiagram (quotientOfRaw Φ) C,
      TemplateSimpleGroundClass e →
      SourceExtension d e → SourceExtension e d

/-- A source diagram saturated in the template-simple domain must
    realize both possible template link kinds, in the cardinality
    sense of having exactly two graph edges. -/
theorem ground_templateSimple_saturated_edgeCount_two
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (hsat : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    δ.diagram.presentation.graph.edgeCount = 2 := by
  have hbound := templateSimple_edgeCount_le_two δ hs
  have hmax := hsat.2
  by_cases hz : δ.diagram.presentation.graph.edgeCount = 0
  · obtain ⟨hext, hnot⟩ :=
      ground_zeroEdge_proper_templateFan_extension δ hz
    exact False.elim (hnot
      (hmax (sourceDiagramOf templateFan)
        templateFan_templateSimpleGroundClass hext))
  · by_cases ho : δ.diagram.presentation.graph.edgeCount = 1
    · obtain ⟨hext, hnot⟩ :=
        ground_oneEdge_proper_templateFan_extension δ ho
      exact False.elim (hnot
        (hmax (sourceDiagramOf templateFan)
          templateFan_templateSimpleGroundClass hext))
    · omega

/-- The fan itself is saturated in the explicitly selected
    template-simple source-class domain. -/
theorem templateFan_templateSimpleGroundSaturated :
    TemplateSimpleGroundSaturated (sourceDiagramOf templateFan) :=
  ⟨templateFan_templateSimpleGroundClass,
    templateFan_saturated_in_templateSimple⟩


/-- Any saturated two-edge diagram actually uses both template-link
    kinds: one link with the first negative template and one with the
    second. This still does not prove that the two edges share a single
    positive occurrence, which is needed for the final fan census. -/
theorem ground_templateSimple_saturated_uses_both_kinds
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (hsat : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    let e0 : Fin δ.diagram.presentation.graph.edgeCount :=
      ⟨0, by have h := ground_templateSimple_saturated_edgeCount_two δ hs hsat; omega⟩
    let e1 : Fin δ.diagram.presentation.graph.edgeCount :=
      ⟨1, by have h := ground_templateSimple_saturated_edgeCount_two δ hs hsat; omega⟩
    (templateEdgeKind δ e0 = true ∧ templateEdgeKind δ e1 = false) ∨
    (templateEdgeKind δ e0 = false ∧ templateEdgeKind δ e1 = true) := by
  dsimp
  have heq := ground_templateSimple_saturated_edgeCount_two δ hs hsat
  let e0 : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  let e1 : Fin δ.diagram.presentation.graph.edgeCount := ⟨1, by omega⟩
  have hdiff : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    have h01 : (0 : Nat) = 1 := by simpa [e0, e1] using hv
    omega
  have hinj := templateSimple_edgeKind_injective δ hs
  have hneq : templateEdgeKind δ e0 ≠ templateEdgeKind δ e1 :=
    fun h => hdiff (hinj h)
  change (templateEdgeKind δ e0 = true ∧ templateEdgeKind δ e1 = false) ∨
    (templateEdgeKind δ e0 = false ∧ templateEdgeKind δ e1 = true)
  cases h0 : templateEdgeKind δ e0 <;>
    cases h1 : templateEdgeKind δ e1 <;>
    simp_all


end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
