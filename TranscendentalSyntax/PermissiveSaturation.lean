import TranscendentalSyntax.DiagramExtension
import TranscendentalSyntax.RayInjectiveSaturation

/-!
# Permissive structural saturation is degenerate

Eng–Seiller (2022), Definitions 2.16 and 2.19, under the
occurrence-indexed reading of ray ports used by `PresentedDiagram`
(`DiagramAdmissibility` compares it with the template-indexed reading).

`SimpleRayLinks` forbids ray-link loops and repeated unordered port
pairs, but it does not bound how many links one ray port carries.
Hence any edge `e₀` of a diagram can be copied onto a fresh vertex
carrying the star label of `e₀`'s target: this is `DiagramOver.withLeaf`
(`RayInjectiveSaturation`) at `e₀`'s source, with `e₀`'s dependency edge.
The copy reuses that dependency edge (the same two indexed rays and the
same `Dual` witness); its link pair is new because the fresh vertex is new;
and connectedness is preserved. The original diagram embeds into this
extension, which has one more vertex, so it cannot embed back.

Consequently no permissive source diagram with an edge is
`StructurallySaturated`: only single-vertex, edgeless diagrams can be.
`SaturationExamples.closed_but_not_saturated` (`Calibration`) is one instance.

The argument does not apply to `RayInjectiveSaturated`, because the
copy reuses an occupied ray port, nor to the template-indexed reading
`TemplateSimpleRayLinks`, under which the copy repeats a template-level
port pair.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- No permissive source diagram with an edge is structurally
saturated: it always has a proper extension, a copy of the edge from its
source to a fresh vertex (`DiagramOver.withLeaf`). -/
theorem not_structurallySaturated_of_edge (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    ¬ StructurallySaturated (sourceDiagramOf δ) := by
  intro hsat
  let P := δ.diagram.presentation
  let ε := δ.withLeaf (P.graph.source e₀) true (P.map.edge e₀) (P.map.preservesSource e₀)
  have hext : SourceExtension (sourceDiagramOf δ) (sourceDiagramOf ε) :=
    ⟨δ, ε, rfl, rfl,
      ⟨δ.embedWithLeaf (P.graph.source e₀) true (P.map.edge e₀) (P.map.preservesSource e₀)⟩⟩
  obtain ⟨f⟩ := sourceExtension_all_presentations (hsat _ hext) ε δ rfl rfl
  exact no_injection_fin_succ _ f.vertex.forward f.vertex.injective

/-- Equivalently: every structurally saturated permissive source
diagram is presented by an edgeless (hence single-vertex) graph. -/
theorem structurallySaturated_edgeCount_eq_zero (δ : DiagramOver Ψ A)
    (hsat : StructurallySaturated (sourceDiagramOf δ)) :
    δ.diagram.presentation.graph.edgeCount = 0 := by
  rcases h : δ.diagram.presentation.graph.edgeCount with _ | k
  · rfl
  · exact absurd hsat
      (not_structurallySaturated_of_edge δ ⟨0, by omega⟩)

end TranscendentalSyntax.SourceStellar
