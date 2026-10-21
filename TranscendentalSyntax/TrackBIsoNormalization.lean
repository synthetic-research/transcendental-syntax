import TranscendentalSyntax.TrackBSelectedPort
import TranscendentalSyntax.TrackBPairIso

/-!
# Track B1.0 — quotient normalization for one-edge ground diagrams

This auxiliary theorem constructs an actual DiagramOverIsomorphism from
structural evidence about an arbitrary ray-injective presentation:
two distinct exhaustive endpoints, source-index labels 0 and 1/2,
and the unordered pair of correct ray ports.

It is not a cardinality axiom. The source-specific edge classification
still has to discharge these premises.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Any one-edge ground source diagram with the stated two source
    labels and ray-port link is equivalent to the canonical selected
    witness class. Both vertex and edge bijections have explicit
    inverses. -/
theorem iso_of_labelled_ground_link
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (first : Bool)
    (posV negV : Fin δ.diagram.presentation.graph.vertexCount)
    (hdifferent : posV ≠ negV)
    (hexhaust : ∀ v, v = posV ∨ v = negV)
    (hpositive : δ.diagram.presentation.map.vertex posV = 0)
    (hnegative :
      δ.diagram.presentation.map.vertex negV =
        if first then 1 else 2)
    (hports : SameUndirectedLink
      (⟨posV, 1⟩ : RayPort δ.diagram.presentation.graph)
      (⟨negV, 0⟩ : RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e₀)
      (δ.diagram.presentation.rightPort e₀)) :
    Nonempty (DiagramOverIsomorphism (diagram first) δ) := by
  let vIso := endpointsIso posV negV hdifferent hexhaust
  let eIso := uniqueEdgeIso e₀
    (nonempty_rayInjective_has_only_one_edge δ hi e₀)
  refine ⟨{
    vertex := vIso
    edge := eIso
    starLabel := ?_
    rayLink := ?_
  }⟩
  · intro v
    rcases splitFinTwo v with hv | hv
    · subst v
      change 0 = δ.diagram.presentation.map.vertex posV
      exact hpositive.symm
    · subst v
      change (if first then 1 else 2) =
        δ.diagram.presentation.map.vertex negV
      exact hnegative.symm
  · intro e
    have hc : (diagram first).diagram.presentation.graph.edgeCount = 1 := by
      cases first <;> rfl
    have heval : e.val = 0 := by
      have hb := e.isLt
      have hlt : e.val < 1 := by
        simpa only [hc] using hb
      omega
    have he : e = (⟨0, by cases first <;> decide⟩ :
        Fin (diagram first).diagram.presentation.graph.edgeCount) :=
      Fin.ext heval
    rw [he]
    cases first
    · simpa [vIso, eIso, endpointsIso, uniqueEdgeIso, mapRayPort, diagram, presented, presentedDiagramOver,
        graph, graphMap, link, positiveAt, negativeAtTwo,
        DiagramPresentation.leftPort, DiagramPresentation.rightPort]
        using hports
    · simpa [vIso, eIso, endpointsIso, uniqueEdgeIso, mapRayPort, diagram, presented, presentedDiagramOver,
        graph, graphMap, link, positiveAt, negativeAtOne,
        DiagramPresentation.leftPort, DiagramPresentation.rightPort]
        using hports

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
