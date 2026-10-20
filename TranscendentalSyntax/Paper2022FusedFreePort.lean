import TranscendentalSyntax.Paper2022FusedFreeActualisation
import TranscendentalSyntax.Paper2022ResidualIncidence

/-!
# Distinguishing a source free ray from a free contracted port

Originally Study 51.

The proof about full coloured fused star values has to establish
that the new ray is *actually free* in the new diagram, not merely
a valid indexed ray of the source. The old-to-new ray PORT decoder
prevents a surviving link from accidentally consuming that ray.

The statements here are about the real quotient-level nondeleting
2022 Φ+φ diagram constructed in #48 (correct in #49 and fusion-ready
in #50), not the intermediate occurrence-expanded diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Every new source graph edge-end port decodes to EXACTLY the
corresponding original source occurrence port. This strengthens
the position-only relabelling theorem by composing the old-port trace.
No equality of raw ray terms or stars is used. -/
theorem DiagramOver.paper2022Residual_endPort_decodes
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    δ.canonicalPortDecode e₀ indices (Δ.portAtEdgeSide e side) =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  change δ.canonicalPortDecode e₀ indices
    ((c.toDiagramOver).portAtEdgeSide e side) =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side)
  rw [c.portAtEdgeSide_eq e side]
  have ht := δ.canonicalTracedRetainedRay_port
    hi e₀ indices u.substitution e side
  cases side with
  | false =>
      change δ.canonicalPortDecode e₀ indices
        ⟨indices.toFiniteMultigraph.source e,
          (δ.canonicalTracedRetainedRay hi e₀ indices
            u.substitution e false).index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val false)
      exact ht
  | true =>
      change δ.canonicalPortDecode e₀ indices
        ⟨indices.toFiniteMultigraph.target e,
          (δ.canonicalTracedRetainedRay hi e₀ indices
            u.substitution e true).index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val true)
      exact ht

/-- A genuinely available ray position in the #48 diagram whose
canonical port decoder identifies an originally FREE occurrence is
itself free. Otherwise the new edge would decode to an old link
incident at that old free occurrence, a contradiction. -/
theorem DiagramOver.paper2022Residual_free_of_decodes
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (q : RayPort
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).diagram.presentation.graph)
    (hq : PortAvailable
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) q)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hdecode : δ.canonicalPortDecode e₀
      (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀) q =
        some p.val) :
    FreePort
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) q := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  refine ⟨hq, ?_⟩
  rintro ⟨e, he⟩
  have hends := δ.paper2022Residual_endPort_decodes hi ho hc e₀ u
  rcases he with hl | hr
  · have hq' : δ.canonicalPortDecode e₀ indices
        (Δ.portAtEdgeSide e false) = some p.val := by
      change δ.canonicalPortDecode e₀ indices
        (Δ.diagram.presentation.leftPort e) = some p.val
      rw [hl]
      exact hdecode
    have hport : δ.portAtEdgeSide (indices.edge.forward e).val false =
        p.val := Option.some.inj ((hends e false).symm.trans hq')
    exact p.property.2 ⟨(indices.edge.forward e).val, Or.inl hport⟩
  · have hq' : δ.canonicalPortDecode e₀ indices
        (Δ.portAtEdgeSide e true) = some p.val := by
      change δ.canonicalPortDecode e₀ indices
        (Δ.diagram.presentation.rightPort e) = some p.val
      rw [hr]
      exact hdecode
    have hport : δ.portAtEdgeSide (indices.edge.forward e).val true =
        p.val := Option.some.inj ((hends e true).symm.trans hq')
    exact p.property.2 ⟨(indices.edge.forward e).val, Or.inr hport⟩

/-- The fused vertex of the genuine paper-source diagram has the
actual added star at index zero, even when the ambient original
constellation has infinitely many old templates. -/
theorem DiagramOver.paper2022Residual_fusedVertexLabel
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    Δ.diagram.presentation.map.vertex (indices.vertex.backward (.inr ())) = 0 := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  change δ.shiftedContractionVertexLabel e₀
    (indices.vertex.forward (indices.vertex.backward (.inr ()))) = 0
  rw [indices.vertex.rightInv]
  rfl

/-- Genuine free-ray existence in the literal 2022 new source:
for each old FREE selected-endpoint ray, one new residual FREE port
is backed by an actual coloured IndexedRay of the freshly fused star.
The port decodes to exactly that old occurrence and its value
implements the selected MGU's first actualisation stage.

This does not assert a global principal solution of the new diagram,
or free-ray coverage at untouched vertices: those are separate steps
before the full published actualisation Lemma 2.24. -/
theorem DiagramOver.paper2022FusedFreeRay_is_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val ∧
      ∃ r : IndexedRay (δ.paper2022FusionRaw
          (δ.canonicalResidualRawStar e₀ u.substitution)) 0,
        r.index.val = q.val.position ∧
        r.value = (ScopedTerm.subst u.substitution
          (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  obtain ⟨j, hdecode, hvalue⟩ :=
    δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
  let q : RayPort Δ.diagram.presentation.graph :=
    ⟨indices.vertex.backward (.inr ()), j.val⟩
  have hlabel : Δ.diagram.presentation.map.vertex q.vertex = 0 :=
    δ.paper2022Residual_fusedVertexLabel hi ho hc e₀ u
  have havailable : PortAvailable Δ q := by
    refine ⟨alphaClassOfRaw fused, ?_, ?_⟩
    · change (quotientOfRaw (δ.paper2022FusionRaw fused))
        (Δ.diagram.presentation.map.vertex q.vertex) =
          some (alphaClassOfRaw fused)
      rw [hlabel]
      rfl
    · exact j.isLt
  have hfree : FreePort Δ q :=
    δ.paper2022Residual_free_of_decodes hi ho hc e₀ u
      q havailable p hdecode
  refine ⟨⟨q, hfree⟩, hdecode,
    δ.paper2022FusedIndexedRay fused j, ?_, ?_⟩
  · rfl
  · exact hvalue

end TranscendentalSyntax.SourceStellar
