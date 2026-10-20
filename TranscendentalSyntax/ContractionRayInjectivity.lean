import TranscendentalSyntax.ContractionResidual

/-!
# Ray-injectivity after one contraction step

A contraction step is ray-injective (ES2020 Def 18, thesis §49.16): the
step's edge ends reflect their old ports, and the old diagram is
ray-injective. Instance relabelling (#48) preserves ray-injectivity in the
same way.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Φ : RawConstellation σ}
variable {A : Bool → Nat → Prop}

/-- Relabelling by genuine source-ray instances preserves the original
port occurrences, not only source terms. -/
theorem PresentedDiagram.InstanceRelabelling.portAtEdgeSide_eq
    {d : PresentedDiagram Φ A} {Φ' : RawConstellation σ}
    (c : d.InstanceRelabelling Φ')
    (e : Fin d.presentation.graph.edgeCount) (side : Bool) :
    (c.toDiagramOver).portAtEdgeSide e side =
      if side then d.presentation.rightPort e
      else d.presentation.leftPort e := by
  cases side with
  | false =>
      change
        (⟨d.presentation.graph.source e,
          (c.selectedRay e false).index.val⟩ :
          RayPort d.presentation.graph) =
        ⟨d.presentation.graph.source e,
          (d.presentation.map.edge e).left.index.val⟩
      exact congrArg
        (fun j : Nat =>
          (⟨d.presentation.graph.source e, j⟩ : RayPort d.presentation.graph))
        (c.samePosition e false)
  | true =>
      change
        (⟨d.presentation.graph.target e,
          (c.selectedRay e true).index.val⟩ :
          RayPort d.presentation.graph) =
        ⟨d.presentation.graph.target e,
          (d.presentation.map.edge e).right.index.val⟩
      exact congrArg
        (fun j : Nat =>
          (⟨d.presentation.graph.target e, j⟩ : RayPort d.presentation.graph))
        (c.samePosition e true)

/-- Generic structural theorem: instance relabelling preserves the
entire injection of (edge identity, side) into occurrence-local ray
ports. It does not need a solution of any equation family. -/
theorem PresentedDiagram.InstanceRelabelling.rayInjective
    {d : PresentedDiagram Φ A} {Φ' : RawConstellation σ}
    (c : d.InstanceRelabelling Φ')
    (hi : Function.Injective
      (fun es : Fin d.presentation.graph.edgeCount × Bool =>
        if es.2 then d.presentation.rightPort es.1
        else d.presentation.leftPort es.1)) :
    DiagramRayInjective c.toDiagramOver := by
  apply (c.toDiagramOver).rayInjective_of_incidencePortInjective
  intro x y hxy
  have hx := c.portAtEdgeSide_eq x.1 x.2
  have hy := c.portAtEdgeSide_eq y.1 y.2
  apply hi
  exact hx.symm.trans (hxy.trans hy)

/-- **The step is ray-injective.** This is not merely the weaker
simple-link condition of the diagram carrier: distinct surviving edge ends
never collapse to one ray position, even at the fused vertex. -/
theorem DiagramOver.contractEdge_rayInjective
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramRayInjective
      (δ.contractEdge hi ho hc e₀ u) := by
  apply (δ.contractEdge hi ho hc e₀ u).rayInjective_of_incidencePortInjective
  intro x y hxy
  apply (δ.contractEdgeRealisation hi ho hc e₀ u).endPort_injective hi
  obtain ⟨e, s⟩ := x
  obtain ⟨f, t⟩ := y
  cases s <;> cases t <;> exact hxy

end TranscendentalSyntax.SourceStellar
