import TranscendentalSyntax.Paper2022DirectInstanceDescent
import TranscendentalSyntax.DiagramIncidence

/-!
# Ray-incidence injectivity of the true 2022 nondeleting residual

The new Phi+phi diagram of PR #48 has the exact contracted graph and
ray positions of the canonical occurrence-expanded residual. These
positions are preserved even though the new source-star *values*
are generally not equal. We prove the faithful incidence certificate
necessary for further principal fusion steps, without reintroducing
untouched-star equality or template-coherent alpha assumptions.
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

/-- The canonical objective contraction already has injective residual
edge-end ports, by its traced port decoder and old ray injectivity.
This is the exact matching premise for instance transport. -/
theorem DiagramOver.objectiveCanonicalResidual_incidenceInjective
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Function.Injective
      (fun es :
          Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount × Bool =>
        if es.2 then
          (δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u).presentation.rightPort es.1
        else
          (δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u).presentation.leftPort es.1) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let c := δ.objectiveCanonicalResidualCarrier hi ho e₀ indices u
  have hinj := (c.toCertificate hc).toResidualEdgeRealisation.endPort_injective hi
  intro x y hxy
  apply hinj
  change
    (c.toCertificate hc).toResidualEdgeRealisation.endPort x.1 x.2 =
      (c.toCertificate hc).toResidualEdgeRealisation.endPort y.1 y.2
  exact hxy

/-- The actual 2022 Phi+phi residual is RAY-INJECTIVE. This is not
merely the weaker simple-link condition from the diagram carrier.
In particular distinct surviving edge incidences never collapse to
one ray position at a new fused vertex. -/
theorem DiagramOver.objectivePaper2022InstanceResidual_rayInjective
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramRayInjective
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) := by
  exact (δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u).rayInjective
    (δ.objectiveCanonicalResidual_incidenceInjective hi ho hc e₀ u)

end TranscendentalSyntax.SourceStellar
