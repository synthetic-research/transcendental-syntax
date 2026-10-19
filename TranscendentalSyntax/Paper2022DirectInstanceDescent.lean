import TranscendentalSyntax.Paper2022InstanceEndpoints
import TranscendentalSyntax.SourceInstanceDiagramTransport

/-!
# Unconditional objective diagram-level descent to the 2022 Φ+φ inventory

No literal untouched-star stability or template-coherent alpha premise:
we select an actual ray of the fused star at new source index 0, or
of the old untouched template at index (oldLabel+1), and derive
dual links from the canonically instantiated occurrence-expanded
residual. Original correctness, ray-injectivity, objective prefix
syntax and a mathematical selected principal unifier remain explicit.

The resulting object is a REAL connected source diagram over the
same nondeleting quotient of Φ+φ used in Eng–Seiller Def. 2.22.
This construction does not on its own prove that the new source
diagram is correct2022, preserves principal actualisation, or
handles the larger permissive non-ray-injective source domain.
-/
namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Complete link-level source index/port/value selection for the real
canonical contracted diagram, WITHOUT stability or shared alpha
permutation hypotheses. -/
noncomputable def DiagramOver.objectivePaper2022InstanceRelabelling
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u).InstanceRelabelling
      (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution)) := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let witness := fun (e : Fin indices.edgeCount) (side : Bool) =>
    δ.paper2022_endpoint_instance_exists hi ho hc e₀ u e side
  exact {
    label := fun v => δ.shiftedContractionVertexLabel e₀
      (indices.vertex.forward v)
    defined := by
      intro v
      exact δ.shiftedFinContractionVertexDefined e₀ indices fused v
    selectedRay := fun e side => Classical.choose (witness e side)
    instantiateRay := fun e side =>
      Classical.choose (Classical.choose_spec (witness e side))
    valueInstance := by
      intro e side
      exact (Classical.choose_spec
        (Classical.choose_spec (witness e side))).1
    selectedColour := by
      intro e side
      exact (Classical.choose_spec
        (Classical.choose_spec (witness e side))).2.2
    samePosition := by
      intro e side
      exact (Classical.choose_spec
        (Classical.choose_spec (witness e side))).2.1
  }

/-- Real connected, source-indexed dependency diagram directly over
the 2022 nondeleting Φ+φ. The endpoint witness includes all linked
positions, including residual self-loops and old parallel edges. -/
noncomputable def DiagramOver.objectivePaper2022InstanceResidualPresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    PresentedDiagram
      (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution)) A :=
  (δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u).toPresentedDiagram

/-- The constructed diagram registered over the source's unchanged
2022 alpha quotient, rather than an extra occurrence-expanded source. -/
noncomputable def DiagramOver.objectivePaper2022InstanceResidualDiagramOver
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramOver
      (quotientOfRaw (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution))) A :=
  (δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u).toDiagramOver

end TranscendentalSyntax.SourceStellar
