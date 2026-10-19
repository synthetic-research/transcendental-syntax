import TranscendentalSyntax.CanonicalRayErasedProvenance

/-!
# Canonical source diagram from only PREFIX and PORT proof gates

PR #40's source diagram assembly took three obligations on its
routed rays. By constructing value-certified actual source IndexedRays
for the whole reindexed graph, this module eliminates its erased
provenance assumption entirely. It is a consequence of original
fully coloured edge-end identity and principal substitution plainness.

Only (1) objective/prefix-only source syntax of the actual rays and
(2) old-port reflection for coincident new edge-end ray positions
remain to reconstruct an actual connected residual source diagram.
The index side is a separate proof obligation: equality of source
ray VALUES does not prove equality of ray PORTS.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Only two not-yet-uniformly-proved source properties of the ACTUAL
value-certified canonical ray construction. No new ray membership,
new source constellation, new vertex labels, residual Dual witnesses
or erased equation solutions are requested. -/
structure DiagramOver.CanonicalCertifiedResidualGates
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) where
  prefixRays :
    ∀ e, ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
        u.substitution e false).value =
        Term.app (.colour pol f hf) argsL ∧
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
        u.substitution e true).value =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f
  reflectsOldPort :
    ∀ (e f : Fin indices.edgeCount) (s t : Bool),
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
            u.substitution e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
            u.substitution f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- Fully constructed residual source carrier with exact erased
provenance DERIVED from principal plainness, not separately assumed. -/
noncomputable def DiagramOver.CanonicalCertifiedResidualGates.toCarrier
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalCertifiedResidualGates hi e₀ indices u) :
    δ.PrincipalPrefixResidualCarrier e₀ indices
      (δ.canonicalResidualConstellation e₀ u.substitution) u where
  vertexLabel := δ.canonicalResidualVertexLabel e₀ indices
  vertexDefined := by
    intro v
    exact δ.canonicalResidualVertexLabel_defined e₀ indices
      u.substitution (δ.canonicalResidualRawStar e₀ u.substitution) v
  selectedRay := δ.canonicalValueCertifiedRetainedRay hi e₀ indices u.substitution
  prefixRays := c.prefixRays
  erasedProvenance := δ.principal_certifiedRetainedRay_erasedProvenance hi e₀ indices u
  reflectsOldPort := c.reflectsOldPort

/-- Under the old diagram's correctness, its ray-injectivity and
ONLY prefix syntax/port reflection of the canonical verified ray
selection, we have an actual residual PresentedDiagram. Its residual
Dual edges and remaining erased-equation solvability are deduced. -/
noncomputable def DiagramOver.CanonicalCertifiedResidualGates.toPresentedDiagram
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalCertifiedResidualGates hi e₀ indices u)
    (hc : δ.correct2022) :
    PresentedDiagram (δ.canonicalResidualConstellation e₀ u.substitution) A :=
  c.toCarrier.toPresentedDiagram hc hi

/-- Quotient-level source diagram reconstruction conditional on ONLY
the two remaining source-sensitive proof gates. This theorem does
not assert these hypotheses follow from the printed thesis fusion. -/
noncomputable def DiagramOver.CanonicalCertifiedResidualGates.toDiagramOver
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalCertifiedResidualGates hi e₀ indices u)
    (hc : δ.correct2022) :
    DiagramOver
      (quotientOfRaw
        (δ.canonicalResidualConstellation e₀ u.substitution)) A :=
  c.toCarrier.toDiagramOver hc hi

end TranscendentalSyntax.SourceStellar
