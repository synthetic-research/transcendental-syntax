import TranscendentalSyntax.CanonicalRetainedEdgeRouting
import TranscendentalSyntax.PrincipalPrefixResidualCarrier

/-!
# Canonical residual source diagram: the exact three remaining gates

Unlike PrincipalPrefixResidualCarrier, this interface does NOT request
a new source constellation, vertex labels, any vertex membership, or
new IndexedRay construction. These are now generated from the actual
loop/non-loop canonical fusion plus the occurrence-expanded source
constellation, for every surviving graph edge and either endpoint.

Only three mathematically nontrivial source-fidelity obligations are
left in the present reconstruction:
  (1) prefix-only shape of the actual substituted rays;
  (2) exact per-edge erasure/reification provenance;
  (3) equality-reflection of all new edge-end ray ports.

These remain *conditions*, not claimed consequences of 2022
correctness. Under them correctness and old ray-injectivity DO construct
a genuine residual source diagram with full dependency homomorphism.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Use the selected mathematical substitution to build the actual
one-star or two-star canonical fused raw star. No arbitrary star. -/
noncomputable def DiagramOver.canonicalResidualRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  if hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀ then
    δ.loopCanonicalRawStar e₀ hloop θ
  else δ.nonloopCanonicalRawStar e₀ θ

/-- The actual residual constellation, with a canonical fused star,
independently substituted old graph occurrences and intact ambient
source templates. It is a deliberate candidate index policy. -/
noncomputable def DiagramOver.canonicalResidualConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  δ.occurrenceExpandedConstellation θ (δ.canonicalResidualRawStar e₀ θ)

/-- Only the three genuinely unfinished source-fidelity conditions.
The input does not contain a diagram, a graph, a constellation,
a source vertex label, a source-ray membership certificate, a Dual
witness, or an erased-equation solution. -/
structure DiagramOver.CanonicalPrefixResidualObligations
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) where
  prefixRays :
    ∀ e, ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      (δ.canonicalRetainedSourceRay hi e₀ indices
        u.substitution e false).value =
        Term.app (.colour pol f hf) argsL ∧
      (δ.canonicalRetainedSourceRay hi e₀ indices
        u.substitution e true).value =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f
  erasedProvenance :
    ∀ e side,
      Term.underlying (δ.canonicalRetainedSourceRay hi e₀ indices
        u.substitution e side).value =
        (if side then
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).rhs
         else
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).lhs).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
  reflectsOldPort :
    ∀ (e f : Fin indices.edgeCount) (s t : Bool),
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (δ.canonicalRetainedSourceRay hi e₀ indices
            u.substitution e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (δ.canonicalRetainedSourceRay hi e₀ indices
            u.substitution f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- The three outstanding conditions generate the exact prefix
residual carrier of PR #38, without assuming new source-ray
memberships. The carrier fields are filled by the actual canonical
source construction, in both loop and nonloop branches. -/
noncomputable def DiagramOver.CanonicalPrefixResidualObligations.toCarrier
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalPrefixResidualObligations hi e₀ indices u) :
    δ.PrincipalPrefixResidualCarrier e₀ indices
      (δ.canonicalResidualConstellation e₀ u.substitution) u where
  vertexLabel := δ.canonicalResidualVertexLabel e₀ indices
  vertexDefined := by
    intro v
    exact δ.canonicalResidualVertexLabel_defined e₀ indices
      u.substitution (δ.canonicalResidualRawStar e₀ u.substitution) v
  selectedRay := δ.canonicalRetainedSourceRay hi e₀ indices u.substitution
  prefixRays := c.prefixRays
  erasedProvenance := c.erasedProvenance
  reflectsOldPort := c.reflectsOldPort

/-- If the remaining actual source-syntax and port-reflection gates
hold, the verified principal equation reduction and canonical source
routing construct a REAL connected and simple-ray-link diagram over
a concrete residual source constellation, not just a graph carrier. -/
noncomputable def DiagramOver.CanonicalPrefixResidualObligations.toPresentedDiagram
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalPrefixResidualObligations hi e₀ indices u)
    (hc : δ.correct2022) :
    PresentedDiagram (δ.canonicalResidualConstellation e₀ u.substitution) A :=
  c.toCarrier.toPresentedDiagram hc hi

/-- Register the source-verified residual graph under its alpha-quotient
only AFTER its actual canonical source rays, residual Dual witnesses
and simple-link proof have been constructed. The remaining three
hypotheses are the exact source-sensitive proof gates above. -/
noncomputable def DiagramOver.CanonicalPrefixResidualObligations.toDiagramOver
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalPrefixResidualObligations hi e₀ indices u)
    (hc : δ.correct2022) :
    DiagramOver
      (quotientOfRaw
        (δ.canonicalResidualConstellation e₀ u.substitution)) A :=
  c.toCarrier.toDiagramOver hc hi

end TranscendentalSyntax.SourceStellar
