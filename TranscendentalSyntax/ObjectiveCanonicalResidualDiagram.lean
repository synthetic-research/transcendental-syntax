import TranscendentalSyntax.CanonicalTracedRetainedRays
import TranscendentalSyntax.CertifiedObjectivePrefixReduction
import TranscendentalSyntax.ContractionFinIndexTotal
import TranscendentalSyntax.PrincipalPrefixResidualCarrier

/-!
# Objective prefix-only principal fusion: a REAL residual source diagram

With the canonical source-ray position decoder, the last source
provenance gate can be proved, not assumed:
- every post-fusion edge end is an actual IndexedRay of the new source;
- the complete coloured term is its old occurrence ray, substituted
  and reified without variable-scope collision;
- the exact source ray POSITION decodes to its old occurrence port;
- coincident new edge-end ports reflect to identical old ports.

The 2022 objective/prefix-only restriction on ORIGINAL links plus
the selected principal unifier's plainness proves opposite signed
heads and plain arguments on the ACTUAL new source rays. Correctness
supplies a common erased unifier for the leftover equations, which
produces residual Dual links by the existing PR #38 theorem.

This is a genuine source diagram over the occurrence-expanded
canonical constellation, conditional only on the original 2022
correctness, ray injectivity and existence of a selected mathematical
principal MGU, plus the explicit original objective-prefix restriction.

It does not claim that the occurrence-expanded index policy equals
Eng's literal thesis §49.33 template update, nor prove principal
MGU existence for every possible signature and old equation.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- No post-fusion source fields are assumed. The 2022 objective
prefix source input's exact fused source rays and the finite graph
homomorphism are all derived from original diagram and selected MGU. -/
noncomputable def DiagramOver.objectiveCanonicalResidualCarrier
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    δ.PrincipalPrefixResidualCarrier e₀ indices
      (δ.canonicalResidualConstellation e₀ u.substitution) u where
  vertexLabel := δ.canonicalResidualVertexLabel e₀ indices
  vertexDefined := by
    intro v
    exact δ.canonicalResidualVertexLabel_defined e₀ indices
      u.substitution (δ.canonicalResidualRawStar e₀ u.substitution) v
  selectedRay := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution
  prefixRays := by
    intro e
    obtain ⟨pol, f, hf, argsL, argsR, hL, hR, hpL, hpR, ha, hb⟩ :=
      δ.principal_certifiedResidual_prefixRays ho hi e₀ indices u e
    refine ⟨pol, f, hf, argsL, argsR, ?_, ?_, hpL, hpR, ha, hb⟩
    · exact (δ.canonicalTracedRetainedRay_value_eq_certified hi e₀
        indices u.substitution e false).trans hL
    · exact (δ.canonicalTracedRetainedRay_value_eq_certified hi e₀
        indices u.substitution e true).trans hR
  erasedProvenance := by
    intro e side
    rw [δ.canonicalTracedRetainedRay_value_eq_certified]
    exact δ.principal_certifiedRetainedRay_erasedProvenance hi e₀ indices u e side
  reflectsOldPort := by
    intro e f s t h
    exact δ.canonicalTracedRetainedRay_reflectsOldPort hi e₀
      indices u.substitution e f s t h

/-- **Constructed** connected residual source dependency diagram.
No post-contraction source syntax, Dual, ray membership, algebraic
equation solution, or old-port reflection hypothesis is supplied. -/
noncomputable def DiagramOver.objectiveCanonicalResidualPresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    PresentedDiagram
      (δ.canonicalResidualConstellation e₀ u.substitution) A :=
  (δ.objectiveCanonicalResidualCarrier hi ho e₀
    (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀) u).toPresentedDiagram hc hi

/-- The same construction registered as a genuine source
`DiagramOver` the alpha-quotiented canonical residual constellation.
The source carrier is a new Fin-indexed contracted dependency graph,
with all retained original edge identities and preserved connectedness. -/
noncomputable def DiagramOver.objectiveCanonicalResidualDiagramOver
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramOver
      (quotientOfRaw
        (δ.canonicalResidualConstellation e₀ u.substitution)) A :=
  (δ.objectiveCanonicalResidualCarrier hi ho e₀
    (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀) u).toDiagramOver hc hi

end TranscendentalSyntax.SourceStellar
