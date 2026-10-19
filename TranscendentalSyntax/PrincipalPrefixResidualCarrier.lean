import TranscendentalSyntax.ObjectiveFusionSolvability
import TranscendentalSyntax.PrefixResidualRealisation

/-!
# Prefix-only source diagrams after a principal contraction

This is the source-fidelity bridge from an old CORRECT source
diagram and a selected edge's principal unifier to a genuinely
new source graph. Rather than assuming the remaining source erased
equations have already become equal or are soluble, the mathematics
derives their common source unifier from principal fusion.

What remains explicitly certified here is only source-concrete data:
actual new IndexedRay memberships, opposite prefix/plain-argument
syntax at each surviving link, and the fact that the new indexed
source rays ARE the reification of the corresponding old rays after
the selected substitution. Ray port coincidence must reflect old
occurrence ports. This is a conditional reconstruction, not yet a
construction of all those witnesses from canonical source fusion.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Concrete post-contraction source ray carrier with **erased-value
provenance**. Crucially, we do NOT request an extra erased unifier or
post-fusion Dual condition. Those are deduced from source correctness
and the selected principal equation unifier. -/
structure DiagramOver.PrincipalPrefixResidualCarrier
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (Φ' : RawConstellation σ)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) where
  vertexLabel : Fin indices.vertexCount → Nat
  vertexDefined : ∀ v, Occurs Φ' (vertexLabel v)
  selectedRay : (e : Fin indices.edgeCount) → (side : Bool) →
    IndexedRay Φ'
      (vertexLabel
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e))
  prefixRays :
    ∀ e, ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      (selectedRay e false).value =
        Term.app (.colour pol f hf) argsL ∧
      (selectedRay e true).value =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f
  erasedProvenance :
    ∀ e side,
      Term.underlying (selectedRay e side).value =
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
          (selectedRay e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (selectedRay f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- Correctness supplies one common source Nat unifier after fusion.
Erased residual solvability is therefore PROVED rather than supplied.
All other fields carry actual provenance of the new source graph. -/
noncomputable def DiagramOver.PrincipalPrefixResidualCarrier.toCertificate
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.PrincipalPrefixResidualCarrier e₀ indices Φ' u)
    (hc : δ.correct2022) :
    δ.PrefixResidualCertificate e₀ indices Φ' := by
  let h := δ.principalContraction_reifiedRemainder_solvable hc e₀ u indices
  let η := Classical.choose h
  have hη := Classical.choose_spec h
  exact {
    vertexLabel := c.vertexLabel
    vertexDefined := c.vertexDefined
    selectedRay := c.selectedRay
    prefixRays := c.prefixRays
    erasedSolvable := by
      intro e
      refine ⟨η, ?_⟩
      have hl := c.erasedProvenance e false
      have hr := c.erasedProvenance e true
      rw [hl, hr]
      exact hη e
    reflectsOldPort := c.reflectsOldPort
  }

/-- Under source correctness, original ray injectivity and genuine
new-source provenance, this returns a REAL connected residual
dependency graph. No extra duality hypothesis, no extra erased
unification certificate, no colour-sensitive global witness. -/
noncomputable def DiagramOver.PrincipalPrefixResidualCarrier.toPresentedDiagram
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.PrincipalPrefixResidualCarrier e₀ indices Φ' u)
    (hc : δ.correct2022) (hi : DiagramRayInjective δ) :
    PresentedDiagram Φ' A :=
  (c.toCertificate hc).toPresentedDiagram hi

noncomputable def DiagramOver.PrincipalPrefixResidualCarrier.toDiagramOver
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.PrincipalPrefixResidualCarrier e₀ indices Φ' u)
    (hc : δ.correct2022) (hi : DiagramRayInjective δ) :
    DiagramOver (quotientOfRaw Φ') A :=
  (c.toCertificate hc).toDiagramOver hi

end TranscendentalSyntax.SourceStellar
