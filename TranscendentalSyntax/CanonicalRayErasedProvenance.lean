import TranscendentalSyntax.RetainedEdgeCertifiedValues
import TranscendentalSyntax.PrincipalPrefixSourcePreservation

/-!
# Principal source erasure is a THEOREM for every value-certified ray

Merged PR #40's CanonicalPrefixResidualObligations conservatively
requested a source erased-provenance witness. Here it is supplied by
the actual existence of an IndexedRay whose complete coloured value
is the reified substituted old linked endpoint (proved in the
preceding module), together with principal substitution plainness.

The proof never assumes that two leftover equations are *equal* at
the selected MGU: correctness only gives common remaining solvability,
as established in PR #38.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The old source edge-end ScopedTerm agrees definitionally with
the original edge's exact source/target occurrence and fully coloured
indexed source ray, for both ends of any old graph loop. -/
theorem DiagramOver.oldEdgeSideScopedTerm_eq
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    δ.oldEdgeSideScopedTerm e side =
      if side then
        ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
          (δ.diagram.presentation.map.edge e).right.value
      else
        ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
          (δ.diagram.presentation.map.edge e).left.value := by
  cases side <;> rfl

/-- When the selected unifier is mathematically principal, the
fully coloured new source ray's ERASED value is exactly the
reified old underlying edge-equation endpoint after that unifier.
This is now a proved conclusion, not source data supplied by callers. -/
theorem DiagramOver.principal_certifiedRetainedRay_erasedProvenance
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin indices.edgeCount)
    (side : Bool) :
    Term.underlying
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
        u.substitution e side).value =
        (if side then
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).rhs
         else
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).lhs).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  rw [δ.canonicalValueCertifiedRetainedRay_value]
  rw [δ.oldEdgeSideScopedTerm_eq]
  exact δ.principal_oldEdgeSide_erasedProvenance e₀ u
    (indices.edge.forward e).val side

end TranscendentalSyntax.SourceStellar
