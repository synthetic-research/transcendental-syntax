import TranscendentalSyntax.SourceInstanceDiagramTransport
import TranscendentalSyntax.Paper2022LinkedPortObstruction
import TranscendentalSyntax.CanonicalTracedRetainedRays

/-!
# Old-template rays instantiate to the canonical objective residual rays

This is the concrete term bridge required for transporting a residual
link back into the 2022 nondeleting Phi + phi source inventory.

The old template ray is an ACTUAL source IndexedRay at original source
index and finite position. Its substituted occurrence instance agrees
exactly with the retained ray in the occurrence-expanded construction.

This theorem holds for arbitrary scoped substitutions; there is no
assumed raw-star equality or coherent alpha-renaming.

It does not yet construct all the finite source rays of the final
contracted *paper-style* graph, or discharge residual correctness.
-/
namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The chosen old template ray becomes the canonical expanded
old-occurrence ray by an explicit SOURCE substitution. The right side
has the unchanged raw old-template ray of the literal 2022 Phi + phi
summand (not an invented substituted source member). -/
theorem DiagramOver.paper2022_oldRay_expanded_instance
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) :
    (δ.expandedPortRay θ fused (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
    Term.subst
      (fun x => (θ (δ.portAtEdgeSide e side).vertex x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
      (δ.paper2022OldEdgeSideRay fused e side).value := by
  rw [δ.expandedOldEdgeSideRay_value θ fused e side]
  change
    (ScopedTerm.subst θ
      (ScopedTerm.fromTerm (δ.portAtEdgeSide e side).vertex
        (δ.oldEdgeSideIndexedRay e side).value)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
      Term.subst
        (fun x => (θ (δ.portAtEdgeSide e side).vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.oldEdgeSideIndexedRay e side).value
  exact SourceDualDescent.toSource_subst_fromTerm _ θ _ _

/-- Concrete retained-link endpoint source value is a substitution
instance of a REAL old-template ray in the 2022 Phi + phi inventory.
This holds for any residual linked edge end (fused or untouched), any
original graph loop or parallel edge, and any scoped substitution.
The destination source ray is still in the occurrence-expanded family;
its descent to the 2022 inventory is a separate construction. -/
theorem DiagramOver.canonicalTracedRetainedRay_oldTemplate_instance
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    (δ.canonicalTracedRetainedRay hi e₀ indices θ e side).value =
      Term.subst
        (fun x => (θ
          (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex x
            ).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.paper2022OldEdgeSideRay
          (δ.canonicalResidualRawStar e₀ θ)
          (indices.edge.forward e).val side).value := by
  rw [δ.canonicalTracedRetainedRay_value]
  change
    (ScopedTerm.subst θ
      (ScopedTerm.fromTerm
        (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex
        (δ.oldEdgeSideIndexedRay (indices.edge.forward e).val side).value)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
      Term.subst
        (fun x => (θ
          (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.oldEdgeSideIndexedRay (indices.edge.forward e).val side).value
  exact SourceDualDescent.toSource_subst_fromTerm _ θ _ _

end TranscendentalSyntax.SourceStellar
