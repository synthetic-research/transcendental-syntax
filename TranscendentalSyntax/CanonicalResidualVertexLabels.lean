import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.ContractionReindex
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Source labels of the contracted vertices

The source vertex of a retained edge in the contracted graph is
either the new fused vertex (source index 0) or an untouched old
occurrence (new source index old_vertex+1). In both branches the
post-contraction source constellation is the occurrence-expanded
candidate; old ambient templates retain their separate offset.

`canonicalResidualVertexLabel` gives each new vertex its source label,
and `retainedEdge_newVertex_eq` locates the new vertex of every retained
edge end. The routed source rays that used to live here were retired in
#89. The traced rays of `CanonicalTracedRetainedRays` replace them and
carry the port guarantees (see the ownership blueprint, §6).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The source label used for the source- and target-vertex images of
the canonical graph contraction. Its validity follows from the
existing occurrence-expanded constellation theorem. -/
def DiagramOver.canonicalResidualVertexLabel
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀) :
    Fin indices.vertexCount → Nat :=
  fun v => δ.occurrenceContractedVertexLabel e₀
    (indices.vertex.forward v)

/-- Every newly Fin-numbered graph vertex denotes an ACTUAL
source star in the occurrence-expanded constellation: the fused
star at 0 or the correctly substituted old occurrence's own star. -/
theorem DiagramOver.canonicalResidualVertexLabel_defined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) :
    ∀ v : Fin indices.vertexCount,
      Occurs (δ.occurrenceExpandedConstellation θ fused)
        (δ.canonicalResidualVertexLabel e₀ indices v) := by
  intro v
  exact δ.occurrenceContractedVertex_defined e₀ θ fused
    (indices.vertex.forward v)

/-- The graph's exact surviving edge-index bijection identifies the
endpoint's new contracted vertex with contraction of its ORIGINAL
source ray port. This is the bridge from old-port-based routing to
new graph homomorphism edge endpoints. -/
theorem DiagramOver.retainedEdge_newVertex_eq
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (e : Fin indices.edgeCount) (side : Bool) :
    indices.vertex.forward
      (if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e) =
      δ.diagram.presentation.graph.contractVertex e₀
        (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex := by
  cases side with
  | false =>
      change indices.vertex.forward
        (indices.vertex.backward
          (δ.diagram.presentation.graph.contractedSource e₀
            (indices.edge.forward e))) =
        δ.diagram.presentation.graph.contractedSource e₀
          (indices.edge.forward e)
      exact indices.vertex.rightInv _
  | true =>
      change indices.vertex.forward
        (indices.vertex.backward
          (δ.diagram.presentation.graph.contractedTarget e₀
            (indices.edge.forward e))) =
        δ.diagram.presentation.graph.contractedTarget e₀
          (indices.edge.forward e)
      exact indices.vertex.rightInv _

end TranscendentalSyntax.SourceStellar
