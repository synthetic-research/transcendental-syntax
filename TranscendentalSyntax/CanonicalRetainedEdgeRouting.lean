import TranscendentalSyntax.RetainedEdgeFusionMembership
import TranscendentalSyntax.ContractionFinIndexTotal

/-!
# Route every retained linked edge endpoint into an actual source star

The source vertex of a retained edge in the contracted graph is
either the new fused vertex (source index 0) or an untouched old
occurrence (new source index old_vertex+1). In both branches the
post-contraction source constellation is the occurrence-expanded
candidate; old ambient templates retain their separate offset.

This file builds genuine IndexedRay membership for EVERY surviving
edge endpoint, without asking the caller to supply a new port or its
source-star membership. The source is a selected-math-substitution,
ray-injective old diagram, and a canonical graph contraction.

Two local fusion cases are necessary: a selected non-loop fuses two
old stars; a selected self-loop removes two positions from one star.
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

/-- In the NON-LOOP case, each retained edge endpoint routes to a
real source IndexedRay in either the canonical two-star fused
source star or the occurrence-specific, substituted untouched star.

The selected edge's port exclusion is a theorem of old ray injectivity,
not an extra hypothesis on individual edge ends. -/
noncomputable def DiagramOver.nonloopRetainedSourceRayAtOldPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    IndexedRay
      (δ.occurrenceExpandedConstellation θ
        (δ.nonloopCanonicalRawStar e₀ θ))
      (δ.occurrenceContractedVertexLabel e₀
        (δ.diagram.presentation.graph.contractVertex e₀
          (δ.portAtEdgeSide e.val side).vertex)) := by
  classical
  let p := δ.portAtEdgeSide e.val side
  by_cases hs : p.vertex = δ.diagram.presentation.graph.source e₀
  · have hp : δ.FusionLocalSurvivor e₀ p :=
      δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hne e side (Or.inl hs)
    let q := Classical.choose (δ.localSurvivor_has_position e₀ p hp)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inr () := by
      rw [hs]
      exact δ.diagram.presentation.graph.contractVertex_source e₀
    rw [hc]
    exact δ.nonloopCanonicalIndexedRay e₀ θ q
  · by_cases ht : p.vertex = δ.diagram.presentation.graph.target e₀
    · have hp : δ.FusionLocalSurvivor e₀ p :=
        δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hne e side (Or.inr ht)
      let q := Classical.choose (δ.localSurvivor_has_position e₀ p hp)
      have hc :
          δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
            .inr () := by
        rw [ht]
        exact δ.diagram.presentation.graph.contractVertex_target e₀
      rw [hc]
      exact δ.nonloopCanonicalIndexedRay e₀ θ q
    · exact
        (show IndexedRay
          (δ.occurrenceExpandedConstellation θ
            (δ.nonloopCanonicalRawStar e₀ θ))
          (δ.occurrenceContractedVertexLabel e₀
            (δ.diagram.presentation.graph.contractVertex e₀ p.vertex)) from
          by
            simpa [DiagramOver.occurrenceContractedVertexLabel,
              FiniteMultigraph.contractVertex, hs, ht] using
              (δ.expandedPortRay θ (δ.nonloopCanonicalRawStar e₀ θ)
                p (δ.edgeSide_portAvailable e.val side)))

/-- In the selected SELF-LOOP case, the single fused source star
removes exactly two positions of one original occurrence.
Every other old occurrence has its own separately substituted star. -/
noncomputable def DiagramOver.loopRetainedSourceRayAtOldPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    IndexedRay
      (δ.occurrenceExpandedConstellation θ
        (δ.loopCanonicalRawStar e₀ hloop θ))
      (δ.occurrenceContractedVertexLabel e₀
        (δ.diagram.presentation.graph.contractVertex e₀
          (δ.portAtEdgeSide e.val side).vertex)) := by
  classical
  let p := δ.portAtEdgeSide e.val side
  by_cases hs : p.vertex = δ.diagram.presentation.graph.source e₀
  · have hp : δ.LoopLocalSurvivor e₀ hloop p :=
      δ.retainedEndpoint_is_loopSurvivor hi e₀ hloop e side hs
    let q := Classical.choose
      (δ.loopLocalSurvivor_has_position e₀ hloop p hp)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inr () := by
      rw [hs]
      exact δ.diagram.presentation.graph.contractVertex_source e₀
    rw [hc]
    exact δ.loopCanonicalIndexedRay e₀ hloop θ q
  · have ht : p.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      intro he
      exact hs (he.trans hloop.symm)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inl ⟨p.vertex, hs, ht⟩ := by
      simp [FiniteMultigraph.contractVertex, hs, ht]
    rw [hc]
    exact δ.expandedPortRay θ (δ.loopCanonicalRawStar e₀ hloop θ)
      p (δ.edgeSide_portAvailable e.val side)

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

/-- Every NEW graph edge end now has an actual IndexedRay in the new
source constellation at precisely its new graph-vertex source label,
for both loop and non-loop contraction. No arbitrary source-index,
new-ray or edge-end membership witness is required. -/
noncomputable def DiagramOver.canonicalRetainedSourceRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    IndexedRay
      (δ.occurrenceExpandedConstellation θ
        (if hloop : δ.diagram.presentation.graph.source e₀ =
            δ.diagram.presentation.graph.target e₀ then
          δ.loopCanonicalRawStar e₀ hloop θ
         else δ.nonloopCanonicalRawStar e₀ θ))
      (δ.canonicalResidualVertexLabel e₀ indices
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e)) := by
  classical
  have hv := δ.retainedEdge_newVertex_eq e₀ indices e side
  unfold DiagramOver.canonicalResidualVertexLabel
  rw [hv]
  split
  next hloop =>
    exact δ.loopRetainedSourceRayAtOldPort hi e₀ hloop θ
      (indices.edge.forward e) side
  next hne =>
    exact δ.nonloopRetainedSourceRayAtOldPort hi e₀ hne θ
      (indices.edge.forward e) side

end TranscendentalSyntax.SourceStellar
