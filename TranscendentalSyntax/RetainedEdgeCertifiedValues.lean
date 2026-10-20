import TranscendentalSyntax.RetainedEdgeOldRayValues
import TranscendentalSyntax.CanonicalResidualConstellation
import TranscendentalSyntax.CanonicalResidualVertexLabels
import TranscendentalSyntax.RetainedEdgeFusionMembership

/-!
# Full-colour VALUE-CERTIFIED source membership for every surviving link

Each canonical fused ray was already an actual source IndexedRay;
each edge end was already routable into the occurrence-expanded
constellation. Here we strengthen the existence theorem: every
retained edge end admits an actual source IndexedRay whose complete
coloured value is the exact old edge-end ray after the mathematical
substitution and occurrence-scope reification.

No subjective or ordinary erasure is used to construct or certify
the source ray. This theorem works with ANY scoped substitution and
both the non-loop and self-loop canonical fused star construction.

The chosen ray's original POSITION provenance will be needed to
establish cross-branch port reflection; equality of coloured values
alone is not an acceptable replacement for ray-position equality.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- At an old linked edge end, the individually substituted occurrence
source star contains exactly the fully coloured reified old edge term. -/
theorem DiagramOver.expandedOldEdgeSideRay_value
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.expandedPortRay θ fused
      (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm e side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.expandedPortRay_value θ fused
    (δ.portAtEdgeSide e side)
    (δ.edgeSide_portAvailable e side)
    (δ.oldEdgeSideIndexedRay e side)
    (δ.oldEdgeSideIndexedRay_position e side)

/-- Every retained endpoint under non-loop fusion has an actual new
IndexedRay AND a proof its FULL coloured value equals the substituted,
reified old linked source term. Works also for a surviving parallel
link whose two ends now both map to fused source index 0. -/
theorem DiagramOver.nonloopRetainedRay_exists_with_value
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    ∃ r : IndexedRay
        (δ.occurrenceExpandedConstellation θ
          (δ.nonloopCanonicalRawStar e₀ θ))
        (δ.occurrenceContractedVertexLabel e₀
          (δ.diagram.presentation.graph.contractVertex e₀
            (δ.portAtEdgeSide e.val side).vertex)),
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e.val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let p := δ.portAtEdgeSide e.val side
  by_cases hs : p.vertex = δ.diagram.presentation.graph.source e₀
  · have hp := δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hne
        e side (Or.inl hs)
    let q := Classical.choose (δ.localSurvivor_has_position e₀ p hp)
    have hq : δ.fusedStarOriginalPort e₀ q = p :=
      Classical.choose_spec (δ.localSurvivor_has_position e₀ p hp)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inr () := by
      rw [hs]
      exact δ.diagram.presentation.graph.contractVertex_source e₀
    rw [hc]
    refine ⟨δ.nonloopCanonicalIndexedRay e₀ θ q, ?_⟩
    calc
      (δ.nonloopCanonicalIndexedRay e₀ θ q).value =
          (δ.fusedStarRay e₀ θ q).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
        δ.nonloopCanonicalIndexedRay_value e₀ θ q
      _ = (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e.val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
        congrArg (fun t => t.toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
          (δ.fusedStarRay_matches_oldEdgeEnd e₀ θ q e.val side hq)
  · by_cases ht : p.vertex = δ.diagram.presentation.graph.target e₀
    · have hp := δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hne
          e side (Or.inr ht)
      let q := Classical.choose (δ.localSurvivor_has_position e₀ p hp)
      have hq : δ.fusedStarOriginalPort e₀ q = p :=
        Classical.choose_spec (δ.localSurvivor_has_position e₀ p hp)
      have hc :
          δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
            .inr () := by
        rw [ht]
        exact δ.diagram.presentation.graph.contractVertex_target e₀
      rw [hc]
      refine ⟨δ.nonloopCanonicalIndexedRay e₀ θ q, ?_⟩
      calc
        (δ.nonloopCanonicalIndexedRay e₀ θ q).value =
            (δ.fusedStarRay e₀ θ q).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
          δ.nonloopCanonicalIndexedRay_value e₀ θ q
        _ = (ScopedTerm.subst θ
            (δ.oldEdgeSideScopedTerm e.val side)).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
          congrArg (fun t => t.toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
            (δ.fusedStarRay_matches_oldEdgeEnd e₀ θ q e.val side hq)
    · have hc :
          δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
            .inl ⟨p.vertex, hs, ht⟩ := by
        simp [FiniteMultigraph.contractVertex, hs, ht]
      rw [hc]
      refine ⟨δ.expandedPortRay θ (δ.nonloopCanonicalRawStar e₀ θ)
        p (δ.edgeSide_portAvailable e.val side), ?_⟩
      exact δ.expandedOldEdgeSideRay_value θ
        (δ.nonloopCanonicalRawStar e₀ θ) e.val side

/-- A selected self-loop contracts exactly one original star and
leaves the other occurrences independent; in both cases every
remaining linked endpoint has the correct complete coloured source
value after substitution. -/
theorem DiagramOver.loopRetainedRay_exists_with_value
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    ∃ r : IndexedRay
        (δ.occurrenceExpandedConstellation θ
          (δ.loopCanonicalRawStar e₀ hloop θ))
        (δ.occurrenceContractedVertexLabel e₀
          (δ.diagram.presentation.graph.contractVertex e₀
            (δ.portAtEdgeSide e.val side).vertex)),
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e.val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let p := δ.portAtEdgeSide e.val side
  by_cases hs : p.vertex = δ.diagram.presentation.graph.source e₀
  · have hp := δ.retainedEndpoint_is_loopSurvivor hi e₀ hloop e side hs
    let q := Classical.choose (δ.loopLocalSurvivor_has_position e₀ hloop p hp)
    have hq : δ.loopFusedOriginalPort e₀ hloop q = p :=
      Classical.choose_spec
        (δ.loopLocalSurvivor_has_position e₀ hloop p hp)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inr () := by
      rw [hs]
      exact δ.diagram.presentation.graph.contractVertex_source e₀
    rw [hc]
    refine ⟨δ.loopCanonicalIndexedRay e₀ hloop θ q, ?_⟩
    calc
      (δ.loopCanonicalIndexedRay e₀ hloop θ q).value =
          (δ.loopFusedRay e₀ hloop θ q).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
        δ.loopCanonicalIndexedRay_value e₀ hloop θ q
      _ = (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e.val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
        congrArg (fun t => t.toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
          (δ.loopFusedRay_matches_oldEdgeEnd e₀ hloop θ q e.val side hq)
  · have ht : p.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      intro he
      exact hs (he.trans hloop.symm)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inl ⟨p.vertex, hs, ht⟩ := by
      simp [FiniteMultigraph.contractVertex, hs, ht]
    rw [hc]
    refine ⟨δ.expandedPortRay θ (δ.loopCanonicalRawStar e₀ hloop θ)
      p (δ.edgeSide_portAvailable e.val side), ?_⟩
    exact δ.expandedOldEdgeSideRay_value θ
      (δ.loopCanonicalRawStar e₀ hloop θ) e.val side

/-- The full contraction reindexing transports the source-value
certificate to EVERY end of the new graph. Both branches (non-loop
and loop) are internal, and the source index is precisely the
canonical new vertex source label constructed in PR #40. -/
theorem DiagramOver.canonicalRetainedRay_exists_with_value
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount)
    (side : Bool) :
    ∃ r : IndexedRay
        (δ.canonicalResidualConstellation e₀ θ)
        (δ.canonicalResidualVertexLabel e₀ indices
          (if side then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e)),
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  have hv := δ.retainedEdge_newVertex_eq e₀ indices e side
  unfold DiagramOver.canonicalResidualVertexLabel
  rw [hv]
  unfold DiagramOver.canonicalResidualConstellation
    DiagramOver.canonicalResidualRawStar
  by_cases hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀
  · have hF :
        (if h : δ.diagram.presentation.graph.source e₀ =
            δ.diagram.presentation.graph.target e₀ then
          δ.loopCanonicalRawStar e₀ h θ
         else δ.nonloopCanonicalRawStar e₀ θ) =
            δ.loopCanonicalRawStar e₀ hloop θ := by
      simp [hloop]
    rw [hF]
    exact δ.loopRetainedRay_exists_with_value hi e₀ hloop θ
      (indices.edge.forward e) side
  · have hF :
        (if h : δ.diagram.presentation.graph.source e₀ =
            δ.diagram.presentation.graph.target e₀ then
          δ.loopCanonicalRawStar e₀ h θ
         else δ.nonloopCanonicalRawStar e₀ θ) =
            δ.nonloopCanonicalRawStar e₀ θ := by
      simp [hloop]
    rw [hF]
    exact δ.nonloopRetainedRay_exists_with_value hi e₀ hloop θ
      (indices.edge.forward e) side

/-- A genuine source IndexedRay selected *from the mathematically
certified existence theorem*, with full coloured old-edge provenance.
The original-ray index still needs port-reflection, not equality
of (possibly duplicate) source ray term values. -/
noncomputable def DiagramOver.canonicalValueCertifiedRetainedRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    IndexedRay (δ.canonicalResidualConstellation e₀ θ)
      (δ.canonicalResidualVertexLabel e₀ indices
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e)) :=
  Classical.choose
    (δ.canonicalRetainedRay_exists_with_value hi e₀ indices θ e side)

/-- The certified source ray always denotes the fully coloured,
substituted and scope-reified ORIGINAL linked edge-end source ray,
not merely a unifiable underlying term. -/
theorem DiagramOver.canonicalValueCertifiedRetainedRay_value
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount)
    (side : Bool) :
    (δ.canonicalValueCertifiedRetainedRay hi e₀ indices θ e side).value =
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm
          (indices.edge.forward e).val side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  Classical.choose_spec
    (δ.canonicalRetainedRay_exists_with_value hi e₀ indices θ e side)

end TranscendentalSyntax.SourceStellar
