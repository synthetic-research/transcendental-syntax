import TranscendentalSyntax.CanonicalPortDecoder
import TranscendentalSyntax.RetainedEdgeCertifiedValues

/-!
# Genuine residual source rays carrying BOTH full values and exact old positions

This strengthens the value-only existential witnesses of PR #41.
Every constructed source IndexedRay has (1) the full substituted
original coloured ray, and (2) a canonical new port index which the
explicit finite-position decoder maps back to its original port.

Crucially, merely selecting an arbitrary source ray with the right
term value would NOT suffice in a star with duplicate ray terms.
The present proof uses the exact original-port survivor bijections,
including the single-star two-deletion self-loop case.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A retained edge end at a distinct-vertex selected fusion has an
actual source ray with its FULL old source value AND a certified
inverse source position. The recovered port is the literal original
graph-occurrence ray position, not a term-equivalence class. -/
theorem DiagramOver.nonloopRetainedRay_exists_traced
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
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
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward
          (δ.diagram.presentation.graph.contractVertex e₀
            (δ.portAtEdgeSide e.val side).vertex), r.index.val⟩ =
        some (δ.portAtEdgeSide e.val side) := by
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
    refine ⟨δ.nonloopCanonicalIndexedRay e₀ θ q, ?_, ?_⟩
    · calc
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
    · exact (δ.canonicalPortDecode_nonloopFusion e₀ indices hne q).trans
        (congrArg some hq)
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
      refine ⟨δ.nonloopCanonicalIndexedRay e₀ θ q, ?_, ?_⟩
      · calc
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
      · exact (δ.canonicalPortDecode_nonloopFusion e₀ indices hne q).trans
          (congrArg some hq)
    · have hc :
          δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
            .inl ⟨p.vertex, hs, ht⟩ := by
        simp [FiniteMultigraph.contractVertex, hs, ht]
      rw [hc]
      refine ⟨δ.expandedPortRay θ (δ.nonloopCanonicalRawStar e₀ θ)
        p (δ.edgeSide_portAvailable e.val side), ?_, ?_⟩
      · exact δ.expandedOldEdgeSideRay_value θ
          (δ.nonloopCanonicalRawStar e₀ θ) e.val side
      · exact δ.canonicalPortDecode_untouched e₀ indices
          ⟨p.vertex, hs, ht⟩ p.position

/-- A selected graph self-loop has one fused original occurrence,
not a duplicated two-star output; the same value+port certificate
holds for every retained linked edge endpoint. -/
theorem DiagramOver.loopRetainedRay_exists_traced
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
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
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward
          (δ.diagram.presentation.graph.contractVertex e₀
            (δ.portAtEdgeSide e.val side).vertex), r.index.val⟩ =
        some (δ.portAtEdgeSide e.val side) := by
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
    refine ⟨δ.loopCanonicalIndexedRay e₀ hloop θ q, ?_, ?_⟩
    · calc
        (δ.loopCanonicalIndexedRay e₀ hloop θ q).value =
            (δ.loopFusedRay e₀ hloop θ q).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
          δ.loopCanonicalIndexedRay_value e₀ hloop θ q
        _ = (ScopedTerm.subst θ
            (δ.oldEdgeSideScopedTerm e.val side)).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
          congrArg (fun t => t.toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
            (δ.loopFusedRay_matches_oldEdgeEnd
              e₀ hloop θ q e.val side hq)
    · exact (δ.canonicalPortDecode_loopFusion e₀ indices hloop q).trans
        (congrArg some hq)
  · have ht : p.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      intro h
      exact hs (h.trans hloop.symm)
    have hc :
        δ.diagram.presentation.graph.contractVertex e₀ p.vertex =
          .inl ⟨p.vertex, hs, ht⟩ := by
      simp [FiniteMultigraph.contractVertex, hs, ht]
    rw [hc]
    refine ⟨δ.expandedPortRay θ (δ.loopCanonicalRawStar e₀ hloop θ)
      p (δ.edgeSide_portAvailable e.val side), ?_, ?_⟩
    · exact δ.expandedOldEdgeSideRay_value θ
        (δ.loopCanonicalRawStar e₀ hloop θ) e.val side
    · exact δ.canonicalPortDecode_untouched e₀ indices
        ⟨p.vertex, hs, ht⟩ p.position

end TranscendentalSyntax.SourceStellar
