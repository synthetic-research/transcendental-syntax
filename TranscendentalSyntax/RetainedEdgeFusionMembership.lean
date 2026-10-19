import TranscendentalSyntax.CanonicalSourceRayMembership
import TranscendentalSyntax.FusionFreePositionBridge
import TranscendentalSyntax.ContractionStarTerms

/-!
# Every retained linked edge endpoint survives as a canonical fused port

Earlier source lemmas established local-survivor positions for FREE
rays on a fused occurrence. But a contracted dependency graph must
reconnect the endpoints of surviving LINKED edges. This file proves
exactly that those endpoints are valid positions of the canonical
non-loop or loop fused star, using old ray-injectivity to exclude the
consumed ports and old source membership to establish finite bounds.

No extra source-duality or post-fusion equality premise is introduced.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Each surviving linked edge end at either endpoint of a
NON-LOOP selected edge has a genuine local survivor position in
the original fused-star index family. This includes a parallel old
edge, which becomes a graph self-loop after fusion. -/
theorem DiagramOver.retainedEndpoint_is_nonloopSurvivor
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (_hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool)
    (hv : (δ.portAtEdgeSide e.val side).vertex =
        δ.diagram.presentation.graph.source e₀ ∨
      (δ.portAtEdgeSide e.val side).vertex =
        δ.diagram.presentation.graph.target e₀) :
    δ.FusionLocalSurvivor e₀ (δ.portAtEdgeSide e.val side) := by
  let p := δ.portAtEdgeSide e.val side
  have ha : PortAvailable δ p := δ.edgeSide_portAvailable e.val side
  have hn : ¬ PortUsedBy δ p e₀ :=
    δ.residualEndpoint_ne_consumed hi e₀ e side
  rcases hv with hv | hv
  · refine Or.inl ⟨hv,
      δ.available_at_source_bound e₀ p ha hv, ?_⟩
    intro heq
    have hp : p = δ.diagram.presentation.leftPort e₀ :=
      rayPort_eq_parts p (δ.diagram.presentation.leftPort e₀) hv heq
    exact hn (Or.inl hp.symm)
  · refine Or.inr ⟨hv,
      δ.available_at_target_bound e₀ p ha hv, ?_⟩
    intro heq
    have hp : p = δ.diagram.presentation.rightPort e₀ :=
      rayPort_eq_parts p (δ.diagram.presentation.rightPort e₀) hv heq
    exact hn (Or.inr hp.symm)

/-- Every surviving edge endpoint at the selected non-loop vertices
has an actual ray of the NEW source constellation at index zero,
with a PROVEN original occurrence-port trace. The witness does not
collapse old parallel edges or equal syntactic ray contents. -/
theorem DiagramOver.retainedEndpoint_has_nonloopCanonicalRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool)
    (hv : (δ.portAtEdgeSide e.val side).vertex =
        δ.diagram.presentation.graph.source e₀ ∨
      (δ.portAtEdgeSide e.val side).vertex =
        δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = δ.portAtEdgeSide e.val side ∧
      (δ.nonloopCanonicalIndexedRay e₀ θ q).value =
        (δ.fusedStarRay e₀ θ q).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  obtain ⟨q, hq⟩ := δ.localSurvivor_has_position e₀ _
    (δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hne e side hv)
  exact ⟨q, hq, δ.nonloopCanonicalIndexedRay_value e₀ θ q⟩

/-- For a selected SELF-LOOP, a retained linked endpoint at its
single incident vertex cannot be either of the two removed ray
positions. It therefore has one valid source-ray index in the
canonical single-star fused inventory. -/
theorem DiagramOver.retainedEndpoint_is_loopSurvivor
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool)
    (hv : (δ.portAtEdgeSide e.val side).vertex =
      δ.diagram.presentation.graph.source e₀) :
    δ.LoopLocalSurvivor e₀ hloop
      (δ.portAtEdgeSide e.val side) := by
  let p := δ.portAtEdgeSide e.val side
  have ha : PortAvailable δ p := δ.edgeSide_portAvailable e.val side
  have hn : ¬ PortUsedBy δ p e₀ :=
    δ.residualEndpoint_ne_consumed hi e₀ e side
  refine ⟨hv, δ.available_at_source_bound e₀ p ha hv, ?_, ?_⟩
  · intro heq
    have hp : p = δ.diagram.presentation.leftPort e₀ :=
      rayPort_eq_parts p (δ.diagram.presentation.leftPort e₀) hv heq
    exact hn (Or.inl hp.symm)
  · intro heq
    have htarget : p.vertex =
        δ.diagram.presentation.graph.target e₀ := hv.trans hloop
    have hp : p = δ.diagram.presentation.rightPort e₀ :=
      rayPort_eq_parts p (δ.diagram.presentation.rightPort e₀)
        htarget heq
    exact hn (Or.inr hp.symm)

/-- Every retained edge end at the old self-loop vertex belongs to
the genuine canonical fused one-star source constellation. -/
theorem DiagramOver.retainedEndpoint_has_loopCanonicalRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool)
    (hv : (δ.portAtEdgeSide e.val side).vertex =
      δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q =
        δ.portAtEdgeSide e.val side ∧
      (δ.loopCanonicalIndexedRay e₀ hloop θ q).value =
        (δ.loopFusedRay e₀ hloop θ q).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  obtain ⟨q, hq⟩ := δ.loopLocalSurvivor_has_position e₀ hloop _
    (δ.retainedEndpoint_is_loopSurvivor hi e₀ hloop e side hv)
  exact ⟨q, hq, δ.loopCanonicalIndexedRay_value e₀ hloop θ q⟩

end TranscendentalSyntax.SourceStellar
