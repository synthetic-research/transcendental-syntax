import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.ContractionCarrierFreeRays

/-!
# Rays of the fused star

The rays of a contraction step's fused star, as indexed rays of the star at
index 0 of Φ+φ (`fusedStarIndexedRay`). Every end of a surviving edge at a
merged endpoint is a surviving position of the two merged stars, or of the
one star of a self-loop (`retainedEndpoint_is_nonloopSurvivor`,
`retainedEndpoint_is_loopSurvivor`), so it has such a ray.

This module merges `CanonicalSourceRayMembership`, `RetainedEdgeFusionMembership` (batch 4 of the
ownership blueprint, #123).
-/

/-!
## The fused star's rays in Φ+φ

The fused star sits at index 0 of the nondeleting Φ+φ (`withFusedStar`),
so each of its positions is an actual `IndexedRay` there, with its value
and position read off the star.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A real source ray of the nondeleting 2022 Φ+φ at the freshly
allocated fused source-star index zero. In particular, it is NOT a
ray of the artificial occurrence-expanded constellation. -/
def DiagramOver.fusedStarIndexedRay
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    IndexedRay (δ.withFusedStar fused) 0 where
  count := fused.1
  star := fused.2
  found := rfl
  index := j

@[simp] theorem DiagramOver.fusedStarIndexedRay_value
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    (δ.fusedStarIndexedRay fused j).value = fused.2 j := rfl

@[simp] theorem DiagramOver.fusedStarIndexedRay_position
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    (δ.fusedStarIndexedRay fused j).index.val = j.val := rfl

end TranscendentalSyntax.SourceStellar


/-!
## Every retained linked edge endpoint survives as a canonical fused port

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

end TranscendentalSyntax.SourceStellar
