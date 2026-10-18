import TranscendentalSyntax.FusionSourceRayBridge
import TranscendentalSyntax.FusionLoop

/-!
# Free occurrence rays have unique positions in the actual fused star

ContractionFreePortIso tracks OLD occurrence identities on the
contracted carrier; FusionStar and FusionLoop separately enumerate
the surviving positions of the NEW fused vertex. These theorems
connect the two inventories without identifying ray term values,
assuming a selected port is ray-free only if its own occurrence/position
is truly unused by every edge.

This is a positional theorem. No unjustified post-substitution Dual
witness for residual links is asserted.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

private theorem DiagramOver.freePort_not_leftEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.leftPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inl h⟩

private theorem DiagramOver.freePort_not_rightEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.rightPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inr h⟩

/-- Real raw-star membership shows that an arbitrary available old ray
at the selected edge's source vertex is in-bounds of the actual left
source star, even if source template names repeat elsewhere. -/
private theorem DiagramOver.available_at_source_bound
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : RayPort δ.diagram.presentation.graph)
    (ha : PortAvailable δ p)
    (hv : p.vertex = δ.diagram.presentation.graph.source e₀) :
    p.position < (δ.diagram.presentation.map.edge e₀).left.count := by
  let left := (δ.diagram.presentation.map.edge e₀).left
  have hidx :
      δ.diagram.presentation.map.vertex p.vertex = (δ.diagram.presentation.map.edge e₀).source := by
    calc
      δ.diagram.presentation.map.vertex p.vertex =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀) :=
        congrArg δ.diagram.presentation.map.vertex hv
      _ = (δ.diagram.presentation.map.edge e₀).source :=
        (δ.diagram.presentation.map.preservesSource e₀).symm
  have hstar : (δ.occurrenceRawStar p.vertex).1 = left.count := by
    have heq : some (δ.occurrenceRawStar p.vertex) =
        some (⟨left.count, left.star⟩ : RawStar σ) := by
      calc
        some (δ.occurrenceRawStar p.vertex) =
          δ.raw (δ.diagram.presentation.map.vertex p.vertex) :=
          (δ.occurrenceRawStar_found p.vertex).symm
        _ = δ.raw (δ.diagram.presentation.map.edge e₀).source := congrArg δ.raw hidx
        _ = some (⟨left.count, left.star⟩ : RawStar σ) :=
          left.found
    exact congrArg Sigma.fst (Option.some.inj heq)
  rw [← hstar]
  exact δ.port_lt_occurrenceRawStar p ha

/-- Symmetric valid finite-position bound on the selected right star. -/
private theorem DiagramOver.available_at_target_bound
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : RayPort δ.diagram.presentation.graph)
    (ha : PortAvailable δ p)
    (hv : p.vertex = δ.diagram.presentation.graph.target e₀) :
    p.position < (δ.diagram.presentation.map.edge e₀).right.count := by
  let right := (δ.diagram.presentation.map.edge e₀).right
  have hidx :
      δ.diagram.presentation.map.vertex p.vertex = (δ.diagram.presentation.map.edge e₀).target := by
    calc
      δ.diagram.presentation.map.vertex p.vertex =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀) :=
        congrArg δ.diagram.presentation.map.vertex hv
      _ = (δ.diagram.presentation.map.edge e₀).target :=
        (δ.diagram.presentation.map.preservesTarget e₀).symm
  have hstar : (δ.occurrenceRawStar p.vertex).1 = right.count := by
    have heq : some (δ.occurrenceRawStar p.vertex) =
        some (⟨right.count, right.star⟩ : RawStar σ) := by
      calc
        some (δ.occurrenceRawStar p.vertex) =
          δ.raw (δ.diagram.presentation.map.vertex p.vertex) :=
          (δ.occurrenceRawStar_found p.vertex).symm
        _ = δ.raw (δ.diagram.presentation.map.edge e₀).target := congrArg δ.raw hidx
        _ = some (⟨right.count, right.star⟩ : RawStar σ) :=
          right.found
    exact congrArg Sigma.fst (Option.some.inj heq)
  rw [← hstar]
  exact δ.port_lt_occurrenceRawStar p ha

/-- Every free ray on either selected endpoint of a NON-LOOP edge is
one of the local survivor positions of the two input source stars. -/
theorem DiagramOver.freeEndpoint_is_nonloopSurvivor
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (_hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    δ.FusionLocalSurvivor e₀ p.val := by
  rcases hv with hv | hv
  · refine Or.inl ⟨hv,
        δ.available_at_source_bound e₀ p.val p.property.1 hv, ?_⟩
    intro heq
    apply δ.freePort_not_leftEnd e₀ p
    cases p.val with
    | mk v pos =>
      change v = δ.diagram.presentation.graph.source e₀ at hv
      change pos = (δ.diagram.presentation.map.edge e₀).left.index.val at heq
      cases hv
      cases heq
      rfl
  · refine Or.inr ⟨hv,
        δ.available_at_target_bound e₀ p.val p.property.1 hv, ?_⟩
    intro heq
    apply δ.freePort_not_rightEnd e₀ p
    cases p.val with
    | mk v pos =>
      change v = δ.diagram.presentation.graph.target e₀ at hv
      change pos = (δ.diagram.presentation.map.edge e₀).right.index.val at heq
      cases hv
      cases heq
      rfl

/-- The canonical non-loop fused star has EXACTLY ONE new position
for any original free ray on either consumed edge endpoint. -/
theorem DiagramOver.freeEndpoint_unique_nonloopFusionPosition
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      ∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q := by
  exact (δ.fusionLocalSurvivor_iff_unique_position e₀ hne p.val).mp
    (δ.freeEndpoint_is_nonloopSurvivor e₀ hne p hv)

/-- Every old free ray on the vertex of a selected SELF-LOOP is a
surviving single-star position: neither selected occurrence position
is ever free. -/
theorem DiagramOver.freeLoopEndpoint_is_loopSurvivor
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    δ.LoopLocalSurvivor e₀ hloop p.val := by
  refine ⟨hv, δ.available_at_source_bound e₀ p.val p.property.1 hv,
    ?_, ?_⟩
  · intro heq
    apply δ.freePort_not_leftEnd e₀ p
    cases p.val with
    | mk v pos =>
      change v = δ.diagram.presentation.graph.source e₀ at hv
      change pos = (δ.diagram.presentation.map.edge e₀).left.index.val at heq
      cases hv
      cases heq
      rfl
  · intro heq
    apply δ.freePort_not_rightEnd e₀ p
    cases p.val with
    | mk v pos =>
      change v = δ.diagram.presentation.graph.source e₀ at hv
      change pos = (δ.loopRightPosition e₀ hloop).val at heq
      have hr : (δ.loopRightPosition e₀ hloop).val =
          (δ.diagram.presentation.map.edge e₀).right.index.val := rfl
      rw [hr] at heq
      cases hv
      cases hloop
      cases heq
      rfl

/-- The canonical loop-fused star also retains exactly one new
position for each originally free ray on the fused vertex. -/
theorem DiagramOver.freeLoopEndpoint_uniqueFusionPosition
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      ∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q := by
  obtain ⟨q, hq⟩ := δ.loopLocalSurvivor_has_position e₀ hloop p.val
    (δ.freeLoopEndpoint_is_loopSurvivor e₀ hloop p hv)
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  apply δ.loopFusedOriginalPort_injective e₀ hloop
  exact hq'.trans hq.symm

end TranscendentalSyntax.SourceStellar
