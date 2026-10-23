import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.FusionStar
import TranscendentalSyntax.FusionCanonical

/-!
# Free rays at the fused endpoints of a contraction step

Free rays at a fused endpoint have unique positions in the fused star, and
their values there are the substituted old values. The free ports of the
step's diagram over Φ+φ, and their bijection with the old ones, are in
`ContractionFreePorts`.

This module merges `ContractionStarTerms`, `FusionFreePositionBridge`, `FusionFreeRayValues`, `FusionFreeRayNaturality`, `FusionSourceRayBridge` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
the merge left their declarations unchanged.
-/

/-!
## Edge ends are available ray ports

Every available old ray position identifies one actual ray from the
chosen raw representative of the quotient source constellation
(`rawRayAtAvailablePort`). Every end of an old edge is such a position
(`edgeSide_portAvailable`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Every original linked edge end is a *real* source ray. This
reuses the original dependency-edge's indexed ray witness; it is not an
extra condition invented for the contracted graph. -/
theorem DiagramOver.edgeSide_portAvailable
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    PortAvailable δ (δ.portAtEdgeSide e side) := by
  cases side with
  | false =>
      change PortAvailable δ (δ.diagram.presentation.leftPort e)
      let r := (δ.diagram.presentation.map.edge e).left
      let i := δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e)
      have hs : δ.raw i = some (⟨r.count, r.star⟩ : RawStar σ) := by
        change δ.raw (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e)) =
          some (⟨r.count, r.star⟩ : RawStar σ)
        rw [← δ.diagram.presentation.map.preservesSource e]
        exact r.found
      have hq : Ψ i = some (alphaClassOfRaw
          (⟨r.count, r.star⟩ : RawStar σ)) := by
        have hx : quotientOfRaw δ.raw i = some (alphaClassOfRaw
            (⟨r.count, r.star⟩ : RawStar σ)) := by
          simp [quotientOfRaw, hs]
        exact (congrArg (fun f : Constellation σ => f i)
          δ.identifies).symm.trans hx
      exact ⟨alphaClassOfRaw ⟨r.count, r.star⟩, hq,
        r.index.isLt⟩
  | true =>
      change PortAvailable δ (δ.diagram.presentation.rightPort e)
      let r := (δ.diagram.presentation.map.edge e).right
      let i := δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e)
      have hs : δ.raw i = some (⟨r.count, r.star⟩ : RawStar σ) := by
        change δ.raw (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e)) =
          some (⟨r.count, r.star⟩ : RawStar σ)
        rw [← δ.diagram.presentation.map.preservesTarget e]
        exact r.found
      have hq : Ψ i = some (alphaClassOfRaw
          (⟨r.count, r.star⟩ : RawStar σ)) := by
        have hx : quotientOfRaw δ.raw i = some (alphaClassOfRaw
            (⟨r.count, r.star⟩ : RawStar σ)) := by
          simp [quotientOfRaw, hs]
        exact (congrArg (fun f : Constellation σ => f i)
          δ.identifies).symm.trans hx
      exact ⟨alphaClassOfRaw ⟨r.count, r.star⟩, hq,
        r.index.isLt⟩

end TranscendentalSyntax.SourceStellar


/-!
## Free occurrence rays have unique positions in the actual fused star

FusionStar and FusionLoop enumerate the surviving positions of the NEW
fused vertex. These theorems place each OLD free ray occurrence at a
selected endpoint among them, without identifying ray term values,
assuming a selected port is ray-free only if its own occurrence/position
is truly unused by every edge.

This is a positional theorem. No unjustified post-substitution Dual
witness for residual links is asserted.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

theorem rayPort_eq_parts
    {g : FiniteMultigraph} (p q : RayPort g)
    (hv : p.vertex = q.vertex)
    (hj : p.position = q.position) : p = q := by
  cases p with
  | mk v j =>
    cases q with
    | mk w k =>
      cases hv
      cases hj
      rfl

private theorem DiagramOver.freePort_not_leftEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.leftPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inl h.symm⟩

private theorem DiagramOver.freePort_not_rightEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.rightPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inr h.symm⟩

/-- Real raw-star membership shows that an arbitrary available old ray
at the selected edge's source vertex is in-bounds of the actual left
source star, even if source template names repeat elsewhere. -/
theorem DiagramOver.available_at_source_bound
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
theorem DiagramOver.available_at_target_bound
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
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.leftPort e₀) hv heq
  · refine Or.inr ⟨hv,
        δ.available_at_target_bound e₀ p.val p.property.1 hv, ?_⟩
    intro heq
    apply δ.freePort_not_rightEnd e₀ p
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.rightPort e₀) hv heq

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
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.leftPort e₀) hv heq
  · intro heq
    apply δ.freePort_not_rightEnd e₀ p
    have hvRight : p.val.vertex =
        δ.diagram.presentation.graph.target e₀ :=
      hv.trans hloop
    have hpRight : p.val.position =
        (δ.diagram.presentation.rightPort e₀).position := by
      change p.val.position =
        (δ.diagram.presentation.map.edge e₀).right.index.val
      exact heq
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.rightPort e₀) hvRight hpRight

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


/-!
## Actualised coloured value at the NEW canonical fused-star position

The previous section gives the unique position in the fused-star
inventory of each free ray at a selected edge endpoint. Here we connect
it, through substitution and source reification, to the actual RawStar
at the NEW fused vertex, not to an untouched old occurrence's star.

Both distinct-vertex and self-loop fusion are handled, without
assuming that any residual edge preserves the source Dual judgment.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Read the same fully coloured source ray at a non-loop fused
position as at the original free ray occurrence. The selected edge
supplies its source-star membership proof even if the source-star
template occurs elsewhere in the diagram. -/
private theorem DiagramOver.nonloopFusedRay_freeTerm
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀)
    (hf : FreePort δ (δ.fusedStarOriginalPort e₀ q)) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ
        (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ q, hf⟩) := by
  cases q with
  | inl j =>
      let rr : IndexedRay δ.raw
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e₀)) := {
        count := (δ.diagram.presentation.map.edge e₀).left.count
        star := (δ.diagram.presentation.map.edge e₀).left.star
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e₀]
          exact (δ.diagram.presentation.map.edge e₀).left.found
        index := j.val
      }
      let w : δ.FreeRayWitness := {
        port := δ.fusedStarOriginalPort e₀ (.inl j)
        ray := rr
        position_eq := rfl
        free := hf
      }
      have hterm := δ.freeRayTerm_witness w
      change δ.freeRayTerm
        ⟨δ.fusedStarOriginalPort e₀ (.inl j), hf⟩ =
        ScopedTerm.fromTerm
          (δ.diagram.presentation.graph.source e₀)
          ((δ.diagram.presentation.map.edge e₀).left.star j.val) at hterm
      change ScopedTerm.subst θ
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.source e₀)
            ((δ.diagram.presentation.map.edge e₀).left.star j.val)) =
        ScopedTerm.subst θ
          (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ (.inl j), hf⟩)
      rw [hterm]
  | inr j =>
      let rr : IndexedRay δ.raw
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e₀)) := {
        count := (δ.diagram.presentation.map.edge e₀).right.count
        star := (δ.diagram.presentation.map.edge e₀).right.star
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e₀]
          exact (δ.diagram.presentation.map.edge e₀).right.found
        index := j.val
      }
      let w : δ.FreeRayWitness := {
        port := δ.fusedStarOriginalPort e₀ (.inr j)
        ray := rr
        position_eq := rfl
        free := hf
      }
      have hterm := δ.freeRayTerm_witness w
      change δ.freeRayTerm
        ⟨δ.fusedStarOriginalPort e₀ (.inr j), hf⟩ =
        ScopedTerm.fromTerm
          (δ.diagram.presentation.graph.target e₀)
          ((δ.diagram.presentation.map.edge e₀).right.star j.val) at hterm
      change ScopedTerm.subst θ
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.target e₀)
            ((δ.diagram.presentation.map.edge e₀).right.star j.val)) =
        ScopedTerm.subst θ
          (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ (.inr j), hf⟩)
      rw [hterm]

/-- The selected self-loop has ONE original star occurrence and two
deleted positions. Each remaining free position has exactly the
original source ray with the same occurrence variable scope. -/
private theorem DiagramOver.loopFusedRay_freeTerm
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop)
    (hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q)) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ
        (δ.freeRayTerm ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩) := by
  let rr : IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) := {
    count := (δ.diagram.presentation.map.edge e₀).left.count
    star := (δ.diagram.presentation.map.edge e₀).left.star
    found := by
      rw [← δ.diagram.presentation.map.preservesSource e₀]
      exact (δ.diagram.presentation.map.edge e₀).left.found
    index := q.val
  }
  let w : δ.FreeRayWitness := {
    port := δ.loopFusedOriginalPort e₀ hloop q
    ray := rr
    position_eq := rfl
    free := hf
  }
  have hterm := δ.freeRayTerm_witness w
  change δ.freeRayTerm
      ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ =
    ScopedTerm.fromTerm
      (δ.diagram.presentation.graph.source e₀)
      ((δ.diagram.presentation.map.edge e₀).left.star q.val) at hterm
  change ScopedTerm.subst θ
      (ScopedTerm.fromTerm
        (δ.diagram.presentation.graph.source e₀)
        ((δ.diagram.presentation.map.edge e₀).left.star q.val)) =
    ScopedTerm.subst θ
      (δ.freeRayTerm ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩)
  rw [hterm]

/-!
### Any substitution, in particular the selected edge's unifier

The literal 2022 Φ+φ fusion builds its new star using the principal
unifier of JUST the SELECTED EDGE. These ray equalities hold for any
substitution θ, so for that unifier, and do not imply the existence or
principality of a solution of the remaining equations.
-/

/-- In the distinct-endpoint case, the genuine raw fused source star
contains the fully coloured selected-substitution instance of EVERY
originally free endpoint ray, at a unique surviving finite position.
The substitution need not solve the entire original equation family. -/
theorem DiagramOver.nonloopCanonicalFreeRay_subst
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀ θ).2
        ((δ.nonloopFusionIndex e₀).backward q) =
          (ScopedTerm.subst θ (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeEndpoint_unique_nonloopFusionPosition e₀ hne p hv
  have hf : FreePort δ (δ.fusedStarOriginalPort e₀ q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.nonloopCanonicalRawStar_ray e₀ θ q]
  rw [δ.nonloopFusedRay_freeTerm e₀ θ q hf]
  have hsub :
      (⟨δ.fusedStarOriginalPort e₀ q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x}) = p :=
    Subtype.ext hport
  rw [hsub]

/-- The selected SELF-LOOP deletes two ray positions of a SINGLE old
star. Every originally free ray of that star appears once in the raw
fused star as its selected-substitution instance. -/
theorem DiagramOver.loopCanonicalFreeRay_subst
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop θ).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
          (ScopedTerm.subst θ (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeLoopEndpoint_uniqueFusionPosition e₀ hloop p hv
  have hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.loopCanonicalRawStar_ray e₀ hloop θ q]
  rw [δ.loopFusedRay_freeTerm e₀ hloop θ q hf]
  have hsub :
      (⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x}) = p :=
    Subtype.ext hport
  rw [hsub]

end TranscendentalSyntax.SourceStellar
