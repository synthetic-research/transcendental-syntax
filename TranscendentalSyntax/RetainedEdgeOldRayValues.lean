import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.FusionStar

/-!
# Original occurrence witnesses of canonical retained source rays

For a source edge, a diagram-port position denotes an actual member
of its chosen source RawStar. The two local fusion families likewise
have genuine old IndexedRay membership at their original occurrence,
not just an untyped array lookup. By comparing indexed membership at
equal old ray ports we can prove *full coloured value* provenance,
prior to erasing source colours or applying a principal MGU.

All port equalities below compare graph-occurrence identities and
positions, never mere equality of source ray values.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The *old* source-indexed ray selected by an arbitrary graph-edge
end, transported across the original source graph homomorphism. -/
def DiagramOver.oldEdgeSideIndexedRay
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex) := by
  cases side with
  | false =>
      let edge := δ.diagram.presentation.map.edge e
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e))
      exact {
        count := edge.left.count
        star := edge.left.star
        index := edge.left.index
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e]
          exact edge.left.found
      }
  | true =>
      let edge := δ.diagram.presentation.map.edge e
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e))
      exact {
        count := edge.right.count
        star := edge.right.star
        index := edge.right.index
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e]
          exact edge.right.found
      }

/-- The old source ray at a graph edge end occupies exactly its
original local ray-port position, for both sides and graph loops. -/
theorem DiagramOver.oldEdgeSideIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.oldEdgeSideIndexedRay e side).index.val =
      (δ.portAtEdgeSide e side).position := by
  cases side <;> rfl

/-- Old coloured source term of the edge-end witness, with its
actual diagram-occurrence scope. -/
def DiagramOver.oldEdgeSideScopedTerm
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.fromTerm (δ.portAtEdgeSide e side).vertex
    (δ.oldEdgeSideIndexedRay e side).value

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

/-- A local surviving ray of non-loop fusion is also an actual
old source ray, indexed at its exact ORIGINAL endpoint occurrence. -/
def DiagramOver.nonloopFusedOldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (q : δ.FusedStarPositions e₀) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.fusedStarOriginalPort e₀ q).vertex) := by
  cases q with
  | inl j =>
      let edge := δ.diagram.presentation.map.edge e₀
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀))
      exact {
        count := edge.left.count
        star := edge.left.star
        index := j.val
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e₀]
          exact edge.left.found
      }
  | inr k =>
      let edge := δ.diagram.presentation.map.edge e₀
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀))
      exact {
        count := edge.right.count
        star := edge.right.star
        index := k.val
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e₀]
          exact edge.right.found
      }

/-- Substituted non-loop fused terms are exactly substitutions of
the real OLD IndexedRay at their original occurrence-scoped port. -/
theorem DiagramOver.fusedStarRay_from_oldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm
          (δ.fusedStarOriginalPort e₀ q).vertex
          (δ.nonloopFusedOldIndexedRay e₀ q).value) := by
  cases q with
  | inl j => rfl
  | inr k => rfl

/-- Local original port index agrees with the explicit old source
IndexedRay index for each non-loop canonical fusion survivor. -/
theorem DiagramOver.nonloopFusedOldIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (q : δ.FusedStarPositions e₀) :
    (δ.nonloopFusedOldIndexedRay e₀ q).index.val =
      (δ.fusedStarOriginalPort e₀ q).position := by
  cases q with
  | inl j => rfl
  | inr k => rfl

/-- In a self-loop, both consumed ends are rays of ONE old
occurrence. Each survivor therefore also indexes the LEFT side's
old source star, without constructing a second input star. -/
def DiagramOver.loopFusedOldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (q : δ.LoopFusedPositions e₀ hloop) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.loopFusedOriginalPort e₀ hloop q).vertex) := by
  let edge := δ.diagram.presentation.map.edge e₀
  change IndexedRay δ.raw
    (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e₀))
  exact {
    count := edge.left.count
    star := edge.left.star
    index := q.val
    found := by
      rw [← δ.diagram.presentation.map.preservesSource e₀]
      exact edge.left.found
  }

/-- Self-loop fused ray value is substitution of its exact
old source ray and original occurrence scope. -/
theorem DiagramOver.loopFusedRay_from_oldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm
          (δ.loopFusedOriginalPort e₀ hloop q).vertex
          (δ.loopFusedOldIndexedRay e₀ hloop q).value) := rfl

theorem DiagramOver.loopFusedOldIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (q : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopFusedOldIndexedRay e₀ hloop q).index.val =
      (δ.loopFusedOriginalPort e₀ hloop q).position := rfl

/-- Under equal OLD diagram ray ports, actual old source ray
memberships have the same value, independent of how those members
were obtained (from an old linked end, or from a fusion survivor). -/
theorem IndexedRay.value_eq_of_occurrencePort
    {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (vertex : Fin g.vertexCount → Nat)
    (p q : RayPort g)
    (rp : IndexedRay Φ (vertex p.vertex))
    (rq : IndexedRay Φ (vertex q.vertex))
    (hp : rp.index.val = p.position)
    (hq : rq.index.val = q.position)
    (heq : p = q) :
    rp.value = rq.value := by
  cases heq
  exact IndexedRay.value_eq_of_position rp rq (hp.trans hq.symm)

/-- A local non-loop surviving fused ray reads precisely the
substituted old LINKED endpoint at any matching original occurrence
port. It is valid for arbitrary retained edges and arbitrary
occurrence-scoped substitutions, not just MGUs. -/
theorem DiagramOver.fusedStarRay_matches_oldEdgeEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (hp : δ.fusedStarOriginalPort e₀ q =
      δ.portAtEdgeSide e side) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ (δ.oldEdgeSideScopedTerm e side) := by
  rw [δ.fusedStarRay_from_oldIndexedRay e₀ θ q]
  have hv := congrArg RayPort.vertex hp
  have hr : (δ.nonloopFusedOldIndexedRay e₀ q).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
    IndexedRay.value_eq_of_occurrencePort
      δ.diagram.presentation.map.vertex
      (δ.fusedStarOriginalPort e₀ q)
      (δ.portAtEdgeSide e side)
      (δ.nonloopFusedOldIndexedRay e₀ q)
      (δ.oldEdgeSideIndexedRay e side)
      (δ.nonloopFusedOldIndexedRay_position e₀ q)
      (δ.oldEdgeSideIndexedRay_position e side) hp
  rw [hr, hv]
  rfl

/-- Matching original source ray ports also give identical fully
coloured reified values for canonical *self-loop* survivors. -/
theorem DiagramOver.loopFusedRay_matches_oldEdgeEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (hp : δ.loopFusedOriginalPort e₀ hloop q =
      δ.portAtEdgeSide e side) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ (δ.oldEdgeSideScopedTerm e side) := by
  rw [δ.loopFusedRay_from_oldIndexedRay e₀ hloop θ q]
  have hv := congrArg RayPort.vertex hp
  have hr : (δ.loopFusedOldIndexedRay e₀ hloop q).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
    IndexedRay.value_eq_of_occurrencePort
      δ.diagram.presentation.map.vertex
      (δ.loopFusedOriginalPort e₀ hloop q)
      (δ.portAtEdgeSide e side)
      (δ.loopFusedOldIndexedRay e₀ hloop q)
      (δ.oldEdgeSideIndexedRay e side)
      (δ.loopFusedOldIndexedRay_position e₀ hloop q)
      (δ.oldEdgeSideIndexedRay_position e side) hp
  rw [hr, hv]
  rfl

end TranscendentalSyntax.SourceStellar
