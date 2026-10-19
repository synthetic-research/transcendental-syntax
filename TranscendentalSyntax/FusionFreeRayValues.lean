import TranscendentalSyntax.FusionFreePositionBridge
import TranscendentalSyntax.FusionCanonical

/-!
# Actualised coloured value at the NEW canonical fused-star position

The earlier fusion study has separate verified results for
* the bijection of occurrence-level free ray ports under contraction,
* the unique position in the fused-star inventory of each free ray
  at a selected edge endpoint, and
* substitution and source reification.

Here we connect those facts directly to the actual RawStar at the
NEW fused vertex, not to an untouched old occurrence's reserved star.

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

/-- Main source-level result for fusion of TWO distinct vertices.
At the UNIQUE canonical fused-star position corresponding to a free
ray at an old selected endpoint, the actual NEW source RawStar has
exactly the fully coloured, scope-encoded principal actualisation.
The uniqueness is not merely a cardinality assertion. -/
theorem DiagramOver.nonloopCanonicalFreeRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀ u.substitution).2
        ((δ.nonloopFusionIndex e₀).backward q) =
        (u.actualisation p).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeEndpoint_unique_nonloopFusionPosition e₀ hne p hv
  have hf : FreePort δ (δ.fusedStarOriginalPort e₀ q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.nonloopCanonicalRawStar_ray e₀ u.substitution q]
  rw [δ.nonloopFusedRay_freeTerm e₀ u.substitution q hf]
  have hsub :
      (⟨δ.fusedStarOriginalPort e₀ q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x})
        = p := Subtype.ext hport
  rw [hsub]
  rfl

/-- Same exact fused-position/value result for ONE vertex carrying
a selected self-loop, without inventing a second occurrence. -/
theorem DiagramOver.loopCanonicalFreeRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop u.substitution).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
        (u.actualisation p).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeLoopEndpoint_uniqueFusionPosition e₀ hloop p hv
  have hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.loopCanonicalRawStar_ray e₀ hloop u.substitution q]
  rw [δ.loopFusedRay_freeTerm e₀ hloop u.substitution q hf]
  have hsub :
      (⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x})
        = p := Subtype.ext hport
  rw [hsub]
  rfl


/-!
## Complete principal selected-edge/remainder fusion at the new ray

Specializing the exact canonical fused-position theorem to the
principal solution produced by equation-family fusion yields a
big-step/small-step commuting square IN THE REAL canonical fused
RawStar. The source Dual edge-reconstruction obligation remains
separate.
-/

/-- For non-loop fusion, the actual new finite source star evaluated
under the global composed principal solution contains, at the UNIQUE
new position of any old free endpoint ray, precisely the result of
selected-edge MGU followed by principal remainder substitution. -/
theorem DiagramOver.nonloopCanonicalFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution).2
        ((δ.nonloopFusionIndex e₀).backward q) =
        (ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution
            (δ.freeRayTerm p))).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, hval, huniq⟩ :=
    δ.nonloopCanonicalFreeRay_value e₀ hne
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
      p hv
  refine ⟨q, hport, ?_, huniq⟩
  rw [hval]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-- Identical small-step/big-step commuting result for self-loop
fusion: the selected edge deletes TWO positions of one original
star, with no invented second occurrence. -/
theorem DiagramOver.loopCanonicalFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
        (ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution
            (δ.freeRayTerm p))).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, hval, huniq⟩ :=
    δ.loopCanonicalFreeRay_value e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
      p hv
  refine ⟨q, hport, ?_, huniq⟩
  rw [hval]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-!
## General selected-MGU stage, before the remainder principal solution

The previous named canonical-free-ray theorems instantiate the fused
source star with a PRINCIPAL GLOBAL solution. The literal 2022 Φ+φ
fusion, however, builds its new star using the principal solution
of JUST the SELECTED EDGE. This intermediate ray equality is the
actual first stage of the required actualisation square, and does
not imply the existence/principality of the residual global solver.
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
