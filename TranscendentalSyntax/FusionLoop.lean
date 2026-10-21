import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.FusionPositions

/-!
# One-star self-loop fusion: source-term and ray-index fragment

Eng's 2026 thesis §49.33 separately describes contracting a graph
self-loop: one and the same diagram occurrence loses *both* linked
ray positions, and its remaining coloured rays are substituted.
There must not be a spurious second copy of the occurrence.

This module uses the original diagram homomorphism to prove the two
endpoint rays refer to the *same indexed source star* (including equal
ray counts), then implements the single-star residual inventory and
its substitution composition. This is local source syntax with
occurrence-scoped variables, NOT a new source constellation or complete
graph-homomorphism update.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Both endpoints of a selected graph self-loop refer to the very same
source star index. Their indexed *ray counts* therefore coincide. -/
theorem DiagramOver.loopRayCountsEqual
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    (δ.diagram.presentation.map.edge e₀).left.count =
    (δ.diagram.presentation.map.edge e₀).right.count := by
  let r := δ.diagram.presentation.map.edge e₀
  have hlabel : r.source = r.target := by
    calc
      r.source = δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀) :=
        δ.diagram.presentation.map.preservesSource e₀
      _ = δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀) :=
        congrArg δ.diagram.presentation.map.vertex hloop
      _ = r.target :=
        (δ.diagram.presentation.map.preservesTarget e₀).symm
  have hstar :
      (some (⟨r.left.count, r.left.star⟩ : RawStar σ)) =
      some (⟨r.right.count, r.right.star⟩ : RawStar σ) := by
    calc
      _ = δ.raw r.source := r.left.found.symm
      _ = δ.raw r.target := congrArg δ.raw hlabel
      _ = _ := r.right.found
  exact congrArg Sigma.fst (Option.some.inj hstar)

/-- Transport the right selected ray index into the *same* finite
index family as the left selected ray, without duplicating that star. -/
def DiagramOver.loopRightPosition
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    Fin (δ.diagram.presentation.map.edge e₀).left.count :=
  ⟨(δ.diagram.presentation.map.edge e₀).right.index.val, by
    rw [δ.loopRayCountsEqual e₀ hloop]
    exact (δ.diagram.presentation.map.edge e₀).right.index.isLt⟩

/-- The diagram's simple-ray-link condition ensures that the two
distinct ends of a self-loop select *different* ray positions. -/
theorem DiagramOver.loopSelectedPositionsDistinct
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    (δ.diagram.presentation.map.edge e₀).left.index ≠
      δ.loopRightPosition e₀ hloop := by
  intro heq
  have hval :
      (δ.diagram.presentation.map.edge e₀).left.index.val =
      (δ.diagram.presentation.map.edge e₀).right.index.val :=
    congrArg Fin.val heq
  have hp :
      δ.diagram.presentation.leftPort e₀ =
      δ.diagram.presentation.rightPort e₀ := by
    change (⟨δ.diagram.presentation.graph.source e₀,
      (δ.diagram.presentation.map.edge e₀).left.index.val⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e₀,
        (δ.diagram.presentation.map.edge e₀).right.index.val⟩
    calc
      (⟨δ.diagram.presentation.graph.source e₀,
        (δ.diagram.presentation.map.edge e₀).left.index.val⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e₀,
        (δ.diagram.presentation.map.edge e₀).left.index.val⟩ :=
          congrArg (fun v => (⟨v,
            (δ.diagram.presentation.map.edge e₀).left.index.val⟩ :
            RayPort δ.diagram.presentation.graph)) hloop
      _ = ⟨δ.diagram.presentation.graph.target e₀,
          (δ.diagram.presentation.map.edge e₀).right.index.val⟩ :=
          congrArg (fun n => (⟨δ.diagram.presentation.graph.target e₀, n⟩ :
            RayPort δ.diagram.presentation.graph)) hval
  exact (δ.diagram.rayLinksSimple.1 e₀) hp

/-- A self-loop contracts one star by deleting two distinct ray
positions, not by concatenating the star with itself. -/
abbrev DiagramOver.LoopFusedPositions
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :=
  LoopFusionPositions
    (δ.diagram.presentation.map.edge e₀).left.index
    (δ.loopRightPosition e₀ hloop)

/-- Map each unconsumed local ray back to its original single-vertex
occurrence and its original finite ray position. -/
def DiagramOver.loopFusedOriginalPort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : δ.LoopFusedPositions e₀ hloop) :
    RayPort δ.diagram.presentation.graph :=
  ⟨δ.diagram.presentation.graph.source e₀, p.val.val⟩

/-- Independent, non-circular specification of the two-deletion
survivor predicate at one original diagram occurrence. -/
def DiagramOver.LoopLocalSurvivor
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph) : Prop :=
  p.vertex = δ.diagram.presentation.graph.source e₀ ∧
  p.position < (δ.diagram.presentation.map.edge e₀).left.count ∧
  p.position ≠ (δ.diagram.presentation.map.edge e₀).left.index.val ∧
  p.position ≠ (δ.loopRightPosition e₀ hloop).val

theorem DiagramOver.loopFusedOriginalPort_local
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : δ.LoopFusedPositions e₀ hloop) :
    δ.LoopLocalSurvivor e₀ hloop
      (δ.loopFusedOriginalPort e₀ hloop p) := by
  refine ⟨rfl, p.val.isLt, ?_, ?_⟩
  · intro heq
    exact p.property.1 (Fin.ext heq)
  · intro heq
    exact p.property.2 (Fin.ext heq)

theorem DiagramOver.loopLocalSurvivor_has_position
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : δ.LoopLocalSurvivor e₀ hloop p) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p := by
  obtain ⟨hv, hb, hn₁, hn₂⟩ := hp
  let j : Fin (δ.diagram.presentation.map.edge e₀).left.count :=
    ⟨p.position, hb⟩
  have hj₁ : j ≠ (δ.diagram.presentation.map.edge e₀).left.index := by
    intro heq
    exact hn₁ (congrArg Fin.val heq)
  have hj₂ : j ≠ δ.loopRightPosition e₀ hloop := by
    intro heq
    exact hn₂ (congrArg Fin.val heq)
  refine ⟨⟨j, hj₁, hj₂⟩, ?_⟩
  cases p with
  | mk v position =>
      change v = δ.diagram.presentation.graph.source e₀ at hv
      cases hv
      rfl

theorem DiagramOver.loopFusedOriginalPort_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    Function.Injective (δ.loopFusedOriginalPort e₀ hloop) := by
  intro p q hpq
  have hpos : p.val = q.val :=
    Fin.ext (congrArg RayPort.position hpq)
  exact Subtype.ext hpos

/-- The complete, exact one-star survivor-index correspondence for a
self-loop, separate from `fusedStarPortBijection` for two vertices. -/
noncomputable def DiagramOver.loopFusedPortBijection
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    IndexBijection (δ.LoopFusedPositions e₀ hloop)
      {p : RayPort δ.diagram.presentation.graph //
        δ.LoopLocalSurvivor e₀ hloop p} where
  forward := fun q =>
    ⟨δ.loopFusedOriginalPort e₀ hloop q,
      δ.loopFusedOriginalPort_local e₀ hloop q⟩
  backward := fun p =>
    Classical.choose (δ.loopLocalSurvivor_has_position
      e₀ hloop p.val p.property)
  leftInv := by
    intro q
    apply δ.loopFusedOriginalPort_injective e₀ hloop
    exact Classical.choose_spec (δ.loopLocalSurvivor_has_position
      e₀ hloop (δ.loopFusedOriginalPort e₀ hloop q)
      (δ.loopFusedOriginalPort_local e₀ hloop q))
  rightInv := by
    intro p
    apply Subtype.ext
    exact Classical.choose_spec (δ.loopLocalSurvivor_has_position
      e₀ hloop p.val p.property)

/-- The coloured ray at a surviving position of the *single* original
star, with variables scoped to the one existing diagram occurrence. -/
def DiagramOver.loopFusedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.subst θ
    (ScopedTerm.fromTerm
      (δ.diagram.presentation.graph.source e₀)
      ((δ.diagram.presentation.map.edge e₀).left.star p.val))

theorem DiagramOver.loopFusedRay_subst_comp
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ μ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    ScopedTerm.subst μ (δ.loopFusedRay e₀ hloop θ p) =
    δ.loopFusedRay e₀ hloop
      (fun v x => ScopedTerm.subst μ (θ v x)) p :=
  ScopedTerm.subst_comp θ μ
    (ScopedTerm.fromTerm
      (δ.diagram.presentation.graph.source e₀)
      ((δ.diagram.presentation.map.edge e₀).left.star p.val))

/-- Equation-first versus composed principal solution also agrees on
all single-star surviving coloured rays of a self-loop. This is only
the substitution fragment, not thesis §49.37's diagram theorem. -/
theorem DiagramOver.loopFusedRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : δ.LoopFusedPositions e₀ hloop) :
    δ.loopFusedRay e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution p =
    ScopedTerm.subst r.substitution
      (δ.loopFusedRay e₀ hloop u.substitution p) := by
  change δ.loopFusedRay e₀ hloop
      (fun v x => ScopedTerm.subst r.substitution (u.substitution v x)) p =
    ScopedTerm.subst r.substitution
      (δ.loopFusedRay e₀ hloop u.substitution p)
  exact (δ.loopFusedRay_subst_comp e₀ hloop
    u.substitution r.substitution p).symm

end TranscendentalSyntax.SourceStellar
