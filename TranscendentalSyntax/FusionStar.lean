import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.FusionPorts

/-!
# The occurrence-scoped star formed by one fusion step

This module constructs the *local residual star family* of Definition 2.22:
both selected ray positions are consumed, all other positions retain their
side and original position, and the chosen substitution acts on each
original **coloured** ray.

The terms still carry the original diagram-vertex variable scopes. This
is an intermediate star, NOT a new source `Star` with Nat variables, nor
a contracted connected diagram. Repacking scopes into source syntax,
redirecting all remaining edges, proving connectivity, and descending
to the diagram quotient are separate obligations.

The injection of residual positions into original diagram ports requires
the selected edge to join distinct diagram *occurrences*. A self-loop
needs a different construction. Ray-injectivity ensures that surviving
links do not refer to either consumed position, but does not follow
from simple ray-link graphs.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The precisely indexed rays of the fused star, with one summand for
each side of the selected edge. Equal ray terms at different indices
remain different occurrences. -/
abbrev DiagramOver.FusedStarPositions (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  FusionRayPositions
    (δ.diagram.presentation.map.edge e₀).left.index
    (δ.diagram.presentation.map.edge e₀).right.index

/-- Each surviving local ray position remembers the *original* diagram
occurrence and ray index. Thus no source-star template is conflated
with a fresh diagram occurrence. -/
def DiagramOver.fusedStarOriginalPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.FusedStarPositions e₀ → RayPort δ.diagram.presentation.graph
  | .inl j => ⟨δ.diagram.presentation.graph.source e₀, j.val.val⟩
  | .inr k => ⟨δ.diagram.presentation.graph.target e₀, k.val.val⟩

/-- Distinct incident vertices make the left/right residual indices
disjoint as **diagram ray occurrences**, not merely as ray terms. -/
theorem DiagramOver.fusedStarOriginalPort_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀) :
    Function.Injective (δ.fusedStarOriginalPort e₀) := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hp : x.val = y.val :=
        Fin.ext (congrArg RayPort.position hxy)
      have hs : x = y := Subtype.ext hp
      cases hs
      rfl
    | inr y =>
      have hv := congrArg RayPort.vertex hxy
      exact False.elim (hne hv)
  | inr x =>
    cases y with
    | inl y =>
      have hv := congrArg RayPort.vertex hxy
      exact False.elim (hne hv.symm)
    | inr y =>
      have hp : x.val = y.val :=
        Fin.ext (congrArg RayPort.position hxy)
      have hs : x = y := Subtype.ext hp
      cases hs
      rfl

/-- A first-class local fused *star family*, not a graph contraction.
It contains every unconsumed indexed ray from the two incident stars,
with all internal colours intact and the selected substitution applied.
The terms retain distinct variable scopes for the original occurrences. -/
def DiagramOver.fusedStarRay (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.FusedStarPositions e₀ →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)
  | .inl j =>
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e₀)
          ((δ.diagram.presentation.map.edge e₀).left.star j.val))
  | .inr k =>
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e₀)
          ((δ.diagram.presentation.map.edge e₀).right.star k.val))

/-- Substitution of the complete indexed fused star is natural in a
second substitution. This statement preserves every original coloured
constructor, not only the colour-erased equations. -/
theorem DiagramOver.fusedStarRay_subst_comp
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ μ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.FusedStarPositions e₀) :
    ScopedTerm.subst μ (δ.fusedStarRay e₀ θ p) =
      δ.fusedStarRay e₀
        (fun v x => ScopedTerm.subst μ (θ v x)) p := by
  cases p with
  | inl j =>
      exact ScopedTerm.subst_comp θ μ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e₀)
          ((δ.diagram.presentation.map.edge e₀).left.star j.val))
  | inr k =>
      exact ScopedTerm.subst_comp θ μ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e₀)
          ((δ.diagram.presentation.map.edge e₀).right.star k.val))

/-- Specialise the new local fused-star family to the already verified
principal-solution composition theorem. One step of fusion followed by
a principal remainder solution gives the same coloured term at *every
local surviving ray position* as the composed global solution. This
strengthens the previously verified equality restricted to free rays,
but does not yet identify quotient-level residual stars. -/
theorem DiagramOver.fusedStarRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : δ.FusedStarPositions e₀) :
    δ.fusedStarRay e₀
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution p =
      ScopedTerm.subst r.substitution
        (δ.fusedStarRay e₀ u.substitution p) := by
  change δ.fusedStarRay e₀
      (fun v x => ScopedTerm.subst r.substitution (u.substitution v x)) p =
    ScopedTerm.subst r.substitution
      (δ.fusedStarRay e₀ u.substitution p)
  exact (δ.fusedStarRay_subst_comp e₀
    u.substitution r.substitution p).symm

/-- Ray-injective source diagrams have an exact literal endpoint trace
for all edges not selected for fusion. The trace and fused-star family
are separate until a contracted graph homomorphism is constructed. -/
theorem DiagramOver.rayInjective_fusion_endpoint_trace
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Nonempty (LiteralFusionPortTrace δ e₀) :=
  (literalFusionPortTrace_iff_safe δ e₀).mpr
    (fusionPortSafe_of_rayInjective δ hi e₀)

end TranscendentalSyntax.SourceStellar
