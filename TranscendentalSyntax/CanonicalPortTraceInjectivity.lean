import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.FusionStar

/-!
# A collision-free source port inventory for canonical contraction

A new source vertex position has two fundamentally different origins:
one untouched old graph occurrence, or one of the original positions
surviving in the canonically fused star. The disjoint sum preserves
that provenance even when source ray TERMS are identical.

Here we prove the entire combined inventory has a faithful,
injective map BACK to original occurrence ports, including all
fused/untouched cross branches. The nonloop proof uses the existing
two-star port injection; the loop proof uses the one-star two-deletion
port injection. This is a position theorem, independent of coloured
terms, substitution and unification.

Connecting the old-to-new inverse of these inventories to the
numerically reindexed IndexedRay chosen by the residual diagram
is a separate and still necessary step.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Candidate new ray positions are either an untouched occurrence
ray port or a survivor of the TWO source stars fused by a nonloop. -/
abbrev DiagramOver.NonloopCanonicalSourcePort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  Sum
    {p : RayPort δ.diagram.presentation.graph //
      p.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.vertex ≠ δ.diagram.presentation.graph.target e₀}
    (δ.FusedStarPositions e₀)

/-- Exact old occurrence and old finite ray position underlying one
new canonical source port. No source terms are inspected. -/
def DiagramOver.nonloopSourcePortOriginal
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.NonloopCanonicalSourcePort e₀ →
      RayPort δ.diagram.presentation.graph
  | .inl p => p.val
  | .inr p => δ.fusedStarOriginalPort e₀ p

/-- Uniform nonloop port reflection: no two DISTINCT new source
positions can trace to the SAME old occurrence ray port. The
fused/untouched cross branch is impossible by vertex identity,
even when two distinct ray positions contain equal terms. -/
theorem DiagramOver.nonloopSourcePortOriginal_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀) :
    Function.Injective (δ.nonloopSourcePortOriginal e₀) := by
  intro x y h
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      have hp : p = q := Subtype.ext h
      cases hp
      rfl
    | inr q =>
      have hv : p.val.vertex =
          (δ.fusedStarOriginalPort e₀ q).vertex :=
        congrArg RayPort.vertex h
      have hlocal := δ.fusedStarOriginalPort_local e₀ q
      rcases hlocal with hs | ht
      · exact False.elim (p.property.1 (hv.trans hs.1))
      · exact False.elim (p.property.2 (hv.trans ht.1))
  | inr p =>
    cases y with
    | inl q =>
      have hv : q.val.vertex =
          (δ.fusedStarOriginalPort e₀ p).vertex :=
        congrArg RayPort.vertex h.symm
      have hlocal := δ.fusedStarOriginalPort_local e₀ p
      rcases hlocal with hs | ht
      · exact False.elim (q.property.1 (hv.trans hs.1))
      · exact False.elim (q.property.2 (hv.trans ht.1))
    | inr q =>
      have hp : p = q :=
        δ.fusedStarOriginalPort_injective e₀ hne h
      cases hp
      rfl

/-- Candidate new source ray positions for a selected SELF-LOOP:
untouched occurrences plus survivors of exactly ONE original star
with the two selected, distinct ports removed. -/
abbrev DiagramOver.LoopCanonicalSourcePort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :=
  Sum
    {p : RayPort δ.diagram.presentation.graph //
      p.vertex ≠ δ.diagram.presentation.graph.source e₀}
    (δ.LoopFusedPositions e₀ hloop)

/-- Old occurrence and old ray position underlying a new self-loop
canonical source port. -/
def DiagramOver.loopSourcePortOriginal
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    δ.LoopCanonicalSourcePort e₀ hloop →
      RayPort δ.diagram.presentation.graph
  | .inl p => p.val
  | .inr p => δ.loopFusedOriginalPort e₀ hloop p

/-- Uniform selected-loop port reflection: distinct remaining
source positions do not share an original occurrence port; in
particular two distinct source positions can have identical rays
without becoming one edge end. -/
theorem DiagramOver.loopSourcePortOriginal_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    Function.Injective (δ.loopSourcePortOriginal e₀ hloop) := by
  intro x y h
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      have hp : p = q := Subtype.ext h
      cases hp
      rfl
    | inr q =>
      have hv : p.val.vertex =
          (δ.loopFusedOriginalPort e₀ hloop q).vertex :=
        congrArg RayPort.vertex h
      exact False.elim (p.property (hv.trans
        (δ.loopFusedOriginalPort_local e₀ hloop q).1))
  | inr p =>
    cases y with
    | inl q =>
      have hv : q.val.vertex =
          (δ.loopFusedOriginalPort e₀ hloop p).vertex :=
        congrArg RayPort.vertex h.symm
      exact False.elim (q.property (hv.trans
        (δ.loopFusedOriginalPort_local e₀ hloop p).1))
    | inr q =>
      have hp : p = q :=
        δ.loopFusedOriginalPort_injective e₀ hloop h
      cases hp
      rfl

end TranscendentalSyntax.SourceStellar
