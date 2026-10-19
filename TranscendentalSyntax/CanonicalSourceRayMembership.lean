import TranscendentalSyntax.PrincipalPrefixResidualCarrier
import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.FusionCanonical
import TranscendentalSyntax.FusionLoop

/-!
# Actual IndexedRay membership and positional provenance of canonical fusion

Earlier canonical fusion constructs raw stars with proved ray values.
The residual source-carrier theorem needs more: every reindexed
survivor has to be an IndexedRay in a *real* post-fusion constellation,
not merely a term in a hypothetical raw star.

This file constructs those source-index membership witnesses under
the occurrence-expanded constellation (where unaffected repeated
diagram occurrences receive distinct substituted templates). It
separately treats the two-star non-loop fusion and the one-star
self-loop fusion. Their literal ray values and index injectivity
are derived, not assumed. Actual residual-edge routing across the
contracted graph remains a distinct theorem.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Each of the non-loop canonical fused star's rays is an actual
IndexedRay of the occurrence-expanded residual constellation at
the distinguished fused-template index 0. -/
def DiagramOver.nonloopCanonicalIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.FusedStarPositions e₀) :
    IndexedRay
      (δ.occurrenceExpandedConstellation θ
        (δ.nonloopCanonicalRawStar e₀ θ)) 0 where
  count := δ.nonloopFusionRayCount e₀
  star := (δ.nonloopCanonicalRawStar e₀ θ).2
  found := rfl
  index := (δ.nonloopFusionIndex e₀).backward p

/-- This is a theorem about the value of an actual source IndexedRay,
not merely an equality between intermediate scoped terms. -/
theorem DiagramOver.nonloopCanonicalIndexedRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.FusedStarPositions e₀) :
    (δ.nonloopCanonicalIndexedRay e₀ θ p).value =
      (δ.fusedStarRay e₀ θ p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.nonloopCanonicalRawStar_ray e₀ θ p

/-- Distinct original survivor positions receive distinct natural
finite source-ray indices. In particular duplicate TERMS do not
collapse an edge endpoint or an occurrence identity. -/
theorem DiagramOver.nonloopCanonicalIndexedRay_index_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Function.Injective
      (fun p : δ.FusedStarPositions e₀ =>
        (δ.nonloopCanonicalIndexedRay e₀ θ p).index.val) := by
  intro p q h
  have hfin : (δ.nonloopFusionIndex e₀).backward p =
      (δ.nonloopFusionIndex e₀).backward q := Fin.ext h
  have hf := congrArg (δ.nonloopFusionIndex e₀).forward hfin
  simpa only [(δ.nonloopFusionIndex e₀).rightInv] using hf

/-- The actual new source-ray position determines the exact old
diagram-occurrence port, provided the selected graph edge is not
a loop. This is the port-reflection mechanism for *both* sides of
the fused star, including surviving parallel edges. -/
theorem DiagramOver.nonloopCanonicalIndexedRay_reflects_originalPort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p q : δ.FusedStarPositions e₀)
    (h : (δ.nonloopCanonicalIndexedRay e₀ θ p).index.val =
      (δ.nonloopCanonicalIndexedRay e₀ θ q).index.val) :
    δ.fusedStarOriginalPort e₀ p = δ.fusedStarOriginalPort e₀ q :=
  congrArg (δ.fusedStarOriginalPort e₀)
    (δ.nonloopCanonicalIndexedRay_index_injective e₀ θ h)

/-- Self-loop contraction uses one source occurrence and removes two
selected positions. Its survivor is an IndexedRay of the actual
single-star canonical result, never a spurious concatenation. -/
def DiagramOver.loopCanonicalIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    IndexedRay
      (δ.occurrenceExpandedConstellation θ
        (δ.loopCanonicalRawStar e₀ hloop θ)) 0 where
  count := δ.loopFusionRayCount e₀
  star := (δ.loopCanonicalRawStar e₀ hloop θ).2
  found := rfl
  index := (δ.loopFusionIndex e₀ hloop).backward p

/-- The canonical self-loop source membership has exactly the
substituted coloured survivor value at the original occurrence. -/
theorem DiagramOver.loopCanonicalIndexedRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopCanonicalIndexedRay e₀ hloop θ p).value =
      (δ.loopFusedRay e₀ hloop θ p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.loopCanonicalRawStar_ray e₀ hloop θ p

/-- The two-deletion self-loop index map cannot identify two
different survivor ports, even if their coloured ray values coincide. -/
theorem DiagramOver.loopCanonicalIndexedRay_index_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Function.Injective
      (fun p : δ.LoopFusedPositions e₀ hloop =>
        (δ.loopCanonicalIndexedRay e₀ hloop θ p).index.val) := by
  intro p q h
  have hfin : (δ.loopFusionIndex e₀ hloop).backward p =
      (δ.loopFusionIndex e₀ hloop).backward q := Fin.ext h
  have hf := congrArg (δ.loopFusionIndex e₀ hloop).forward hfin
  simpa only [(δ.loopFusionIndex e₀ hloop).rightInv] using hf

/-- Old occurrence-port reflection for the canonical *one-star*
self-loop contraction, regardless of how the remaining edges connect. -/
theorem DiagramOver.loopCanonicalIndexedRay_reflects_originalPort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p q : δ.LoopFusedPositions e₀ hloop)
    (h : (δ.loopCanonicalIndexedRay e₀ hloop θ p).index.val =
      (δ.loopCanonicalIndexedRay e₀ hloop θ q).index.val) :
    δ.loopFusedOriginalPort e₀ hloop p =
      δ.loopFusedOriginalPort e₀ hloop q :=
  congrArg (δ.loopFusedOriginalPort e₀ hloop)
    (δ.loopCanonicalIndexedRay_index_injective e₀ hloop θ h)

end TranscendentalSyntax.SourceStellar
