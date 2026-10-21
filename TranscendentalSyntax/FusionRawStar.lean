import TranscendentalSyntax.ScopedReification
import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.FusionStar

/-!
# Construct actual source RawStar objects from local fusion

Unlike FusionStar/FusionLoop's occurrence-scoped local ray families,
these definitions produce genuine `RawStar σ`: finite-indexed
`Fin n → Term σ`, with Nat variables, full coloured ray contents,
and no identification of duplicate ray occurrences.

The inputs are explicit *proof-relevant encoding certificates*:
- a bijection between `Fin n` and the precisely surviving local
  positions (all non-loop or all self-loop positions);
- an injective variable name assignment for the original diagram
  occurrences.

The resulting objects can be placed into a fresh source constellation.
The code does NOT yet prove that the selected unifier and a reindexed
dependency graph produce a complete source `PresentedDiagram`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Genuine source star (not a scoped star) produced by fusion of two
distinct diagram vertices, after the chosen scoped substitution.
Ray positions are exact, including zero/duplicate rays. -/
def DiagramOver.nonloopFusedRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.FusedStarPositions e₀))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  ⟨n, fun j => (δ.fusedStarRay e₀ θ (positions.forward j)).toSource code⟩

/-- Every indexed ray of the constructed *source* star is exactly the
reification of its unique surviving local ray, including colours. -/
theorem DiagramOver.nonloopFusedRawStar_ray
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.FusedStarPositions e₀))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.FusedStarPositions e₀) :
    (δ.nonloopFusedRawStar e₀ n positions code θ).2
        (positions.backward p) =
      (δ.fusedStarRay e₀ θ p).toSource code := by
  change (δ.fusedStarRay e₀ θ
      (positions.forward (positions.backward p))).toSource code =
    (δ.fusedStarRay e₀ θ p).toSource code
  rw [positions.rightInv]

/-- A genuine single-source-star contraction for an original graph
self-loop, deleting *two positions in the same original star*. -/
def DiagramOver.loopFusedRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  ⟨n, fun j =>
    (δ.loopFusedRay e₀ hloop θ (positions.forward j)).toSource code⟩

theorem DiagramOver.loopFusedRawStar_ray
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopFusedRawStar e₀ hloop n positions code θ).2
        (positions.backward p) =
      (δ.loopFusedRay e₀ hloop θ p).toSource code := by
  change (δ.loopFusedRay e₀ hloop θ
      (positions.forward (positions.backward p))).toSource code =
    (δ.loopFusedRay e₀ hloop θ p).toSource code
  rw [positions.rightInv]

/-- The previously proved stronger non-loop principal-fusion theorem
now has a literal source-`Term` consequence at every fused ray. -/
theorem DiagramOver.nonloopRawRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.FusedStarPositions e₀))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (j : Fin n) :
    (δ.nonloopFusedRawStar e₀ n positions code
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution).2 j =
    (ScopedTerm.subst r.substitution
      (δ.fusedStarRay e₀ u.substitution (positions.forward j))).toSource
        code := by
  change (δ.fusedStarRay e₀
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution (positions.forward j)).toSource code =
    (ScopedTerm.subst r.substitution
      (δ.fusedStarRay e₀ u.substitution (positions.forward j))).toSource code
  exact congrArg (ScopedTerm.toSource code)
    (δ.fusedStarRay_afterEquationFusion e₀ u r (positions.forward j))

/-- The distinct *single-star* self-loop proof equally produces an
equality on each source-`Term` ray, after Nat-variable reification. -/
theorem DiagramOver.loopRawRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexBijection (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount))
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (j : Fin n) :
    (δ.loopFusedRawStar e₀ hloop n positions code
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution).2 j =
    (ScopedTerm.subst r.substitution
      (δ.loopFusedRay e₀ hloop u.substitution (positions.forward j))).toSource
        code := by
  change (δ.loopFusedRay e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution (positions.forward j)).toSource code =
    (ScopedTerm.subst r.substitution
      (δ.loopFusedRay e₀ hloop u.substitution (positions.forward j))).toSource code
  exact congrArg (ScopedTerm.toSource code)
    (δ.loopFusedRay_afterEquationFusion e₀ hloop u r (positions.forward j))

end TranscendentalSyntax.SourceStellar
