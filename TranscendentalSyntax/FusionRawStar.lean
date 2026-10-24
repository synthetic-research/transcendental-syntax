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

`FusionCanonical` fixes both certificates canonically (`fusedRawStar`).
The contraction step puts that star at index 0 of Φ+φ and builds the
contracted diagram around it (`contractEdge`, `ContractionResidual`).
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

end TranscendentalSyntax.SourceStellar
