import TranscendentalSyntax.FusionRawStar
import TranscendentalSyntax.ContractionFreshIndex

/-!
# Actual raw constellations containing the fused star

This module combines:
* the mathematically constructed coloured RawStar for the chosen
  occurrence-scoped fusion (non-loop and loop cases separately);
* the now-total injective encoding of original diagram-vertex names
  into source Nat variables;
* an explicit candidate shift of all old source template indices
  `i ↦ i+1`, using index 0 for the newly fused star.

The output is an *actual* `RawConstellation σ`, including all
unaffected source templates. It cannot yet be claimed to implement
Eng's thesis §49.33, which gives a different printed constellation
index update. In particular, this has not constructed dependency-edge
duality for the contracted diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Genuine raw constellation resulting from a **candidate**
non-loop contraction, using an actual coloured fused RawStar, not
a placeholder. The only remaining input certificate is a finite
numbering of the exact surviving ray positions. -/
def DiagramOver.nonloopFusionRawConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.FusedStarPositions e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw
    (δ.nonloopFusedRawStar e₀ n positions
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ)

/-- The newly allocated source star at index zero is **exactly**
the indexed coloured non-loop fused raw star. -/
theorem DiagramOver.nonloopFusion_constellation_fused
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.FusedStarPositions e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.nonloopFusionRawConstellation e₀ n positions θ 0 =
      some (δ.nonloopFusedRawStar e₀ n positions
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ) :=
  rfl

/-- All unrelated source star templates remain exactly unchanged
at their shifted names, including templates used by other occurrences
of one of the consumed diagram vertices. -/
theorem DiagramOver.nonloopFusion_constellation_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.FusedStarPositions e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (i : Nat) :
    δ.nonloopFusionRawConstellation e₀ n positions θ (i + 1) =
      δ.raw i :=
  rfl

/-- Candidate self-loop contraction is an actual source constellation
whose newly installed RawStar uses **one** original occurrence with
two selected ray positions deleted. -/
def DiagramOver.loopFusionRawConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw
    (δ.loopFusedRawStar e₀ hloop n positions
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ)

theorem DiagramOver.loopFusion_constellation_fused
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.loopFusionRawConstellation e₀ hloop n positions θ 0 =
      some (δ.loopFusedRawStar e₀ hloop n positions
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ) :=
  rfl

theorem DiagramOver.loopFusion_constellation_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (i : Nat) :
    δ.loopFusionRawConstellation e₀ hloop n positions θ (i + 1) =
      δ.raw i :=
  rfl

/-- For either fused star, its **candidate** quotient constellation
is now constructed by the pre-existing mathematical source quotient,
not posited or abstractly supplied. -/
def DiagramOver.nonloopFusionConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.FusedStarPositions e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Constellation σ :=
  quotientOfRaw (δ.nonloopFusionRawConstellation e₀ n positions θ)

/-- Self-loop case of the same actual source quotient construction. -/
def DiagramOver.loopFusionConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Constellation σ :=
  quotientOfRaw (δ.loopFusionRawConstellation e₀ hloop n positions θ)

/-- The concrete non-loop fused source constellation validates every
contracted graph vertex's source-star label, including old repeated
templates, without assuming that any old Nat source index is unused. -/
theorem DiagramOver.nonloopFusion_vertexDefined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.FusedStarPositions e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.nonloopFusionRawConstellation e₀ n positions θ)
      (δ.shiftedContractionVertexLabel e₀ v) := by
  exact δ.shiftedContractionVertexLabel_defined e₀
    (δ.nonloopFusedRawStar e₀ n positions
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ) v

/-- Same source-vertex domain theorem for the **one-star** self-loop
fusion, where no second copy of the contracted occurrence is made. -/
theorem DiagramOver.loopFusion_vertexDefined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (n : Nat)
    (positions : IndexIso (Fin n) (δ.LoopFusedPositions e₀ hloop))
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.loopFusionRawConstellation e₀ hloop n positions θ)
      (δ.shiftedContractionVertexLabel e₀ v) := by
  exact δ.shiftedContractionVertexLabel_defined e₀
    (δ.loopFusedRawStar e₀ hloop n positions
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ) v

end TranscendentalSyntax.SourceStellar
