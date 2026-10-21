import TranscendentalSyntax.FusionFinPositions
import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.FusionRawStar

/-!
# Non-loop fusion with no artificial representation certificates

For a source-selected edge joining two distinct diagram occurrences,
the selected edge already supplies nonempty input star inventories.
The source ray counts determine the precise new cardinality:
  (left.count - 1) + (right.count - 1).
`fusionFinPositions` supplies a canonical finite numbering;
`ScopeCode.forFin` supplies the verified collision-free Nat coding.

This constructs the actual post-substitution coloured source RawStar
and a candidate RawConstellation without accepting either an indexing
or variable-coding certificate from callers. The `θ` parameter is
the mathematical solution of the selected equation, not assumed to
exist for arbitrary source diagrams.

The essential remaining gap is still graph/source correspondence:
the ambient source template policy is candidate, and dependency-edge
duality plus reindexed link positions are not proved here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Number of rays of the *canonical* non-loop fused source star. -/
def DiagramOver.nonloopFusionRayCount
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : Nat :=
  ((δ.diagram.presentation.map.edge e₀).left.count - 1) +
  ((δ.diagram.presentation.map.edge e₀).right.count - 1)

/-- No arbitrary finite index certificate: the two selected indexed
source rays determine the natural canonical surviving-ray numbering. -/
def DiagramOver.nonloopFusionIndex
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    IndexBijection (Fin (δ.nonloopFusionRayCount e₀))
      (δ.FusedStarPositions e₀) :=
  fusionFinPositions
    (δ.diagram.presentation.map.edge e₀).left.index
    (δ.diagram.presentation.map.edge e₀).right.index

/-- Actual coloured `RawStar σ` of a non-loop fusion, with no
additional encoding/reindexing certificates. It has exactly the
expected ray count and source Nat variables are collision-free. -/
def DiagramOver.nonloopCanonicalRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  δ.nonloopFusedRawStar e₀ (δ.nonloopFusionRayCount e₀)
    (δ.nonloopFusionIndex e₀)
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ

/-- Every canonical ray is the reification of its exact surviving
local old-occurrence ray, with no term-value deduplication. -/
theorem DiagramOver.nonloopCanonicalRawStar_ray
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.FusedStarPositions e₀) :
    (δ.nonloopCanonicalRawStar e₀ θ).2
      ((δ.nonloopFusionIndex e₀).backward p) =
    (δ.fusedStarRay e₀ θ p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.nonloopFusedRawStar_ray e₀
    (δ.nonloopFusionRayCount e₀) (δ.nonloopFusionIndex e₀)
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ p

/-- Candidate source constellation, with all old templates preserved
at shifted positive indices and the actual fused source RawStar at 0.
This is a genuine raw constellation, not a diagram-level theorem. -/
def DiagramOver.nonloopCanonicalConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw (δ.nonloopCanonicalRawStar e₀ θ)

/-- The fused star's literal source ray count is precisely the
expected sum of the two deleted inventories. -/
theorem DiagramOver.nonloopCanonical_rayCount
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (δ.nonloopCanonicalRawStar e₀ θ).1 =
      δ.nonloopFusionRayCount e₀ := rfl

/-- Validity of every contracted vertex's source-star label under
the explicitly **candidate** source-index policy. -/
theorem DiagramOver.nonloopCanonical_vertexDefined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.nonloopCanonicalConstellation e₀ θ)
      (δ.shiftedContractionVertexLabel e₀ v) :=
  δ.shiftedContractionVertexLabel_defined e₀
    (δ.nonloopCanonicalRawStar e₀ θ) v

/-- Canonical surviving-ray count for **one** original star with
two different selected self-loop positions removed. -/
def DiagramOver.loopFusionRayCount
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : Nat :=
  (δ.diagram.presentation.map.edge e₀).left.count - 1 - 1

/-- Fully canonical finite numbering for both deleted positions of a
selected graph self-loop, with no second copy of the input star. -/
def DiagramOver.loopFusionIndex
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀) :
    IndexBijection (Fin (δ.loopFusionRayCount e₀))
      (δ.LoopFusedPositions e₀ hloop) :=
  loopFinPositions
    (δ.diagram.presentation.map.edge e₀).left.index
    (δ.loopRightPosition e₀ hloop)
    (δ.loopSelectedPositionsDistinct e₀ hloop)

/-- The actual source `RawStar` of a selected self-loop fusion.
Neither variable coding nor ray numbering is a hypothesis: both
are fixed by proved constructors. -/
def DiagramOver.loopCanonicalRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  δ.loopFusedRawStar e₀ hloop (δ.loopFusionRayCount e₀)
    (δ.loopFusionIndex e₀ hloop)
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ

/-- Every source ray of the canonical self-loop result comes from
exactly one surviving position of the same original star. -/
theorem DiagramOver.loopCanonicalRawStar_ray
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopCanonicalRawStar e₀ hloop θ).2
      ((δ.loopFusionIndex e₀ hloop).backward p) =
    (δ.loopFusedRay e₀ hloop θ p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.loopFusedRawStar_ray e₀ hloop
    (δ.loopFusionRayCount e₀) (δ.loopFusionIndex e₀ hloop)
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) θ p

/-- Candidate updated source constellation in the self-loop case,
with an actual source RawStar at 0 and all unrelated old templates
shifted intact to positive indices. -/
def DiagramOver.loopCanonicalConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw (δ.loopCanonicalRawStar e₀ hloop θ)

/-- Candidate contracted graph vertices remain source-labelled by
existing stars after this canonical self-loop fusion. -/
theorem DiagramOver.loopCanonical_vertexDefined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.loopCanonicalConstellation e₀ hloop θ)
      (δ.shiftedContractionVertexLabel e₀ v) :=
  δ.shiftedContractionVertexLabel_defined e₀
    (δ.loopCanonicalRawStar e₀ hloop θ) v

/-- **The fused star of a selected edge**: the two-star fusion for a non-loop,
the one-star fusion for a self-loop. The contraction step puts it at index 0
of Φ+φ. -/
noncomputable def DiagramOver.fusedRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  if hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀ then
    δ.loopCanonicalRawStar e₀ hloop θ
  else δ.nonloopCanonicalRawStar e₀ θ

end TranscendentalSyntax.SourceStellar
