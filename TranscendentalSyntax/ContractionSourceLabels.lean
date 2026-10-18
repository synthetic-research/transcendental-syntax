import TranscendentalSyntax.ContractionRayPorts
import TranscendentalSyntax.ContractionReindex

/-!
# Source-index domain of a contracted graph: explicit policy alternatives

The 2026 HAL thesis §49.33 prints an updated constellation index
set deleting the two old star-template indices and introducing a fresh
fused index, even though §49.18 explicitly permits another diagram
vertex to reference one of those old templates. Under a *literal
global-deletion* reading an unaffected occurrence can become ill-typed.

We prove that obstruction as a conditional theorem, and give a
separately **labelled candidate policy** that preserves the old source
templates while adding one fresh fused template. This candidate
guarantees every contracted graph vertex still refers to a defined
star. It is NOT claimed to implement the exact source rewrite:
retaining source templates may enlarge the ambient dependency graph,
and duality of updated surviving edges and source actualisation remain
separate proof obligations.

The fused source RawStar is a supplied parameter, not a theorem that
the occurrence-scoped substitution has been repacked into Nat syntax.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Literal deletion of a selected source template cannot preserve a
different diagram occurrence labelled by that same template. This is
a statement about the **printed global-index interpretation**, not
a claim that Eng intended that reading. -/
theorem DiagramOver.deletedTemplate_strands_repeatedOccurrence
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : Fin δ.diagram.presentation.graph.vertexCount)
    (same : δ.diagram.presentation.map.vertex u =
      δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀))
    (rawNew : RawConstellation σ)
    (deleted : rawNew
      (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) = none) :
    ¬ Occurs rawNew (δ.diagram.presentation.map.vertex u) := by
  simp [Occurs, same, deleted]

/-- One possible *nondeleting* raw constellation policy: keep every
source template and adjoin a newly constructed fused star at a fresh
index. We keep this distinct from the printed §49.33 update. -/
def DiagramOver.constellationWithFreshFusedStar
    (δ : DiagramOver Ψ A)
    (fresh : Nat) (fused : RawStar σ) :
    RawConstellation σ :=
  fun i => if i = fresh then some fused else δ.raw i

theorem DiagramOver.fresh_is_not_existingOccurrence
    (δ : DiagramOver Ψ A)
    (fresh : Nat)
    (hfresh : δ.raw fresh = none)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v ≠ fresh := by
  intro hv
  have he := δ.diagram.presentation.map.vertexDefined v
  unfold Occurs at he
  rw [hv, hfresh] at he
  simp at he

/-- Every originally used source-star template remains defined, and
its full raw star is unchanged, under the candidate nondeleting policy. -/
theorem DiagramOver.freshPolicy_keeps_oldStar
    (δ : DiagramOver Ψ A)
    (fresh : Nat) (hfresh : δ.raw fresh = none)
    (fused : RawStar σ)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.constellationWithFreshFusedStar fresh fused
      (δ.diagram.presentation.map.vertex v) =
      δ.raw (δ.diagram.presentation.map.vertex v) := by
  simp [DiagramOver.constellationWithFreshFusedStar,
    δ.fresh_is_not_existingOccurrence fresh hfresh v]

/-- In the candidate policy, the new contracted-graph vertex carries
the fused template; untouched graph vertices keep their original
source labels, even if some originally shared one template index. -/
def DiagramOver.contractedVertexSourceLabel
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fresh : Nat) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat
  | .inr _ => fresh
  | .inl v => δ.diagram.presentation.map.vertex v.val

/-- Complete **vertex-domain** well-typedness of the candidate updated
constellation, for both self-loop and non-loop contraction.
No constraint disallows repeated old templates. -/
theorem DiagramOver.contractedVertexSourceLabel_defined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fresh : Nat)
    (hfresh : δ.raw fresh = none)
    (fused : RawStar σ)
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.constellationWithFreshFusedStar fresh fused)
      (δ.contractedVertexSourceLabel e₀ fresh v) := by
  cases v with
  | inr u =>
      cases u
      simp [Occurs, DiagramOver.contractedVertexSourceLabel,
        DiagramOver.constellationWithFreshFusedStar]
  | inl u =>
      change Occurs (δ.constellationWithFreshFusedStar fresh fused)
        (δ.diagram.presentation.map.vertex u.val)
      change (δ.constellationWithFreshFusedStar fresh fused
        (δ.diagram.presentation.map.vertex u.val)).isSome = true
      rw [δ.freshPolicy_keeps_oldStar fresh hfresh fused u.val]
      exact δ.diagram.presentation.map.vertexDefined u.val

/-- The *vertex* part of the prospective graph homomorphism,
after reindexing the contracted graph into the required FiniteMultigraph
API, over the nondeleting candidate source constellation. The edge
part (and dependency-edge duality) remains an open obligation. -/
def DiagramOver.reindexedContractionVertexLabels
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (fresh : Nat) (_fused : RawStar σ) :
    Fin indices.vertexCount → Nat :=
  fun v => δ.contractedVertexSourceLabel e₀ fresh
    (indices.vertex.forward v)

/-- Every vertex of the genuinely Fin-indexed contracted graph has a
defined source-star label under the candidate nondeleting policy.
This witnesses the `vertexDefined` field of a prospective
GraphHomomorphism, though it supplies no edge map or duality. -/
theorem DiagramOver.reindexedContractionVertexDefined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (fresh : Nat)
    (hfresh : δ.raw fresh = none)
    (fused : RawStar σ) :
    ∀ v : Fin indices.vertexCount,
      Occurs (δ.constellationWithFreshFusedStar fresh fused)
        (δ.reindexedContractionVertexLabels e₀ indices fresh fused v) := by
  intro v
  exact δ.contractedVertexSourceLabel_defined e₀
    fresh hfresh fused (indices.vertex.forward v)

end TranscendentalSyntax.SourceStellar
