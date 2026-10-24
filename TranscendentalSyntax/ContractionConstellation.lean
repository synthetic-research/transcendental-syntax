import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.DiagramQuotient

/-!
# The constellation of one contraction step

ES2022 Def 2.22 puts the residual diagram over Φ+φ, the old constellation
with the fused star added. This module defines that constellation, with the
fused star at index 0 and the old templates shifted by one, and the labels
of the contracted diagram's vertices in it.

This module merges `ContractionFreshIndex`, `ContractionConstellation` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## A total source-star index allocation for a proposed contraction

Source constellations are Nat-indexed partial families, and their
support may occupy all of Nat. Therefore the hypothesis "pick a
fresh unused Nat index" is *not* a general theorem.

Instead, every old source index i moves to i+1, and the fused star
takes index 0 (`sourceIndicesWithFusedStar`). This deletes no star
template, so another diagram occurrence of a contracted template keeps
its star. It is the nondeleting Φ+φ of ES2022 Def 2.22; thesis §49.33
instead deletes the contracted templates and puts the fused star at a
fresh index (`ContractionThesisUpdate`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {A : Bool → Nat → Prop}

/-- Unconditionally adjoin one fused source star at reserved index 0.
Unlike picking a fresh Nat, this works even for fully-supported
countable constellations and never deletes an old source template. -/
def sourceIndicesWithFusedStar
    (Φ : RawConstellation σ) (fused : RawStar σ) :
    RawConstellation σ
  | 0 => some fused
  | n + 1 => Φ n

@[simp] theorem sourceIndicesWithFusedStar_zero
    (Φ : RawConstellation σ) (fused : RawStar σ) :
    sourceIndicesWithFusedStar Φ fused 0 = some fused := rfl

@[simp] theorem sourceIndicesWithFusedStar_succ
    (Φ : RawConstellation σ) (fused : RawStar σ) (i : Nat) :
    sourceIndicesWithFusedStar Φ fused (i + 1) = Φ i := rfl

/-- The updated template index for each contracted vertex: the new
fused occurrence uses 0 and each unaffected old occurrence retains
its full original source template under the +1 reindexing. -/
def DiagramOver.shiftedContractionVertexLabel
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat
  | .inr _ => 0
  | .inl v => δ.diagram.presentation.map.vertex v.val + 1

/-- Full vertex-domain admissibility without ANY global-fresh-index
assumption: all old stars are still present at their shifted labels,
including arbitrarily many repeated occurrences of a selected
template. A substituted fused star is still an input parameter. -/
theorem DiagramOver.shiftedContractionVertexLabel_defined
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ)
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (sourceIndicesWithFusedStar δ.raw fused)
      (δ.shiftedContractionVertexLabel e₀ v) := by
  cases v with
  | inr u =>
      cases u
      change (some fused).isSome = true
      rfl
  | inl u =>
      change (δ.raw (δ.diagram.presentation.map.vertex u.val)).isSome = true
      exact δ.diagram.presentation.map.vertexDefined u.val

/-- Every Fin-indexed re-enumeration of the contracted graph admits
the same total candidate source-vertex labels. -/
theorem DiagramOver.shiftedFinContractionVertexDefined
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (fused : RawStar σ) :
    ∀ v : Fin indices.vertexCount,
      Occurs (sourceIndicesWithFusedStar δ.raw fused)
        (δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward v)) := by
  intro v
  exact δ.shiftedContractionVertexLabel_defined e₀ fused
    (indices.vertex.forward v)

end TranscendentalSyntax.SourceStellar


/-!
## Eng–Seiller 2022 Def. 2.22: the nondeleting Φ+φ

Eng–Seiller's 2022 Definition 2.22 states that fusion creates a diagram
over D[Φ + φ; A], with the original constellation Φ still present and
a new fused star φ. Our concrete Nat-indexed presentation of that
nondeleting inventory is `sourceIndicesWithFusedStar δ.raw fused`:
source index 0 contains φ; source index i+1 contains old template i.

The occurrence-expanded constellation from PR #42
(`occurrenceExpandedConstellation`) is NOT that same raw family: after
the fused star at 0, it also holds a separately substituted star for
EACH original diagram occurrence, then every old source template at a
disjoint offset. #45's descent criterion compares the two
(`DiagramOver.paper2022_rawStarAgreement_iff`, `ContractionDescent`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The paper-style nondeleting fused constellation written with
our explicit Nat source-index convention (fused index 0; originals
at i+1). This is a representation of Φ + φ, *not* an assertion
about the thesis's distinct global-deleting index update. -/
def DiagramOver.withFusedStar
    (δ : DiagramOver Ψ A) (fused : RawStar σ) : RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw fused

end TranscendentalSyntax.SourceStellar
