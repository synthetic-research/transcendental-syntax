import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.FusionCanonical

/-!
# The occurrence-expanded residual constellation

`canonicalResidualRawStar` is the fused star of a selected edge, for both
a non-loop and a self-loop; the contraction step puts it at index 0 of
Φ+φ. `canonicalResidualConstellation` is the occurrence-expanded
constellation around it: the fused star, one separately substituted star
per original occurrence, and the untouched ambient templates. #45's
descent criterion and `Paper2022AlphaDescent` compare Φ+φ with it.

The step over Φ+φ used to be built through a residual diagram over this
constellation; #104 retired that construction (see the ownership
blueprint, §6).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Use the selected mathematical substitution to build the actual
one-star or two-star canonical fused raw star. No arbitrary star. -/
noncomputable def DiagramOver.canonicalResidualRawStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  if hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀ then
    δ.loopCanonicalRawStar e₀ hloop θ
  else δ.nonloopCanonicalRawStar e₀ θ

/-- The actual residual constellation, with a canonical fused star,
independently substituted old graph occurrences and intact ambient
source templates. It is a deliberate candidate index policy. -/
noncomputable def DiagramOver.canonicalResidualConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  δ.occurrenceExpandedConstellation θ (δ.canonicalResidualRawStar e₀ θ)

end TranscendentalSyntax.SourceStellar
