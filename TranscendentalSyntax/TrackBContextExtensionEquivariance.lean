import TranscendentalSyntax.TrackBContextActualisation
import TranscendentalSyntax.DiagramExtension

/-!
# Track B — source extension embeddings are equivariant

Structural saturation is defined through labelled injective diagram
embeddings. We prove that when a raw source-index automorphism fixes
both raw constellation values, the exact existence of an embedding
between two real diagrams is invariant under simultaneous relabelling.

For the nondeleting context Φ+φ, swapUnderContext is involutive and
preserves the literal raw inventory for any adjoined star. This gives
a conditional context embedding equivalence for any pair of diagrams
over that literal raw source.

This is not yet an unconditional SourceExtension theorem on quotient
classes represented by arbitrary alpha-renamed raw inventories.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Forward transport of a *real* subgraph embedding, preserving
graph vertex/edge injections and the exact undirected source-ray
link incidence. Only the two source-star label maps change. -/
def DiagramEmbedding.relabelAtPreservedSource
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (π : Nat → Nat)
    (hδ : ∀ i, δ.raw (π i) = δ.raw i)
    (hε : ∀ i, ε.raw (π i) = ε.raw i)
    (f : DiagramEmbedding δ ε) :
    DiagramEmbedding
      (DiagramOver.relabelAtPreservedSource δ π hδ)
      (DiagramOver.relabelAtPreservedSource ε π hε) where
  vertex := f.vertex
  edge := f.edge
  starLabel := by
    intro v
    exact congrArg π (f.starLabel v)
  rayLink := by
    intro e
    exact f.rayLink e

/-- Any involutive raw-index symmetry preserving the source
inventory preserves and reflects existence of labelled subgraph
embeddings between valid diagrams. This includes embeddings with
additional vertices, links and arbitrary repeated templates. -/
theorem diagramEmbedding_iff_under_involution
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat)
    (hinv : ∀ i, π (π i) = i)
    (δ ε : DiagramOver Ψ A)
    (hδ : ∀ i, δ.raw (π i) = δ.raw i)
    (hε : ∀ i, ε.raw (π i) = ε.raw i) :
    Nonempty (DiagramEmbedding δ ε) ↔
    Nonempty (DiagramEmbedding
      (DiagramOver.relabelAtPreservedSource δ π hδ)
      (DiagramOver.relabelAtPreservedSource ε π hε)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨DiagramEmbedding.relabelAtPreservedSource π hδ hε f⟩
  · rintro ⟨f⟩
    refine ⟨{
      vertex := f.vertex
      edge := f.edge
      starLabel := ?_
      rayLink := ?_
    }⟩
    · intro v
      have h := f.starLabel v
      change π (δ.diagram.presentation.map.vertex v) =
        π (ε.diagram.presentation.map.vertex (f.vertex.forward v)) at h
      have h' := congrArg π h
      simpa only [hinv] using h'
    · intro e
      exact f.rayLink e

/-- The context operation itself is a genuine source-value-preserving
automorphism for ANY context star, hence the representative-level
extension preorder is equivariant for a pair of diagrams whose
chosen raw presentations are the literal extended constellation. -/
theorem source_context_embedding_equivariant
    (context : RawStar σ)
    (δ ε : DiagramOver
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C)
    (hδ : δ.raw = sourceIndicesWithFusedStar Φ context)
    (hε : ε.raw = sourceIndicesWithFusedStar Φ context) :
    ∃ (hd : ∀ i, δ.raw (swapUnderContext i) = δ.raw i)
      (he : ∀ i, ε.raw (swapUnderContext i) = ε.raw i),
      Nonempty (DiagramEmbedding δ ε) ↔
      Nonempty (DiagramEmbedding
        (DiagramOver.relabelAtPreservedSource δ swapUnderContext hd)
        (DiagramOver.relabelAtPreservedSource ε swapUnderContext he)) := by
  have hd : ∀ i, δ.raw (swapUnderContext i) = δ.raw i := by
    intro i
    rw [hδ]
    exact swapUnderContext_preserves_raw context i
  have he : ∀ i, ε.raw (swapUnderContext i) = ε.raw i := by
    intro i
    rw [hε]
    exact swapUnderContext_preserves_raw context i
  exact ⟨hd, he,
    diagramEmbedding_iff_under_involution swapUnderContext
      swapUnderContext_involutive δ ε hd he⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
