import TranscendentalSyntax.ContractionCarrier

/-!
# Re-enumerating a contracted graph in the FiniteMultigraph API

The contracted graph carrier has finite, concrete vertex and edge
identities. A source `FiniteMultigraph`, however, numbers them by
`Fin vertexCount` and `Fin edgeCount`. This file states the exact
finite reindexing data and constructs an honest `FiniteMultigraph`
from it, proving that graph walks and connectivity transport.

The structure `ContractionFinIndex` is explicit reindexing input.
This module does not yet prove the existence of those index
bijections for every graph. Thus `toFiniteMultigraph` is an
*unconditional construction from an index certificate*, not an
unconditional full stellar diagram contraction.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Certified numbering of all and only the contracted graph vertices
and the surviving edge identities by finite numeric index sets. -/
structure FiniteMultigraph.ContractionFinIndex
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) where
  vertexCount : Nat
  edgeCount : Nat
  vertex : IndexIso (Fin vertexCount) (g.ContractedVertices e₀)
  edge : IndexIso (Fin edgeCount) (g.ContractedEdges e₀)

/-- Source-level Fin-indexed multigraph presenting exactly the
contracted graph and exactly the surviving original edges. -/
def FiniteMultigraph.ContractionFinIndex.toFiniteMultigraph
    {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    (indices : g.ContractionFinIndex e₀) : FiniteMultigraph where
  vertexCount := indices.vertexCount
  edgeCount := indices.edgeCount
  source := fun e =>
    indices.vertex.backward
      (g.contractedSource e₀ (indices.edge.forward e))
  target := fun e =>
    indices.vertex.backward
      (g.contractedTarget e₀ (indices.edge.forward e))

theorem FiniteMultigraph.ContractionFinIndex.source_eq
    {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    (indices : g.ContractionFinIndex e₀)
    (e : g.ContractedEdges e₀) :
    indices.toFiniteMultigraph.source (indices.edge.backward e) =
    indices.vertex.backward (g.contractedSource e₀ e) := by
  simp [FiniteMultigraph.ContractionFinIndex.toFiniteMultigraph,
    indices.edge.rightInv]

theorem FiniteMultigraph.ContractionFinIndex.target_eq
    {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    (indices : g.ContractionFinIndex e₀)
    (e : g.ContractedEdges e₀) :
    indices.toFiniteMultigraph.target (indices.edge.backward e) =
    indices.vertex.backward (g.contractedTarget e₀ e) := by
  simp [FiniteMultigraph.ContractionFinIndex.toFiniteMultigraph,
    indices.edge.rightInv]

/-- Exact transport of each contracted walk to the numeric graph:
every edge identity is mapped through the inverse certified
reindexing, including edges which have become graph self-loops. -/
theorem FiniteMultigraph.ContractionWalk.toFinWalk
    {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    (indices : g.ContractionFinIndex e₀)
    {u v : g.ContractedVertices e₀}
    (walk : g.ContractionWalk e₀ u v) :
    indices.toFiniteMultigraph.Walk
      (indices.vertex.backward u) (indices.vertex.backward v) := by
  induction walk with
  | refl v => exact .refl _
  | @step e x y z adjacent tail ih =>
      refine .step (indices.edge.backward e) ?_ ih
      rcases adjacent with h | h
      · exact Or.inl ⟨
          (congrArg indices.vertex.backward h.1).trans
            (indices.source_eq e).symm,
          (congrArg indices.vertex.backward h.2).trans
            (indices.target_eq e).symm⟩
      · exact Or.inr ⟨
          (congrArg indices.vertex.backward h.1).trans
            (indices.target_eq e).symm,
          (congrArg indices.vertex.backward h.2).trans
            (indices.source_eq e).symm⟩

/-- Every genuine Fin-indexed presentation of the contracted carrier
is connected when the original graph was connected. -/
theorem FiniteMultigraph.ContractionFinIndex.connected
    {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    (indices : g.ContractionFinIndex e₀)
    (hc : g.Connected) :
    indices.toFiniteMultigraph.Connected := by
  constructor
  · have hn : (indices.vertex.backward (.inr ())).val <
        indices.vertexCount :=
      (indices.vertex.backward (.inr ())).isLt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  · intro x y
    let u := indices.vertex.forward x
    let v := indices.vertex.forward y
    have hwalk := (g.contraction_connected e₀ hc u v).toFinWalk indices
    simpa [u, v, indices.vertex.leftInv] using hwalk

end TranscendentalSyntax.SourceStellar
