import TranscendentalSyntax.ContractionReindex
import TranscendentalSyntax.FusionFinPositions

/-!
# Canonical, unconditional numeric reindexing of a contracted graph

Previous `ContractionReindex.lean` constructed a true Fin-indexed
graph given `ContractionFinIndex` data. Here that data is *proved to
exist* for every selected graph edge:
- edge identities are `Fin (edgeCount-1)`, deleting only e₀;
- for a selected **self-loop**, vertices are still `Fin vertexCount`;
- for an edge joining **distinct** vertices, exactly one vertex slot is
  eliminated, leaving `Fin (vertexCount-1)`.

No arithmetic/finiteness lemma from Mathlib is needed.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Remove the source endpoint's finite index and use the remaining
target endpoint as the unique representative of the merged vertex.
Every other original graph vertex has exactly one slot. -/
def FiniteMultigraph.nonloopContractedVertexIso
    (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount)
    (hne : g.source e₀ ≠ g.target e₀) :
    IndexIso (Fin (g.vertexCount - 1)) (g.ContractedVertices e₀) := by
  let omission := omitFinPosition (g.source e₀)
  let target : {p : Fin g.vertexCount // p ≠ g.source e₀} :=
    ⟨g.target e₀, hne.symm⟩
  refine {
    forward := fun k =>
      if ht : (omission.forward k).val = g.target e₀ then .inr ()
      else .inl ⟨(omission.forward k).val,
        (omission.forward k).property, ht⟩
    backward := fun
      | .inr _ => omission.backward target
      | .inl p => omission.backward ⟨p.val, p.property.1⟩
    leftInv := ?_
    rightInv := ?_
  }
  · intro k
    change (if h : (omission.forward k).val = g.target e₀ then
      omission.backward target
      else omission.backward
        (⟨(omission.forward k).val, (omission.forward k).property⟩ :
          {p : Fin g.vertexCount // p ≠ g.source e₀})) = k
    split
    · have hh : omission.forward k = target := Subtype.ext (by
        exact (‹(omission.forward k).val = g.target e₀›))
      rw [← hh]
      exact omission.leftInv k
    · exact omission.leftInv k
  · intro p
    cases p with
    | inr u =>
        cases u
        change (if h : (omission.forward (omission.backward target)).val =
            g.target e₀ then Sum.inr ()
          else Sum.inl ⟨(omission.forward (omission.backward target)).val,
            (omission.forward (omission.backward target)).property, h⟩) =
            (Sum.inr () : g.ContractedVertices e₀)
        rw [omission.rightInv]
        simp [target]
    | inl p =>
        change (if h :
            (omission.forward
              (omission.backward
                (⟨p.val, p.property.1⟩ :
                  {q : Fin g.vertexCount // q ≠ g.source e₀}))).val =
                g.target e₀
          then Sum.inr ()
          else Sum.inl ⟨(omission.forward
              (omission.backward
                (⟨p.val, p.property.1⟩ :
                  {q : Fin g.vertexCount // q ≠ g.source e₀}))).val,
                (omission.forward
                  (omission.backward
                    (⟨p.val, p.property.1⟩ :
                      {q : Fin g.vertexCount // q ≠ g.source e₀}))).property,
                h⟩) = .inl p
        rw [omission.rightInv]
        have ht : p.val ≠ g.target e₀ := p.property.2
        simp [ht]

/-- Every finite multigraph and every selected edge admits an exact
and invertible finite numerical reindexing of the contracted graph.
Parallel edges, existing loops, and newly created loops all survive
as separate edge identities. -/
noncomputable def FiniteMultigraph.canonicalContractionFinIndex
    (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) :
    g.ContractionFinIndex e₀ := by
  by_cases h : g.source e₀ = g.target e₀
  · exact {
      vertexCount := g.vertexCount
      edgeCount := g.edgeCount - 1
      vertex := g.contractLoopVertexIso e₀ h
      edge := omitFinPosition e₀
    }
  · exact {
      vertexCount := g.vertexCount - 1
      edgeCount := g.edgeCount - 1
      vertex := g.nonloopContractedVertexIso e₀ h
      edge := omitFinPosition e₀
    }

/-- Contract any selected edge into an *actual* numerically indexed
source multigraph, requiring no external Fin numbering certificates. -/
noncomputable def FiniteMultigraph.contractToFinite
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) :
    FiniteMultigraph :=
  (g.canonicalContractionFinIndex e₀).toFiniteMultigraph

/-- The unconditional numeric graph contraction preserves
connectedness of the original graph for either selected-edge case. -/
theorem FiniteMultigraph.contractToFinite_connected
    (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount)
    (hc : g.Connected) :
    (g.contractToFinite e₀).Connected :=
  (g.canonicalContractionFinIndex e₀).connected hc

end TranscendentalSyntax.SourceStellar
