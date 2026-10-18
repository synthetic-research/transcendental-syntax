import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.Indexing

/-!
# The graph carrier of one edge contraction

A contraction consumes exactly one *edge identity*. Every other edge
remains a distinct member of the residual edge family, even if its
endpoints become equal and it becomes a graph self-loop.

The resulting graph is indexed by explicit finite types, rather than
renumbered to `Fin n`. This isolates the graph-topology theorem from
the separate constellation, ray-index, and α-scope transport obligations.

For an edge between *distinct* vertices, the two vertices are replaced
by one merged vertex; for a graph self-loop, no vertex is deleted.
The connectedness theorem treats both cases uniformly. This constructs
a graph carrier and proves its connectivity, NOT a new
`PresentedDiagram`, whose homomorphism into a new source constellation
has not yet been supplied.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The vertices of the graph after contracting one selected edge.
The surviving vertices keep their original identity, and one merged
vertex represents both endpoints (one endpoint for a graph loop). -/
abbrev FiniteMultigraph.ContractedVertices (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) :=
  {v : Fin g.vertexCount //
    v ≠ g.source e₀ ∧ v ≠ g.target e₀} ⊕ Unit

/-- Every residual graph edge retains its original edge identity. -/
abbrev FiniteMultigraph.ContractedEdges (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) :=
  {e : Fin g.edgeCount // e ≠ e₀}

/-- Collapse exactly the two endpoint vertices of the chosen edge. -/
def FiniteMultigraph.contractVertex (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) (v : Fin g.vertexCount) :
    g.ContractedVertices e₀ :=
  if hs : v = g.source e₀ then .inr () else
  if ht : v = g.target e₀ then .inr () else
    .inl ⟨v, hs, ht⟩

@[simp] theorem FiniteMultigraph.contractVertex_source
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) :
    g.contractVertex e₀ (g.source e₀) = .inr () := by
  simp [FiniteMultigraph.contractVertex]

@[simp] theorem FiniteMultigraph.contractVertex_target
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) :
    g.contractVertex e₀ (g.target e₀) = .inr () := by
  by_cases h : g.target e₀ = g.source e₀
  · simp [FiniteMultigraph.contractVertex, h]
  · simp [FiniteMultigraph.contractVertex, h]

/-- Every new vertex has a preimage: no ghost or isolated artificial
vertex has been introduced by the contraction. -/
theorem FiniteMultigraph.contractVertex_surjective
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) :
    Function.Surjective (g.contractVertex e₀) := by
  intro v
  rcases v with v | u
  · exact ⟨v.val, by
      simp [FiniteMultigraph.contractVertex, v.property.1, v.property.2]⟩
  · cases u
    exact ⟨g.source e₀, by simp⟩

/-- Source and target of a surviving link in the contracted graph. -/
def FiniteMultigraph.contractedSource (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) (e : g.ContractedEdges e₀) :
    g.ContractedVertices e₀ :=
  g.contractVertex e₀ (g.source e.val)

def FiniteMultigraph.contractedTarget (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) (e : g.ContractedEdges e₀) :
    g.ContractedVertices e₀ :=
  g.contractVertex e₀ (g.target e.val)

/-- Walks in the exactly contracted finite-index graph carrier. -/
inductive FiniteMultigraph.ContractionWalk (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) :
    g.ContractedVertices e₀ → g.ContractedVertices e₀ → Prop where
  | refl (v : g.ContractedVertices e₀) : ContractionWalk g e₀ v v
  | step (e : g.ContractedEdges e₀)
      {u v w : g.ContractedVertices e₀}
      (adjacent :
        (u = g.contractedSource e₀ e ∧
          v = g.contractedTarget e₀ e) ∨
        (u = g.contractedTarget e₀ e ∧
          v = g.contractedSource e₀ e))
      (tail : ContractionWalk g e₀ v w) :
      ContractionWalk g e₀ u w

/-- The original selected edge becomes an identity path; other edges
remain steps with their original identities. -/
theorem FiniteMultigraph.Walk.contract
    {g : FiniteMultigraph} (e₀ : Fin g.edgeCount)
    {u v : Fin g.vertexCount}
    (path : g.Walk u v) :
    g.ContractionWalk e₀
      (g.contractVertex e₀ u) (g.contractVertex e₀ v) := by
  induction path with
  | refl v => exact .refl _
  | @step e x y z adjacent tail ih =>
      by_cases he : e = e₀
      · subst e
        have hu : g.contractVertex e₀ x =
            g.contractVertex e₀ y := by
          rcases adjacent with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
            simp
          · rw [hu, hv]
            simp
        rw [hu]
        exact ih
      · apply FiniteMultigraph.ContractionWalk.step
          ⟨e, he⟩ ?_ ih
        rcases adjacent with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨congrArg (g.contractVertex e₀) hu,
            congrArg (g.contractVertex e₀) hv⟩
        · exact Or.inr ⟨congrArg (g.contractVertex e₀) hu,
            congrArg (g.contractVertex e₀) hv⟩

/-- Contracting an edge of a connected graph leaves the residual
carrier connected, including the self-loop and parallel-edge cases. -/
theorem FiniteMultigraph.contraction_connected
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (hc : g.Connected) :
    ∀ u v : g.ContractedVertices e₀,
      g.ContractionWalk e₀ u v := by
  intro u v
  obtain ⟨a, ha⟩ := g.contractVertex_surjective e₀ u
  obtain ⟨b, hb⟩ := g.contractVertex_surjective e₀ v
  rw [← ha, ← hb]
  exact (hc.2 a b).contract e₀

/-- A surviving edge between the two contracted endpoint vertices
naturally becomes a graph self-loop; it is *not* silently dropped. -/
theorem FiniteMultigraph.parallelEdge_becomes_loop
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (e : g.ContractedEdges e₀)
    (hs : g.source e.val = g.source e₀)
    (ht : g.target e.val = g.target e₀) :
    g.contractedSource e₀ e = g.contractedTarget e₀ e := by
  simp [FiniteMultigraph.contractedSource,
    FiniteMultigraph.contractedTarget, hs, ht]

/-- A graph self-loop consumes only its edge identity and does not
delete its vertex. Both graph endpoints were already one vertex. -/
theorem FiniteMultigraph.contracted_loop_vertex
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (hloop : g.source e₀ = g.target e₀) :
    ∀ v : Fin g.vertexCount,
      g.contractVertex e₀ v = .inr () ↔ v = g.source e₀ := by
  intro v
  constructor
  · intro hv
    by_cases hs : v = g.source e₀
    · exact hs
    · have ht : v ≠ g.target e₀ := by simpa [← hloop] using hs
      have h : g.contractVertex e₀ v =
          Sum.inl (⟨v, hs, ht⟩ :
            {u : Fin g.vertexCount //
              u ≠ g.source e₀ ∧ u ≠ g.target e₀}) := by
        simp [FiniteMultigraph.contractVertex, hs, ht]
      rw [h] at hv
      cases hv
  · intro hv
    subst v
    simp

/-- In the self-loop branch contraction does not identify two
*distinct* original vertices. Every old graph vertex corresponds to
exactly one new vertex, so the vertex replacement is only a
renaming of the graph's vertex inventory (while the selected edge
is still deleted). -/
theorem FiniteMultigraph.contractVertex_injective_of_loop
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (hloop : g.source e₀ = g.target e₀) :
    Function.Injective (g.contractVertex e₀) := by
  intro u v h
  by_cases hu : u = g.source e₀
  · have hcu : g.contractVertex e₀ u = .inr () := by
      rw [hu]
      simp
    have hcv : g.contractVertex e₀ v = .inr () :=
      h.symm.trans hcu
    have hv := (g.contracted_loop_vertex e₀ hloop v).mp hcv
    exact hu.trans hv.symm
  · by_cases hv : v = g.source e₀
    · have hcv : g.contractVertex e₀ v = .inr () := by
        rw [hv]
        simp
      have hcu : g.contractVertex e₀ u = .inr () :=
        h.trans hcv
      exact False.elim (hu
        ((g.contracted_loop_vertex e₀ hloop u).mp hcu))
    · have hu' : u ≠ g.target e₀ := by
        simpa [← hloop] using hu
      have hv' : v ≠ g.target e₀ := by
        simpa [← hloop] using hv
      have heq :
          (Sum.inl (⟨u, hu, hu'⟩ :
            {w : Fin g.vertexCount //
              w ≠ g.source e₀ ∧ w ≠ g.target e₀}) :
            g.ContractedVertices e₀) =
          Sum.inl (⟨v, hv, hv'⟩ :
            {w : Fin g.vertexCount //
              w ≠ g.source e₀ ∧ w ≠ g.target e₀}) := by
        simpa [FiniteMultigraph.contractVertex, hu, hu', hv, hv'] using h
      have hsub := Sum.inl.inj heq
      exact congrArg Subtype.val hsub

/-- For a selected graph self-loop the contraction vertex map is a
bijection. In particular, it does not duplicate or collapse a second
occurrence of the same source-star template. -/
noncomputable def FiniteMultigraph.contractLoopVertexIso
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (hloop : g.source e₀ = g.target e₀) :
    IndexIso (Fin g.vertexCount) (g.ContractedVertices e₀) where
  forward := g.contractVertex e₀
  backward := fun p => Classical.choose (g.contractVertex_surjective e₀ p)
  leftInv := by
    intro v
    exact (g.contractVertex_injective_of_loop e₀ hloop)
      (Classical.choose_spec
        (g.contractVertex_surjective e₀ (g.contractVertex e₀ v)))
  rightInv := by
    intro p
    exact Classical.choose_spec (g.contractVertex_surjective e₀ p)

end TranscendentalSyntax.SourceStellar
