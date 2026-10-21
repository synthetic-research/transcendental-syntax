import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.Indexing
import TranscendentalSyntax.FusionFinPositions
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FreeRays

/-!
# The graph of one contraction step

The graph side of contracting one edge (thesis §49.33). The edge identity
is consumed, the incident vertices merge (a self-loop keeps its vertex), and
the result is renumbered as a finite multigraph. Unselected edges keep their
ray ports, and the module records which ports survive.

This module merges `ContractionCarrier`, `ContractionReindex`, `ContractionFinIndexTotal`, `ContractionIncidence`, `ContractionRayPorts`, `FusionPorts` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## The graph carrier of one edge contraction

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

@[simp] theorem FiniteMultigraph.contractVertex_untouched
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (v : {v : Fin g.vertexCount // v ≠ g.source e₀ ∧ v ≠ g.target e₀}) :
    g.contractVertex e₀ v.val = .inl v := by
  unfold FiniteMultigraph.contractVertex
  rw [dite_eq_right v.property.1, dite_eq_right v.property.2]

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
noncomputable def FiniteMultigraph.contractLoopVertexBijection
    (g : FiniteMultigraph) (e₀ : Fin g.edgeCount)
    (hloop : g.source e₀ = g.target e₀) :
    IndexBijection (Fin g.vertexCount) (g.ContractedVertices e₀) where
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


/-!
## Re-enumerating a contracted graph in the FiniteMultigraph API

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
  vertex : IndexBijection (Fin vertexCount) (g.ContractedVertices e₀)
  edge : IndexBijection (Fin edgeCount) (g.ContractedEdges e₀)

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
    have hwalk := (g.contraction_connected e₀ hc
      (indices.vertex.forward x) (indices.vertex.forward y)).toFinWalk indices
    rwa [indices.vertex.leftInv x, indices.vertex.leftInv y] at hwalk

end TranscendentalSyntax.SourceStellar


/-!
## Canonical, unconditional numeric reindexing of a contracted graph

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
def FiniteMultigraph.nonloopContractedVertexBijection
    (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount)
    (hne : g.source e₀ ≠ g.target e₀) :
    IndexBijection (Fin (g.vertexCount - 1)) (g.ContractedVertices e₀) := by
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
    by_cases ht : (omission.forward k).val = g.target e₀
    · simp only [dite_eq_left ht]
      have hh : omission.forward k = target := Subtype.ext ht
      rw [← hh]
      exact omission.leftInv k
    · simp only [dite_eq_right ht]
      exact omission.leftInv k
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
      vertex := g.contractLoopVertexBijection e₀ h
      edge := omitFinPosition e₀
    }
  · exact {
      vertexCount := g.vertexCount - 1
      edgeCount := g.edgeCount - 1
      vertex := g.nonloopContractedVertexBijection e₀ h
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


/-!
## Surviving edge-end incidences on the contracted graph carrier

On a ray-injective diagram, all *unselected* edge identities keep their
two original ray ports after removing one selected edge. Each old port
is attached to the image of its original vertex under graph contraction.

The proof is valid for both inter-vertex contraction and the self-loop
case, and retains parallel edges. It does not yet give new ray positions
on the fused source star or reestablish the complete dependency-graph
homomorphism into a modified constellation (Eng's thesis §49.33).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- One ray occurrence that is not an endpoint of the consumed link. -/
abbrev DiagramOver.ResidualPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : RayPort δ.diagram.presentation.graph //
    ¬ PortUsedBy δ p e₀}

/-- Every remaining indexed edge end has a ray occurrence that survives
the selected fusion. Critically, two ends of a graph loop stay distinct. -/
def DiagramOver.residualEndpointPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) : δ.ResidualPort e₀ :=
  ⟨δ.portAtEdgeSide e.val side, by
    intro hconsumed
    exact e.property (hi (δ.portAtEdgeSide e.val side)
      e.val e₀ (δ.portAtEdgeSide_usedBy e.val side)
      hconsumed)⟩

/-- The residual ray port is attached to the correct new graph vertex.
The statement works whether the edge becomes a loop after contraction
or was already a loop before contraction. -/
theorem DiagramOver.residualEndpoint_vertex
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    δ.diagram.presentation.graph.contractVertex e₀
      (δ.residualEndpointPort hi e₀ e side).val.vertex =
    if side then
      δ.diagram.presentation.graph.contractedTarget e₀ e
    else
      δ.diagram.presentation.graph.contractedSource e₀ e := by
  cases side <;>
    rfl

/-- No two different unconsumed edge-end incidences can become the same
surviving original port. Port identity retains the original occurrence
and position even when graph vertices are contracted together. -/
theorem DiagramOver.residualEndpoint_injective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Function.Injective
      (fun es : δ.diagram.presentation.graph.ContractedEdges e₀ × Bool =>
        δ.residualEndpointPort hi e₀ es.1 es.2) := by
  intro x y hxy
  rcases x with ⟨e, s⟩
  rcases y with ⟨f, t⟩
  have hp : δ.portAtEdgeSide e.val s =
      δ.portAtEdgeSide f.val t :=
    congrArg Subtype.val hxy
  have heq : (e.val, s) = (f.val, t) :=
    (δ.incidencePortInjective_of_rayInjective hi) hp
  have hedge : e = f :=
    Subtype.ext (congrArg Prod.fst heq)
  cases hedge
  have hside : s = t := congrArg Prod.snd heq
  cases hside
  rfl

/-- Edge endpoints cannot use either consumed port; any
literal port-preserving reindexing of the contracted graph has this
necessary well-definedness property automatically. -/
theorem DiagramOver.residualEndpoint_ne_consumed
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    ¬ PortUsedBy δ
      (δ.portAtEdgeSide e.val side) e₀ :=
  (δ.residualEndpointPort hi e₀ e side).property

/-- Incidence in the residual graph, measured by old occurrence
ports and the explicitly retained edge identities. The selected edge
is no longer an inhabitant of `ContractedEdges`. -/
def DiagramOver.ResidualPortIncident
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) : Prop :=
  ∃ e : δ.diagram.presentation.graph.ContractedEdges e₀,
    PortUsedBy δ p.val e.val

/-- For an original ray occurrence other than the two consumed ports,
removing the selected edge leaves its link-incidence predicate exactly
unchanged. This does *not* depend on ray-injectivity: a consumed port
has already been ruled out by the residual-port subtype. -/
theorem DiagramOver.residualPortIncident_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) :
    δ.ResidualPortIncident e₀ p ↔ PortIncident δ p.val := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.val, he⟩
  · rintro ⟨e, he⟩
    have hne : e ≠ e₀ := by
      intro heq
      cases heq
      exact p.property he
    exact ⟨⟨e, hne⟩, he⟩

/-- Preservation of **diagram-occurrence** free-ray status on every
surviving old port. This is a partial-result lemma for a future
actualisation proof; it does not identify this local `FreePort` with
the global dependency-graph-degree expression printed in thesis
§49.21, nor provide the new constellation's free-ray family. -/
theorem DiagramOver.residualPort_free_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) :
    (PortAvailable δ p.val ∧
      ¬ δ.ResidualPortIncident e₀ p) ↔
      FreePort δ p.val := by
  unfold FreePort
  exact and_congr Iff.rfl
    (not_congr (δ.residualPortIncident_iff_original e₀ p))

end TranscendentalSyntax.SourceStellar


/-!
## Ray ports on the contracted graph carrier

A contracted ray port records the *new* graph vertex together with the
specific surviving ray position of an *original diagram occurrence*.
The locality equality is part of the type. This does not identify two
old ports that happen to share one source-star template or ray value.

All surviving ports are carried over, not just the endpoints of
surviving edges, so original free-ray occurrences are retained as
well. This makes the topology-to-ray bridge explicit for both selected
self-loops and non-loop edges. No claim is made yet that the resulting
types have been repacked into Fin-indexed source stars or that the
updated constellation defines a source diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Ray occurrence in the residual graph: an old nonconsumed port
attached to the exact image of its old graph vertex under contraction. -/
structure DiagramOver.ContractedRayPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) where
  vertex : δ.diagram.presentation.graph.ContractedVertices e₀
  original : δ.ResidualPort e₀
  located : vertex =
    δ.diagram.presentation.graph.contractVertex e₀ original.val.vertex

/-- Canonical lift of any surviving occurrence to its new graph vertex,
without discarding occurrence identity or the old position. -/
def DiagramOver.transportResidualPort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) : δ.ContractedRayPort e₀ where
  vertex := δ.diagram.presentation.graph.contractVertex e₀ p.val.vertex
  original := p
  located := rfl

/-- Transporting back to the original nonconsumed port is a bijection;
in particular graph contraction cannot silently merge equal source-star
ray values from distinct old occurrences. -/
def DiagramOver.contractedPortBijection
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    IndexBijection (δ.ResidualPort e₀) (δ.ContractedRayPort e₀) where
  forward := δ.transportResidualPort e₀
  backward := DiagramOver.ContractedRayPort.original
  leftInv := by intro p; rfl
  rightInv := by
    intro p
    cases p with
    | mk v o h =>
      cases h
      rfl

/-- A surviving edge end is genuinely a port *at the corresponding
new endpoint vertex*, even for an edge that becomes a graph loop. -/
def DiagramOver.contractedEndpointPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) : δ.ContractedRayPort e₀ :=
  δ.transportResidualPort e₀ (δ.residualEndpointPort hi e₀ e side)

theorem DiagramOver.contractedEndpointPort_vertex
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    (δ.contractedEndpointPort hi e₀ e side).vertex =
    if side then
      δ.diagram.presentation.graph.contractedTarget e₀ e
    else
      δ.diagram.presentation.graph.contractedSource e₀ e := by
  cases side <;> rfl

/-- Distinct retained (edge, side) incidences cannot map to an
identical contracted ray port, even if their graph vertices have
been identified by the contraction. -/
theorem DiagramOver.contractedEndpointPort_injective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Function.Injective
      (fun es : δ.diagram.presentation.graph.ContractedEdges e₀ × Bool =>
        δ.contractedEndpointPort hi e₀ es.1 es.2) := by
  intro x y h
  apply δ.residualEndpoint_injective hi e₀
  exact congrArg DiagramOver.ContractedRayPort.original h

/-- The exact residual-edge incidence predicate uses original
edge identities, but it is now attached to a contracted ray port. -/
def DiagramOver.ContractedPortIncident
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) : Prop :=
  ∃ e : δ.diagram.presentation.graph.ContractedEdges e₀,
    PortUsedBy δ p.original.val e.val

/-- The graph contraction leaves the *old occurrence-local* incidence
status unchanged on every surviving ray, including unused rays.
This does not equate the predicate with Eng's dependency-graph degree
formula for free(δ) in thesis §49.21. -/
theorem DiagramOver.contractedPortIncident_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) :
    δ.ContractedPortIncident e₀ p ↔
      PortIncident δ p.original.val := by
  exact δ.residualPortIncident_iff_original e₀ p.original

/-- Every available, originally free ray occurrence remains free as a
contracted port, not just the endpoints of linked rays. -/
theorem DiagramOver.contractedPortFree_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) :
    (PortAvailable δ p.original.val ∧
      ¬ δ.ContractedPortIncident e₀ p) ↔
      FreePort δ p.original.val := by
  exact δ.residualPort_free_iff_original e₀ p.original

end TranscendentalSyntax.SourceStellar


/-!
## Port survival under candidate graph-level fusion

Eng–Seiller 2022 Definition 2.16 permits a simple ray-link graph
in which distinct edges use the same *ray occurrence*. Definition 2.22
then removes both ray ports selected by the fused edge and reconnects
remaining diagram edges after merging the incident star occurrences.

Before specifying a contracted diagram, we check whether the
unfused edge identities can retain their actual indexed ray endpoints
after the two fused ports have been removed.

The construction is deliberately *not* a fusion algorithm. It proves
the precise precondition for a "literal residual" which retains every
other link and its exact old ray port, as well as a failure theorem
when a remaining edge refers to a consumed port.

This does not rule out a genuinely different source interpretation
that explicitly rewires, duplicates or eliminates residual links.
Such a rule must be sourced and stated before being formalised.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual source ray ports remaining after consuming both ports
selected by the fused edge. No term-value equality is used here. -/
def SurvivingPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : RayPort δ.diagram.presentation.graph //
    ¬ PortUsedBy δ p e₀}

/-- Every other edge uses only surviving ray occurrences. This is
a condition on *individual edges and indexed ports*, not a
restriction on duplicate star templates or on equation solvability. -/
def FusionPortSafe (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  ∀ (e : Fin δ.diagram.presentation.graph.edgeCount),
    e ≠ e₀ →
    ∀ (p : RayPort δ.diagram.presentation.graph),
      PortUsedBy δ p e → ¬ PortUsedBy δ p e₀

/-- A witness that every remaining edge can retain its exact ray-port
endpoints as members of the surviving-port set. The two equalities
prevent remapping an invalid endpoint to a convenient different ray. -/
structure LiteralFusionPortTrace (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) where
  left : (e : {e : Fin δ.diagram.presentation.graph.edgeCount // e ≠ e₀}) →
    SurvivingPort δ e₀
  right : (e : {e : Fin δ.diagram.presentation.graph.edgeCount // e ≠ e₀}) →
    SurvivingPort δ e₀
  left_eq : ∀ e, (left e).val = δ.diagram.presentation.leftPort e.val
  right_eq : ∀ e, (right e).val = δ.diagram.presentation.rightPort e.val

/-- A literal residual endpoint assignment is possible exactly when
no remaining edge uses either of the two consumed ray occurrences.
This is independent of the source unification problem. -/
theorem literalFusionPortTrace_iff_safe
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Nonempty (LiteralFusionPortTrace δ e₀) ↔ FusionPortSafe δ e₀ := by
  constructor
  · rintro ⟨t⟩
    intro e hne p hp
    rcases hp with hleft | hright
    · intro hused
      have h := (t.left ⟨e, hne⟩).property
      rw [t.left_eq ⟨e, hne⟩] at h
      exact h (hleft.symm ▸ hused)
    · intro hused
      have h := (t.right ⟨e, hne⟩).property
      rw [t.right_eq ⟨e, hne⟩] at h
      exact h (hright.symm ▸ hused)
  · intro hs
    exact ⟨{
      left := fun e =>
        ⟨δ.diagram.presentation.leftPort e.val,
          hs e.val e.property _ (Or.inl rfl)⟩
      right := fun e =>
        ⟨δ.diagram.presentation.rightPort e.val,
          hs e.val e.property _ (Or.inr rfl)⟩
      left_eq := by intro e; rfl
      right_eq := by intro e; rfl
    }⟩

/-- 2020 ray-injectivity guarantees literal port survival for every
edge chosen for fusion. The permissive 2022 simple-link condition
does not imply this property. -/
theorem fusionPortSafe_of_rayInjective
    (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    FusionPortSafe δ e₀ := by
  intro e hne p he hselected
  exact hne (hi p e e₀ he hselected)

/-- Exact equivalence of admissibility and **uniform port safety**
for the literal contraction reading. Every link may be chosen as
the consumed edge while retaining the remaining link-port
assignments exactly if and only if no ray occurrence is linked by
two distinct edges.

This theorem is solely about residual *port survival*, not the
existence of a valid fused graph with propagated substitutions. -/
theorem all_fusionPortSafe_iff_rayInjective
    (δ : DiagramOver Ψ A) :
    (∀ e₀ : Fin δ.diagram.presentation.graph.edgeCount,
      FusionPortSafe δ e₀) ↔ DiagramRayInjective δ := by
  constructor
  · intro hs p e f he hf
    by_cases hne : e = f
    · exact hne
    · exact False.elim ((hs f e hne p he) hf)
  · intro hi e₀
    exact fusionPortSafe_of_rayInjective δ hi e₀

/-- Contrapositive obstruction: a distinct link sharing a consumed
ray makes *any* literal port-preserving residual impossible. -/
theorem no_literalFusionPortTrace_of_shared
    (δ : DiagramOver Ψ A)
    (e₀ e : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e ≠ e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hother : PortUsedBy δ p e)
    (hconsumed : PortUsedBy δ p e₀) :
    ¬ Nonempty (LiteralFusionPortTrace δ e₀) := by
  intro ht
  exact ((literalFusionPortTrace_iff_safe δ e₀).mp ht
    e hne p hother) hconsumed

/-- The graph's exact surviving edge-index bijection identifies the
endpoint's new contracted vertex with contraction of its ORIGINAL
source ray port. This is the bridge from old-port-based routing to
new graph homomorphism edge endpoints. -/
theorem DiagramOver.retainedEdge_newVertex_eq
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (e : Fin indices.edgeCount) (side : Bool) :
    indices.vertex.forward
      (if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e) =
      δ.diagram.presentation.graph.contractVertex e₀
        (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex := by
  cases side with
  | false =>
      change indices.vertex.forward
        (indices.vertex.backward
          (δ.diagram.presentation.graph.contractedSource e₀
            (indices.edge.forward e))) =
        δ.diagram.presentation.graph.contractedSource e₀
          (indices.edge.forward e)
      exact indices.vertex.rightInv _
  | true =>
      change indices.vertex.forward
        (indices.vertex.backward
          (δ.diagram.presentation.graph.contractedTarget e₀
            (indices.edge.forward e))) =
        δ.diagram.presentation.graph.contractedTarget e₀
          (indices.edge.forward e)
      exact indices.vertex.rightInv _

end TranscendentalSyntax.SourceStellar
