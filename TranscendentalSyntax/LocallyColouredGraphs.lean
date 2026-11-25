import TranscendentalSyntax.SwitchingGraphWalks

/-!
# Locally coloured graphs

Finite multigraphs without loops whose edges carry a colour at each end: the locally coloured
graphs of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for Locally
Colored Graphs: the Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1 (DLTV below),
§§2.1–2.2. A colour is attached to a half-edge, so the two ends of one edge may have different
colours. Nothing here mentions formulas, proof structures or the semantics: vertices are any type.

- **Graphs** (`LocallyColouredGraph.Edge`, `LocallyColouredGraph`). A graph is a list of edges,
  each with two distinct ends `a` and `b` and a colour at each, `ca` at `a` and `cb` at `b`. Edges
  are kept apart by their position in the list, so parallel edges are allowed; a loop is not an
  edge. The vertices are the ends of the edges (`vertices`).
- **Traversals** (`LocallyColouredGraph.Dart`): an edge by position and a direction, with the
  vertex it leaves and the one it reaches (`tail`, `head`), and the edge's colours there
  (`tailColour`, `headColour`).
- **Paths as lists of traversals**, read from DLTV's alternating sequences of vertices and edges:
  - trails (`Trail`): consecutive traversals, each leaving where the one before arrived, of
    pairwise distinct edges;
  - their vertices (`verts`): the tails, then where the last traversal arrives;
  - simple open paths (`SimpleOpen`): non-empty trails through pairwise distinct vertices;
  - cycles (`IsCycle`): non-empty trails through pairwise distinct vertices that return to where
    they started. Two parallel edges make a cycle of length two.
- **Reachability** (`Reach`), and **reachability avoiding a vertex** (`ReachAvoid`): walks of `G`,
  and walks of `G \ v` that never visit `v`.
- **Trees, colours ignored** (`Acyclic`, `Connected`, `IsTree`): no cycle; the ends of any two
  traversals joined; and, for a tree, at least one edge as well.

`LocallyColouredGraphWalks` gives walks with their ends, and the toolkit on paths and cycles.

**Its place.** Public theory (role P) in the main library, for its own mathematical content. It
is the setting of local colourings, and a general one: a colouring of half-edges specialises to an
edge colouring when both ends of every edge agree, and to an uncoloured multigraph when the colours
are ignored, as trees are here. The parametrised Local Yeo theorem and the sequentialisation of
cell nets (#58, C3; promotion package 5, PRs B to E) state their results on these graphs, and so
does the bridge from partitions of sites to trees.

**Sources.** The definitions are DLTV's, for total graphs: "A (finite undirected multi) partial
graph (without loop) is a triple (V, E, ψ) where V (vertices) and E (edges) are disjoint finite
sets and ψ (the incidence function) associates to each edge a set of at most two vertices."
(§2.1). DLTV's partial edges, with fewer than two ends, are left out. "A path is simple if its
edges are pairwise distinct and its vertices are pairwise distinct except possibly its endpoints
which may be equal. A path is closed if it has equal endpoints, otherwise it is open. A cycle is a
non-empty simple closed path." (§2.1). An open path is non-empty, since an empty path is closed.
The local colouring is "a function c mapping each pair of an edge e and one of its endpoints v, to
a color c(e, v)" (§2.2), here the fields `ca` and `cb`, with colours in `Nat`.

**Changes from the research proofs.** The definitions of the research interface
`TranscendentalSyntax/LocalYeoGraphs.lean` of branch `research/c3-cell-nets` at 59f08f1 that do not
mention cusps, unchanged but for the names:
- `LocalYeo.CEdge` is `LocallyColouredGraph.Edge`, and `LocalYeo.CGraph` is
  `LocallyColouredGraph`;
- the namespace is `TranscendentalSyntax.MLL`, for the research
  `TranscendentalSyntax.MLL.LocalYeo`.

The research module's cusp notions, the relations `↱` and `◁` and splitting in the form `SplitsAt`
go with the Local Yeo theorem (package 5, PR B).
-/

namespace TranscendentalSyntax.MLL

/-- **An edge of a locally coloured graph**: two distinct ends, and a colour at each end, `ca` at
`a` and `cb` at `b`. This is a colouring of half-edges, DLTV's local colouring (§2.2). -/
structure LocallyColouredGraph.Edge (V : Type) where
  a : V
  b : V
  ca : Nat
  cb : Nat
  ne : a ≠ b

/-- **A finite locally coloured multigraph without loops**: its edges, by position, so parallel
edges are kept apart. Vertices are the ends of edges. DLTV's partial edges are left out. -/
abbrev LocallyColouredGraph (V : Type) := List (LocallyColouredGraph.Edge V)

namespace LocallyColouredGraph

variable {V : Type} (G : LocallyColouredGraph V)

/-- **A traversal**: an edge by position, with `true` when it goes from `b` to `a`. -/
abbrev Dart := Fin G.length × Bool

/-- The vertex a traversal leaves. -/
def tail (d : G.Dart) : V := if d.2 then G[d.1].b else G[d.1].a

/-- The vertex a traversal reaches. -/
def head (d : G.Dart) : V := if d.2 then G[d.1].a else G[d.1].b

/-- The colour of the traversed edge at the vertex it leaves. -/
def tailColour (d : G.Dart) : Nat := if d.2 then G[d.1].cb else G[d.1].ca

/-- The colour of the traversed edge at the vertex it reaches. -/
def headColour (d : G.Dart) : Nat := if d.2 then G[d.1].ca else G[d.1].cb

/-- The ends of the edges. -/
def vertices : List V := G.flatMap fun e => [e.a, e.b]

/-- **A trail**: consecutive traversals of pairwise distinct edges. -/
def Trail (p : List G.Dart) : Prop :=
  DartChain G.tail G.head (fun _ _ => False) p ∧ (p.map Prod.fst).Nodup

/-- The vertices a walk visits: its tails, then the head of its last traversal. -/
def verts (p : List G.Dart) : List V := p.map G.tail ++ (p.getLast?.map G.head).toList

/-- **A simple open path**: non-empty, with distinct edges and distinct vertices. -/
def SimpleOpen (p : List G.Dart) : Prop := p ≠ [] ∧ G.Trail p ∧ (G.verts p).Nodup

/-- **A cycle**: a non-empty trail through distinct vertices that returns to its source. -/
def IsCycle (p : List G.Dart) : Prop :=
  ∃ h : p ≠ [], G.Trail p ∧ (p.map G.tail).Nodup ∧ G.head (p.getLast h) = G.tail (p.head h)

end LocallyColouredGraph

/-- **Reachability**, by a walk that may take each edge in either direction. -/
inductive LocallyColouredGraph.Reach {V : Type} (G : LocallyColouredGraph V) : V → V → Prop
  | refl (u : V) : G.Reach u u
  | step (d : G.Dart) {w : V} : G.Reach (G.head d) w → G.Reach (G.tail d) w

/-- **Reachability in `G \ v`**, by a walk that never visits `v`. -/
inductive LocallyColouredGraph.ReachAvoid {V : Type} (G : LocallyColouredGraph V) (v : V) :
    V → V → Prop
  | refl {u : V} : u ≠ v → G.ReachAvoid v u u
  | step (d : G.Dart) {w : V} : G.tail d ≠ v → G.head d ≠ v →
      G.ReachAvoid v (G.head d) w → G.ReachAvoid v (G.tail d) w

namespace LocallyColouredGraph

variable {V : Type} (G : LocallyColouredGraph V)

/-- **No cycle.** -/
def Acyclic : Prop := ∀ p, ¬ G.IsCycle p

/-- **Connected**: the ends of any two traversals are joined. -/
def Connected : Prop := ∀ d d' : G.Dart, G.Reach (G.tail d) (G.tail d')

/-- **A tree**, colours ignored: at least one edge, no cycle, and connected. -/
def IsTree : Prop := G ≠ [] ∧ G.Acyclic ∧ G.Connected

end LocallyColouredGraph

end TranscendentalSyntax.MLL
