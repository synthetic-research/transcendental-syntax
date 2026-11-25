import TranscendentalSyntax.SwitchingGraphWalks

/-!
# Locally coloured graphs, and the parametrised Local Yeo principle as a proposition

The graph notions of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for
Locally Colored Graphs: the Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1
(DLTV below), §§2.1–2.2 and Definition 3.1, and `Principle`, the part of their §3 that a
sequentialisation argument uses, as a proposition. This module has definitions only; `LocalYeo`
proves `Principle` (`LocalYeo.principle`).

- **Graphs** (`CEdge`, `CGraph`). A locally coloured multigraph without loops is a list of edges,
  each with two distinct ends and a colour at each end. Edges are kept apart by their position in
  the list, so parallel edges are allowed. DLTV's partial edges (edges with fewer than two ends)
  are left out.
- **Traversals** (`CGraph.Dart`): an edge by position and a direction, with its ends (`tail`,
  `head`) and its colours at them (`tailColour`, `headColour`). Paths are lists of traversals:
  trails (`Trail`, consecutive traversals of distinct edges), simple open paths (`SimpleOpen`)
  and cycles (`IsCycle`), read from DLTV's sequences of vertices and edges.
- **Cusps** (`Cusp`, `CuspPoint`, `CuspFree`, `CuspFreeCycle`, `NoCuspFreeCycle`).
- **DLTV's Definition 3.1** (`ReachesVia`, `Before`): the relations `↱` and `◁` on vertex-colour
  pairs.
- **Reachability** (`Reach`, `ReachAvoid`), splitting in the form the sequentialisation uses
  (`SplitsAt`), and trees with colours ignored (`Acyclic`, `Connected`, `IsTree`).
- **`Principle`**: DLTV's Lemma 3.4, Theorem 3.6 with "splitting" read as `SplitsAt`, and
  Lemma 3.7 under the global hypothesis that there is no cusp-free cycle.

**Sources and labels.** Quotations are from DLTV, arXiv:2603.03262v1.
- [text] "A (finite undirected multi) partial graph (without loop) is a triple (V, E, ψ) where V
  (vertices) and E (edges) are disjoint finite sets and ψ (the incidence function) associates to
  each edge a set of at most two vertices." (§2.1). `CGraph` is the case where every edge is
  total; its vertices are the ends of its edges (`vertices`), so it has no isolated vertex.
- [text] "A path is simple if its edges are pairwise distinct and its vertices are pairwise
  distinct except possibly its endpoints which may be equal. A path is closed if it has equal
  endpoints, otherwise it is open. A cycle is a non-empty simple closed path." (§2.1). An open
  path is non-empty, since an empty path is closed.
- [text] "A cusp at v of color α is a triple (e, v, f ) where e and f are distinct edges such
  that v is an endpoint of both of these edges and c(e, v) = α = c(f, v) … and (v, α) is called
  a cusp-point." (§2.2). "A cusp of a path p is either a cusp made by a sub-sequence (e, v, f ) of
  this path … or, in case p is closed, a cusp (en , v0 , e1 ) … A cusp-free path, also called an
  alternating path, is one without cusp." (§2.2). `CuspFreeCycle` asks for no cusp between
  consecutive traversals and none between the last and the first (`DartCycle`).
- [text] Definition 3.1: "We write (v, α) ↱ (u, β) if p is a simple open cusp-free path from v
  to u with starting color not α and with ending color β", and "(v, α) ◁ (u, β) when
  (v, α) ↱ (u, β) and for all vertex x, color τ and path q such that (u, β) ↱ (x, τ ), x is not
  in p". (The path labels that the PDF prints over `↱` and `◁` are left out.)
- [text] "We call splitting a vertex v such that any cycle containing it has a cusp at v." (§2.2),
  and, after Theorem 4.1: "a vertex v is splitting if and only if any two edges with endpoint v
  and connected in G \ v have the same color on v." `SplitsAt` is the second form. DLTV state
  the equivalence without proof; `LocalYeo` proves the direction from the first form to
  `SplitsAt` [derived].
- [derived] Colours are natural numbers, and a vertex-colour pair is any `V × Nat`, realised in
  the graph or not, as in DLTV §2.2.
-/

namespace TranscendentalSyntax.MLL.LocalYeo

/-- **A coloured edge**: two distinct ends, and a colour at each end, `ca` at `a` and `cb` at
`b`. This is a colouring of half-edges, DLTV's local colouring (§2.2). -/
structure CEdge (V : Type) where
  a : V
  b : V
  ca : Nat
  cb : Nat
  ne : a ≠ b

/-- **A finite locally coloured multigraph without loops**: its edges, by position, so parallel
edges are kept apart. Vertices are the ends of edges. DLTV's partial edges are left out. -/
abbrev CGraph (V : Type) := List (CEdge V)

namespace CGraph

variable {V : Type} (G : CGraph V)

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

/-- **A cusp** where `d'` follows `d`: two distinct edges with one colour at the vertex between
them. -/
def Cusp (d d' : G.Dart) : Prop := d.1 ≠ d'.1 ∧ G.headColour d = G.tailColour d'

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

/-- **Cusp-free** (alternating), for an open path: no cusp between consecutive traversals. -/
def CuspFree (p : List G.Dart) : Prop := DartChain G.tail G.head G.Cusp p

/-- **A cusp-free cycle**: a cycle with no cusp, the closing one included. -/
def CuspFreeCycle (p : List G.Dart) : Prop := G.IsCycle p ∧ DartCycle G.tail G.head G.Cusp p

/-- **No cusp-free cycle.** -/
def NoCuspFreeCycle : Prop := ∀ p, ¬ G.CuspFreeCycle p

/-- **A cusp-point** `(v, α)`: two distinct edges of colour `α` at `v`. -/
def CuspPoint (x : V × Nat) : Prop :=
  ∃ d d' : G.Dart, d.1 ≠ d'.1 ∧ G.tail d = x.1 ∧ G.tail d' = x.1 ∧
    G.tailColour d = x.2 ∧ G.tailColour d' = x.2

/-- **`(v, α) ↱ (u, β)` along `p`** (DLTV, Definition 3.1): `p` is a simple open cusp-free path
from `v` to `u`, with starting colour not `α` and ending colour `β`. -/
def ReachesVia (x y : V × Nat) (p : List G.Dart) : Prop :=
  ∃ h : p ≠ [], G.SimpleOpen p ∧ G.CuspFree p ∧ G.tail (p.head h) = x.1 ∧
    G.tailColour (p.head h) ≠ x.2 ∧ G.head (p.getLast h) = y.1 ∧
    G.headColour (p.getLast h) = y.2

/-- **`(v, α) ◁ (u, β)`** (DLTV, Definition 3.1): along some `p` with `(v, α) ↱ (u, β)`, such
that no path `q` with `(u, β) ↱ (x, τ)` ends on a vertex of `p`. -/
def Before (x y : V × Nat) : Prop :=
  ∃ p, G.ReachesVia x y p ∧ ∀ z q, G.ReachesVia y z q → z.1 ∉ G.verts p

end CGraph

/-- **Reachability**, by a walk that may take each edge in either direction. -/
inductive CGraph.Reach {V : Type} (G : CGraph V) : V → V → Prop
  | refl (u : V) : G.Reach u u
  | step (d : G.Dart) {w : V} : G.Reach (G.head d) w → G.Reach (G.tail d) w

/-- **Reachability in `G \ v`**, by a walk that never visits `v`. -/
inductive CGraph.ReachAvoid {V : Type} (G : CGraph V) (v : V) : V → V → Prop
  | refl {u : V} : u ≠ v → G.ReachAvoid v u u
  | step (d : G.Dart) {w : V} : G.tail d ≠ v → G.head d ≠ v →
      G.ReachAvoid v (G.head d) w → G.ReachAvoid v (G.tail d) w

namespace CGraph

variable {V : Type} (G : CGraph V)

/-- **`v` splits**, in the form the sequentialisation uses (DLTV's characterisation after
Theorem 4.1): two distinct edges at `v` with different colours there are not joined in
`G \ v`. -/
def SplitsAt (v : V) : Prop :=
  ∀ d d' : G.Dart, G.tail d = v → G.tail d' = v → d.1 ≠ d'.1 →
    G.tailColour d ≠ G.tailColour d' → ¬ G.ReachAvoid v (G.head d) (G.head d')

/-- **No cycle.** -/
def Acyclic : Prop := ∀ p, ¬ G.IsCycle p

/-- **Connected**: the ends of any two traversals are joined. -/
def Connected : Prop := ∀ d d' : G.Dart, G.Reach (G.tail d) (G.tail d')

/-- **A tree**, colours ignored: at least one edge, no cycle, and connected. -/
def IsTree : Prop := G ≠ [] ∧ G.Acyclic ∧ G.Connected

end CGraph

/-- **What a sequentialisation uses from DLTV §3.** `LocalYeo.principle` proves it; a
sequentialisation can take it as an argument.
- `before_irrefl`, `before_trans`: Lemma 3.4, "The relation ◁ is a strict partial order on
  vertex-color pairs."
- `splitsAt_of_maximal`: Theorem 3.6, for a family `P` of vertex-colour pairs that dominates
  cusp-points, with "splitting" read as `SplitsAt`.
- `before_along`: Lemma 3.7, under the global hypothesis that there is no cusp-free cycle, and
  without naming the path `(v, e, u)`. -/
structure Principle : Prop where
  /-- Lemma 3.4: `◁` is irreflexive. -/
  before_irrefl : ∀ {V : Type} [DecidableEq V] (G : CGraph V) (x : V × Nat), ¬ G.Before x x
  /-- Lemma 3.4: `◁` is transitive. -/
  before_trans : ∀ {V : Type} [DecidableEq V] (G : CGraph V) {x y z : V × Nat},
    G.Before x y → G.Before y z → G.Before x z
  /-- Theorem 3.6, with "splitting" read as `SplitsAt`. -/
  splitsAt_of_maximal : ∀ {V : Type} [DecidableEq V] (G : CGraph V) (P : V × Nat → Prop),
    G.NoCuspFreeCycle → (∀ x, G.CuspPoint x → P x ∨ ∃ y, P y ∧ G.Before x y) →
    ∀ x, P x → (∀ y, P y → ¬ G.Before x y) → G.SplitsAt x.1
  /-- Lemma 3.7, under the global hypothesis that there is no cusp-free cycle. -/
  before_along : ∀ {V : Type} [DecidableEq V] (G : CGraph V) (e : G.Dart) (α : Nat),
    G.NoCuspFreeCycle → ¬ G.CuspPoint (G.tail e, G.tailColour e) → α ≠ G.tailColour e →
    G.Before (G.tail e, α) (G.head e, G.headColour e)

end TranscendentalSyntax.MLL.LocalYeo
