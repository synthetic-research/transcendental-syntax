import TranscendentalSyntax.LocallyColouredGraphs
import TranscendentalSyntax.LocallyColouredGraphWalks

/-!
# Cusps, the order `◁`, and the Local Yeo principle as a statement

The notions of the Local Yeo theorem of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair,
*Yeo's Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1 (DLTV), for the graphs of `LocallyColouredGraphs`:
- cusps and cusp-free (alternating) paths and cycles;
- the order `◁` on vertex-colour pairs;
- splitting vertices in the form a sequentialisation uses, which does not depend on the order of
  the edges;
- `LocalYeo.Principle`, the statement of what a sequentialisation takes from DLTV §3.

`ParametrisedLocalYeo` proves DLTV's theorems, and `LocalYeo` proves the statement
(`LocalYeo.principle`).

- **Cusps** (`LocallyColouredGraph.Cusp`): two consecutive traversals of distinct edges with one
  colour at the vertex between them. Cusp-free paths and cycles (`CuspFree`, `CuspFreeCycle`,
  `NoCuspFreeCycle`), cusp-points (`CuspPoint`).
- **DLTV's Definition 3.1** (`ReachesVia`, `Before`): the relations `↱` and `◁`.
- **Splitting, in the form a sequentialisation uses** (`SplitsAt`): two distinct edges at `v` with
  different colours there are not joined in `G \ v`. `ParametrisedLocalYeo` has DLTV's own form,
  by cycles (`LocallyColouredGraph.Splitting`), and `LocalYeo` proves the direction from it to
  `SplitsAt`. `SplitsAt` depends only on which edges the graph has, not on their order
  (`splitsAt_of_perm`): two edges of one graph move back to two distinct edges of a permuted graph,
  with the same ends and colours (`LocallyColouredGraphWalks`' `moveDart`) [derived].
- **`LocalYeo.Principle`**: DLTV's Lemma 3.4, Theorem 3.6 read through `SplitsAt`, and Lemma 3.7
  under the global hypothesis that there is no cusp-free cycle. Its scope is set out below.

**Its place.** Public theory (role P) in the main library, for its own mathematical content. Cusps
and alternating cycles are the objects of Yeo's theorem on edge-coloured graphs and its variants
(Kotzig, Seymour, Grossman–Häggkvist, Shoesmith–Smiley), which DLTV §4 derives from the local
form. The order `◁` is what makes their parametrised version work, and `SplitsAt` is the
graph-theoretic content of a splitting vertex in sequentialisation. `LocalYeo.Principle` lets a
sequentialisation state exactly what it takes from this theory (#58, C3; promotion package 5).
`splitsAt_of_perm` sits beside `SplitsAt`, so that a module that reorders edges without using the
Local Yeo theorem, as the commutation layer of the proof identity of cell derivations does, need not
import the theorem.

**Sources.** Quotations are from DLTV, with the page of the arXiv PDF.
- §2.2, p. 6: "A cusp at v of color α is a triple (e, v, f ) where e and f are distinct edges
  such that v is an endpoint of both of these edges and c(e, v) = α = c(f, v) (as a consequence
  (f, v, e) is also a cusp). In this case, v is called the vertex of the cusp, α the color of the
  cusp and (v, α) is called a cusp-point."
- §2.2, p. 7: "A cusp of a path p is either a cusp made by a sub-sequence (e, v, f ) of this path
  – named an internal cusp of p – or, in case p is closed, a cusp (en , v0 , e1 ) made by its last
  edge en , its source (and target) v0 and its first edge e1 ." `CuspFreeCycle` excludes both
  kinds of cusp, the closing one through `DartCycle`.
- Definition 3.1, §3.1, p. 10: "We write (v, α) ↱ (u, β) if p is a simple open cusp-free path from
  v to u with starting color not α and with ending color β". Also: "We note (v, α) ◁ (u, β) when
  (v, α) ↱ (u, β) and for all vertex x, color τ and path q such that (u, β) ↱ (x, τ ), x is not
  in p." The PDF prints the paths `p` and `q` over the arrows; they are left out of the quotes.
- After Theorem 4.1, §4.1, p. 12: "a vertex v is splitting if and only if any two edges with
  endpoint v and connected in G \ v have the same color on v." `SplitsAt` is this form. DLTV
  state the equivalence without proof.

**The scope of `LocalYeo.Principle`.** It formalises the following, for the graphs of
`LocallyColouredGraphs`.
- Lemma 3.4, §3.1, p. 11: "The relation ◁ is a strict partial order on vertex-color pairs."
- Theorem 3.6 (Parametrized Local Yeo), §3.1, p. 11: "Consider G a partial graph with a local
  coloring and pose P a set of vertex-color pairs which dominates cusp-points. If G has no
  cusp-free cycle, the vertex of any ◁-maximal element of P ( i.e. for ◁ restricted to P ) is
  splitting."
- Lemma 3.7, §3.2, p. 12: "Consider an edge e of endpoints v and u. Assume that (v, c(e, v)) is
  not a cusp-point ( i.e. all edges f with endpoint v respect that (f, v, e) is not a cusp).
  Then, either v belongs to a cusp-free cycle, or for all colors α ≠ c(e, v),
  (v, α) ◁ (u, c(e, u))."

Theorem 3.6 is conditional on a `◁`-maximal pair. `Principle.splitsAt_of_maximal` assumes a pair
`x` with no element of `P` `◁`-above it, and concludes that `x.1` splits. It does not claim that a
family `P` has a maximal element. That is a separate obligation for whoever applies the theorem;
a sequentialisation meets it by finiteness, since `◁` is a strict order (Lemma 3.4) and a finite
non-empty family has a `◁`-maximal element.

These graphs are a fragment of DLTV's. They are edge-supported, every edge is total, and there are
no loops.
- **Partial edges.** DLTV's partial graphs have edges with fewer than two ends (§2.1, p. 5); these
  do not.
- **Isolated vertices.** There is no independent vertex set, so no isolated vertex is represented.
  `vertices` is the list of the edges' ends, with repetitions; `Reach.refl` holds at any element
  of `V`; and `Connected` quantifies over the ends of edges only.
- **The empty graph.** `IsTree` asks for at least one edge, so the tree with one vertex and no edge
  is not represented.

**The degenerate cases.** The principle's statements quantify over traversals and non-empty
paths, so they say the right thing, vacuously, where DLTV's graphs have more.
- A vertex that is no edge's end splits: no traversal leaves it, so `SplitsAt v` holds. DLTV
  observe the same in the proof of Theorem 4.1 (§4.1, p. 12): "If there is a vertex which is not
  the endpoint of any edge, it is splitting."
- A pair `(v, α)` at such a vertex is related by `◁` to nothing, either way, since `↱` needs a
  non-empty path.
- In the graph with no edge there is no cusp-point and no cusp-free cycle, and every vertex splits.

No statement assumes that the graph has an edge, so none needs `IsTree`.

**Arbitrary arities.** Degrees are not bounded: a vertex may be the end of any number of edges. So
the principle applies to the graphs of DLTV's generalised proof structures (§6.5, p. 29): "The
arities of vertices can moreover be relaxed to allow for ax -vertices with any number of
conclusions, and … - and ⊗-vertices with any number of premises, to obtain generalized (untyped)
proof structures." The cell nets of package 5's later PRs are of that kind.

**Changes from the research proofs.** The definitions of the research interface
`TranscendentalSyntax/LocalYeoGraphs.lean`, of branch `research/c3-cell-nets` at 59f08f1, that
mention cusps, `↱`, `◁` or splitting. They are unchanged but for the names of #413:
`LocalYeo.CGraph` is `LocallyColouredGraph`, in namespace `TranscendentalSyntax.MLL`.
`LocalYeo.Principle` keeps its name.

`splitsAt_of_perm` comes from the research `TranscendentalSyntax/LocalYeoPerm.lean`, unchanged but
for the names of #413. Package 5 put it in `LocalYeo`, and package 6's preparatory PR moved it here
(#58, C3). For it, the module imports `LocallyColouredGraphWalks`, whose matching of positions
(`exists_index_map_of_perm`, `moveDart`) it uses.
-/

namespace TranscendentalSyntax.MLL

namespace LocallyColouredGraph

variable {V : Type} (G : LocallyColouredGraph V)

/-- **A cusp** where `d'` follows `d`: distinct edges, with the colour of `d` where it arrives equal
to the colour of `d'` where it leaves.

`Cusp` is a local predicate on a pair of traversals. It does not ask that `d'` leave where `d`
arrives, so two traversals that do not meet can satisfy it. Where it is used, the walk or chain in
which `d'` follows `d` supplies that they meet: `CuspFree`, `CuspFreeCycle`, and the counts of
`CuspCounting`. -/
def Cusp (d d' : G.Dart) : Prop := d.1 ≠ d'.1 ∧ G.headColour d = G.tailColour d'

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

/-- **`v` splits**, in the form a sequentialisation uses (DLTV's characterisation after
Theorem 4.1): two distinct edges at `v` with different colours there are not joined in
`G \ v`. -/
def SplitsAt (v : V) : Prop :=
  ∀ d d' : G.Dart, G.tail d = v → G.tail d' = v → d.1 ≠ d'.1 →
    G.tailColour d ≠ G.tailColour d' → ¬ G.ReachAvoid v (G.head d) (G.head d')

end LocallyColouredGraph

namespace LocallyColouredGraph

-- Reopened without the explicit `G` of the variables above: this lemma relates two graphs.

/-- **`SplitsAt` depends only on the edges, not on their order**: two edges of `H` at `v` move
back to two distinct edges of `G` at `v`, with the same colours and ends. -/
theorem splitsAt_of_perm {V : Type} {G H : LocallyColouredGraph V} (h : G.Perm H) {v : V} :
    G.SplitsAt v → H.SplitsAt v := by
  intro hs d d' htd htd' hne hcol hr
  obtain ⟨ψ, hinj, hψ⟩ := exists_index_map_of_perm h.symm
  refine hs (moveDart ψ d) (moveDart ψ d') (by rw [tail_moveDart hψ]; exact htd)
    (by rw [tail_moveDart hψ]; exact htd') (fun he => hne (hinj _ _ he))
    (by rw [tailColour_moveDart hψ, tailColour_moveDart hψ]; exact hcol) ?_
  rw [head_moveDart hψ, head_moveDart hψ]
  exact reachAvoid_of_perm h.symm hr

end LocallyColouredGraph

namespace LocalYeo

/-- **What a sequentialisation uses from DLTV §3.** `LocalYeo.principle` proves it; a
sequentialisation can take it as an argument.
- `before_irrefl`, `before_trans`: Lemma 3.4, "The relation ◁ is a strict partial order on
  vertex-color pairs."
- `splitsAt_of_maximal`: Theorem 3.6, for a family `P` of vertex-colour pairs that dominates
  cusp-points, with "splitting" read as `SplitsAt`.
  - It is conditional on a `◁`-maximal pair, and does not claim that `P` has one; whoever applies
    it must supply one, as a sequentialisation does by finiteness.
  - Its hypothesis `P x`, that the maximal pair is in `P`, is DLTV's, and is kept. DLTV's proof
    does not use it [derived] (`LocalYeo`).
- `before_along`: Lemma 3.7, under the global hypothesis that there is no cusp-free cycle, and
  without naming the path `(v, e, u)`.

The graphs are those of `LocallyColouredGraphs`: edge-supported, with total edges and no loops.
The module header sets out this scope and the degenerate cases. -/
structure Principle : Prop where
  /-- Lemma 3.4: `◁` is irreflexive. -/
  before_irrefl : ∀ {V : Type} [DecidableEq V] (G : LocallyColouredGraph V) (x : V × Nat),
    ¬ G.Before x x
  /-- Lemma 3.4: `◁` is transitive. -/
  before_trans : ∀ {V : Type} [DecidableEq V] (G : LocallyColouredGraph V) {x y z : V × Nat},
    G.Before x y → G.Before y z → G.Before x z
  /-- Theorem 3.6, with "splitting" read as `SplitsAt`. It is conditional on a `◁`-maximal pair `x`
  of `P`. It does not claim that `P` has one: that is a separate obligation, which a
  sequentialisation meets by finiteness. -/
  splitsAt_of_maximal : ∀ {V : Type} [DecidableEq V] (G : LocallyColouredGraph V)
    (P : V × Nat → Prop),
    G.NoCuspFreeCycle → (∀ x, G.CuspPoint x → P x ∨ ∃ y, P y ∧ G.Before x y) →
    ∀ x, P x → (∀ y, P y → ¬ G.Before x y) → G.SplitsAt x.1
  /-- Lemma 3.7, under the global hypothesis that there is no cusp-free cycle. -/
  before_along : ∀ {V : Type} [DecidableEq V] (G : LocallyColouredGraph V) (e : G.Dart)
    (α : Nat),
    G.NoCuspFreeCycle → ¬ G.CuspPoint (G.tail e, G.tailColour e) → α ≠ G.tailColour e →
    G.Before (G.tail e, α) (G.head e, G.headColour e)

end LocalYeo

end TranscendentalSyntax.MLL
