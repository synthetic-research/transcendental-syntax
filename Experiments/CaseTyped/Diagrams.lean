import Experiments.CaseTyped.Bundles
import TranscendentalSyntax.CyclicCovers

/-!
# R_c⁺: diagrams over a link relation

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. Its verdicts count diagrams under the typed duality `D_c`, and
its execution runs diagrams under ES2022's `D` (plan issuecomment-7284732686, §0, Finding 2). The
main library's diagram layer is bound to `Dual`, which needs unifiable payloads, so it cannot
express `D_c`. This module is the plan's one diagram layer, parametric in the link relation (the
user's decision 1 of 30 November 2026; vh's own design, `partners(X, TY, duality)`, ll. 224–231): an
X copy of the library's `DependencyEdge`, `GraphHomomorphism`, `DiagramPresentation`,
`PresentedDiagram`, `DiagramRayInjective`, `DiagramOver.Linkable`, `correct2022` and
`DiagramOverIsomorphism`, over one raw constellation. Definitions, and the generic facts about them
that the later modules share (below). B13 of the plan's §1.1.

**What it defines.**
- `LinkRelation`, a relation on ray values; `LinkEdge`, `LinkHom` and `LinkDiagram` (B13), and
  `PairDiagram L M T`, the diagrams of `M ⊎ T` under `D_c`: a finite connected multigraph mapped
  into the dependency multigraph of `R`, with one edge per linked pair of ray occurrences,
  ray-injective (each ray occurrence ends at most one edge end; two rays of one vertex may be
  linked: H report ll. 113–115; VH report ll. 47–49; vh `diagrams`, ll. 343–398).
- *Saturation*, static (`LinkDiagram.Saturated`): every linkable port (`LinkDiagram.Linkable`) ends
  an edge, so no free ray has a partner in the constellation, which is equivalent to Def 2.19's
  maximality (H report ll. 116–118; VH report l. 48; plan §1.4, A5).
- *Correctness* (`LinkDiagram.Correct`): the edges' equations, each vertex's variables scoped apart,
  are jointly solvable (Robinson unification read mathematically: ES2022 Def 2.23; vh `equations`,
  ll. 335–340), with the library's `ScopedEquation`.
- *Diagram isomorphism* (`LinkDiagram.Iso`, `LinkDiagram.IsoRel`): a vertex and an edge bijection
  keeping star labels and ray positions, edges up to orientation (vh `canon`, ll. 295–329, with
  exact labels; rc `canon`, ll. 216–242). Diagram classes are its classes; they are not shadow
  classes (`CaseTyped.Shadows`), which the pole counts (decision of 30 November 2026, requirement
  4).
- *Residuals*: the ports no edge uses (`LinkDiagram.PortUsed`, `LinkDiagram.freePorts`), whose rays
  execution actualises (`CaseTyped.Execution`).
- *Cycles* (`LinkDiagram.OnCycle`): an edge on a cycle of the diagram's graph, the library's
  `FiniteMultigraph.OnCycle`, for H's (P1) (H report ll. 481–484), later.

**What it proves.** Diagram-layer facts, over any link relation, most of which the layering
follow-up after D4 (the reviews of #481, §4, and #490) moved here, their lowest owner, from the
modules that first needed them:
- *Every diagram is in its own class* (`LinkDiagram.Iso.refl`).
- *The diagram of one star* (`LinkDiagram.single`), with no edge: correct
  (`LinkDiagram.single_correct`), saturated when no link ends at its star
  (`LinkDiagram.single_saturated`), and both when there is no link at all
  (`LinkDiagram.single_correctSaturated`). `single` was first declared in `CaseTyped.PointTests`,
  and moved to `CaseTyped.TreeComponents` when F3 became its second consumer; it moved here from
  there with its first two lemmas, and the third from `CaseTyped.PointTests`, so that
  `CaseTyped.PointTests` need not import F3.
- *The ray at an end of an edge* (`LinkDiagram.endRay`) is the ray at its port
  (`LinkDiagram.rayRef_endPort`), moved here from F1's `CaseTyped.Grounding`, so that F3 need not
  import F1.
- *The free ports* are the ports that end no edge (`LinkDiagram.mem_freePorts`, with
  `LinkDiagram.not_portUsed_of_mem_freePorts` and `LinkDiagram.portUsedB_eq_true`), each listed
  once (`LinkDiagram.nodup_freePorts`); a port is its vertex and its position
  (`LinkDiagram.port_ext`). Moved here from `CaseTyped.CopyLaw`, and the first from
  `CaseTyped.ChainExecutions`, after the review of #490.
- *The generic constructors* beside `LinkDiagram.single`: the diagram of one link
  (`LinkDiagram.ofLink`), of two links in a row (`LinkDiagram.ofPath`, on `LinkDiagram.pathGraph`,
  connected, `LinkDiagram.pathGraph_connected`), and of a star with leaves (`LinkDiagram.ofStar`, on
  `LinkDiagram.starGraph`, connected, `LinkDiagram.starGraph_connected`), with
  `LinkDiagram.occurs_of_indexedRay` and `fin_two_eq_zero_or_one`. Moved here from
  `CaseTyped.InternalCompleteness`, `CaseTyped.JointRelations` and (the last)
  `CaseTyped.ConsumerTests`, after the review of #490 ("ofStar beside the generic diagram
  constructors"). The lemmas that read their correctness and saturation, which need F1's unscoped
  solutions or have one consumer, stay where they are used.

**Choices made here.** Diagrams are over one raw constellation, not over its α-class: the pole
compares diagrams of one union `M ⊎ T`, and execution one cut union. An edge's equation equates the
two rays' uncoloured terms, as the library's `DiagramOver.underlyingEquation` does; for a site ray
and its opposite at one site this is the equation of the payloads.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** Any fact about these diagrams beyond the generic ones above: that
isomorphism is an equivalence, that a cycle gives covers (H's (P1)) or that diagrams over `D` match
the library's (the plan's optional bridge) are theorems to come.

**Ledger** (plan §4). Scope: base. Supplied here: S0.psh (B13: diagrams, saturation, correctness and
isomorphism over a link relation; H report ll. 108–138, 163; VH report ll. 47–49; vh ll. 295–398; rc
ll. 257–314). Support, proved: the facts above (S0.psh, and S0.exec for the free ports, S0.pres for
`LinkDiagram.occurs_of_indexedRay`), with the rows they had where they were first proved. Generated
here: nothing.

**Imports.** `CaseTyped.Bundles`; `TranscendentalSyntax.CyclicCovers`, for
`FiniteMultigraph.OnCycle`; through them the library's `FiniteMultigraph`,
`FiniteMultigraph.singleton_connected`, `FiniteMultigraph.Walk`, `IndexedRay` with
`IndexedRay.rayRef_eq`, `RayPort`, `IndexBijection`, `mapRayPort`, `SameUndirectedLink` and
`ScopedEquation`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-- **A link relation** (B13; ledger S0.psh): which ray values may be linked, `D_c` for the verdicts
and `D` for execution (plan §0, Finding 2). -/
abbrev LinkRelation := Term signature → Term signature → Prop

/-- **An edge of the dependency multigraph of `R`** (B13; ledger S0.psh): two ray occurrences and
their link; the X copy of the library's `DependencyEdge`, with `R` for `Dual`. -/
structure LinkEdge (X : RawConstellation signature) (R : LinkRelation) where
  /-- The star of the left ray. -/
  source : Nat
  /-- The star of the right ray. -/
  target : Nat
  /-- The left ray. -/
  left : IndexedRay X source
  /-- The right ray. -/
  right : IndexedRay X target
  /-- They are linked. -/
  link : R left.value right.value

/-- **A homomorphism of a finite multigraph into the dependency multigraph of `R`** (B13; ledger
S0.psh): the X copy of the library's `GraphHomomorphism`. -/
structure LinkHom (X : RawConstellation signature) (R : LinkRelation) (g : FiniteMultigraph) where
  /-- The star at each vertex. -/
  vertex : Fin g.vertexCount → Nat
  /-- Each is a star of `X`. -/
  vertexDefined : ∀ v, Occurs X (vertex v)
  /-- The link of each edge. -/
  edge : Fin g.edgeCount → LinkEdge X R
  /-- Edges keep their source star. -/
  preservesSource : ∀ e, (edge e).source = vertex (g.source e)
  /-- Edges keep their target star. -/
  preservesTarget : ∀ e, (edge e).target = vertex (g.target e)

/-- **The ray port at an end of an edge** (ledger S0.psh): its target end for `true`, its source end
for `false`. -/
def LinkHom.endPort {X : RawConstellation signature} {R : LinkRelation} {g : FiniteMultigraph}
    (h : LinkHom X R g) (e : Fin g.edgeCount) : Bool → RayPort g
  | true => ⟨g.target e, (h.edge e).right.index.val⟩
  | false => ⟨g.source e, (h.edge e).left.index.val⟩

/-- **A diagram of `X` over the link relation `R`** (B13; ledger S0.psh): connected, and
ray-injective: no ray occurrence ends two edge ends, so a loop links two distinct rays of one vertex
(H report ll. 108–115; VH report ll. 47–49; vh `diagrams`, ll. 343–398; rc `saturated_diagrams`,
ll. 257–314). -/
structure LinkDiagram (X : RawConstellation signature) (R : LinkRelation) where
  /-- The graph. -/
  graph : FiniteMultigraph
  /-- Its map into the dependency multigraph. -/
  map : LinkHom X R graph
  /-- Connected and nonempty. -/
  connected : graph.Connected
  /-- Ray-injective. -/
  rayInjective : ∀ e f (b c : Bool), map.endPort e b = map.endPort f c → e = f ∧ b = c

/-- **The diagrams of a pair under the typed duality** (B13, B15; ledger S0.psh): the diagrams of
`M ⊎ T` over `D_c`, whose shadows the pole counts. -/
abbrev PairDiagram {S : SortSignature} (L : Location S) (M T : RawConstellation signature) : Type :=
  LinkDiagram (pairUnion M T) (DualC L)

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **The star at a vertex** (ledger S0.psh). -/
def starAt (v : Fin δ.graph.vertexCount) : RawStar signature :=
  (X (δ.map.vertex v)).get (δ.map.vertexDefined v)

/-- **The port `(v, p)` ends an edge** (ledger S0.psh; B13). -/
def PortUsed (v : Fin δ.graph.vertexCount) (p : Nat) : Prop :=
  ∃ e b, δ.map.endPort e b = ⟨v, p⟩

/-- **A linkable port** (B13; ledger S0.psh): an `R`-edge of `X` has an end at the port's star and
ray position, in either orientation `out`; the X copy of the library's `DiagramOver.Linkable`. -/
def Linkable (p : RayPort δ.graph) : Prop :=
  ∃ (out : Bool) (d : LinkEdge X R), cond out d.source d.target = δ.map.vertex p.vertex ∧
    cond out d.left.index.val d.right.index.val = p.position

/-- **Static saturation** (B13; ledger S0.psh): every linkable port ends an edge, that is, no free
ray of the diagram has a partner in `X` (H report ll. 116–118; VH report l. 48: equivalent to
ES2022 Def 2.19's maximality; vh `diagrams`, the open rays, ll. 362–366; the library's criterion,
"saturation is the absence of a linkable free port"). -/
def Saturated : Prop :=
  ∀ p : RayPort δ.graph, δ.Linkable p → δ.PortUsed p.vertex p.position

/-- **The equation of an edge** (B13; ledger S0.psh): its two rays' uncoloured terms, each in its
vertex's scope (ES2022 Def 2.21; the library's `DiagramOver.underlyingEquation`). -/
def equation (e : Fin δ.graph.edgeCount) : ScopedEquation signature (Fin δ.graph.vertexCount) :=
  { lhs := ScopedTerm.fromTerm (δ.graph.source e) (Term.underlying (δ.map.edge e).left.value)
    rhs := ScopedTerm.fromTerm (δ.graph.target e) (Term.underlying (δ.map.edge e).right.value) }

/-- **A correct diagram** (B13; ledger S0.psh): its equations are jointly solvable (ES2022 Def 2.23;
H report l. 119; vh `diagrams`, `prune`, l. 360). -/
def Correct : Prop := ScopedEquation.FamilySolvable δ.equation

/-- **Correct and saturated** (B13, B15; ledger S0.psh). -/
def CorrectSaturated : Prop := δ.Correct ∧ δ.Saturated

/-- **An edge on a cycle** of the diagram's graph (ledger S0.psh): the library's `OnCycle`. -/
def OnCycle (e : Fin δ.graph.edgeCount) : Prop := δ.graph.OnCycle e

/-- **The ports of a vertex** (ledger S0.psh), as a finite type. -/
abbrev Port := Σ v : Fin δ.graph.vertexCount, Fin (δ.starAt v).1

/-- **Whether a port ends an edge** (ledger S0.psh), computed over the finitely many edge ends. -/
def portUsedB (v : Fin δ.graph.vertexCount) (p : Nat) : Bool :=
  (List.ofFn (n := δ.graph.edgeCount) id).any fun e =>
    δ.map.endPort e true == ⟨v, p⟩ || δ.map.endPort e false == ⟨v, p⟩

/-- **The free ports**, the residual rays that execution actualises (B13, B21; ledger S0.psh),
vertex by vertex and in ray order. -/
def freePorts : List δ.Port :=
  (List.ofFn fun v : Fin δ.graph.vertexCount =>
    ((List.ofFn fun p : Fin (δ.starAt v).1 => (⟨v, p⟩ : δ.Port)).filter fun q =>
      !δ.portUsedB q.1 q.2.val)).flatten

/-- **Diagram isomorphism** (B13, B21; ledger S0.psh): a vertex and an edge bijection that keep the
star at each vertex and carry each edge's two ports, positions kept, to the image edge's, in either
orientation; the X copy of the library's `DiagramOverIsomorphism`. Its classes are the diagram
classes of execution. -/
structure Iso (δ ε : LinkDiagram X R) where
  /-- The vertex bijection. -/
  vertex : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount)
  /-- The edge bijection. -/
  edge : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount)
  /-- The star at each vertex is kept. -/
  starLabel : ∀ v, δ.map.vertex v = ε.map.vertex (vertex.forward v)
  /-- Each edge goes to the image edge, ports and positions kept, in either orientation. -/
  rayLink : ∀ e, SameUndirectedLink (mapRayPort vertex (δ.map.endPort e false))
    (mapRayPort vertex (δ.map.endPort e true)) (ε.map.endPort (edge.forward e) false)
    (ε.map.endPort (edge.forward e) true)

/-- **Two diagrams in one diagram class** (B13, B21; ledger S0.psh): they are isomorphic. -/
def IsoRel (δ ε : LinkDiagram X R) : Prop := Nonempty (Iso δ ε)

/-- **Every diagram is in its own class** (ledger S0.psh). -/
def Iso.refl : Iso δ δ where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel _ := rfl
  rayLink e := by
    simp only [mapRayPort_identity]
    exact SameUndirectedLink.refl _ _

end LinkDiagram

/-! ## The diagram of one star, and the rays at an edge's ends -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The diagram of one star, with no edge** (support; ledger S0.psh): one vertex, at the star `k`
of `X`. Moved here unchanged from `CaseTyped.TreeComponents` in the layering follow-up after D4 (the
review of #481, §4: diagram-layer mathematics, unrelated to a forest or grounding), so that
`CaseTyped.PointTests` need not import F3 for it; it was first declared in `CaseTyped.PointTests`,
and moved to `CaseTyped.TreeComponents` when F3 became its second consumer. -/
def single (X : RawConstellation signature) (R : LinkRelation) (k : Nat) (hk : Occurs X k) :
    LinkDiagram X R where
  graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
  map :=
    { vertex := fun _ => k
      vertexDefined := fun _ => hk
      edge := Fin.elim0
      preservesSource := fun e => e.elim0
      preservesTarget := fun e => e.elim0 }
  connected := FiniteMultigraph.singleton_connected
  rayInjective := fun e => e.elim0

/-- **The diagram of one star is correct** (support; ledger S0.psh): it has no equation. Moved here
from `CaseTyped.TreeComponents`, with `single`. -/
theorem single_correct (k : Nat) (hk : Occurs X k) : (single X R k hk).Correct :=
  ⟨fun v x => .var v x, fun e => e.elim0⟩

/-- **With no link at its star, the diagram of one star is saturated** (support; ledger S0.psh): no
port is linkable. Moved here from `CaseTyped.TreeComponents`, with `single`. -/
theorem single_saturated {k : Nat} (hk : Occurs X k)
    (h : ∀ d : LinkEdge X R, d.source ≠ k ∧ d.target ≠ k) : (single X R k hk).Saturated := by
  rintro _ ⟨out, d, hd, -⟩
  cases out
  · exact absurd hd (h d).2
  · exact absurd hd (h d).1

/-- **With no link, the diagram of one star is correct and saturated** (support; ledger S0.psh): it
has no equation, and no port is linkable. Moved here from `CaseTyped.PointTests`, beside `single`;
`CaseTyped.InternalCompleteness` and `CaseTyped.ErasureCalibration` use it too. -/
theorem single_correctSaturated (hR : LinkEdge X R → False) (k : Nat) (hk : Occurs X k) :
    (single X R k hk).CorrectSaturated :=
  ⟨⟨fun v x => .var v x, fun e => e.elim0⟩, fun _ ⟨_, d, _⟩ => (hR d).elim⟩

variable (δ : LinkDiagram X R)

/-- **The ray at an end of an edge** (support; ledger S0.psh): its source ray for `false`, its
target ray for `true`. Moved here from `CaseTyped.Grounding` (F1) in the layering follow-up after
D4, with `rayRef_endPort` (the review of #481, §4): F3, Lemma B, the chain executions, IC6 and D-1
read edge ends with them, and F3 does not need F1. -/
def endRay (e : Fin δ.graph.edgeCount) : Bool → Term signature
  | false => (δ.map.edge e).left.value
  | true => (δ.map.edge e).right.value

/-- **The ray at an end of an edge is the ray at its port** (support; ledger S0.psh). Moved here
from `CaseTyped.Grounding`, with `endRay`. -/
theorem rayRef_endPort (e : Fin δ.graph.edgeCount) (b : Bool) :
    X.rayRef (δ.map.vertex (δ.map.endPort e b).vertex) (δ.map.endPort e b).position =
      some (δ.endRay e b) := by
  cases b
  · show X.rayRef (δ.map.vertex (δ.graph.source e)) (δ.map.edge e).left.index.val =
      some (δ.map.edge e).left.value
    rw [← δ.map.preservesSource e]
    exact IndexedRay.rayRef_eq _
  · show X.rayRef (δ.map.vertex (δ.graph.target e)) (δ.map.edge e).right.index.val =
      some (δ.map.edge e).right.value
    rw [← δ.map.preservesTarget e]
    exact IndexedRay.rayRef_eq _

end LinkDiagram

/-! ## The free ports

The ports that no edge uses, `LinkDiagram.freePorts`, are exactly those
(`LinkDiagram.mem_freePorts`, with `LinkDiagram.not_portUsed_of_mem_freePorts` and
`LinkDiagram.portUsedB_eq_true`), listed once each (`LinkDiagram.nodup_freePorts`); a port is its
vertex and position (`LinkDiagram.port_ext`). Moved here from `CaseTyped.CopyLaw` and
`CaseTyped.ChainExecutions` in the layering follow-up after D4 (the review of #490), the owner of
`freePorts`, `PortUsed` and `Port`. -/

/-- **A free port ends no edge** (support; ledger S0.exec). -/
theorem LinkDiagram.not_portUsed_of_mem_freePorts {X : RawConstellation signature}
    {R : LinkRelation} (δ : LinkDiagram X R) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    ¬ δ.PortUsed q.1 q.2.val := by
  rintro ⟨e, b, he⟩
  unfold LinkDiagram.freePorts at hq
  obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨-, hb⟩ := List.mem_filter.mp hql
  have hused : δ.portUsedB q.1 q.2.val = true := by
    unfold LinkDiagram.portUsedB
    refine List.any_eq_true.mpr ⟨e, List.mem_ofFn.mpr ⟨e, rfl⟩, ?_⟩
    cases b <;> simp [he]
  rw [hused] at hb
  cases hb

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **`portUsedB` decides `PortUsed`** (support; ledger S0.psh). -/
theorem portUsedB_eq_true {v : Fin δ.graph.vertexCount} {p : Nat} :
    δ.portUsedB v p = true ↔ δ.PortUsed v p := by
  unfold portUsedB PortUsed
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, -, he⟩
    rcases Bool.or_eq_true_iff.mp he with h | h
    · exact ⟨e, true, beq_iff_eq.mp h⟩
    · exact ⟨e, false, beq_iff_eq.mp h⟩
  · rintro ⟨e, b, he⟩
    refine ⟨e, List.mem_ofFn.mpr ⟨e, rfl⟩, ?_⟩
    cases b
    · exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr he))
    · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr he))

/-- **The free ports are the ports that end no edge** (support; ledger S0.exec). -/
theorem mem_freePorts {q : δ.Port} : q ∈ δ.freePorts ↔ ¬ δ.PortUsed q.1 q.2.val := by
  constructor
  · exact δ.not_portUsed_of_mem_freePorts
  · intro h
    unfold freePorts
    refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨q.1, rfl⟩, List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨q.2, rfl⟩, ?_⟩⟩
    cases hb : δ.portUsedB q.1 q.2.val with
    | true => exact absurd (δ.portUsedB_eq_true.mp hb) h
    | false => rfl

/-- **The free ports are listed once each** (support; ledger S0.exec). -/
theorem nodup_freePorts : δ.freePorts.Nodup := by
  unfold freePorts List.Nodup
  rw [List.pairwise_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
    refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun a b ha hb hab heq => ?_)
    rw [List.getElem_ofFn, List.getElem_ofFn] at heq
    have h2 := congrArg (fun x : δ.Port => x.2.val) heq
    simp only at h2
    omega
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab x hx y hy heq => ?_
    rw [List.getElem_ofFn] at hx
    rw [List.getElem_ofFn] at hy
    obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    obtain ⟨hy, -⟩ := List.mem_filter.mp hy
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨p', rfl⟩ := List.mem_ofFn.mp hy
    have h1 := congrArg (fun x : δ.Port => x.1.val) heq
    simp only at h1
    omega

/-- **Two ports at one vertex and one position are one** (support; ledger S0.exec). -/
theorem port_ext {q q' : δ.Port} (h₁ : q.1 = q'.1) (h₂ : q.2.val = q'.2.val) : q = q' := by
  obtain ⟨v, p⟩ := q
  obtain ⟨v', p'⟩ := q'
  simp only at h₁ h₂
  subst h₁
  exact congrArg (Sigma.mk v) (Fin.ext h₂)

end LinkDiagram

/-! ## Diagrams of one link, of two links in a row and of a star with leaves

The generic diagram constructors beside `LinkDiagram.single`: `LinkDiagram.ofLink`,
`LinkDiagram.ofPath` (on `LinkDiagram.pathGraph`) and `LinkDiagram.ofStar` (on
`LinkDiagram.starGraph`), with `LinkDiagram.occurs_of_indexedRay`. Moved here from
`CaseTyped.InternalCompleteness` and `CaseTyped.JointRelations` in the layering follow-up after D4
(the review of #490: "ofStar beside the generic diagram constructors"); the lemmas that read their
correctness and saturation stay with their one consumer each. `fin_two_eq_zero_or_one`, which
`LinkDiagram.ofLink` and `LinkDiagram.ofPath` read their edges with, moved here with them from
`CaseTyped.ConsumerTests`, which uses it too. -/

/-- **An index below `2` is `0` or `1`** (support; no ledger item). -/
theorem fin_two_eq_zero_or_one (v : Fin 2) : v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ := by
  obtain ⟨_ | _ | n, h⟩ := v
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd h (by omega)

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The star of an indexed ray occurs** (support; ledger S0.pres). -/
theorem occurs_of_indexedRay {k : Nat} (r : IndexedRay X k) : Occurs X k := by
  unfold Occurs
  rw [r.found]
  rfl

/-- **The diagram of one link** (support; ledger S0.psh): the star `k₁` at vertex `0` and `k₂` at
vertex `1`, the rays `r₁` and `r₂` linked. -/
def ofLink {k₁ k₂ : Nat} (r₁ : IndexedRay X k₁) (r₂ : IndexedRay X k₂) (h : R r₁.value r₂.value) :
    LinkDiagram X R where
  graph := ⟨2, 1, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  map :=
    { vertex := fun v => if v.val = 0 then k₁ else k₂
      vertexDefined := fun v => by
        by_cases hv : v.val = 0
        · rw [ite_eq_left hv]
          exact occurs_of_indexedRay r₁
        · rw [ite_eq_right hv]
          exact occurs_of_indexedRay r₂
      edge := fun _ => ⟨k₁, k₂, r₁, r₂, h⟩
      preservesSource := fun _ => rfl
      preservesTarget := fun _ => rfl }
  connected := ⟨by decide, fun u v => by
    rcases fin_two_eq_zero_or_one u with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one v with rfl | rfl
    · exact .refl _
    · exact .step ⟨0, Nat.one_pos⟩ (.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step ⟨0, Nat.one_pos⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayInjective := fun e f b c h => by
    have he : e.val < 1 := e.isLt
    have hf : f.val < 1 := f.isLt
    refine ⟨Fin.ext (by omega), ?_⟩
    cases b <;> cases c
    · rfl
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.zero_ne_one
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.one_ne_zero
    · rfl

/-- **The graph of two edges in a row** (support; ledger S0.psh): `0 – 1 – 2`. -/
def pathGraph : FiniteMultigraph :=
  ⟨3, 2, fun e => if e.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
    fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩

/-- **It is connected** (support; ledger S0.psh). -/
theorem pathGraph_connected : pathGraph.Connected := by
  have to0 : ∀ w : Fin 3, FiniteMultigraph.Walk pathGraph w ⟨0, by decide⟩ := by
    intro w
    match w with
    | ⟨0, _⟩ => exact .refl _
    | ⟨1, _⟩ => exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    | ⟨2, _⟩ =>
        exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩)
          (.refl _))
  exact ⟨by decide, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **The diagram of two links in a row** (support; ledger S0.psh): the stars `k₁`, `k₂` and `k₃`
at the vertices `0`, `1` and `2`; `r₁` linked to `r₂`, and `s₂` to `r₃`, with `r₂` and `s₂` two
rays of the middle star. -/
def ofPath {k₁ k₂ k₃ : Nat} (r₁ : IndexedRay X k₁) (r₂ s₂ : IndexedRay X k₂)
    (r₃ : IndexedRay X k₃) (h₁ : R r₁.value r₂.value) (h₂ : R s₂.value r₃.value)
    (hne : r₂.index.val ≠ s₂.index.val) : LinkDiagram X R where
  graph := pathGraph
  map :=
    { vertex := fun v => if v.val = 0 then k₁ else if v.val = 1 then k₂ else k₃
      vertexDefined := fun v => by
        by_cases h0 : v.val = 0
        · rw [ite_eq_left h0]
          exact occurs_of_indexedRay r₁
        · rw [ite_eq_right h0]
          by_cases h1 : v.val = 1
          · rw [ite_eq_left h1]
            exact occurs_of_indexedRay r₂
          · rw [ite_eq_right h1]
            exact occurs_of_indexedRay r₃
      edge := fun e => if e.val = 0 then ⟨k₁, k₂, r₁, r₂, h₁⟩ else ⟨k₂, k₃, s₂, r₃, h₂⟩
      preservesSource := fun e => by
        rcases fin_two_eq_zero_or_one e with rfl | rfl <;> rfl
      preservesTarget := fun e => by
        rcases fin_two_eq_zero_or_one e with rfl | rfl <;> rfl }
  connected := pathGraph_connected
  rayInjective := fun e f b c h => by
    have hv := congrArg (fun r => r.vertex.val) h
    have hp := congrArg RayPort.position h
    rcases fin_two_eq_zero_or_one e with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one f with rfl | rfl <;> cases b <;> cases c <;>
      simp [LinkHom.endPort, pathGraph] at hv hp <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hp hne | exact absurd hp.symm hne

/-- **The star graph with `m` leaves** (support; ledger S0.psh): the centre `0`, the leaves
`1, …, m`, and the edge `e` from the centre to the leaf `e + 1`. -/
def starGraph (m : Nat) : FiniteMultigraph :=
  ⟨m + 1, m, fun _ => ⟨0, Nat.succ_pos m⟩, fun e => ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩⟩

/-- **It is connected** (support; ledger S0.psh). -/
theorem starGraph_connected (m : Nat) : (starGraph m).Connected := by
  have to0 : ∀ w : Fin (m + 1), FiniteMultigraph.Walk (starGraph m) w ⟨0, Nat.succ_pos m⟩ := by
    intro w
    obtain ⟨w, hw⟩ := w
    cases w with
    | zero => exact .refl _
    | succ w => exact .step (⟨w, by omega⟩ : Fin m) (.inr ⟨rfl, rfl⟩) (.refl _)
  exact ⟨Nat.succ_pos m, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **The diagram of a star with leaves** (support; ledger S0.psh): the star `k₀` at the centre,
its rays `r e` linked to the rays of the stars at the leaves, `s e`. -/
def ofStar {k₀ m : Nat} (hk₀ : Occurs X k₀) (r : Fin m → IndexedRay X k₀)
    (s : Fin m → Σ n, IndexedRay X n) (h : ∀ e, R (r e).value (s e).2.value)
    (hinj : ∀ e e', (r e).index.val = (r e').index.val → e = e') : LinkDiagram X R where
  graph := starGraph m
  map :=
    { vertex := fun w => if hw : w.val = 0 then k₀ else
        (s ⟨w.val - 1, by have : w.val < m + 1 := w.isLt; omega⟩).1
      vertexDefined := fun w => by
        by_cases hw : w.val = 0
        · rw [dite_eq_left hw]
          exact hk₀
        · rw [dite_eq_right hw]
          exact occurs_of_indexedRay (s _).2
      edge := fun e => ⟨k₀, (s e).1, r e, (s e).2, h e⟩
      preservesSource := fun e => by
        rw [dite_eq_left (show ((starGraph m).source e).val = 0 from rfl)]
      preservesTarget := fun e => by
        rw [dite_eq_right (show ¬ ((starGraph m).target e).val = 0 from Nat.succ_ne_zero _)]
        exact congrArg (fun e' : Fin m => (s e').1)
          (Fin.ext (show e.val = e.val + 1 - 1 by omega)) }
  connected := starGraph_connected m
  rayInjective := fun e f b c h => by
    cases b <;> cases c
    · exact ⟨hinj e f (congrArg RayPort.position h), rfl⟩
    · exact absurd (congrArg (fun r => r.vertex.val) h) (by show ¬ (0 = f.val + 1); omega)
    · exact absurd (congrArg (fun r => r.vertex.val) h) (by show ¬ (e.val + 1 = 0); omega)
    · have hv : e.val + 1 = f.val + 1 := congrArg (fun r => r.vertex.val) h
      exact ⟨Fin.ext (by omega), rfl⟩

end LinkDiagram

end TranscendentalSyntax.MLL.CaseTyped
