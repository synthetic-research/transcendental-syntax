import TranscendentalSyntax.RayDuality

/-!
# Source-first stellar dependency and diagram presentations

Eng–Seiller (2022), Definitions 2.11, 2.14 and 2.16. The graph
homomorphism is **primitive** and not defined by an operational
construction schedule.

Finite multigraphs come with walks, traversals of an edge in either direction
(`FiniteMultigraph.dartTail`, `FiniteMultigraph.dartHead`) and walks that do not
go back (`FiniteMultigraph.NonBacktracking`), which the acyclicity argument in
`AcyclicConstellation` and the cycle argument in `DependencyCycles` use. A walk
of length `n` through `x 0, x 1, …, x n` (`FiniteMultigraph.VertexWalk`, each
vertex `FiniteMultigraph.Adjacent` to the next) has a length and vertices to
read, and every walk passes through one (`FiniteMultigraph.Walk.exists_vertexWalk`);
these were moved here from `DiagramAutomorphisms` by #58 record 7552934197.

A presented diagram chooses concrete alpha representatives of its
constellation. Its ray links are occurrence-simple (`SimpleRayLinks`), the
library's own reading of Definition 2.16, which no source defines, though
ES2022's Figure 11(c) supports links between occurrences (`SimpleRayLinks`). This
module does not treat the choice of representatives, the isomorphism
quotient or saturation: `DiagramQuotient` (`DiagramOver`, `SourceDiagram`),
`DiagramExtension` and `DiagramAdmissibility` do. Presented diagrams with the
same graph and maps are equal (`PresentedDiagram.ext`, moved here from
`EnrichedExecutionRoundTrip` by #58 record 7552934197).
-/

namespace TranscendentalSyntax.SourceStellar

/-- Finite multigraph with independent edge identities: loops and
    parallel edges are representable (Definitions 2.14–2.16). -/
structure FiniteMultigraph where
  vertexCount : Nat
  edgeCount : Nat
  source : Fin edgeCount → Fin vertexCount
  target : Fin edgeCount → Fin vertexCount

namespace FiniteMultigraph

inductive Walk (g : FiniteMultigraph) :
    Fin g.vertexCount → Fin g.vertexCount → Prop where
  | refl (v : Fin g.vertexCount) : Walk g v v
  | step (e : Fin g.edgeCount)
      {u v w : Fin g.vertexCount}
      (adjacent :
        (u = g.source e ∧ v = g.target e) ∨
        (u = g.target e ∧ v = g.source e))
      (tail : Walk g v w) : Walk g u w

/-- Walks compose. -/
theorem Walk.trans {g : FiniteMultigraph}
    {u v w : Fin g.vertexCount}
    (p : Walk g u v) (q : Walk g v w) :
    Walk g u w := by
  induction p generalizing w with
  | refl _ => exact q
  | step e adjacent tail ih =>
      exact .step e adjacent (ih q)

theorem Walk.symm {g : FiniteMultigraph}
    {u v : Fin g.vertexCount}
    (p : Walk g u v) : Walk g v u := by
  induction p with
  | refl v => exact .refl v
  | step e adjacent tail ih =>
      apply Walk.trans ih
      refine .step e ?_ (.refl _)
      rcases adjacent with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩

/-- Nonempty connected finite multigraph, as specified in Definition
    2.16. Unlike operational reachability, this is independent of any
    particular diagram-building grammar. -/
def Connected (g : FiniteMultigraph) : Prop :=
  0 < g.vertexCount ∧
  ∀ u v : Fin g.vertexCount, Walk g u v

/-- The single vertex graph is connected even with no edges. -/
theorem singleton_connected :
    Connected {
      vertexCount := 1
      edgeCount := 0
      source := Fin.elim0
      target := Fin.elim0
    } := by
  constructor
  · decide
  · intro u v
    have hu : u.val = 0 := by
      have hb : u.val < 1 := by simp
      omega
    have hv : v.val = 0 := by
      have hb : v.val < 1 := by simp
      omega
    have heq : u = v := Fin.ext (hu.trans hv.symm)
    subst v
    exact Walk.refl _

/-- A connected graph with no edges has one vertex. -/
theorem Connected.vertex_eq_of_edgeless {g : FiniteMultigraph}
    (hc : g.Connected) (hz : g.edgeCount = 0) (u v : Fin g.vertexCount) :
    u = v := by
  induction hc.2 u v with
  | refl _ => rfl
  | step e _ _ _ => exact Fin.elim0 (hz ▸ e)

/-- In a connected graph, a set of vertices that contains one vertex and is
closed along every edge contains every vertex. -/
theorem Connected.forall_of_closed {g : FiniteMultigraph} (hc : g.Connected)
    (S : Fin g.vertexCount → Prop) (v₀ : Fin g.vertexCount) (h₀ : S v₀)
    (hclosed : ∀ e, S (g.source e) ↔ S (g.target e)) (v : Fin g.vertexCount) : S v := by
  have along : ∀ {u w : Fin g.vertexCount}, Walk g u w → S u → S w := by
    intro u w walk
    induction walk with
    | refl _ => exact id
    | step e adjacent _ ih =>
        intro hu
        apply ih
        rcases adjacent with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [hs] at hu
          rw [ht]
          exact (hclosed e).mp hu
        · rw [ht] at hu
          rw [hs]
          exact (hclosed e).mpr hu
  exact along (hc.2 v₀ v) h₀

/-- Each vertex meets at most one edge. Loops and parallel edges count. -/
def UniqueIncidentEdge (g : FiniteMultigraph) : Prop :=
  ∀ (v : Fin g.vertexCount) (e f : Fin g.edgeCount),
    (g.source e = v ∨ g.target e = v) →
    (g.source f = v ∨ g.target f = v) →
    e = f

/-- A walk from an end of an edge, in a graph where each vertex meets at most
one edge, stays at the ends of that edge. -/
theorem UniqueIncidentEdge.walk_endpoint {g : FiniteMultigraph}
    (hu : g.UniqueIncidentEdge) (e₀ : Fin g.edgeCount)
    {u v : Fin g.vertexCount} (w : Walk g u v)
    (hmem : u = g.source e₀ ∨ u = g.target e₀) :
    v = g.source e₀ ∨ v = g.target e₀ := by
  induction w with
  | refl _ => exact hmem
  | step e adjacent _ ih =>
      have he : e = e₀ := by
        apply hu _ e e₀
        · rcases adjacent with ⟨hs, _⟩ | ⟨ht, _⟩
          · exact Or.inl hs.symm
          · exact Or.inr ht.symm
        · rcases hmem with hs | ht
          · exact Or.inl hs.symm
          · exact Or.inr ht.symm
      subst e
      apply ih
      rcases adjacent with ⟨_, hd⟩ | ⟨_, hd⟩
      · exact Or.inr hd
      · exact Or.inl hd

/-- A connected graph in which each vertex meets at most one edge has at most
one edge. -/
theorem Connected.edge_eq_of_uniqueIncidentEdge {g : FiniteMultigraph}
    (hc : g.Connected) (hu : g.UniqueIncidentEdge) (e₀ : Fin g.edgeCount)
    (e : Fin g.edgeCount) : e = e₀ := by
  apply hu (g.source e) e e₀ (Or.inl rfl)
  rcases hu.walk_endpoint e₀ (hc.2 (g.source e₀) (g.source e)) (Or.inl rfl) with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Such a graph has no vertex besides the two ends of its edge. -/
theorem Connected.vertex_endpoint_of_uniqueIncidentEdge {g : FiniteMultigraph}
    (hc : g.Connected) (hu : g.UniqueIncidentEdge) (e₀ : Fin g.edgeCount)
    (v : Fin g.vertexCount) : v = g.source e₀ ∨ v = g.target e₀ :=
  hu.walk_endpoint e₀ (hc.2 (g.source e₀) v) (Or.inl rfl)

/-! ## Walks through sequences of vertices -/

section VertexWalks

variable {g : FiniteMultigraph}

/-- Two vertices are **adjacent** when an edge joins them, either way round. -/
def Adjacent (g : FiniteMultigraph) (u v : Fin g.vertexCount) : Prop :=
  ∃ e, (u = g.source e ∧ v = g.target e) ∨ (u = g.target e ∧ v = g.source e)

/-- **The walk of length `n` through `x 0, x 1, …, x n`**: each vertex is adjacent to the next.
The values of `x` beyond `n` are not read. -/
def VertexWalk (g : FiniteMultigraph) (x : Nat → Fin g.vertexCount) (n : Nat) : Prop :=
  ∀ i, i < n → g.Adjacent (x i) (x (i + 1))

/-- **A walk passes through a sequence of vertices.** -/
theorem Walk.exists_vertexWalk {u v : Fin g.vertexCount} (p : g.Walk u v) :
    ∃ (n : Nat) (x : Nat → Fin g.vertexCount), g.VertexWalk x n ∧ x 0 = u ∧ x n = v := by
  induction p with
  | refl v => exact ⟨0, fun _ => v, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  | @step e u v w adjacent _ ih =>
      obtain ⟨n, x, hx, h0, hn⟩ := ih
      refine ⟨n + 1, fun | 0 => u | i + 1 => x i, fun i hi => ?_, rfl, hn⟩
      cases i with
      | zero =>
          show g.Adjacent u (x 0)
          rw [h0]
          exact ⟨e, adjacent⟩
      | succ i => exact hx i (by omega)

end VertexWalks

/-! ## Traversals of edges, and walks that do not go back -/

section Traversals

variable {g : FiniteMultigraph}

/-- The vertex a traversal of an edge leaves: its source, or its target when the edge
is traversed backwards. -/
def dartTail (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.target d.1 else g.source d.1

/-- The vertex a traversal of an edge reaches. -/
def dartHead (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.source d.1 else g.target d.1

/-- A traversal goes from one end of its edge to the other. -/
theorem dart_ends (d : Fin g.edgeCount × Bool) :
    (g.dartTail d = g.source d.1 ∧ g.dartHead d = g.target d.1) ∨
      (g.dartTail d = g.target d.1 ∧ g.dartHead d = g.source d.1) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Traversing an edge back leaves where the traversal arrived. -/
theorem dartTail_reverse (e : Fin g.edgeCount) (b : Bool) :
    g.dartTail (e, !b) = g.dartHead (e, b) := by
  cases b <;> rfl

/-- **A walk that does not go back**, from `u` to `v`, through the traversals `ds`: each
traversal leaves where the previous one arrived, and none traverses back the edge just
traversed. -/
def NonBacktracking (g : FiniteMultigraph) (u v : Fin g.vertexCount) :
    List (Fin g.edgeCount × Bool) → Prop
  | [] => False
  | [d] => g.dartTail d = u ∧ g.dartHead d = v
  | d :: d' :: ds => g.dartTail d = u ∧ g.dartTail d' = g.dartHead d ∧ d' ≠ (d.1, !d.2) ∧
      NonBacktracking g (g.dartHead d) v (d' :: ds)

/-- It leaves `u` by its first traversal. -/
theorem NonBacktracking.start {u v : Fin g.vertexCount} {d : Fin g.edgeCount × Bool}
    {ds : List (Fin g.edgeCount × Bool)} (h : g.NonBacktracking u v (d :: ds)) :
    g.dartTail d = u := by
  cases ds with
  | nil => exact h.1
  | cons _ _ => exact h.1

end Traversals

end FiniteMultigraph

/-- A ray at a named constellation index carries its actual finite
    position and its lookup witness. Equal rays at distinct positions
    remain distinct (Definitions 2.3 and 2.6). -/
structure IndexedRay {σ : Signature}
    (Φ : RawConstellation σ) (starIndex : Nat) where
  count : Nat
  star : Star σ count
  found : Φ starIndex = some ⟨count, star⟩
  index : Fin count

def IndexedRay.value {σ : Signature} {Φ : RawConstellation σ}
    {i : Nat} (r : IndexedRay Φ i) : Term σ :=
  r.star r.index

/-- Raw-star membership is proof-irrelevant: if two indexed rays
reference the same source star and ray position, they denote the
same term. Not an equality of dependency-edge identities. -/
theorem IndexedRay.value_eq_of_position
    {σ : Signature} {Φ : RawConstellation σ} {i : Nat}
    (r s : IndexedRay Φ i)
    (hpos : r.index.val = s.index.val) :
    r.value = s.value := by
  cases r with
  | mk n star hr j =>
      cases s with
      | mk m other hs k =>
          have hstar : (⟨n, star⟩ : RawStar σ) =
              ⟨m, other⟩ :=
            Option.some.inj (hr.symm.trans hs)
          cases hstar
          have hj : j = k := Fin.ext hpos
          cases hj
          rfl

/-- A ray at an occurrence equal to another, as a ray there. Its count, star and
position are the original ray's, by definition. -/
def IndexedRay.castOcc {σ : Signature} {Φ : RawConstellation σ} {k k' : Nat} (hk : k = k')
    (r : IndexedRay Φ k) : IndexedRay Φ k' :=
  { count := r.count, star := r.star, found := hk ▸ r.found, index := r.index }

@[simp] theorem IndexedRay.castOcc_index {σ : Signature} {Φ : RawConstellation σ} {k k' : Nat}
    (hk : k = k') (r : IndexedRay Φ k) : (r.castOcc hk).index.val = r.index.val :=
  rfl

/-- Reindexing an occurrence keeps the ray. -/
@[simp] theorem IndexedRay.castOcc_value {σ : Signature} {Φ : RawConstellation σ} {k k' : Nat}
    (hk : k = k') (r : IndexedRay Φ k) : (r.castOcc hk).value = r.value :=
  rfl

/-- One labelled edge of the (possibly infinite) dependency multigraph.
    The two rays and their duality witness are part of the edge data,
    so distinct ray-pairs yield distinct parallel edges. We do not
    collapse them to a Boolean adjacency test (Definition 2.14). -/
structure DependencyEdge {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  source : Nat
  target : Nat
  left : IndexedRay Φ source
  right : IndexedRay Φ target
  dual : Dual A left.value right.value

/-- A finite graph homomorphism into the dependency multigraph. Mapping
    edge identities as well as vertices is essential: different edges
    between the same stars may select different rays (Definition 2.16). -/
structure GraphHomomorphism {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (g : FiniteMultigraph) where
  vertex : Fin g.vertexCount → Nat
  vertexDefined : ∀ v, Occurs Φ (vertex v)
  edge : Fin g.edgeCount → DependencyEdge Φ A
  preservesSource : ∀ e, (edge e).source = vertex (g.source e)
  preservesTarget : ∀ e, (edge e).target = vertex (g.target e)

/-- Presentation of a source diagram as a finite graph homomorphism,
    with no assumed generation schedule or implementation indexes. -/
structure DiagramPresentation {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  graph : FiniteMultigraph
  map : GraphHomomorphism Φ A graph

/-- Ray vertices in the *diagram*, indexed by diagram occurrence rather
    than conflating two equal copies of one catalogue star. -/
structure RayPort (g : FiniteMultigraph) where
  vertex : Fin g.vertexCount
  position : Nat
  deriving DecidableEq

def DiagramPresentation.leftPort {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : RayPort δ.graph :=
  ⟨δ.graph.source e, (δ.map.edge e).left.index.val⟩

def DiagramPresentation.rightPort {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : RayPort δ.graph :=
  ⟨δ.graph.target e, (δ.map.edge e).right.index.val⟩

/-- **Occurrence-simple ray links**: no link joins a ray port to itself, and
    no two links join the same unordered pair of ports, with ray ports taken
    per diagram occurrence. This deliberately does NOT require port degree
    at most one. It is the library's own reading of the simplicity
    condition of ES2022 Def 2.16; no source defines it. ES2022 Def 2.16
    indexes ray ports by star template and takes the links as a set
    (`TemplateSimpleRayLinks`, in `DiagramAdmissibility`, its reading as a
    multigraph), and ES2020 Def 18 and thesis §49.16 ask for ray-injectivity
    (`DiagramRayInjective`). ES2022's examples point the other way: Figure 11(c)
    (Example 2.17) draws repeated occurrences of one star whose links reuse a
    port pair of the star, which only links between occurrences admit. Neither
    this reading nor the template-simple one transcribes all of the paper's
    prose and examples. -/
def SimpleRayLinks {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A) : Prop :=
  (∀ e, δ.leftPort e ≠ δ.rightPort e) ∧
  ∀ e f, e ≠ f →
    ¬ ((δ.leftPort e = δ.leftPort f ∧
        δ.rightPort e = δ.rightPort f) ∨
       (δ.leftPort e = δ.rightPort f ∧
        δ.rightPort e = δ.leftPort f))

/-- Source-level diagram formation for a *chosen raw presentation*:
    graph homomorphism, nonempty connected domain, and occurrence-simple
    ray links. Over an alpha-quotiented constellation a diagram is a
    `DiagramOver`, and its class under graph isomorphism and renaming of
    the raw stars is a `SourceDiagram` (both in `DiagramQuotient`);
    renaming the raw stars gives the same class (`renamedDiagram_eq`). -/
structure PresentedDiagram {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  presentation : DiagramPresentation Φ A
  connected : presentation.graph.Connected
  rayLinksSimple : SimpleRayLinks presentation

/-! ## Equality of presented diagrams -/

section Ext

variable {σ : Signature}

/-- **Presented diagrams with the same graph and maps are equal**: the same counts, and at each
index the same source, target, label and edge (the proofs of connectedness and of simple ray links
are irrelevant). -/
theorem PresentedDiagram.ext {R : RawConstellation σ} {S : Bool → Nat → Prop}
    {δ ε : PresentedDiagram R S}
    (hv : δ.presentation.graph.vertexCount = ε.presentation.graph.vertexCount)
    (he : δ.presentation.graph.edgeCount = ε.presentation.graph.edgeCount)
    (hsource : ∀ e, (δ.presentation.graph.source e).val =
      (ε.presentation.graph.source (Fin.cast he e)).val)
    (htarget : ∀ e, (δ.presentation.graph.target e).val =
      (ε.presentation.graph.target (Fin.cast he e)).val)
    (hlabel : ∀ v, δ.presentation.map.vertex v = ε.presentation.map.vertex (Fin.cast hv v))
    (hedge : ∀ e, δ.presentation.map.edge e = ε.presentation.map.edge (Fin.cast he e)) :
    δ = ε := by
  obtain ⟨⟨⟨vc, ec, s, t⟩, ⟨l, ld, d, ds, dt⟩⟩, c, r⟩ := δ
  obtain ⟨⟨⟨vc', ec', s', t'⟩, ⟨l', ld', d', ds', dt'⟩⟩, c', r'⟩ := ε
  dsimp only at hv he
  subst hv he
  have hs : s = s' := funext fun e => Fin.ext (hsource e)
  have ht : t = t' := funext fun e => Fin.ext (htarget e)
  have hl : l = l' := funext hlabel
  have hd : d = d' := funext hedge
  subst hs ht hl hd
  rfl

end Ext

end TranscendentalSyntax.SourceStellar
