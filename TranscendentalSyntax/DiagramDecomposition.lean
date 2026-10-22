import TranscendentalSyntax.DiagramGluing

/-!
# Decomposing a diagram into its parts

A diagram for a selection `S`, and a smaller selection `S₀`, decompose into
**parts**: the components of the subgraph of its edges whose rays are dual for
`S₀`, each a diagram for `S₀`, joined by the other edges, its **links**
(`DiagramOver.decompose`).
- **Components** of a finite multigraph along the edges satisfying a predicate
  are numbered by their least vertices (`FiniteMultigraph.component`): two
  vertices are in one component exactly when such edges join them
  (`FiniteMultigraph.component_eq_iff`). They are found classically, by deciding
  reachability, not by a traversal algorithm, so they are noncomputable.
- **The parts** are diagrams for `S₀` on the components
  (`DiagramOver.decompositionPart`): connected, with simple ray links, and
  ray-injective when the diagram is (`DiagramOver.decompositionPart_rayInjective`).
  No edge for `S₀` joins two of them (`DiagramOver.partOf_target_of_partEdge`),
  the links are exactly the other edges (`DiagramOver.mem_links`), and the free
  ports of a part are the available ports that no edge for `S₀` uses
  (`DiagramOver.decompositionPart_freePort_iff`).
- **A gluing.** For a ray-injective diagram, the parts and links are valid
  gluing data (`DiagramOver.decompose`, a `Gluing`), and gluing them gives the
  diagram back, up to isomorphism (`DiagramOver.decompose_isomorphism`,
  `DiagramOver.sourceDiagramOf_decompose`).
- **Decomposing a gluing gives back its parts.** When the links of a gluing are
  not for `S₀`, two vertices are in one part of the decomposition exactly when
  they are in one part of the gluing (`Gluing.partOf_eq_iff`), so the parts
  correspond (`Gluing.partCorrespondence`), each up to isomorphism
  (`Gluing.partIsomorphism`), and so do the links (`Gluing.linkCorrespondence`).

This is the contraction side of the correspondence behind partial execution,
ES2022 Lemma 3.17 and thesis Lemma 64.9: the `B`-parts of a diagram over `Φ` are
the diagrams whose entries become the stars of `Ex_B(Φ)` (#135, gate 5, core
part 3). It is new implementation mathematics, not a source definition.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Components of a multigraph -/

namespace FiniteMultigraph

variable (g : FiniteMultigraph) (P : Fin g.edgeCount → Prop)

/-- A walk along edges satisfying `P`. -/
inductive PWalk : Fin g.vertexCount → Fin g.vertexCount → Prop where
  | refl (v : Fin g.vertexCount) : PWalk v v
  | step (e : Fin g.edgeCount) (he : P e) {u v w : Fin g.vertexCount}
      (adjacent : (u = g.source e ∧ v = g.target e) ∨ (u = g.target e ∧ v = g.source e))
      (tail : PWalk v w) : PWalk u w

variable {g P}

theorem PWalk.trans {u v w : Fin g.vertexCount} (p : g.PWalk P u v) (q : g.PWalk P v w) :
    g.PWalk P u w := by
  induction p with
  | refl _ => exact q
  | step e he adj _ ih => exact .step e he adj (ih q)

theorem PWalk.symm {u v : Fin g.vertexCount} (p : g.PWalk P u v) : g.PWalk P v u := by
  induction p with
  | refl v => exact .refl v
  | step e he adj _ ih =>
      refine ih.trans (.step e he ?_ (.refl _))
      rcases adj with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩

/-- An edge satisfying `P` joins its ends. -/
theorem PWalk.ofEdge {e : Fin g.edgeCount} (he : P e) : g.PWalk P (g.source e) (g.target e) :=
  .step e he (Or.inl ⟨rfl, rfl⟩) (.refl _)

/-- A walk along edges satisfying `P` is a walk. -/
theorem PWalk.walk {u v : Fin g.vertexCount} (p : g.PWalk P u v) : g.Walk u v := by
  induction p with
  | refl v => exact .refl v
  | step e _ adj _ ih => exact .step e adj ih

open Classical in
variable (g P) in
/-- The vertices that edges satisfying `P` join to `v`, in increasing order. -/
noncomputable def reachable (v : Fin g.vertexCount) : List (Fin g.vertexCount) :=
  (List.finRange g.vertexCount).filter fun w => decide (g.PWalk P v w)

theorem mem_reachable {v w : Fin g.vertexCount} : w ∈ g.reachable P v ↔ g.PWalk P v w := by
  classical
  unfold reachable
  simp [List.mem_filter, List.mem_finRange]

theorem reachable_ne_nil (v : Fin g.vertexCount) : g.reachable P v ≠ [] :=
  List.ne_nil_of_mem (mem_reachable.mpr (.refl v))

variable (g P) in
/-- The **representative** of `v`: the least vertex that edges satisfying `P`
join to it. -/
noncomputable def rep (v : Fin g.vertexCount) : Fin g.vertexCount :=
  (g.reachable P v).head (reachable_ne_nil v)

theorem walk_rep (v : Fin g.vertexCount) : g.PWalk P v (g.rep P v) :=
  mem_reachable.mp (List.head_mem _)

/-- Vertices joined by edges satisfying `P` have one representative. -/
theorem rep_eq_of_walk {v w : Fin g.vertexCount} (h : g.PWalk P v w) : g.rep P v = g.rep P w := by
  have hl : g.reachable P v = g.reachable P w := by
    classical
    unfold reachable
    refine List.filter_congr fun x _ => ?_
    exact decide_eq_decide.mpr ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  unfold rep
  congr 1

theorem walk_of_rep_eq {v w : Fin g.vertexCount} (h : g.rep P v = g.rep P w) :
    g.PWalk P v w := by
  have hw := (walk_rep (P := P) w).symm
  rw [← h] at hw
  exact (walk_rep v).trans hw

theorem rep_rep (v : Fin g.vertexCount) : g.rep P (g.rep P v) = g.rep P v :=
  (rep_eq_of_walk (walk_rep v)).symm

open Classical in
variable (g P) in
/-- The representatives, one per component, in increasing order. -/
noncomputable def reps : List (Fin g.vertexCount) :=
  (List.finRange g.vertexCount).filter fun v => decide (g.rep P v = v)

theorem reps_nodup : (g.reps P).Nodup := by
  classical
  exact (List.nodup_finRange _).filter _

theorem mem_reps {v : Fin g.vertexCount} : v ∈ g.reps P ↔ g.rep P v = v := by
  classical
  unfold reps
  simp [List.mem_filter, List.mem_finRange]

theorem rep_mem_reps (v : Fin g.vertexCount) : g.rep P v ∈ g.reps P := mem_reps.mpr (rep_rep v)

variable (g P) in
/-- The number of components. -/
noncomputable def componentCount : Nat := (g.reps P).length

variable (g P) in
/-- The components, numbered by the positions of their representatives. -/
noncomputable def componentNumbering :
    IndexBijection (Fin (g.componentCount P)) {v // v ∈ g.reps P} :=
  IndexBijection.ofNodup _ reps_nodup

variable (g P) in
/-- The **component** of `v`. -/
noncomputable def component (v : Fin g.vertexCount) : Fin (g.componentCount P) :=
  (g.componentNumbering P).backward ⟨g.rep P v, rep_mem_reps v⟩

/-- **Two vertices are in one component exactly when edges satisfying `P` join
them.** -/
theorem component_eq_iff {v w : Fin g.vertexCount} :
    g.component P v = g.component P w ↔ g.PWalk P v w := by
  constructor
  · intro h
    have h' := congrArg (fun k => ((g.componentNumbering P).forward k).val) h
    simp only [component, IndexBijection.rightInv] at h'
    exact walk_of_rep_eq h'
  · intro h
    unfold component
    congr 2
    exact rep_eq_of_walk h

/-- An edge satisfying `P` has its ends in one component. -/
theorem component_target {e : Fin g.edgeCount} (he : P e) :
    g.component P (g.target e) = g.component P (g.source e) :=
  (component_eq_iff.mpr (PWalk.ofEdge he)).symm

open Classical in
variable (g P) in
/-- The vertices of component `k`, in increasing order. -/
noncomputable def componentVertices (k : Fin (g.componentCount P)) : List (Fin g.vertexCount) :=
  (List.finRange g.vertexCount).filter fun v => decide (g.component P v = k)

theorem componentVertices_nodup (k : Fin (g.componentCount P)) :
    (g.componentVertices P k).Nodup := by
  classical
  exact (List.nodup_finRange _).filter _

theorem mem_componentVertices {k : Fin (g.componentCount P)} {v : Fin g.vertexCount} :
    v ∈ g.componentVertices P k ↔ g.component P v = k := by
  classical
  unfold componentVertices
  simp [List.mem_filter, List.mem_finRange]

/-- Every component has a vertex: its representative. -/
theorem componentVertices_ne_nil (k : Fin (g.componentCount P)) :
    g.componentVertices P k ≠ [] := by
  refine List.ne_nil_of_mem (a := ((g.componentNumbering P).forward k).val) ?_
  refine mem_componentVertices.mpr ?_
  unfold component
  have hrep : g.rep P ((g.componentNumbering P).forward k).val =
      ((g.componentNumbering P).forward k).val :=
    mem_reps.mp ((g.componentNumbering P).forward k).property
  rw [show (⟨g.rep P ((g.componentNumbering P).forward k).val, rep_mem_reps _⟩ :
      {v // v ∈ g.reps P}) = (g.componentNumbering P).forward k from Subtype.ext hrep]
  exact (g.componentNumbering P).leftInv k

open Classical in
variable (g P) in
/-- The edges of component `k` that satisfy `P`, in increasing order. -/
noncomputable def componentEdges (k : Fin (g.componentCount P)) : List (Fin g.edgeCount) :=
  (List.finRange g.edgeCount).filter fun e => decide (P e ∧ g.component P (g.source e) = k)

theorem componentEdges_nodup (k : Fin (g.componentCount P)) : (g.componentEdges P k).Nodup := by
  classical
  exact (List.nodup_finRange _).filter _

theorem mem_componentEdges {k : Fin (g.componentCount P)} {e : Fin g.edgeCount} :
    e ∈ g.componentEdges P k ↔ P e ∧ g.component P (g.source e) = k := by
  classical
  unfold componentEdges
  simp [List.mem_filter, List.mem_finRange]

open Classical in
variable (g P) in
/-- The edges that do not satisfy `P`, in increasing order. -/
noncomputable def linkList : List (Fin g.edgeCount) :=
  (List.finRange g.edgeCount).filter fun e => decide (¬ P e)

theorem linkList_nodup : (g.linkList P).Nodup := by
  classical
  exact (List.nodup_finRange _).filter _

theorem mem_linkList {e : Fin g.edgeCount} : e ∈ g.linkList P ↔ ¬ P e := by
  classical
  unfold linkList
  simp [List.mem_filter, List.mem_finRange]

end FiniteMultigraph

/-! ## The parts of a diagram -/

namespace DiagramOver

variable {σ : Signature} {Ψ : Constellation σ} {S : Bool → Nat → Prop}
variable (S₀ : Bool → Nat → Prop) (δ : DiagramOver Ψ S)

/-- An edge whose two rays are dual for `S₀`. -/
def PartEdge (e : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  Dual S₀ (δ.diagram.presentation.map.edge e).left.value
    (δ.diagram.presentation.map.edge e).right.value

/-- The number of parts: components along the edges for `S₀`. -/
noncomputable abbrev partCount : Nat :=
  δ.diagram.presentation.graph.componentCount (δ.PartEdge S₀)

/-- The part of a vertex. -/
noncomputable abbrev partOf (v : Fin δ.diagram.presentation.graph.vertexCount) :
    Fin (δ.partCount S₀) :=
  δ.diagram.presentation.graph.component (δ.PartEdge S₀) v

/-- The vertices of a part. -/
noncomputable abbrev partVertices (k : Fin (δ.partCount S₀)) :
    List (Fin δ.diagram.presentation.graph.vertexCount) :=
  δ.diagram.presentation.graph.componentVertices (δ.PartEdge S₀) k

/-- The edges of a part. -/
noncomputable abbrev partEdges (k : Fin (δ.partCount S₀)) :
    List (Fin δ.diagram.presentation.graph.edgeCount) :=
  δ.diagram.presentation.graph.componentEdges (δ.PartEdge S₀) k

/-- The links: the edges that are not for `S₀`. -/
noncomputable abbrev links : List (Fin δ.diagram.presentation.graph.edgeCount) :=
  δ.diagram.presentation.graph.linkList (δ.PartEdge S₀)

/-- The vertices of a part, numbered. -/
noncomputable def partVertexNumbering (k : Fin (δ.partCount S₀)) :
    IndexBijection (Fin (δ.partVertices S₀ k).length) {v // v ∈ δ.partVertices S₀ k} :=
  IndexBijection.ofNodup _ (FiniteMultigraph.componentVertices_nodup k)

/-- The edges of a part, numbered. -/
noncomputable def partEdgeNumbering (k : Fin (δ.partCount S₀)) :
    IndexBijection (Fin (δ.partEdges S₀ k).length) {e // e ∈ δ.partEdges S₀ k} :=
  IndexBijection.ofNodup _ (FiniteMultigraph.componentEdges_nodup k)

/-- The links, numbered. -/
noncomputable def linkNumbering :
    IndexBijection (Fin (δ.links S₀).length) {e // e ∈ δ.links S₀} :=
  IndexBijection.ofNodup _ FiniteMultigraph.linkList_nodup

/-- Vertex `a` of part `k`, in the diagram. -/
noncomputable def partVertex (k : Fin (δ.partCount S₀)) (a : Fin (δ.partVertices S₀ k).length) :
    Fin δ.diagram.presentation.graph.vertexCount :=
  ((δ.partVertexNumbering S₀ k).forward a).val

/-- Edge `f` of part `k`, in the diagram. -/
noncomputable def partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    Fin δ.diagram.presentation.graph.edgeCount :=
  ((δ.partEdgeNumbering S₀ k).forward f).val

/-- Link `j`, in the diagram. -/
noncomputable def linkAt (j : Fin (δ.links S₀).length) :
    Fin δ.diagram.presentation.graph.edgeCount :=
  ((δ.linkNumbering S₀).forward j).val

/-- A vertex of part `k`, as a vertex of the part. -/
noncomputable def localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v ∈ δ.partVertices S₀ k) : Fin (δ.partVertices S₀ k).length :=
  (δ.partVertexNumbering S₀ k).backward ⟨v, hv⟩

/-- A vertex, as a vertex of its part. -/
noncomputable def localVertex (v : Fin δ.diagram.presentation.graph.vertexCount) :
    Fin (δ.partVertices S₀ (δ.partOf S₀ v)).length :=
  δ.localIn S₀ (δ.partOf S₀ v) v (FiniteMultigraph.mem_componentVertices.mpr rfl)

variable {S₀ δ}

theorem partOf_partVertex (k : Fin (δ.partCount S₀)) (a : Fin (δ.partVertices S₀ k).length) :
    δ.partOf S₀ (δ.partVertex S₀ k a) = k :=
  FiniteMultigraph.mem_componentVertices.mp ((δ.partVertexNumbering S₀ k).forward a).property

theorem partVertex_localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v ∈ δ.partVertices S₀ k) : δ.partVertex S₀ k (δ.localIn S₀ k v hv) = v := by
  unfold partVertex localIn
  rw [(δ.partVertexNumbering S₀ k).rightInv]

theorem localIn_partVertex (k : Fin (δ.partCount S₀)) (a : Fin (δ.partVertices S₀ k).length)
    (h : δ.partVertex S₀ k a ∈ δ.partVertices S₀ k) : δ.localIn S₀ k (δ.partVertex S₀ k a) h = a := by
  unfold localIn partVertex
  rw [show (⟨((δ.partVertexNumbering S₀ k).forward a).val, h⟩ : {v // v ∈ δ.partVertices S₀ k}) =
    (δ.partVertexNumbering S₀ k).forward a from Subtype.ext rfl]
  exact (δ.partVertexNumbering S₀ k).leftInv a

theorem localIn_congr {k : Fin (δ.partCount S₀)} {v w : Fin δ.diagram.presentation.graph.vertexCount}
    (h : v = w) (hv : v ∈ δ.partVertices S₀ k) (hw : w ∈ δ.partVertices S₀ k) :
    δ.localIn S₀ k v hv = δ.localIn S₀ k w hw := by
  subst h
  rfl

theorem partVertex_localVertex (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.partVertex S₀ (δ.partOf S₀ v) (δ.localVertex S₀ v) = v :=
  δ.partVertex_localIn _ _ _

theorem partVertex_injective (k : Fin (δ.partCount S₀)) : Function.Injective (δ.partVertex S₀ k) :=
  fun _ _ h => (δ.partVertexNumbering S₀ k).forward_injective (Subtype.ext h)

/-- A vertex of a part, with its part, is the vertex with its own part. -/
theorem sigma_localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v ∈ δ.partVertices S₀ k) :
    (⟨δ.partOf S₀ v, δ.localVertex S₀ v⟩ : Σ k : Fin (δ.partCount S₀), Fin (δ.partVertices S₀ k).length) =
      ⟨k, δ.localIn S₀ k v hv⟩ := by
  have hk : δ.partOf S₀ v = k := FiniteMultigraph.mem_componentVertices.mp hv
  subst hk
  rfl

theorem partEdge_partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.PartEdge S₀ (δ.partEdgeAt S₀ k f) :=
  (FiniteMultigraph.mem_componentEdges.mp ((δ.partEdgeNumbering S₀ k).forward f).property).1

theorem partOf_source_partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partOf S₀ (δ.diagram.presentation.graph.source (δ.partEdgeAt S₀ k f)) = k :=
  (FiniteMultigraph.mem_componentEdges.mp ((δ.partEdgeNumbering S₀ k).forward f).property).2

theorem partOf_target_partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partOf S₀ (δ.diagram.presentation.graph.target (δ.partEdgeAt S₀ k f)) = k :=
  (FiniteMultigraph.component_target (δ.partEdge_partEdgeAt k f)).trans
    (δ.partOf_source_partEdgeAt k f)

theorem partEdgeAt_injective (k : Fin (δ.partCount S₀)) : Function.Injective (δ.partEdgeAt S₀ k) :=
  fun _ _ h => (δ.partEdgeNumbering S₀ k).forward_injective (Subtype.ext h)

theorem partEdgeAt_backward (k : Fin (δ.partCount S₀)) (e : Fin δ.diagram.presentation.graph.edgeCount)
    (he : e ∈ δ.partEdges S₀ k) : δ.partEdgeAt S₀ k ((δ.partEdgeNumbering S₀ k).backward ⟨e, he⟩) = e := by
  unfold partEdgeAt
  rw [(δ.partEdgeNumbering S₀ k).rightInv]

theorem not_partEdge_linkAt (j : Fin (δ.links S₀).length) : ¬ δ.PartEdge S₀ (δ.linkAt S₀ j) :=
  FiniteMultigraph.mem_linkList.mp ((δ.linkNumbering S₀).forward j).property

theorem linkAt_injective : Function.Injective (δ.linkAt S₀) :=
  fun _ _ h => (δ.linkNumbering S₀).forward_injective (Subtype.ext h)

theorem linkAt_backward (e : Fin δ.diagram.presentation.graph.edgeCount) (he : e ∈ δ.links S₀) :
    δ.linkAt S₀ ((δ.linkNumbering S₀).backward ⟨e, he⟩) = e := by
  unfold linkAt
  rw [(δ.linkNumbering S₀).rightInv]

variable (S₀ δ)

/-- The graph of part `k`. -/
noncomputable def partGraph (k : Fin (δ.partCount S₀)) : FiniteMultigraph where
  vertexCount := (δ.partVertices S₀ k).length
  edgeCount := (δ.partEdges S₀ k).length
  source f := δ.localIn S₀ k (δ.diagram.presentation.graph.source (δ.partEdgeAt S₀ k f))
    (FiniteMultigraph.mem_componentVertices.mpr (δ.partOf_source_partEdgeAt k f))
  target f := δ.localIn S₀ k (δ.diagram.presentation.graph.target (δ.partEdgeAt S₀ k f))
    (FiniteMultigraph.mem_componentVertices.mpr (δ.partOf_target_partEdgeAt k f))

variable {S₀ δ}

theorem partVertex_source (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partVertex S₀ k ((δ.partGraph S₀ k).source f) =
      δ.diagram.presentation.graph.source (δ.partEdgeAt S₀ k f) :=
  δ.partVertex_localIn _ _ _

theorem partVertex_target (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partVertex S₀ k ((δ.partGraph S₀ k).target f) =
      δ.diagram.presentation.graph.target (δ.partEdgeAt S₀ k f) :=
  δ.partVertex_localIn _ _ _

/-- A walk along edges for `S₀` from a vertex of part `k` is a walk of part `k`. -/
private theorem partWalk {k : Fin (δ.partCount S₀)} {u w : Fin δ.diagram.presentation.graph.vertexCount}
    (p : δ.diagram.presentation.graph.PWalk (δ.PartEdge S₀) u w) :
    ∀ (hu : u ∈ δ.partVertices S₀ k) (hw : w ∈ δ.partVertices S₀ k),
      (δ.partGraph S₀ k).Walk (δ.localIn S₀ k u hu) (δ.localIn S₀ k w hw) := by
  induction p with
  | refl v => exact fun _ _ => .refl _
  | @step e he u v w adj tail ih =>
      intro hu hw
      have huv : δ.partOf S₀ v = δ.partOf S₀ u := by
        refine FiniteMultigraph.component_eq_iff.mpr ?_
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1 h2
          exact (FiniteMultigraph.PWalk.ofEdge he).symm
        · subst h1 h2
          exact FiniteMultigraph.PWalk.ofEdge he
      have hk : δ.partOf S₀ u = k := FiniteMultigraph.mem_componentVertices.mp hu
      have hv : v ∈ δ.partVertices S₀ k :=
        FiniteMultigraph.mem_componentVertices.mpr (huv.trans hk)
      have hsrc : δ.partOf S₀ (δ.diagram.presentation.graph.source e) = k := by
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1]; exact hk
        · rw [← h2]; exact huv.trans hk
      have hmem : e ∈ δ.partEdges S₀ k := FiniteMultigraph.mem_componentEdges.mpr ⟨he, hsrc⟩
      let f := (δ.partEdgeNumbering S₀ k).backward ⟨e, hmem⟩
      have hf : δ.partEdgeAt S₀ k f = e := δ.partEdgeAt_backward k e hmem
      refine .step f ?_ (ih hv hw)
      have es : (δ.partGraph S₀ k).source f =
          δ.localIn S₀ k (δ.diagram.presentation.graph.source e)
            (FiniteMultigraph.mem_componentVertices.mpr hsrc) :=
        δ.localIn_congr (congrArg _ hf) _ _
      have et : (δ.partGraph S₀ k).target f =
          δ.localIn S₀ k (δ.diagram.presentation.graph.target e)
            (FiniteMultigraph.mem_componentVertices.mpr
              ((FiniteMultigraph.component_target he).trans hsrc)) :=
        δ.localIn_congr (congrArg _ hf) _ _
      rw [es, et]
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨δ.localIn_congr h1 _ _, δ.localIn_congr h2 _ _⟩
      · exact Or.inr ⟨δ.localIn_congr h1 _ _, δ.localIn_congr h2 _ _⟩

/-- **Each part is connected.** -/
theorem partGraph_connected (k : Fin (δ.partCount S₀)) : (δ.partGraph S₀ k).Connected := by
  refine ⟨List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k), fun a b => ?_⟩
  have ha := ((δ.partVertexNumbering S₀ k).forward a).property
  have hb := ((δ.partVertexNumbering S₀ k).forward b).property
  have hab : δ.diagram.presentation.graph.PWalk (δ.PartEdge S₀) (δ.partVertex S₀ k a)
      (δ.partVertex S₀ k b) :=
    FiniteMultigraph.component_eq_iff.mp ((δ.partOf_partVertex k a).trans (δ.partOf_partVertex k b).symm)
  have hw := partWalk hab ha hb
  rwa [δ.localIn_partVertex k a ha, δ.localIn_partVertex k b hb] at hw


variable (S₀ δ)

/-- An edge for `S₀`, as a dependency edge for `S₀`. -/
def restrictEdge (e : Fin δ.diagram.presentation.graph.edgeCount) (h : δ.PartEdge S₀ e) :
    DependencyEdge δ.raw S₀ where
  source := (δ.diagram.presentation.map.edge e).source
  target := (δ.diagram.presentation.map.edge e).target
  left := (δ.diagram.presentation.map.edge e).left
  right := (δ.diagram.presentation.map.edge e).right
  dual := h

/-- The presentation of part `k`. -/
noncomputable def partPresentation (k : Fin (δ.partCount S₀)) : DiagramPresentation δ.raw S₀ where
  graph := δ.partGraph S₀ k
  map :=
    { vertex := fun a => δ.diagram.presentation.map.vertex (δ.partVertex S₀ k a)
      vertexDefined := fun a => δ.diagram.presentation.map.vertexDefined (δ.partVertex S₀ k a)
      edge := fun f => δ.restrictEdge S₀ (δ.partEdgeAt S₀ k f) (δ.partEdge_partEdgeAt k f)
      preservesSource := fun f =>
        (δ.diagram.presentation.map.preservesSource (δ.partEdgeAt S₀ k f)).trans
          (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_source k f).symm)
      preservesTarget := fun f =>
        (δ.diagram.presentation.map.preservesTarget (δ.partEdgeAt S₀ k f)).trans
          (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_target k f).symm) }

/-- A port of part `k`, as a port of the diagram. -/
noncomputable def liftPort (k : Fin (δ.partCount S₀)) (p : RayPort (δ.partGraph S₀ k)) :
    RayPort δ.diagram.presentation.graph :=
  ⟨δ.partVertex S₀ k p.vertex, p.position⟩

variable {S₀ δ}

theorem liftPort_injective (k : Fin (δ.partCount S₀)) : Function.Injective (δ.liftPort S₀ k) := by
  intro p q h
  simp only [liftPort, RayPort.mk.injEq] at h
  exact RayPort.ext (δ.partVertex_injective k h.1) h.2

theorem liftPort_leftPort (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.liftPort S₀ k ((δ.partPresentation S₀ k).leftPort f) =
      δ.diagram.presentation.leftPort (δ.partEdgeAt S₀ k f) :=
  RayPort.ext (δ.partVertex_source k f) rfl

theorem liftPort_rightPort (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.liftPort S₀ k ((δ.partPresentation S₀ k).rightPort f) =
      δ.diagram.presentation.rightPort (δ.partEdgeAt S₀ k f) :=
  RayPort.ext (δ.partVertex_target k f) rfl

/-- **The ray links of a part are simple.** -/
theorem partPresentation_simple (k : Fin (δ.partCount S₀)) :
    SimpleRayLinks (δ.partPresentation S₀ k) := by
  have hl := δ.liftPort_leftPort (S₀ := S₀) k
  have hr := δ.liftPort_rightPort (S₀ := S₀) k
  constructor
  · intro f h
    exact δ.diagram.rayLinksSimple.1 (δ.partEdgeAt S₀ k f)
      ((hl f).symm.trans ((congrArg (δ.liftPort S₀ k) h).trans (hr f)))
  · intro f f' hff h
    apply δ.diagram.rayLinksSimple.2 (δ.partEdgeAt S₀ k f) (δ.partEdgeAt S₀ k f')
      (fun he => hff (δ.partEdgeAt_injective k he))
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hl f).symm.trans ((congrArg (δ.liftPort S₀ k) h1).trans (hl f')),
        (hr f).symm.trans ((congrArg (δ.liftPort S₀ k) h2).trans (hr f'))⟩
    · exact Or.inr ⟨(hl f).symm.trans ((congrArg (δ.liftPort S₀ k) h1).trans (hr f')),
        (hr f).symm.trans ((congrArg (δ.liftPort S₀ k) h2).trans (hl f'))⟩

variable (S₀ δ)

/-- **Part `k`**, a diagram for `S₀`. -/
noncomputable def decompositionPart (k : Fin (δ.partCount S₀)) : PresentedDiagram δ.raw S₀ where
  presentation := δ.partPresentation S₀ k
  connected := δ.partGraph_connected k
  rayLinksSimple := δ.partPresentation_simple k

/-- Part `k`, over the diagram's constellation. -/
noncomputable def decompositionPartOver (k : Fin (δ.partCount S₀)) : DiagramOver Ψ S₀ :=
  ⟨δ.raw, δ.identifies, δ.decompositionPart S₀ k⟩

variable {S₀ δ}

/-- **A part is ray-injective** when the diagram is. -/
theorem decompositionPart_rayInjective (hi : DiagramRayInjective δ) (k : Fin (δ.partCount S₀)) :
    DiagramRayInjective (δ.decompositionPartOver S₀ k) := by
  intro p f f' hf hf'
  apply δ.partEdgeAt_injective k
  apply hi (δ.liftPort S₀ k p)
  · rcases hf with h | h
    · exact Or.inl ((δ.liftPort_leftPort k f).symm.trans (congrArg _ h))
    · exact Or.inr ((δ.liftPort_rightPort k f).symm.trans (congrArg _ h))
  · rcases hf' with h | h
    · exact Or.inl ((δ.liftPort_leftPort k f').symm.trans (congrArg _ h))
    · exact Or.inr ((δ.liftPort_rightPort k f').symm.trans (congrArg _ h))

/-- **The free ports of a part** are the ports of the diagram at its vertices that
are available and that no edge for `S₀` uses. -/
theorem decompositionPart_freePort_iff (k : Fin (δ.partCount S₀)) (p : RayPort (δ.partGraph S₀ k)) :
    FreePort (δ.decompositionPartOver S₀ k) p ↔
      PortAvailable δ (δ.liftPort S₀ k p) ∧
        ∀ e, PortUsedBy δ (δ.liftPort S₀ k p) e → ¬ δ.PartEdge S₀ e := by
  unfold FreePort
  have havail : PortAvailable (δ.decompositionPartOver S₀ k) p ↔ PortAvailable δ (δ.liftPort S₀ k p) :=
    Iff.rfl
  rw [havail]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hn e hu he
    have hsrc : δ.partOf S₀ (δ.diagram.presentation.graph.source e) = k := by
      rcases hu with h | h
      · exact (congrArg (δ.partOf S₀) (congrArg RayPort.vertex h)).trans
          (δ.partOf_partVertex k _)
      · exact (FiniteMultigraph.component_target he).symm.trans
          ((congrArg (δ.partOf S₀) (congrArg RayPort.vertex h)).trans (δ.partOf_partVertex k _))
    have hmem : e ∈ δ.partEdges S₀ k := FiniteMultigraph.mem_componentEdges.mpr ⟨he, hsrc⟩
    let f := (δ.partEdgeNumbering S₀ k).backward ⟨e, hmem⟩
    have hf : δ.partEdgeAt S₀ k f = e := δ.partEdgeAt_backward k e hmem
    refine hn ⟨f, ?_⟩
    rcases hu with h | h
    · exact Or.inl (δ.liftPort_injective k
        ((δ.liftPort_leftPort k f).trans ((congrArg δ.diagram.presentation.leftPort hf).trans h)))
    · exact Or.inr (δ.liftPort_injective k
        ((δ.liftPort_rightPort k f).trans ((congrArg δ.diagram.presentation.rightPort hf).trans h)))
  · rintro hn ⟨f, hf⟩
    refine hn (δ.partEdgeAt S₀ k f) ?_ (δ.partEdge_partEdgeAt k f)
    rcases hf with h | h
    · exact Or.inl ((δ.liftPort_leftPort k f).symm.trans (congrArg _ h))
    · exact Or.inr ((δ.liftPort_rightPort k f).symm.trans (congrArg _ h))


/-! ### The parts and links as gluing data -/

variable (S₀ δ)

/-- The **decomposition data**: the parts, and the links between them. -/
noncomputable def decompositionData (mono : ∀ p f, S₀ p f → S p f) : GluingData δ.raw S₀ S where
  mono := mono
  parts := δ.partCount S₀
  part := δ.decompositionPart S₀
  links := (δ.links S₀).length
  linkSource j := δ.partOf S₀ (δ.diagram.presentation.graph.source (δ.linkAt S₀ j))
  linkTarget j := δ.partOf S₀ (δ.diagram.presentation.graph.target (δ.linkAt S₀ j))
  sourceVertex j := δ.localVertex S₀ (δ.diagram.presentation.graph.source (δ.linkAt S₀ j))
  targetVertex j := δ.localVertex S₀ (δ.diagram.presentation.graph.target (δ.linkAt S₀ j))
  link j := δ.diagram.presentation.map.edge (δ.linkAt S₀ j)
  link_source _ := (δ.diagram.presentation.map.preservesSource _).trans
    (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_localVertex _).symm)
  link_target _ := (δ.diagram.presentation.map.preservesTarget _).trans
    (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_localVertex _).symm)

variable {S₀ δ}

/-- A port at an end of a link, as a port of the diagram. -/
noncomputable def liftEnd {mono : ∀ p f, S₀ p f → S p f}
    (x : (δ.decompositionData S₀ mono).Vertex × Nat) : RayPort δ.diagram.presentation.graph :=
  δ.liftPort S₀ x.1.1 ⟨x.1.2, x.2⟩

/-- An end of a link is that end of the link in the diagram. -/
theorem liftEnd_linkEnd (mono : ∀ p f, S₀ p f → S p f) (j : Fin (δ.links S₀).length) (b : Bool) :
    liftEnd ((δ.decompositionData S₀ mono).linkEnd j b) =
      cond b (δ.diagram.presentation.leftPort (δ.linkAt S₀ j))
        (δ.diagram.presentation.rightPort (δ.linkAt S₀ j)) := by
  cases b
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl

private theorem usedBy_cond (e : Fin δ.diagram.presentation.graph.edgeCount) (b : Bool) :
    PortUsedBy δ (cond b (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) e := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A walk of the diagram is a walk of the skeleton, part by part. -/
private theorem skeletonWalk (mono : ∀ p f, S₀ p f → S p f)
    {u w : Fin δ.diagram.presentation.graph.vertexCount} (p : δ.diagram.presentation.graph.Walk u w) :
    (δ.decompositionData S₀ mono).skeleton.Walk (δ.partOf S₀ u) (δ.partOf S₀ w) := by
  induction p with
  | refl v => exact .refl _
  | @step e u v w adj _ ih =>
      by_cases he : δ.PartEdge S₀ e
      · have huv : δ.partOf S₀ u = δ.partOf S₀ v := by
          refine FiniteMultigraph.component_eq_iff.mpr ?_
          rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2
            exact FiniteMultigraph.PWalk.ofEdge he
          · subst h1 h2
            exact (FiniteMultigraph.PWalk.ofEdge he).symm
        rw [huv]
        exact ih
      · have hmem : e ∈ δ.links S₀ := FiniteMultigraph.mem_linkList.mpr he
        let j := (δ.linkNumbering S₀).backward ⟨e, hmem⟩
        have hj : δ.linkAt S₀ j = e := δ.linkAt_backward e hmem
        refine .step j ?_ ih
        show (δ.partOf S₀ u = δ.partOf S₀ (δ.diagram.presentation.graph.source (δ.linkAt S₀ j)) ∧
            δ.partOf S₀ v = δ.partOf S₀ (δ.diagram.presentation.graph.target (δ.linkAt S₀ j))) ∨
          (δ.partOf S₀ u = δ.partOf S₀ (δ.diagram.presentation.graph.target (δ.linkAt S₀ j)) ∧
            δ.partOf S₀ v = δ.partOf S₀ (δ.diagram.presentation.graph.source (δ.linkAt S₀ j)))
        rw [hj]
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
        · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩

/-- **The skeleton of the decomposition is connected**, as the diagram is. -/
theorem decompositionData_skeleton_connected (mono : ∀ p f, S₀ p f → S p f) :
    (δ.decompositionData S₀ mono).skeleton.Connected := by
  have walks : ∀ k k' : Fin (δ.partCount S₀), (δ.decompositionData S₀ mono).skeleton.Walk k k' := by
    intro k k'
    have hk : 0 < (δ.partVertices S₀ k).length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
    have hk' : 0 < (δ.partVertices S₀ k').length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k')
    have hw := skeletonWalk mono
      (δ.diagram.connected.2 (δ.partVertex S₀ k ⟨0, hk⟩) (δ.partVertex S₀ k' ⟨0, hk'⟩))
    rwa [δ.partOf_partVertex, δ.partOf_partVertex] at hw
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (δ.partOf S₀ ⟨0, δ.diagram.connected.1⟩).isLt,
    fun k k' => walks k k'⟩

variable (S₀ δ)

/-- **The decomposition of a ray-injective diagram**: its parts for `S₀` and its
links, as a gluing. -/
noncomputable def decompose (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    Gluing δ.raw S₀ S where
  toGluingData := δ.decompositionData S₀ mono
  skeleton_connected := δ.decompositionData_skeleton_connected mono
  ends_free j b := by
    rintro ⟨f, hf⟩
    let k := ((δ.decompositionData S₀ mono).linkEnd j b).1.1
    have hused : PortUsedBy δ (liftEnd ((δ.decompositionData S₀ mono).linkEnd j b))
        (δ.partEdgeAt S₀ k f) := by
      rcases hf with h | h
      · exact Or.inl ((δ.liftPort_leftPort k f).symm.trans (congrArg (δ.liftPort S₀ k) h))
      · exact Or.inr ((δ.liftPort_rightPort k f).symm.trans (congrArg (δ.liftPort S₀ k) h))
    have hused' := (congrArg (fun q => PortUsedBy δ q (δ.partEdgeAt S₀ k f))
      (liftEnd_linkEnd mono j b)).mp hused
    have heq := hi _ _ _ hused' (usedBy_cond (δ.linkAt S₀ j) b)
    exact δ.not_partEdge_linkAt j (heq ▸ δ.partEdge_partEdgeAt k f)
  ends_distinct j b j' b' h := by
    have hl := (liftEnd_linkEnd mono j b).symm.trans ((congrArg liftEnd h).trans
      (liftEnd_linkEnd mono j' b'))
    have hjj : δ.linkAt S₀ j = δ.linkAt S₀ j' :=
      hi _ _ _ (usedBy_cond (δ.linkAt S₀ j) b) (hl ▸ usedBy_cond (δ.linkAt S₀ j') b')
    have hj : j = j' := δ.linkAt_injective hjj
    subst hj
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact (δ.diagram.rayLinksSimple.1 _ hl.symm).elim
    · exact (δ.diagram.rayLinksSimple.1 _ hl).elim
    · rfl


/-! ### Gluing the parts gives the diagram back -/

variable {S₀ δ}

/-- The vertices of the parts are the vertices of the diagram. -/
noncomputable def partVertexBijection (mono : ∀ p f, S₀ p f → S p f) :
    IndexBijection (δ.decompositionData S₀ mono).Vertex (Fin δ.diagram.presentation.graph.vertexCount) where
  forward x := δ.partVertex S₀ x.1 x.2
  backward v := ⟨δ.partOf S₀ v, δ.localVertex S₀ v⟩
  leftInv x := by
    obtain ⟨k, a⟩ := x
    exact (δ.sigma_localIn k _ ((δ.partVertexNumbering S₀ k).forward a).property).trans
      (congrArg (Sigma.mk k) (δ.localIn_partVertex k a _))
  rightInv v := δ.partVertex_localVertex v

/-- An edge of a part, with its part, is the edge with the part of its source. -/
private theorem sigma_partEdge (k : Fin (δ.partCount S₀)) (e : Fin δ.diagram.presentation.graph.edgeCount)
    (he : e ∈ δ.partEdges S₀ k) (he' : e ∈ δ.partEdges S₀ (δ.partOf S₀ (δ.diagram.presentation.graph.source e))) :
    (⟨δ.partOf S₀ (δ.diagram.presentation.graph.source e),
        (δ.partEdgeNumbering S₀ _).backward ⟨e, he'⟩⟩ :
        Σ k : Fin (δ.partCount S₀), Fin (δ.partEdges S₀ k).length) =
      ⟨k, (δ.partEdgeNumbering S₀ k).backward ⟨e, he⟩⟩ := by
  have hk : δ.partOf S₀ (δ.diagram.presentation.graph.source e) = k :=
    (FiniteMultigraph.mem_componentEdges.mp he).2
  subst hk
  rfl

open Classical in
/-- The edges of the parts and the links are the edges of the diagram. -/
noncomputable def partEdgeBijection (mono : ∀ p f, S₀ p f → S p f) :
    IndexBijection (δ.decompositionData S₀ mono).Edge (Fin δ.diagram.presentation.graph.edgeCount) where
  forward
    | .inl x => δ.partEdgeAt S₀ x.1 x.2
    | .inr j => δ.linkAt S₀ j
  backward e :=
    if he : δ.PartEdge S₀ e then
      .inl ⟨δ.partOf S₀ (δ.diagram.presentation.graph.source e),
        (δ.partEdgeNumbering S₀ _).backward ⟨e, FiniteMultigraph.mem_componentEdges.mpr ⟨he, rfl⟩⟩⟩
    else .inr ((δ.linkNumbering S₀).backward ⟨e, FiniteMultigraph.mem_linkList.mpr he⟩)
  leftInv x := by
    rcases x with ⟨k, f⟩ | j
    · show (if he : δ.PartEdge S₀ (δ.partEdgeAt S₀ k f) then _ else _) = _
      rw [dite_eq_left (δ.partEdge_partEdgeAt k f)]
      refine congrArg Sum.inl ((sigma_partEdge k _
        ((δ.partEdgeNumbering S₀ k).forward f).property _).trans ?_)
      exact congrArg (Sigma.mk k) ((δ.partEdgeNumbering S₀ k).leftInv f)
    · show (if he : δ.PartEdge S₀ (δ.linkAt S₀ j) then _ else _) = _
      rw [dite_eq_right (δ.not_partEdge_linkAt j)]
      exact congrArg Sum.inr ((δ.linkNumbering S₀).leftInv j)
  rightInv e := by
    by_cases he : δ.PartEdge S₀ e
    · show (match (if he : δ.PartEdge S₀ e then _ else _ : (δ.decompositionData S₀ mono).Edge) with
        | .inl x => δ.partEdgeAt S₀ x.1 x.2
        | .inr j => δ.linkAt S₀ j) = e
      rw [dite_eq_left he]
      exact δ.partEdgeAt_backward _ e _
    · show (match (if he : δ.PartEdge S₀ e then _ else _ : (δ.decompositionData S₀ mono).Edge) with
        | .inl x => δ.partEdgeAt S₀ x.1 x.2
        | .inr j => δ.linkAt S₀ j) = e
      rw [dite_eq_right he]
      exact δ.linkAt_backward e _

/-- Each end of an edge of the decomposition is that end of the edge in the diagram. -/
private theorem edgeEnd_eq (mono : ∀ p f, S₀ p f → S p f) (E : (δ.decompositionData S₀ mono).Edge)
    (b : Bool) :
    (⟨(partVertexBijection mono).forward ((δ.decompositionData S₀ mono).edgeEnd E b).1,
        ((δ.decompositionData S₀ mono).edgeEnd E b).2⟩ : RayPort δ.diagram.presentation.graph) =
      cond b (δ.diagram.presentation.leftPort ((partEdgeBijection mono).forward E))
        (δ.diagram.presentation.rightPort ((partEdgeBijection mono).forward E)) := by
  rcases E with ⟨k, f⟩ | j <;> cases b
  · exact RayPort.ext (δ.partVertex_target k f) rfl
  · exact RayPort.ext (δ.partVertex_source k f) rfl
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl

variable (S₀ δ)

/-- **Gluing the parts gives the diagram back**, up to isomorphism. -/
noncomputable def decompose_isomorphism (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    DiagramOverIsomorphism ((δ.decompose S₀ mono hi).diagramOver δ.identifies) δ where
  vertex := (δ.decompositionData S₀ mono).vertexNumbering.trans (partVertexBijection mono)
  edge := (δ.decompositionData S₀ mono).edgeNumbering.trans (partEdgeBijection mono)
  starLabel v := by
    show (δ.decompositionData S₀ mono).vertexLabel ((δ.decompositionData S₀ mono).vertexNumbering.forward v) =
      δ.diagram.presentation.map.vertex
        ((partVertexBijection mono).forward ((δ.decompositionData S₀ mono).vertexNumbering.forward v))
    generalize (δ.decompositionData S₀ mono).vertexNumbering.forward v = x
    obtain ⟨k, a⟩ := x
    rfl
  rayLink e := by
    refine Or.inl ⟨?_, ?_⟩
    · exact (congrArg (fun x : (δ.decompositionData S₀ mono).Vertex × Nat =>
          (⟨(partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.diagram.presentation.graph))
          ((δ.decompositionData S₀ mono).portOf_leftPort e)).trans (edgeEnd_eq mono _ true)
    · exact (congrArg (fun x : (δ.decompositionData S₀ mono).Vertex × Nat =>
          (⟨(partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.diagram.presentation.graph))
          ((δ.decompositionData S₀ mono).portOf_rightPort e)).trans (edgeEnd_eq mono _ false)

/-- **So the decomposition presents the same diagram class.** -/
theorem sourceDiagramOf_decompose (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    sourceDiagramOf ((δ.decompose S₀ mono hi).diagramOver δ.identifies) = sourceDiagramOf δ :=
  sourceDiagram_eq_of_iso (δ.decompose_isomorphism S₀ mono hi)


end DiagramOver

/-! ## Decomposing a gluing gives back its parts -/

namespace Gluing

variable {σ : Signature} {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} (G : Gluing Φ S₀ S)
variable {Ψ : Constellation σ} (hΨ : quotientOfRaw Φ = Ψ)

/-- The part of a vertex of the glued diagram. -/
def vertexPart (v : Fin G.graph.vertexCount) : Fin G.parts := (G.vertexNumbering.forward v).1

theorem vertexPart_embed (i : Fin G.parts) (a : Fin (G.vertexCount i)) :
    G.vertexPart (G.embed i a) = i := by
  unfold vertexPart GluingData.embed
  rw [G.vertexNumbering.rightInv]

variable {G}

/-- An edge of a part is an edge for `S₀` of the glued diagram. -/
theorem partEdge_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    (G.diagramOver hΨ).PartEdge S₀ (G.embedEdge i f) := by
  show Dual S₀ (G.homomorphism.edge (G.embedEdge i f)).left.value
    (G.homomorphism.edge (G.embedEdge i f)).right.value
  rw [G.edge_embedEdge]
  exact ((G.part i).presentation.map.edge f).dual

/-- A link that is not for `S₀` is not an edge for `S₀` of the glued diagram. -/
theorem not_partEdge_linkEdge (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (j : Fin G.links) : ¬ (G.diagramOver hΨ).PartEdge S₀ (G.linkEdge j) := by
  show ¬ Dual S₀ (G.homomorphism.edge (G.linkEdge j)).left.value
    (G.homomorphism.edge (G.linkEdge j)).right.value
  rw [G.edge_linkEdge]
  exact hlinks j

/-- With links not for `S₀`, a walk along edges for `S₀` stays in one part. -/
theorem vertexPart_eq_of_walk (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    {u w : Fin G.graph.vertexCount}
    (p : (G.diagramOver hΨ).diagram.presentation.graph.PWalk ((G.diagramOver hΨ).PartEdge S₀) u w) :
    G.vertexPart u = G.vertexPart w := by
  induction p with
  | refl v => rfl
  | @step e he u v w adj _ ih =>
      refine Eq.trans ?_ ih
      rcases G.edge_cases e with ⟨i, f, rfl⟩ | ⟨j, rfl⟩
      · have hs : G.vertexPart (G.graph.source (G.embedEdge i f)) = i := by
          rw [G.source_embedEdge]; exact G.vertexPart_embed i _
        have ht : G.vertexPart (G.graph.target (G.embedEdge i f)) = i := by
          rw [G.target_embedEdge]; exact G.vertexPart_embed i _
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show u = G.graph.source (G.embedEdge i f) from h1,
            show v = G.graph.target (G.embedEdge i f) from h2, hs, ht]
        · rw [show u = G.graph.target (G.embedEdge i f) from h1,
            show v = G.graph.source (G.embedEdge i f) from h2, hs, ht]
      · exact (not_partEdge_linkEdge hΨ hlinks j he).elim

/-- Vertices of one part are joined by edges for `S₀`. -/
theorem walk_of_part (i : Fin G.parts) (a a' : Fin (G.vertexCount i)) :
    (G.diagramOver hΨ).diagram.presentation.graph.PWalk ((G.diagramOver hΨ).PartEdge S₀)
      (G.embed i a) (G.embed i a') := by
  have p := (G.part i).connected.2 a a'
  induction p with
  | refl a => exact .refl _
  | step f adj _ ih =>
      refine .step (G.embedEdge i f) (partEdge_embedEdge hΨ i f) ?_ ih
      show (G.embed i _ = G.graph.source (G.embedEdge i f) ∧ G.embed i _ = G.graph.target (G.embedEdge i f)) ∨
        (G.embed i _ = G.graph.target (G.embedEdge i f) ∧ G.embed i _ = G.graph.source (G.embedEdge i f))
      rw [G.source_embedEdge, G.target_embedEdge]
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
      · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩

/-- **With links not for `S₀`, two vertices of the glued diagram are in one part of
its decomposition exactly when they are in one part of the gluing.** -/
theorem partOf_eq_iff (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (u w : Fin G.graph.vertexCount) :
    (G.diagramOver hΨ).partOf S₀ u = (G.diagramOver hΨ).partOf S₀ w ↔ G.vertexPart u = G.vertexPart w := by
  constructor
  · intro h
    exact vertexPart_eq_of_walk hΨ hlinks (FiniteMultigraph.component_eq_iff.mp h)
  · intro h
    refine FiniteMultigraph.component_eq_iff.mpr ?_
    obtain ⟨i, a, rfl⟩ := G.vertex_cases u
    obtain ⟨i', a', rfl⟩ := G.vertex_cases w
    rw [G.vertexPart_embed, G.vertexPart_embed] at h
    subst h
    exact walk_of_part hΨ i a a'

variable (G)

/-- A vertex of part `i`, used to name the part. -/
def firstVertex (i : Fin G.parts) : Fin G.graph.vertexCount :=
  G.embed i ⟨0, (G.part i).connected.1⟩

/-- **The parts of the decomposition are the parts of the gluing**, when the links
are not for `S₀`. -/
noncomputable def partCorrespondence
    (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value) :
    IndexBijection (Fin G.parts) (Fin ((G.diagramOver hΨ).partCount S₀)) where
  forward i := (G.diagramOver hΨ).partOf S₀ (G.firstVertex i)
  backward k := G.vertexPart ((G.diagramOver hΨ).partVertex S₀ k
    ⟨0, List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)⟩)
  leftInv i := by
    have h := (partOf_eq_iff hΨ hlinks _ _).mp
      ((G.diagramOver hΨ).partOf_partVertex ((G.diagramOver hΨ).partOf S₀ (G.firstVertex i))
        ⟨0, List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil _)⟩)
    exact h.trans (G.vertexPart_embed i _)
  rightInv k := by
    have hv := (G.diagramOver hΨ).partOf_partVertex k
      ⟨0, List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)⟩
    refine Eq.trans ?_ hv
    refine (partOf_eq_iff hΨ hlinks _ _).mpr ?_
    exact G.vertexPart_embed _ _

variable {G}

theorem partOf_embed (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (i : Fin G.parts) (a : Fin (G.vertexCount i)) :
    (G.diagramOver hΨ).partOf S₀ (G.embed i a) = (G.partCorrespondence hΨ hlinks).forward i :=
  (partOf_eq_iff hΨ hlinks _ _).mpr ((G.vertexPart_embed i a).trans (G.vertexPart_embed i _).symm)

private theorem exists_embed (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (i : Fin G.parts)
    (a : Fin ((G.diagramOver hΨ).partVertices S₀ ((G.partCorrespondence hΨ hlinks).forward i)).length) :
    ∃ a' : Fin (G.vertexCount i),
      G.embed i a' = (G.diagramOver hΨ).partVertex S₀ ((G.partCorrespondence hΨ hlinks).forward i) a := by
  obtain ⟨i', a', hv⟩ := G.vertex_cases
    ((G.diagramOver hΨ).partVertex S₀ ((G.partCorrespondence hΨ hlinks).forward i) a)
  have hi : i' = i := by
    have h1 := (G.diagramOver hΨ).partOf_partVertex ((G.partCorrespondence hΨ hlinks).forward i) a
    rw [hv, partOf_embed hΨ hlinks] at h1
    exact (G.partCorrespondence hΨ hlinks).forward_injective h1
  subst hi
  exact ⟨a', hv.symm⟩

private theorem exists_embedEdge (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (i : Fin G.parts)
    (f : Fin ((G.diagramOver hΨ).partEdges S₀ ((G.partCorrespondence hΨ hlinks).forward i)).length) :
    ∃ f' : Fin (G.edgeCount i),
      G.embedEdge i f' = (G.diagramOver hΨ).partEdgeAt S₀ ((G.partCorrespondence hΨ hlinks).forward i) f := by
  have he := (G.diagramOver hΨ).partEdge_partEdgeAt ((G.partCorrespondence hΨ hlinks).forward i) f
  have hs := (G.diagramOver hΨ).partOf_source_partEdgeAt ((G.partCorrespondence hΨ hlinks).forward i) f
  rcases G.edge_cases ((G.diagramOver hΨ).partEdgeAt S₀ ((G.partCorrespondence hΨ hlinks).forward i) f)
    with ⟨i', f', hf⟩ | ⟨j, hj⟩
  · have hi : i' = i := by
      rw [hf] at hs
      have hs' : (G.diagramOver hΨ).partOf S₀ (G.embed i' ((G.part i').presentation.graph.source f')) =
          (G.partCorrespondence hΨ hlinks).forward i := by
        rw [← G.source_embedEdge]; exact hs
      rw [partOf_embed hΨ hlinks] at hs'
      exact (G.partCorrespondence hΨ hlinks).forward_injective hs'
    subst hi
    exact ⟨f', hf.symm⟩
  · rw [hj] at he
    exact (not_partEdge_linkEdge hΨ hlinks j he).elim

variable (G)

/-- **Each part of the decomposition is the corresponding part of the gluing**, up
to isomorphism, when the links are not for `S₀`. -/
noncomputable def partIsomorphism
    (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value) (i : Fin G.parts) :
    DiagramOverIsomorphism
      ((G.diagramOver hΨ).decompositionPartOver S₀ ((G.partCorrespondence hΨ hlinks).forward i))
      (G.partOver hΨ i) where
  vertex :=
    { forward := fun a => Classical.choose (exists_embed hΨ hlinks i a)
      backward := fun a' => (G.diagramOver hΨ).localIn S₀ _ (G.embed i a')
        (FiniteMultigraph.mem_componentVertices.mpr (partOf_embed hΨ hlinks i a'))
      leftInv := fun a => by
        refine ((G.diagramOver hΨ).localIn_congr
          (Classical.choose_spec (exists_embed hΨ hlinks i a)) _
          ((G.diagramOver hΨ).partVertexNumbering S₀ _ |>.forward a).property).trans ?_
        exact (G.diagramOver hΨ).localIn_partVertex _ a _
      rightInv := fun a' => by
        apply G.embed_injective i
        refine (Classical.choose_spec (exists_embed hΨ hlinks i _)).trans ?_
        exact (G.diagramOver hΨ).partVertex_localIn _ _ _ }
  edge :=
    { forward := fun f => Classical.choose (exists_embedEdge hΨ hlinks i f)
      backward := fun f' => ((G.diagramOver hΨ).partEdgeNumbering S₀ _).backward ⟨G.embedEdge i f',
        FiniteMultigraph.mem_componentEdges.mpr ⟨partEdge_embedEdge hΨ i f',
          (congrArg ((G.diagramOver hΨ).partOf S₀) (G.source_embedEdge i f')).trans
            (partOf_embed hΨ hlinks i _)⟩⟩
      leftInv := fun f => by
        apply (G.diagramOver hΨ).partEdgeAt_injective
        refine ((G.diagramOver hΨ).partEdgeAt_backward _ _ _).trans ?_
        exact Classical.choose_spec (exists_embedEdge hΨ hlinks i f)
      rightInv := fun f' => by
        apply G.embedEdge_injective i
        refine (Classical.choose_spec (exists_embedEdge hΨ hlinks i _)).trans ?_
        exact (G.diagramOver hΨ).partEdgeAt_backward _ _ _ }
  starLabel a := by
    show (G.diagramOver hΨ).diagram.presentation.map.vertex
        ((G.diagramOver hΨ).partVertex S₀ _ a) =
      (G.part i).presentation.map.vertex (Classical.choose (exists_embed hΨ hlinks i a))
    rw [← G.label_embed, Classical.choose_spec (exists_embed hΨ hlinks i a)]
    rfl
  rayLink f := by
    have hf := Classical.choose_spec (exists_embedEdge hΨ hlinks i f)
    refine Or.inl ⟨RayPort.ext ?_ ?_, RayPort.ext ?_ ?_⟩
    · apply G.embed_injective i
      refine (Classical.choose_spec (exists_embed hΨ hlinks i _)).trans ?_
      refine ((G.diagramOver hΨ).partVertex_source _ f).trans ?_
      exact (congrArg G.graph.source hf.symm).trans (G.source_embedEdge i _)
    · exact (congrArg (fun e => ((G.diagramOver hΨ).diagram.presentation.map.edge e).left.index.val)
        hf.symm).trans (congrArg (fun d : DependencyEdge Φ S => d.left.index.val) (G.edge_embedEdge i _))
    · apply G.embed_injective i
      refine (Classical.choose_spec (exists_embed hΨ hlinks i _)).trans ?_
      refine ((G.diagramOver hΨ).partVertex_target _ f).trans ?_
      exact (congrArg G.graph.target hf.symm).trans (G.target_embedEdge i _)
    · exact (congrArg (fun e => ((G.diagramOver hΨ).diagram.presentation.map.edge e).right.index.val)
        hf.symm).trans (congrArg (fun d : DependencyEdge Φ S => d.right.index.val) (G.edge_embedEdge i _))

variable {G}

theorem linkEdge_injective : Function.Injective G.linkEdge :=
  fun _ _ h => Sum.inr.inj (G.edgeNumbering.backward_injective h)

private theorem exists_linkEdge (l : Fin ((G.diagramOver hΨ).links S₀).length) :
    ∃ j : Fin G.links, G.linkEdge j = (G.diagramOver hΨ).linkAt S₀ l := by
  rcases G.edge_cases ((G.diagramOver hΨ).linkAt S₀ l) with ⟨i, f, hf⟩ | ⟨j, hj⟩
  · have h := (G.diagramOver hΨ).not_partEdge_linkAt l
    rw [hf] at h
    exact (h (partEdge_embedEdge hΨ i f)).elim
  · exact ⟨j, hj.symm⟩

variable (G)

/-- **The links of the decomposition are the links of the gluing**, when the
links are not for `S₀`. -/
noncomputable def linkCorrespondence
    (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value) :
    IndexBijection (Fin G.links) (Fin ((G.diagramOver hΨ).links S₀).length) where
  forward j := ((G.diagramOver hΨ).linkNumbering S₀).backward
    ⟨G.linkEdge j, FiniteMultigraph.mem_linkList.mpr (not_partEdge_linkEdge hΨ hlinks j)⟩
  backward l := Classical.choose (exists_linkEdge hΨ l)
  leftInv j := by
    apply linkEdge_injective
    refine (Classical.choose_spec (exists_linkEdge hΨ _)).trans ?_
    exact (G.diagramOver hΨ).linkAt_backward _ _
  rightInv l := by
    apply (G.diagramOver hΨ).linkAt_injective
    refine ((G.diagramOver hΨ).linkAt_backward _ _).trans ?_
    exact Classical.choose_spec (exists_linkEdge hΨ l)

variable {G}

theorem linkAt_linkCorrespondence (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (j : Fin G.links) :
    (G.diagramOver hΨ).linkAt S₀ ((G.linkCorrespondence hΨ hlinks).forward j) = G.linkEdge j :=
  (G.diagramOver hΨ).linkAt_backward _ _

end Gluing

namespace DiagramOver

variable {σ : Signature} {Ψ : Constellation σ} {S₀ S : Bool → Nat → Prop} {δ : DiagramOver Ψ S}

/-- **No edge for `S₀` joins two parts.** -/
theorem partOf_target_of_partEdge {e : Fin δ.diagram.presentation.graph.edgeCount}
    (he : δ.PartEdge S₀ e) :
    δ.partOf S₀ (δ.diagram.presentation.graph.target e) =
      δ.partOf S₀ (δ.diagram.presentation.graph.source e) :=
  FiniteMultigraph.component_target he

/-- **The links are exactly the edges that are not for `S₀`.** -/
theorem mem_links {e : Fin δ.diagram.presentation.graph.edgeCount} :
    e ∈ δ.links S₀ ↔ ¬ δ.PartEdge S₀ e :=
  FiniteMultigraph.mem_linkList

end DiagramOver

end TranscendentalSyntax.SourceStellar
