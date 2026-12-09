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
- **Components of a gluing, along any edges**, moved here from
  `EnrichedExecutionExpansion` by #58 record 7552934197. For a property of
  the edges that no link has, a walk along edges that have it stays in one
  part (`Gluing.vertexPart_eq_of_pWalk`); when every edge of a part has it,
  the vertices of a part are joined by such edges (`Gluing.pWalk_of_part`);
  so two vertices are in one component along those edges exactly when they
  are in one part (`Gluing.component_eq_iff_vertexPart`). These are the forms
  of `Gluing.vertexPart_eq_of_walk`, `Gluing.walk_of_part` and
  `Gluing.partOf_eq_iff` for any such property. The third depends on
  `Classical.choice`, through the components; the first two do not.
- **Parts along any edge predicate.** A predicate on the edges of a diagram,
  each edge satisfying it being dual for `S₀` (`DiagramOver.PartPredicate`), cuts
  it the same way: into parts, the components along those edges, and links, the
  other edges; each vertex lies in one part, at a local vertex
  (`PartPredicate.partOf`, `PartPredicate.localVertex`,
  `PartPredicate.partVertex`). Each part is a diagram for `S₀`
  (`PartPredicate.decompositionPartOver`), ray-injective when the diagram is
  (`PartPredicate.decompositionPart_rayInjective`); its free ports are the
  diagram's available ports at its vertices that no edge in a part uses
  (`PartPredicate.decompositionPart_freePort_iff`). Parts and links form gluing
  data (`PartPredicate.decompose`) whose gluing is isomorphic to the diagram
  (`PartPredicate.decompose_isomorphism`,
  `PartPredicate.sourceDiagramOf_decompose`), and an isomorphism that matches
  the predicates maps parts to parts (`PartPredicate.partOf_iso_iff`,
  `PartPredicate.partIso`, `PartPredicate.partOf_iso`). The decomposition above
  is the case of the edges dual for `S₀`; the part predicates restate its
  construction instead of reusing it. Like it, they depend on `Classical.choice`
  through the components, except `DiagramOver.PartPredicate` and
  `PartPredicate.restrictEdge`, and `PartPredicate.partEdgeBijection` decides the
  predicate classically. They were moved here from `StagedExecutionContraction`
  by #58 record 7540818610 (original: the staged-execution stack, PRs 590 to
  595); that their parts are correct when the diagram is, is in `DiagramParts`.
  The edges dual for a selection form a part predicate
  (`DiagramOver.dualPredicate`, which does not depend on `Classical.choice`),
  moved here from `EnrichedExecutionComponents` by #58 record 7552934197.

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
def PartEdge (e : Fin δ.graph.edgeCount) : Prop :=
  Dual S₀ (δ.diagram.presentation.map.edge e).left.value
    (δ.diagram.presentation.map.edge e).right.value

/-- The number of parts: components along the edges for `S₀`. -/
noncomputable abbrev partCount : Nat :=
  δ.graph.componentCount (δ.PartEdge S₀)

/-- The part of a vertex. -/
noncomputable abbrev partOf (v : Fin δ.graph.vertexCount) :
    Fin (δ.partCount S₀) :=
  δ.graph.component (δ.PartEdge S₀) v

/-- The vertices of a part. -/
noncomputable abbrev partVertices (k : Fin (δ.partCount S₀)) :
    List (Fin δ.graph.vertexCount) :=
  δ.graph.componentVertices (δ.PartEdge S₀) k

/-- The edges of a part. -/
noncomputable abbrev partEdges (k : Fin (δ.partCount S₀)) :
    List (Fin δ.graph.edgeCount) :=
  δ.graph.componentEdges (δ.PartEdge S₀) k

/-- The links: the edges that are not for `S₀`. -/
noncomputable abbrev links : List (Fin δ.graph.edgeCount) :=
  δ.graph.linkList (δ.PartEdge S₀)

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
    Fin δ.graph.vertexCount :=
  ((δ.partVertexNumbering S₀ k).forward a).val

/-- Edge `f` of part `k`, in the diagram. -/
noncomputable def partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    Fin δ.graph.edgeCount :=
  ((δ.partEdgeNumbering S₀ k).forward f).val

/-- Link `j`, in the diagram. -/
noncomputable def linkAt (j : Fin (δ.links S₀).length) :
    Fin δ.graph.edgeCount :=
  ((δ.linkNumbering S₀).forward j).val

/-- A vertex of part `k`, as a vertex of the part. -/
noncomputable def localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.graph.vertexCount)
    (hv : v ∈ δ.partVertices S₀ k) : Fin (δ.partVertices S₀ k).length :=
  (δ.partVertexNumbering S₀ k).backward ⟨v, hv⟩

/-- A vertex, as a vertex of its part. -/
noncomputable def localVertex (v : Fin δ.graph.vertexCount) :
    Fin (δ.partVertices S₀ (δ.partOf S₀ v)).length :=
  δ.localIn S₀ (δ.partOf S₀ v) v (FiniteMultigraph.mem_componentVertices.mpr rfl)

variable {S₀ δ}

theorem partOf_partVertex (k : Fin (δ.partCount S₀)) (a : Fin (δ.partVertices S₀ k).length) :
    δ.partOf S₀ (δ.partVertex S₀ k a) = k :=
  FiniteMultigraph.mem_componentVertices.mp ((δ.partVertexNumbering S₀ k).forward a).property

theorem partVertex_localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.graph.vertexCount)
    (hv : v ∈ δ.partVertices S₀ k) : δ.partVertex S₀ k (δ.localIn S₀ k v hv) = v := by
  unfold partVertex localIn
  rw [(δ.partVertexNumbering S₀ k).rightInv]

theorem localIn_partVertex (k : Fin (δ.partCount S₀)) (a : Fin (δ.partVertices S₀ k).length)
    (h : δ.partVertex S₀ k a ∈ δ.partVertices S₀ k) : δ.localIn S₀ k (δ.partVertex S₀ k a) h = a := by
  unfold localIn partVertex
  rw [show (⟨((δ.partVertexNumbering S₀ k).forward a).val, h⟩ : {v // v ∈ δ.partVertices S₀ k}) =
    (δ.partVertexNumbering S₀ k).forward a from Subtype.ext rfl]
  exact (δ.partVertexNumbering S₀ k).leftInv a

theorem localIn_congr {k : Fin (δ.partCount S₀)} {v w : Fin δ.graph.vertexCount}
    (h : v = w) (hv : v ∈ δ.partVertices S₀ k) (hw : w ∈ δ.partVertices S₀ k) :
    δ.localIn S₀ k v hv = δ.localIn S₀ k w hw := by
  subst h
  rfl

theorem partVertex_localVertex (v : Fin δ.graph.vertexCount) :
    δ.partVertex S₀ (δ.partOf S₀ v) (δ.localVertex S₀ v) = v :=
  δ.partVertex_localIn _ _ _

theorem partVertex_injective (k : Fin (δ.partCount S₀)) : Function.Injective (δ.partVertex S₀ k) :=
  fun _ _ h => (δ.partVertexNumbering S₀ k).forward_injective (Subtype.ext h)

/-- A vertex of a part, with its part, is the vertex with its own part. -/
theorem sigma_localIn (k : Fin (δ.partCount S₀)) (v : Fin δ.graph.vertexCount)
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
    δ.partOf S₀ (δ.graph.source (δ.partEdgeAt S₀ k f)) = k :=
  (FiniteMultigraph.mem_componentEdges.mp ((δ.partEdgeNumbering S₀ k).forward f).property).2

theorem partOf_target_partEdgeAt (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partOf S₀ (δ.graph.target (δ.partEdgeAt S₀ k f)) = k :=
  (FiniteMultigraph.component_target (δ.partEdge_partEdgeAt k f)).trans
    (δ.partOf_source_partEdgeAt k f)

theorem partEdgeAt_injective (k : Fin (δ.partCount S₀)) : Function.Injective (δ.partEdgeAt S₀ k) :=
  fun _ _ h => (δ.partEdgeNumbering S₀ k).forward_injective (Subtype.ext h)

theorem partEdgeAt_backward (k : Fin (δ.partCount S₀)) (e : Fin δ.graph.edgeCount)
    (he : e ∈ δ.partEdges S₀ k) : δ.partEdgeAt S₀ k ((δ.partEdgeNumbering S₀ k).backward ⟨e, he⟩) = e := by
  unfold partEdgeAt
  rw [(δ.partEdgeNumbering S₀ k).rightInv]

theorem not_partEdge_linkAt (j : Fin (δ.links S₀).length) : ¬ δ.PartEdge S₀ (δ.linkAt S₀ j) :=
  FiniteMultigraph.mem_linkList.mp ((δ.linkNumbering S₀).forward j).property

theorem linkAt_injective : Function.Injective (δ.linkAt S₀) :=
  fun _ _ h => (δ.linkNumbering S₀).forward_injective (Subtype.ext h)

theorem linkAt_backward (e : Fin δ.graph.edgeCount) (he : e ∈ δ.links S₀) :
    δ.linkAt S₀ ((δ.linkNumbering S₀).backward ⟨e, he⟩) = e := by
  unfold linkAt
  rw [(δ.linkNumbering S₀).rightInv]

variable (S₀ δ)

/-- The graph of part `k`. -/
noncomputable def partGraph (k : Fin (δ.partCount S₀)) : FiniteMultigraph where
  vertexCount := (δ.partVertices S₀ k).length
  edgeCount := (δ.partEdges S₀ k).length
  source f := δ.localIn S₀ k (δ.graph.source (δ.partEdgeAt S₀ k f))
    (FiniteMultigraph.mem_componentVertices.mpr (δ.partOf_source_partEdgeAt k f))
  target f := δ.localIn S₀ k (δ.graph.target (δ.partEdgeAt S₀ k f))
    (FiniteMultigraph.mem_componentVertices.mpr (δ.partOf_target_partEdgeAt k f))

variable {S₀ δ}

theorem partVertex_source (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partVertex S₀ k ((δ.partGraph S₀ k).source f) =
      δ.graph.source (δ.partEdgeAt S₀ k f) :=
  δ.partVertex_localIn _ _ _

theorem partVertex_target (k : Fin (δ.partCount S₀)) (f : Fin (δ.partEdges S₀ k).length) :
    δ.partVertex S₀ k ((δ.partGraph S₀ k).target f) =
      δ.graph.target (δ.partEdgeAt S₀ k f) :=
  δ.partVertex_localIn _ _ _

/-- A walk along edges for `S₀` from a vertex of part `k` is a walk of part `k`. -/
private theorem partWalk {k : Fin (δ.partCount S₀)} {u w : Fin δ.graph.vertexCount}
    (p : δ.graph.PWalk (δ.PartEdge S₀) u w) :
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
      have hsrc : δ.partOf S₀ (δ.graph.source e) = k := by
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1]; exact hk
        · rw [← h2]; exact huv.trans hk
      have hmem : e ∈ δ.partEdges S₀ k := FiniteMultigraph.mem_componentEdges.mpr ⟨he, hsrc⟩
      let f := (δ.partEdgeNumbering S₀ k).backward ⟨e, hmem⟩
      have hf : δ.partEdgeAt S₀ k f = e := δ.partEdgeAt_backward k e hmem
      refine .step f ?_ (ih hv hw)
      have es : (δ.partGraph S₀ k).source f =
          δ.localIn S₀ k (δ.graph.source e)
            (FiniteMultigraph.mem_componentVertices.mpr hsrc) :=
        δ.localIn_congr (congrArg _ hf) _ _
      have et : (δ.partGraph S₀ k).target f =
          δ.localIn S₀ k (δ.graph.target e)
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
  have hab : δ.graph.PWalk (δ.PartEdge S₀) (δ.partVertex S₀ k a)
      (δ.partVertex S₀ k b) :=
    FiniteMultigraph.component_eq_iff.mp ((δ.partOf_partVertex k a).trans (δ.partOf_partVertex k b).symm)
  have hw := partWalk hab ha hb
  rwa [δ.localIn_partVertex k a ha, δ.localIn_partVertex k b hb] at hw


variable (S₀ δ)

/-- An edge for `S₀`, as a dependency edge for `S₀`. -/
def restrictEdge (e : Fin δ.graph.edgeCount) (h : δ.PartEdge S₀ e) :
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
    RayPort δ.graph :=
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
    have hsrc : δ.partOf S₀ (δ.graph.source e) = k := by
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
  linkSource j := δ.partOf S₀ (δ.graph.source (δ.linkAt S₀ j))
  linkTarget j := δ.partOf S₀ (δ.graph.target (δ.linkAt S₀ j))
  sourceVertex j := δ.localVertex S₀ (δ.graph.source (δ.linkAt S₀ j))
  targetVertex j := δ.localVertex S₀ (δ.graph.target (δ.linkAt S₀ j))
  link j := δ.diagram.presentation.map.edge (δ.linkAt S₀ j)
  link_source _ := (δ.diagram.presentation.map.preservesSource _).trans
    (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_localVertex _).symm)
  link_target _ := (δ.diagram.presentation.map.preservesTarget _).trans
    (congrArg δ.diagram.presentation.map.vertex (δ.partVertex_localVertex _).symm)

variable {S₀ δ}

/-- A port at an end of a link, as a port of the diagram. -/
noncomputable def liftEnd {mono : ∀ p f, S₀ p f → S p f}
    (x : (δ.decompositionData S₀ mono).Vertex × Nat) : RayPort δ.graph :=
  δ.liftPort S₀ x.1.1 ⟨x.1.2, x.2⟩

/-- An end of a link is that end of the link in the diagram. -/
theorem liftEnd_linkEnd (mono : ∀ p f, S₀ p f → S p f) (j : Fin (δ.links S₀).length) (b : Bool) :
    liftEnd ((δ.decompositionData S₀ mono).linkEnd j b) =
      cond b (δ.diagram.presentation.leftPort (δ.linkAt S₀ j))
        (δ.diagram.presentation.rightPort (δ.linkAt S₀ j)) := by
  cases b
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl
  · exact RayPort.ext (δ.partVertex_localVertex _) rfl

private theorem usedBy_cond (e : Fin δ.graph.edgeCount) (b : Bool) :
    PortUsedBy δ (cond b (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) e := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A walk of the diagram is a walk of the skeleton, part by part. -/
private theorem skeletonWalk (mono : ∀ p f, S₀ p f → S p f)
    {u w : Fin δ.graph.vertexCount} (p : δ.graph.Walk u w) :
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
        show (δ.partOf S₀ u = δ.partOf S₀ (δ.graph.source (δ.linkAt S₀ j)) ∧
            δ.partOf S₀ v = δ.partOf S₀ (δ.graph.target (δ.linkAt S₀ j))) ∨
          (δ.partOf S₀ u = δ.partOf S₀ (δ.graph.target (δ.linkAt S₀ j)) ∧
            δ.partOf S₀ v = δ.partOf S₀ (δ.graph.source (δ.linkAt S₀ j)))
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
    IndexBijection (δ.decompositionData S₀ mono).Vertex (Fin δ.graph.vertexCount) where
  forward x := δ.partVertex S₀ x.1 x.2
  backward v := ⟨δ.partOf S₀ v, δ.localVertex S₀ v⟩
  leftInv x := by
    obtain ⟨k, a⟩ := x
    exact (δ.sigma_localIn k _ ((δ.partVertexNumbering S₀ k).forward a).property).trans
      (congrArg (Sigma.mk k) (δ.localIn_partVertex k a _))
  rightInv v := δ.partVertex_localVertex v

/-- An edge of a part, with its part, is the edge with the part of its source. -/
private theorem sigma_partEdge (k : Fin (δ.partCount S₀)) (e : Fin δ.graph.edgeCount)
    (he : e ∈ δ.partEdges S₀ k) (he' : e ∈ δ.partEdges S₀ (δ.partOf S₀ (δ.graph.source e))) :
    (⟨δ.partOf S₀ (δ.graph.source e),
        (δ.partEdgeNumbering S₀ _).backward ⟨e, he'⟩⟩ :
        Σ k : Fin (δ.partCount S₀), Fin (δ.partEdges S₀ k).length) =
      ⟨k, (δ.partEdgeNumbering S₀ k).backward ⟨e, he⟩⟩ := by
  have hk : δ.partOf S₀ (δ.graph.source e) = k :=
    (FiniteMultigraph.mem_componentEdges.mp he).2
  subst hk
  rfl

open Classical in
/-- The edges of the parts and the links are the edges of the diagram. -/
noncomputable def partEdgeBijection (mono : ∀ p f, S₀ p f → S p f) :
    IndexBijection (δ.decompositionData S₀ mono).Edge (Fin δ.graph.edgeCount) where
  forward
    | .inl x => δ.partEdgeAt S₀ x.1 x.2
    | .inr j => δ.linkAt S₀ j
  backward e :=
    if he : δ.PartEdge S₀ e then
      .inl ⟨δ.partOf S₀ (δ.graph.source e),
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
        ((δ.decompositionData S₀ mono).edgeEnd E b).2⟩ : RayPort δ.graph) =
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
          (⟨(partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.graph))
          ((δ.decompositionData S₀ mono).portOf_leftPort e)).trans (edgeEnd_eq mono _ true)
    · exact (congrArg (fun x : (δ.decompositionData S₀ mono).Vertex × Nat =>
          (⟨(partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.graph))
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
    (p : (G.diagramOver hΨ).graph.PWalk ((G.diagramOver hΨ).PartEdge S₀) u w) :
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
    (G.diagramOver hΨ).graph.PWalk ((G.diagramOver hΨ).PartEdge S₀)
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
    IndexBijection (Fin G.links) (Fin ((G.diagramOver hΨ).links S₀).length) :=
  let number j := ((G.diagramOver hΨ).linkNumbering S₀).backward
    ⟨G.linkEdge j, FiniteMultigraph.mem_linkList.mpr (not_partEdge_linkEdge hΨ hlinks j)⟩
  have hnumber : ∀ j, (G.diagramOver hΨ).linkAt S₀ (number j) = G.linkEdge j := fun _ =>
    (G.diagramOver hΨ).linkAt_backward _ _
  IndexBijection.ofBijective number
    (fun j j' h => linkEdge_injective ((hnumber j).symm.trans ((congrArg _ h).trans (hnumber j'))))
    fun l => (exists_linkEdge hΨ l).imp fun j hj =>
      (G.diagramOver hΨ).linkAt_injective ((hnumber j).trans hj)

variable {G}

theorem linkAt_linkCorrespondence (hlinks : ∀ j, ¬ Dual S₀ (G.link j).left.value (G.link j).right.value)
    (j : Fin G.links) :
    (G.diagramOver hΨ).linkAt S₀ ((G.linkCorrespondence hΨ hlinks).forward j) = G.linkEdge j :=
  (G.diagramOver hΨ).linkAt_backward _ _

end Gluing

namespace DiagramOver

variable {σ : Signature} {Ψ : Constellation σ} {S₀ S : Bool → Nat → Prop} {δ : DiagramOver Ψ S}

/-- **No edge for `S₀` joins two parts.** -/
theorem partOf_target_of_partEdge {e : Fin δ.graph.edgeCount}
    (he : δ.PartEdge S₀ e) :
    δ.partOf S₀ (δ.graph.target e) =
      δ.partOf S₀ (δ.graph.source e) :=
  FiniteMultigraph.component_target he

/-- **The links are exactly the edges that are not for `S₀`.** -/
theorem mem_links {e : Fin δ.graph.edgeCount} :
    e ∈ δ.links S₀ ↔ ¬ δ.PartEdge S₀ e :=
  FiniteMultigraph.mem_linkList

end DiagramOver

/-! ## Components of a gluing, along any edges -/

namespace Gluing

variable {σ : Signature} {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} {G : Gluing Φ S₀ S}
  {P : Fin G.graph.edgeCount → Prop}

/-- **A walk along edges that no link satisfies stays in one part**: the form of
`Gluing.vertexPart_eq_of_walk` for any property of the edges, not only duality for the parts'
selection. -/
theorem vertexPart_eq_of_pWalk (hlink : ∀ j, ¬ P (G.linkEdge j)) {u w : Fin G.graph.vertexCount}
    (p : G.graph.PWalk P u w) : G.vertexPart u = G.vertexPart w := by
  induction p with
  | refl v => rfl
  | @step e he u v w adj _ ih =>
      refine Eq.trans ?_ ih
      rcases G.edge_cases e with ⟨i, f, rfl⟩ | ⟨j, rfl⟩
      · have hs : G.vertexPart (G.graph.source (G.embedEdge i f)) = i := by
          rw [G.source_embedEdge]
          exact G.vertexPart_embed i _
        have ht : G.vertexPart (G.graph.target (G.embedEdge i f)) = i := by
          rw [G.target_embedEdge]
          exact G.vertexPart_embed i _
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hs, ht]
        · rw [h1, h2, hs, ht]
      · exact (hlink j he).elim

/-- **The vertices of a part are joined by edges that every edge of a part satisfies**: the form
of `Gluing.walk_of_part` for any such property. -/
theorem pWalk_of_part (hpart : ∀ i f, P (G.embedEdge i f)) (i : Fin G.parts)
    (a a' : Fin (G.vertexCount i)) : G.graph.PWalk P (G.embed i a) (G.embed i a') := by
  have p := (G.part i).connected.2 a a'
  induction p with
  | refl a => exact .refl _
  | step f adj _ ih =>
      refine .step (G.embedEdge i f) (hpart i f) ?_ ih
      rw [G.source_embedEdge, G.target_embedEdge]
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
      · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩

/-- **Two vertices are in one component along edges that the links lack and the edges of the
parts have exactly when they are in one part**: the form of `Gluing.partOf_eq_iff` for any such
property. -/
theorem component_eq_iff_vertexPart (hlink : ∀ j, ¬ P (G.linkEdge j))
    (hpart : ∀ i f, P (G.embedEdge i f)) (u w : Fin G.graph.vertexCount) :
    G.graph.component P u = G.graph.component P w ↔ G.vertexPart u = G.vertexPart w := by
  refine FiniteMultigraph.component_eq_iff.trans ⟨vertexPart_eq_of_pWalk hlink, fun h => ?_⟩
  obtain ⟨i, a, rfl⟩ := G.vertex_cases u
  obtain ⟨i', a', rfl⟩ := G.vertex_cases w
  rw [G.vertexPart_embed, G.vertexPart_embed] at h
  subst h
  exact pWalk_of_part hpart i a a'

end Gluing

/-! ## Parts along an edge predicate -/

namespace DiagramOver

variable {σ : Signature} {Ψ : Constellation σ} {S : Bool → Nat → Prop}

/-- A **part predicate** of a diagram for `S`, for a selection `S₀`: a predicate on its
edges, every edge satisfying it being dual for `S₀`. The **parts** are the components
along the edges that satisfy it, each a diagram for `S₀`, and the other edges are the
**links** (`PartPredicate.decompose`). `DiagramDecomposition` is the case of the edges
dual for `S₀` (`DiagramOver.PartEdge`); the staged contraction uses the edges between
two odd labels (`DiagramOver.oddPredicate`). -/
structure PartPredicate (δ : DiagramOver Ψ S) (S₀ : Bool → Nat → Prop) where
  /-- The edges inside parts. -/
  inPart : Fin δ.graph.edgeCount → Prop
  /-- Their rays are dual for `S₀`. -/
  dual : ∀ e, inPart e → Dual S₀ (δ.diagram.presentation.map.edge e).left.value
    (δ.diagram.presentation.map.edge e).right.value

/-- **The dual predicate** for a selection `S₀`: the edges whose two rays are dual for `S₀`
(`DiagramOver.PartEdge`), as a part predicate. Its parts are the components along those edges, and
its links the other edges (`PartPredicate.decompose`). For hiding adequacy, with `S₀ = A`, these
are the paper's `A`-edges and `A`-components. -/
def dualPredicate (S₀ : Bool → Nat → Prop) (δ : DiagramOver Ψ S) : δ.PartPredicate S₀ where
  inPart := δ.PartEdge S₀
  dual _ h := h

namespace PartPredicate

variable {δ : DiagramOver Ψ S} {S₀ : Bool → Nat → Prop} (B : δ.PartPredicate S₀)


/-- The number of parts: components along the edges in parts. -/
noncomputable abbrev partCount : Nat :=
  δ.graph.componentCount B.inPart

/-- The part of a vertex. For M6. -/
noncomputable abbrev partOf (v : Fin δ.graph.vertexCount) :
    Fin B.partCount :=
  δ.graph.component B.inPart v

/-- The vertices of a part. -/
noncomputable abbrev partVertices (k : Fin B.partCount) :
    List (Fin δ.graph.vertexCount) :=
  δ.graph.componentVertices B.inPart k

/-- The edges of a part. -/
noncomputable abbrev partEdges (k : Fin B.partCount) :
    List (Fin δ.graph.edgeCount) :=
  δ.graph.componentEdges B.inPart k

/-- The links: the edges that are not in parts. -/
noncomputable abbrev links : List (Fin δ.graph.edgeCount) :=
  δ.graph.linkList B.inPart

/-- The vertices of a part, numbered. -/
noncomputable def partVertexNumbering (k : Fin B.partCount) :
    IndexBijection (Fin (B.partVertices k).length) {v // v ∈ B.partVertices k} :=
  IndexBijection.ofNodup _ (FiniteMultigraph.componentVertices_nodup k)

/-- The edges of a part, numbered. -/
noncomputable def partEdgeNumbering (k : Fin B.partCount) :
    IndexBijection (Fin (B.partEdges k).length) {e // e ∈ B.partEdges k} :=
  IndexBijection.ofNodup _ (FiniteMultigraph.componentEdges_nodup k)

/-- The links, numbered. -/
noncomputable def linkNumbering :
    IndexBijection (Fin B.links.length) {e // e ∈ B.links} :=
  IndexBijection.ofNodup _ FiniteMultigraph.linkList_nodup

/-- Vertex `a` of part `k`, in the diagram. For M6. -/
noncomputable def partVertex (k : Fin B.partCount) (a : Fin (B.partVertices k).length) :
    Fin δ.graph.vertexCount :=
  ((B.partVertexNumbering k).forward a).val

/-- Edge `f` of part `k`, in the diagram. -/
noncomputable def partEdgeAt (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    Fin δ.graph.edgeCount :=
  ((B.partEdgeNumbering k).forward f).val

/-- Link `j`, in the diagram. -/
noncomputable def linkAt (j : Fin B.links.length) :
    Fin δ.graph.edgeCount :=
  ((B.linkNumbering).forward j).val

/-- A vertex of part `k`, as a vertex of the part. -/
noncomputable def localIn (k : Fin B.partCount) (v : Fin δ.graph.vertexCount)
    (hv : v ∈ B.partVertices k) : Fin (B.partVertices k).length :=
  (B.partVertexNumbering k).backward ⟨v, hv⟩

/-- A vertex, as a vertex of its part. For M6. -/
noncomputable def localVertex (v : Fin δ.graph.vertexCount) :
    Fin (B.partVertices (B.partOf v)).length :=
  B.localIn (B.partOf v) v (FiniteMultigraph.mem_componentVertices.mpr rfl)

/-- Every part has a vertex: its first. -/
theorem partVertices_length_pos (k : Fin B.partCount) : 0 < (B.partVertices k).length :=
  List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)

/-- The first vertex of a part, as a vertex of the part. -/
def firstLocal (k : Fin B.partCount) : Fin (B.partVertices k).length :=
  ⟨0, B.partVertices_length_pos k⟩

theorem partOf_partVertex (k : Fin B.partCount) (a : Fin (B.partVertices k).length) :
    B.partOf (B.partVertex k a) = k :=
  FiniteMultigraph.mem_componentVertices.mp ((B.partVertexNumbering k).forward a).property

theorem partVertex_localIn (k : Fin B.partCount) (v : Fin δ.graph.vertexCount)
    (hv : v ∈ B.partVertices k) : B.partVertex k (B.localIn k v hv) = v := by
  unfold partVertex localIn
  rw [(B.partVertexNumbering k).rightInv]

theorem localIn_partVertex (k : Fin B.partCount) (a : Fin (B.partVertices k).length)
    (h : B.partVertex k a ∈ B.partVertices k) : B.localIn k (B.partVertex k a) h = a := by
  unfold localIn partVertex
  rw [show (⟨((B.partVertexNumbering k).forward a).val, h⟩ : {v // v ∈ B.partVertices k}) =
    (B.partVertexNumbering k).forward a from Subtype.ext rfl]
  exact (B.partVertexNumbering k).leftInv a

theorem localIn_congr {k : Fin B.partCount} {v w : Fin δ.graph.vertexCount}
    (h : v = w) (hv : v ∈ B.partVertices k) (hw : w ∈ B.partVertices k) :
    B.localIn k v hv = B.localIn k w hw := by
  subst h
  rfl

theorem partVertex_localVertex (v : Fin δ.graph.vertexCount) :
    B.partVertex (B.partOf v) (B.localVertex v) = v :=
  B.partVertex_localIn _ _ _

theorem partVertex_injective (k : Fin B.partCount) : Function.Injective (B.partVertex k) :=
  fun _ _ h => (B.partVertexNumbering k).forward_injective (Subtype.ext h)

/-- A vertex of a part, with its part, is the vertex with its own part. -/
theorem sigma_localIn (k : Fin B.partCount) (v : Fin δ.graph.vertexCount)
    (hv : v ∈ B.partVertices k) :
    (⟨B.partOf v, B.localVertex v⟩ : Σ k : Fin B.partCount, Fin (B.partVertices k).length) =
      ⟨k, B.localIn k v hv⟩ := by
  have hk : B.partOf v = k := FiniteMultigraph.mem_componentVertices.mp hv
  subst hk
  rfl

/-- Vertex `a` of part `k` lies in part `k`, at `a`. -/
theorem sigma_partVertex (k : Fin B.partCount) (a : Fin (B.partVertices k).length) :
    (⟨B.partOf (B.partVertex k a), B.localVertex (B.partVertex k a)⟩ :
      Σ k : Fin B.partCount, Fin (B.partVertices k).length) = ⟨k, a⟩ :=
  (B.sigma_localIn k _ ((B.partVertexNumbering k).forward a).property).trans
    (congrArg (Sigma.mk k) (B.localIn_partVertex k a _))

theorem partEdge_partEdgeAt (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.inPart (B.partEdgeAt k f) :=
  (FiniteMultigraph.mem_componentEdges.mp ((B.partEdgeNumbering k).forward f).property).1

theorem partOf_source_partEdgeAt (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.partOf (δ.graph.source (B.partEdgeAt k f)) = k :=
  (FiniteMultigraph.mem_componentEdges.mp ((B.partEdgeNumbering k).forward f).property).2

theorem partOf_target_partEdgeAt (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.partOf (δ.graph.target (B.partEdgeAt k f)) = k :=
  (FiniteMultigraph.component_target (B.partEdge_partEdgeAt k f)).trans
    (B.partOf_source_partEdgeAt k f)

theorem partEdgeAt_injective (k : Fin B.partCount) : Function.Injective (B.partEdgeAt k) :=
  fun _ _ h => (B.partEdgeNumbering k).forward_injective (Subtype.ext h)

theorem partEdgeAt_backward (k : Fin B.partCount) (e : Fin δ.graph.edgeCount)
    (he : e ∈ B.partEdges k) : B.partEdgeAt k ((B.partEdgeNumbering k).backward ⟨e, he⟩) = e := by
  unfold partEdgeAt
  rw [(B.partEdgeNumbering k).rightInv]

theorem not_partEdge_linkAt (j : Fin B.links.length) : ¬ B.inPart (B.linkAt j) :=
  FiniteMultigraph.mem_linkList.mp ((B.linkNumbering).forward j).property

theorem linkAt_injective : Function.Injective (B.linkAt) :=
  fun _ _ h => (B.linkNumbering).forward_injective (Subtype.ext h)

theorem linkAt_backward (e : Fin δ.graph.edgeCount) (he : e ∈ B.links) :
    B.linkAt ((B.linkNumbering).backward ⟨e, he⟩) = e := by
  unfold linkAt
  rw [(B.linkNumbering).rightInv]


/-- The graph of part `k`. -/
noncomputable def partGraph (k : Fin B.partCount) : FiniteMultigraph where
  vertexCount := (B.partVertices k).length
  edgeCount := (B.partEdges k).length
  source f := B.localIn k (δ.graph.source (B.partEdgeAt k f))
    (FiniteMultigraph.mem_componentVertices.mpr (B.partOf_source_partEdgeAt k f))
  target f := B.localIn k (δ.graph.target (B.partEdgeAt k f))
    (FiniteMultigraph.mem_componentVertices.mpr (B.partOf_target_partEdgeAt k f))


theorem partVertex_source (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.partVertex k ((B.partGraph k).source f) =
      δ.graph.source (B.partEdgeAt k f) :=
  B.partVertex_localIn _ _ _

theorem partVertex_target (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.partVertex k ((B.partGraph k).target f) =
      δ.graph.target (B.partEdgeAt k f) :=
  B.partVertex_localIn _ _ _

/-- A walk along edges in parts from a vertex of part `k` is a walk of part `k`. -/
private theorem partWalk {k : Fin B.partCount} {u w : Fin δ.graph.vertexCount}
    (p : δ.graph.PWalk B.inPart u w) :
    ∀ (hu : u ∈ B.partVertices k) (hw : w ∈ B.partVertices k),
      (B.partGraph k).Walk (B.localIn k u hu) (B.localIn k w hw) := by
  induction p with
  | refl v => exact fun _ _ => .refl _
  | @step e he u v w adj tail ih =>
      intro hu hw
      have huv : B.partOf v = B.partOf u := by
        refine FiniteMultigraph.component_eq_iff.mpr ?_
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1 h2
          exact (FiniteMultigraph.PWalk.ofEdge he).symm
        · subst h1 h2
          exact FiniteMultigraph.PWalk.ofEdge he
      have hk : B.partOf u = k := FiniteMultigraph.mem_componentVertices.mp hu
      have hv : v ∈ B.partVertices k :=
        FiniteMultigraph.mem_componentVertices.mpr (huv.trans hk)
      have hsrc : B.partOf (δ.graph.source e) = k := by
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1]; exact hk
        · rw [← h2]; exact huv.trans hk
      have hmem : e ∈ B.partEdges k := FiniteMultigraph.mem_componentEdges.mpr ⟨he, hsrc⟩
      let f := (B.partEdgeNumbering k).backward ⟨e, hmem⟩
      have hf : B.partEdgeAt k f = e := B.partEdgeAt_backward k e hmem
      refine .step f ?_ (ih hv hw)
      have es : (B.partGraph k).source f =
          B.localIn k (δ.graph.source e)
            (FiniteMultigraph.mem_componentVertices.mpr hsrc) :=
        B.localIn_congr (congrArg _ hf) _ _
      have et : (B.partGraph k).target f =
          B.localIn k (δ.graph.target e)
            (FiniteMultigraph.mem_componentVertices.mpr
              ((FiniteMultigraph.component_target he).trans hsrc)) :=
        B.localIn_congr (congrArg _ hf) _ _
      rw [es, et]
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨B.localIn_congr h1 _ _, B.localIn_congr h2 _ _⟩
      · exact Or.inr ⟨B.localIn_congr h1 _ _, B.localIn_congr h2 _ _⟩

/-- **Each part is connected.** -/
theorem partGraph_connected (k : Fin B.partCount) : (B.partGraph k).Connected := by
  refine ⟨List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k), fun a b => ?_⟩
  have ha := ((B.partVertexNumbering k).forward a).property
  have hb := ((B.partVertexNumbering k).forward b).property
  have hab : δ.graph.PWalk B.inPart (B.partVertex k a)
      (B.partVertex k b) :=
    FiniteMultigraph.component_eq_iff.mp
      ((B.partOf_partVertex k a).trans (B.partOf_partVertex k b).symm)
  have hw := B.partWalk hab ha hb
  rwa [B.localIn_partVertex k a ha, B.localIn_partVertex k b hb] at hw



/-- An edge in a part, as a dependency edge for `S₀`. -/
def restrictEdge (e : Fin δ.graph.edgeCount) (h : B.inPart e) :
    DependencyEdge δ.raw S₀ where
  source := (δ.diagram.presentation.map.edge e).source
  target := (δ.diagram.presentation.map.edge e).target
  left := (δ.diagram.presentation.map.edge e).left
  right := (δ.diagram.presentation.map.edge e).right
  dual := B.dual e h

/-- The presentation of part `k`. -/
noncomputable def partPresentation (k : Fin B.partCount) : DiagramPresentation δ.raw S₀ where
  graph := B.partGraph k
  map :=
    { vertex := fun a => δ.diagram.presentation.map.vertex (B.partVertex k a)
      vertexDefined := fun a => δ.diagram.presentation.map.vertexDefined (B.partVertex k a)
      edge := fun f => B.restrictEdge (B.partEdgeAt k f) (B.partEdge_partEdgeAt k f)
      preservesSource := fun f =>
        (δ.diagram.presentation.map.preservesSource (B.partEdgeAt k f)).trans
          (congrArg δ.diagram.presentation.map.vertex (B.partVertex_source k f).symm)
      preservesTarget := fun f =>
        (δ.diagram.presentation.map.preservesTarget (B.partEdgeAt k f)).trans
          (congrArg δ.diagram.presentation.map.vertex (B.partVertex_target k f).symm) }

/-- A port of part `k`, as a port of the diagram. -/
noncomputable def liftPort (k : Fin B.partCount) (p : RayPort (B.partGraph k)) :
    RayPort δ.graph :=
  ⟨B.partVertex k p.vertex, p.position⟩


theorem liftPort_injective (k : Fin B.partCount) : Function.Injective (B.liftPort k) := by
  intro p q h
  simp only [liftPort, RayPort.mk.injEq] at h
  exact RayPort.ext (B.partVertex_injective k h.1) h.2

theorem liftPort_leftPort (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.liftPort k ((B.partPresentation k).leftPort f) =
      δ.diagram.presentation.leftPort (B.partEdgeAt k f) :=
  RayPort.ext (B.partVertex_source k f) rfl

theorem liftPort_rightPort (k : Fin B.partCount) (f : Fin (B.partEdges k).length) :
    B.liftPort k ((B.partPresentation k).rightPort f) =
      δ.diagram.presentation.rightPort (B.partEdgeAt k f) :=
  RayPort.ext (B.partVertex_target k f) rfl

/-- **The ray links of a part are simple.** -/
theorem partPresentation_simple (k : Fin B.partCount) :
    SimpleRayLinks (B.partPresentation k) := by
  have hl := B.liftPort_leftPort k
  have hr := B.liftPort_rightPort k
  constructor
  · intro f h
    exact δ.diagram.rayLinksSimple.1 (B.partEdgeAt k f)
      ((hl f).symm.trans ((congrArg (B.liftPort k) h).trans (hr f)))
  · intro f f' hff h
    apply δ.diagram.rayLinksSimple.2 (B.partEdgeAt k f) (B.partEdgeAt k f')
      (fun he => hff (B.partEdgeAt_injective k he))
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hl f).symm.trans ((congrArg (B.liftPort k) h1).trans (hl f')),
        (hr f).symm.trans ((congrArg (B.liftPort k) h2).trans (hr f'))⟩
    · exact Or.inr ⟨(hl f).symm.trans ((congrArg (B.liftPort k) h1).trans (hr f')),
        (hr f).symm.trans ((congrArg (B.liftPort k) h2).trans (hl f'))⟩


/-- **Part `k`**, a diagram for `S₀`. -/
noncomputable def decompositionPart (k : Fin B.partCount) : PresentedDiagram δ.raw S₀ where
  presentation := B.partPresentation k
  connected := B.partGraph_connected k
  rayLinksSimple := B.partPresentation_simple k

/-- Part `k`, over the diagram's constellation. -/
noncomputable def decompositionPartOver (k : Fin B.partCount) : DiagramOver Ψ S₀ :=
  ⟨δ.raw, δ.identifies, B.decompositionPart k⟩


/-- **A part is ray-injective** when the diagram is. -/
theorem decompositionPart_rayInjective (hi : DiagramRayInjective δ) (k : Fin B.partCount) :
    DiagramRayInjective (B.decompositionPartOver k) := by
  intro p f f' hf hf'
  apply B.partEdgeAt_injective k
  apply hi (B.liftPort k p)
  · rcases hf with h | h
    · exact Or.inl ((B.liftPort_leftPort k f).symm.trans (congrArg _ h))
    · exact Or.inr ((B.liftPort_rightPort k f).symm.trans (congrArg _ h))
  · rcases hf' with h | h
    · exact Or.inl ((B.liftPort_leftPort k f').symm.trans (congrArg _ h))
    · exact Or.inr ((B.liftPort_rightPort k f').symm.trans (congrArg _ h))

/-- **The free ports of a part** are the ports of the diagram at its vertices that
are available and that no edge in a part uses. -/
theorem decompositionPart_freePort_iff (k : Fin B.partCount) (p : RayPort (B.partGraph k)) :
    FreePort (B.decompositionPartOver k) p ↔
      PortAvailable δ (B.liftPort k p) ∧
        ∀ e, PortUsedBy δ (B.liftPort k p) e → ¬ B.inPart e := by
  unfold FreePort
  have havail : PortAvailable (B.decompositionPartOver k) p ↔ PortAvailable δ (B.liftPort k p) :=
    Iff.rfl
  rw [havail]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hn e hu he
    have hsrc : B.partOf (δ.graph.source e) = k := by
      rcases hu with h | h
      · exact (congrArg (B.partOf) (congrArg RayPort.vertex h)).trans
          (B.partOf_partVertex k _)
      · exact (FiniteMultigraph.component_target he).symm.trans
          ((congrArg (B.partOf) (congrArg RayPort.vertex h)).trans (B.partOf_partVertex k _))
    have hmem : e ∈ B.partEdges k := FiniteMultigraph.mem_componentEdges.mpr ⟨he, hsrc⟩
    let f := (B.partEdgeNumbering k).backward ⟨e, hmem⟩
    have hf : B.partEdgeAt k f = e := B.partEdgeAt_backward k e hmem
    refine hn ⟨f, ?_⟩
    rcases hu with h | h
    · exact Or.inl (B.liftPort_injective k
        ((B.liftPort_leftPort k f).trans ((congrArg δ.diagram.presentation.leftPort hf).trans h)))
    · exact Or.inr (B.liftPort_injective k
        ((B.liftPort_rightPort k f).trans ((congrArg δ.diagram.presentation.rightPort hf).trans h)))
  · rintro hn ⟨f, hf⟩
    refine hn (B.partEdgeAt k f) ?_ (B.partEdge_partEdgeAt k f)
    rcases hf with h | h
    · exact Or.inl ((B.liftPort_leftPort k f).symm.trans (congrArg _ h))
    · exact Or.inr ((B.liftPort_rightPort k f).symm.trans (congrArg _ h))


/-! ### The parts and links as gluing data -/


/-- The **decomposition data**: the parts, and the links between them. -/
noncomputable def decompositionData (mono : ∀ p f, S₀ p f → S p f) : GluingData δ.raw S₀ S where
  mono := mono
  parts := B.partCount
  part := B.decompositionPart
  links := B.links.length
  linkSource j := B.partOf (δ.graph.source (B.linkAt j))
  linkTarget j := B.partOf (δ.graph.target (B.linkAt j))
  sourceVertex j := B.localVertex (δ.graph.source (B.linkAt j))
  targetVertex j := B.localVertex (δ.graph.target (B.linkAt j))
  link j := δ.diagram.presentation.map.edge (B.linkAt j)
  link_source _ := (δ.diagram.presentation.map.preservesSource _).trans
    (congrArg δ.diagram.presentation.map.vertex (B.partVertex_localVertex _).symm)
  link_target _ := (δ.diagram.presentation.map.preservesTarget _).trans
    (congrArg δ.diagram.presentation.map.vertex (B.partVertex_localVertex _).symm)


/-- A port at an end of a link, as a port of the diagram. -/
noncomputable def liftEnd {mono : ∀ p f, S₀ p f → S p f}
    (x : (B.decompositionData mono).Vertex × Nat) : RayPort δ.graph :=
  B.liftPort x.1.1 ⟨x.1.2, x.2⟩

/-- An end of a link is that end of the link in the diagram. -/
theorem liftEnd_linkEnd (mono : ∀ p f, S₀ p f → S p f) (j : Fin B.links.length) (b : Bool) :
    B.liftEnd ((B.decompositionData mono).linkEnd j b) =
      cond b (δ.diagram.presentation.leftPort (B.linkAt j))
        (δ.diagram.presentation.rightPort (B.linkAt j)) := by
  cases b
  · exact RayPort.ext (B.partVertex_localVertex _) rfl
  · exact RayPort.ext (B.partVertex_localVertex _) rfl

private theorem usedBy_cond (e : Fin δ.graph.edgeCount) (b : Bool) :
    PortUsedBy δ
      (cond b (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) e := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A walk of the diagram is a walk of the skeleton, part by part. -/
private theorem skeletonWalk (mono : ∀ p f, S₀ p f → S p f)
    {u w : Fin δ.graph.vertexCount} (p : δ.graph.Walk u w) :
    (B.decompositionData mono).skeleton.Walk (B.partOf u) (B.partOf w) := by
  induction p with
  | refl v => exact .refl _
  | @step e u v w adj _ ih =>
      by_cases he : B.inPart e
      · have huv : B.partOf u = B.partOf v := by
          refine FiniteMultigraph.component_eq_iff.mpr ?_
          rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2
            exact FiniteMultigraph.PWalk.ofEdge he
          · subst h1 h2
            exact (FiniteMultigraph.PWalk.ofEdge he).symm
        rw [huv]
        exact ih
      · have hmem : e ∈ B.links := FiniteMultigraph.mem_linkList.mpr he
        let j := (B.linkNumbering).backward ⟨e, hmem⟩
        have hj : B.linkAt j = e := B.linkAt_backward e hmem
        refine .step j ?_ ih
        show (B.partOf u = B.partOf (δ.graph.source (B.linkAt j)) ∧
            B.partOf v = B.partOf (δ.graph.target (B.linkAt j))) ∨
          (B.partOf u = B.partOf (δ.graph.target (B.linkAt j)) ∧
            B.partOf v = B.partOf (δ.graph.source (B.linkAt j)))
        rw [hj]
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
        · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩

/-- **The skeleton of the decomposition is connected**, as the diagram is. -/
theorem decompositionData_skeleton_connected (mono : ∀ p f, S₀ p f → S p f) :
    (B.decompositionData mono).skeleton.Connected := by
  have walks : ∀ k k' : Fin B.partCount, (B.decompositionData mono).skeleton.Walk k k' := by
    intro k k'
    have hk : 0 < (B.partVertices k).length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
    have hk' : 0 < (B.partVertices k').length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k')
    have hw := B.skeletonWalk mono
      (δ.diagram.connected.2 (B.partVertex k ⟨0, hk⟩) (B.partVertex k' ⟨0, hk'⟩))
    rwa [B.partOf_partVertex, B.partOf_partVertex] at hw
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (B.partOf ⟨0, δ.diagram.connected.1⟩).isLt,
    fun k k' => walks k k'⟩


/-- **The decomposition of a ray-injective diagram**: its parts and its
links, as a gluing. -/
noncomputable def decompose (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    Gluing δ.raw S₀ S where
  toGluingData := B.decompositionData mono
  skeleton_connected := B.decompositionData_skeleton_connected mono
  ends_free j b := by
    rintro ⟨f, hf⟩
    let k := ((B.decompositionData mono).linkEnd j b).1.1
    have hused : PortUsedBy δ (B.liftEnd ((B.decompositionData mono).linkEnd j b))
        (B.partEdgeAt k f) := by
      rcases hf with h | h
      · exact Or.inl ((B.liftPort_leftPort k f).symm.trans (congrArg (B.liftPort k) h))
      · exact Or.inr ((B.liftPort_rightPort k f).symm.trans (congrArg (B.liftPort k) h))
    have hused' := (congrArg (fun q => PortUsedBy δ q (B.partEdgeAt k f))
      (B.liftEnd_linkEnd mono j b)).mp hused
    have heq := hi _ _ _ hused' (usedBy_cond (B.linkAt j) b)
    exact B.not_partEdge_linkAt j (heq ▸ B.partEdge_partEdgeAt k f)
  ends_distinct j b j' b' h := by
    have hl := (B.liftEnd_linkEnd mono j b).symm.trans ((congrArg B.liftEnd h).trans
      (B.liftEnd_linkEnd mono j' b'))
    have hjj : B.linkAt j = B.linkAt j' :=
      hi _ _ _ (usedBy_cond (B.linkAt j) b) (hl ▸ usedBy_cond (B.linkAt j') b')
    have hj : j = j' := B.linkAt_injective hjj
    subst hj
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact (δ.diagram.rayLinksSimple.1 _ hl.symm).elim
    · exact (δ.diagram.rayLinksSimple.1 _ hl).elim
    · rfl


/-! ### Gluing the parts gives the diagram back -/


/-- The vertices of the parts are the vertices of the diagram. -/
noncomputable def partVertexBijection (mono : ∀ p f, S₀ p f → S p f) :
    IndexBijection (B.decompositionData mono).Vertex (Fin δ.graph.vertexCount) where
  forward x := B.partVertex x.1 x.2
  backward v := ⟨B.partOf v, B.localVertex v⟩
  leftInv x := by
    obtain ⟨k, a⟩ := x
    exact (B.sigma_localIn k _ ((B.partVertexNumbering k).forward a).property).trans
      (congrArg (Sigma.mk k) (B.localIn_partVertex k a _))
  rightInv v := B.partVertex_localVertex v

/-- An edge of a part, with its part, is the edge with the part of its source. -/
private theorem sigma_partEdge (k : Fin B.partCount) (e : Fin δ.graph.edgeCount)
    (he : e ∈ B.partEdges k) (he' : e ∈ B.partEdges (B.partOf (δ.graph.source e))) :
    (⟨B.partOf (δ.graph.source e),
        (B.partEdgeNumbering _).backward ⟨e, he'⟩⟩ :
        Σ k : Fin B.partCount, Fin (B.partEdges k).length) =
      ⟨k, (B.partEdgeNumbering k).backward ⟨e, he⟩⟩ := by
  have hk : B.partOf (δ.graph.source e) = k :=
    (FiniteMultigraph.mem_componentEdges.mp he).2
  subst hk
  rfl

open Classical in
/-- The edges of the parts and the links are the edges of the diagram. -/
noncomputable def partEdgeBijection (mono : ∀ p f, S₀ p f → S p f) :
    IndexBijection (B.decompositionData mono).Edge (Fin δ.graph.edgeCount) where
  forward
    | .inl x => B.partEdgeAt x.1 x.2
    | .inr j => B.linkAt j
  backward e :=
    if he : B.inPart e then
      .inl ⟨B.partOf (δ.graph.source e),
        (B.partEdgeNumbering _).backward ⟨e, FiniteMultigraph.mem_componentEdges.mpr ⟨he, rfl⟩⟩⟩
    else .inr ((B.linkNumbering).backward ⟨e, FiniteMultigraph.mem_linkList.mpr he⟩)
  leftInv x := by
    rcases x with ⟨k, f⟩ | j
    · show (if he : B.inPart (B.partEdgeAt k f) then _ else _) = _
      rw [dite_eq_left (B.partEdge_partEdgeAt k f)]
      refine congrArg Sum.inl ((B.sigma_partEdge k _
        ((B.partEdgeNumbering k).forward f).property _).trans ?_)
      exact congrArg (Sigma.mk k) ((B.partEdgeNumbering k).leftInv f)
    · show (if he : B.inPart (B.linkAt j) then _ else _) = _
      rw [dite_eq_right (B.not_partEdge_linkAt j)]
      exact congrArg Sum.inr ((B.linkNumbering).leftInv j)
  rightInv e := by
    by_cases he : B.inPart e
    · show (match (if he : B.inPart e then _ else _ : (B.decompositionData mono).Edge) with
        | .inl x => B.partEdgeAt x.1 x.2
        | .inr j => B.linkAt j) = e
      rw [dite_eq_left he]
      exact B.partEdgeAt_backward _ e _
    · show (match (if he : B.inPart e then _ else _ : (B.decompositionData mono).Edge) with
        | .inl x => B.partEdgeAt x.1 x.2
        | .inr j => B.linkAt j) = e
      rw [dite_eq_right he]
      exact B.linkAt_backward e _

/-- Each end of an edge of the decomposition is that end of the edge in the diagram. -/
private theorem edgeEnd_eq (mono : ∀ p f, S₀ p f → S p f) (E : (B.decompositionData mono).Edge)
    (b : Bool) :
    (⟨(B.partVertexBijection mono).forward ((B.decompositionData mono).edgeEnd E b).1,
        ((B.decompositionData mono).edgeEnd E b).2⟩ : RayPort δ.graph) =
      cond b (δ.diagram.presentation.leftPort ((B.partEdgeBijection mono).forward E))
        (δ.diagram.presentation.rightPort ((B.partEdgeBijection mono).forward E)) := by
  rcases E with ⟨k, f⟩ | j <;> cases b
  · exact RayPort.ext (B.partVertex_target k f) rfl
  · exact RayPort.ext (B.partVertex_source k f) rfl
  · exact RayPort.ext (B.partVertex_localVertex _) rfl
  · exact RayPort.ext (B.partVertex_localVertex _) rfl


/-- **Gluing the parts gives the diagram back**, up to isomorphism. For M6. -/
noncomputable def decompose_isomorphism (mono : ∀ p f, S₀ p f → S p f)
    (hi : DiagramRayInjective δ) :
    DiagramOverIsomorphism ((B.decompose mono hi).diagramOver δ.identifies) δ where
  vertex := (B.decompositionData mono).vertexNumbering.trans (B.partVertexBijection mono)
  edge := (B.decompositionData mono).edgeNumbering.trans (B.partEdgeBijection mono)
  starLabel v := by
    show (B.decompositionData mono).vertexLabel
        ((B.decompositionData mono).vertexNumbering.forward v) =
      δ.diagram.presentation.map.vertex
        ((B.partVertexBijection mono).forward
          ((B.decompositionData mono).vertexNumbering.forward v))
    generalize (B.decompositionData mono).vertexNumbering.forward v = x
    obtain ⟨k, a⟩ := x
    rfl
  rayLink e := by
    refine Or.inl ⟨?_, ?_⟩
    · exact (congrArg (fun x : (B.decompositionData mono).Vertex × Nat =>
          (⟨(B.partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.graph))
          ((B.decompositionData mono).portOf_leftPort e)).trans (B.edgeEnd_eq mono _ true)
    · exact (congrArg (fun x : (B.decompositionData mono).Vertex × Nat =>
          (⟨(B.partVertexBijection mono).forward x.1, x.2⟩ : RayPort δ.graph))
          ((B.decompositionData mono).portOf_rightPort e)).trans (B.edgeEnd_eq mono _ false)

/-- **So the decomposition presents the same diagram class.** -/
theorem sourceDiagramOf_decompose (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    sourceDiagramOf ((B.decompose mono hi).diagramOver δ.identifies) = sourceDiagramOf δ :=
  sourceDiagram_eq_of_iso (B.decompose_isomorphism mono hi)

/-- **No edge in a part joins two parts.** -/
theorem partOf_target_of_inPart {e : Fin δ.graph.edgeCount} (he : B.inPart e) :
    B.partOf (δ.graph.target e) = B.partOf (δ.graph.source e) :=
  FiniteMultigraph.component_target he

/-- **The links are exactly the edges that are not in parts.** -/
theorem mem_links {e : Fin δ.graph.edgeCount} : e ∈ B.links ↔ ¬ B.inPart e :=
  FiniteMultigraph.mem_linkList

/-! ### Isomorphisms map parts to parts -/

variable {ε : DiagramOver Ψ S} {S₀' : Bool → Nat → Prop}

/-- A walk along edges in parts goes, by an isomorphism that sends edges in parts of `B` to
edges in parts of `B'`, to such a walk between the images of its ends. -/
private theorem walk_iso (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e → B'.inPart (h.edge.forward e)) {v w : Fin δ.graph.vertexCount}
    (p : δ.graph.PWalk B.inPart v w) :
    ε.graph.PWalk B'.inPart (h.vertex.forward v) (h.vertex.forward w) := by
  induction p with
  | refl v => exact .refl _
  | step e he adj _ ih =>
      refine .step (h.edge.forward e) (hB e he) ?_ ih
      rcases h.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.source (h.edge.forward e) :=
          congrArg RayPort.vertex h1
        have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.target (h.edge.forward e) :=
          congrArg RayPort.vertex h2
        rcases adj with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e1,
            (congrArg h.vertex.forward a2).trans e2⟩
        · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e2,
            (congrArg h.vertex.forward a2).trans e1⟩
      · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.target (h.edge.forward e) :=
          congrArg RayPort.vertex h1
        have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.source (h.edge.forward e) :=
          congrArg RayPort.vertex h2
        rcases adj with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e1,
            (congrArg h.vertex.forward a2).trans e2⟩
        · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e2,
            (congrArg h.vertex.forward a2).trans e1⟩

/-- **An isomorphism maps parts to parts**: when it sends the edges in parts of `B`
exactly to those of `B'`, two vertices are in one part of `B` exactly when their images
are in one part of `B'`. -/
theorem partOf_iso_iff (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e ↔ B'.inPart (h.edge.forward e)) (v w : Fin δ.graph.vertexCount) :
    B'.partOf (h.vertex.forward v) = B'.partOf (h.vertex.forward w) ↔
      B.partOf v = B.partOf w := by
  constructor
  · intro hvw
    have hB' : ∀ e, B'.inPart e → B.inPart (h.symm.edge.forward e) := fun e he =>
      (hB (h.edge.backward e)).mpr (by rw [h.edge.rightInv]; exact he)
    have p := walk_iso B' h.symm B hB' (FiniteMultigraph.component_eq_iff.mp hvw)
    change δ.graph.PWalk B.inPart (h.vertex.backward (h.vertex.forward v))
      (h.vertex.backward (h.vertex.forward w)) at p
    rw [h.vertex.leftInv, h.vertex.leftInv] at p
    exact FiniteMultigraph.component_eq_iff.mpr p
  · intro hvw
    exact FiniteMultigraph.component_eq_iff.mpr
      (walk_iso B h B' (fun e => (hB e).mp) (FiniteMultigraph.component_eq_iff.mp hvw))

/-- **The parts correspond along an isomorphism**: a part of `B` goes to the part of `B'`
of the image of any of its vertices (`partOf_iso`). For M6. -/
noncomputable def partIso (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e ↔ B'.inPart (h.edge.forward e)) :
    IndexBijection (Fin B.partCount) (Fin B'.partCount) where
  forward k := B'.partOf (h.vertex.forward (B.partVertex k (B.firstLocal k)))
  backward k := B.partOf (h.vertex.backward (B'.partVertex k (B'.firstLocal k)))
  leftInv k := by
    let k' := B'.partOf (h.vertex.forward (B.partVertex k (B.firstLocal k)))
    show B.partOf (h.vertex.backward (B'.partVertex k' (B'.firstLocal k'))) = k
    have hb : B'.partOf
        (h.vertex.forward (h.vertex.backward (B'.partVertex k' (B'.firstLocal k')))) =
        B'.partOf (h.vertex.forward (B.partVertex k (B.firstLocal k))) := by
      rw [h.vertex.rightInv]
      exact B'.partOf_partVertex k' _
    exact ((B.partOf_iso_iff h B' hB _ _).mp hb).trans (B.partOf_partVertex k _)
  rightInv k := by
    let k' := B.partOf (h.vertex.backward (B'.partVertex k (B'.firstLocal k)))
    show B'.partOf (h.vertex.forward (B.partVertex k' (B.firstLocal k'))) = k
    have hb : B.partOf (B.partVertex k' (B.firstLocal k')) =
        B.partOf (h.vertex.backward (B'.partVertex k (B'.firstLocal k))) :=
      B.partOf_partVertex k' _
    have h' := (B.partOf_iso_iff h B' hB _ _).mpr hb
    rw [h.vertex.rightInv] at h'
    exact h'.trans (B'.partOf_partVertex k _)

/-- The part of the image of a vertex is the image of its part. For M6. -/
theorem partOf_iso (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e ↔ B'.inPart (h.edge.forward e)) (v : Fin δ.graph.vertexCount) :
    B'.partOf (h.vertex.forward v) = (B.partIso h B' hB).forward (B.partOf v) :=
  (B.partOf_iso_iff h B' hB _ _).mpr (B.partOf_partVertex _ _).symm

end PartPredicate

end DiagramOver

end TranscendentalSyntax.SourceStellar
