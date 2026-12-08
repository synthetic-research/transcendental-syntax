import TranscendentalSyntax.DiagramDecomposition

/-!
# Staged execution: the contraction lift

Work in progress (porter T1C): the generic decomposition of M1.
-/

namespace TranscendentalSyntax.SourceStellar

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

namespace PartPredicate

variable {δ : DiagramOver Ψ S} {S₀ : Bool → Nat → Prop} (B : δ.PartPredicate S₀)


/-- The number of parts: components along the edges in parts. -/
noncomputable abbrev partCount : Nat :=
  δ.graph.componentCount B.inPart

/-- The part of a vertex. -/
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

/-- Vertex `a` of part `k`, in the diagram. -/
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

/-- A vertex, as a vertex of its part. -/
noncomputable def localVertex (v : Fin δ.graph.vertexCount) :
    Fin (B.partVertices (B.partOf v)).length :=
  B.localIn (B.partOf v) v (FiniteMultigraph.mem_componentVertices.mpr rfl)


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
    FiniteMultigraph.component_eq_iff.mp ((B.partOf_partVertex k a).trans (B.partOf_partVertex k b).symm)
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
    PortUsedBy δ (cond b (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) e := by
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


/-- **Gluing the parts gives the diagram back**, up to isomorphism. -/
noncomputable def decompose_isomorphism (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) :
    DiagramOverIsomorphism ((B.decompose mono hi).diagramOver δ.identifies) δ where
  vertex := (B.decompositionData mono).vertexNumbering.trans (B.partVertexBijection mono)
  edge := (B.decompositionData mono).edgeNumbering.trans (B.partEdgeBijection mono)
  starLabel v := by
    show (B.decompositionData mono).vertexLabel ((B.decompositionData mono).vertexNumbering.forward v) =
      δ.diagram.presentation.map.vertex
        ((B.partVertexBijection mono).forward ((B.decompositionData mono).vertexNumbering.forward v))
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
of the image of any of its vertices (`partOf_iso`). -/
noncomputable def partIso (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e ↔ B'.inPart (h.edge.forward e)) :
    IndexBijection (Fin B.partCount) (Fin B'.partCount) where
  forward k := B'.partOf (h.vertex.forward (B.partVertex k ⟨0, List.length_pos_iff.mpr
    (FiniteMultigraph.componentVertices_ne_nil k)⟩))
  backward k := B.partOf (h.vertex.backward (B'.partVertex k ⟨0, List.length_pos_iff.mpr
    (FiniteMultigraph.componentVertices_ne_nil k)⟩))
  leftInv k := by
    have hk : 0 < (B.partVertices k).length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
    let k' := B'.partOf (h.vertex.forward (B.partVertex k ⟨0, hk⟩))
    have hk' : 0 < (B'.partVertices k').length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k')
    show B.partOf (h.vertex.backward (B'.partVertex k' ⟨0, hk'⟩)) = k
    have hb : B'.partOf (h.vertex.forward (h.vertex.backward (B'.partVertex k' ⟨0, hk'⟩))) =
        B'.partOf (h.vertex.forward (B.partVertex k ⟨0, hk⟩)) := by
      rw [h.vertex.rightInv]
      exact B'.partOf_partVertex k' _
    exact ((B.partOf_iso_iff h B' hB _ _).mp hb).trans (B.partOf_partVertex k _)
  rightInv k := by
    have hk : 0 < (B'.partVertices k).length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
    let k' := B.partOf (h.vertex.backward (B'.partVertex k ⟨0, hk⟩))
    have hk' : 0 < (B.partVertices k').length :=
      List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k')
    show B'.partOf (h.vertex.forward (B.partVertex k' ⟨0, hk'⟩)) = k
    have hb : B.partOf (B.partVertex k' ⟨0, hk'⟩) =
        B.partOf (h.vertex.backward (B'.partVertex k ⟨0, hk⟩)) :=
      B.partOf_partVertex k' _
    have h' := (B.partOf_iso_iff h B' hB _ _).mpr hb
    rw [h.vertex.rightInv] at h'
    exact h'.trans (B'.partOf_partVertex k _)

/-- The part of the image of a vertex is the image of its part. -/
theorem partOf_iso (h : DiagramOverIsomorphism δ ε) (B' : ε.PartPredicate S₀')
    (hB : ∀ e, B.inPart e ↔ B'.inPart (h.edge.forward e)) (v : Fin δ.graph.vertexCount) :
    B'.partOf (h.vertex.forward v) = (B.partIso h B' hB).forward (B.partOf v) :=
  (B.partOf_iso_iff h B' hB _ _).mpr (B.partOf_partVertex _ _).symm

end PartPredicate

end DiagramOver

end TranscendentalSyntax.SourceStellar
