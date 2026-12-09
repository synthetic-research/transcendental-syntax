import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.PartialExecutionEntries
import TranscendentalSyntax.PartialExecutionExpansion
import TranscendentalSyntax.PartialExecutionUnion
import TranscendentalSyntax.StagedExecution

/-!
# Staged execution: the contraction lift

`StagedExecution` states the contraction lift (`StagedContractionLift`), half of agent CMP's
Theorem A1 (#58 record 7523996610, §1, as #58 records 7524947836 and 7525354140 correct and set
it): with `Ψ` and `Ψ′` objective and (Sep), every correct saturated class over `Ψ′ ⊎ Ψ` has one
over `Ψ′ ⊎ Ex(Ψ)` with the same entry. This module proves it (`stagedContractionLift_holds`), with
the contraction as data: each **block** of a diagram over `Ψ′ ⊎ Ψ`, a component of its edges
inside `Ψ`, is replaced by the star of `Ex(Ψ)` at the block's class.

- **Parts along an edge predicate.** A predicate on the edges of a diagram, each dual for a
  selection `S₀` (`DiagramOver.PartPredicate`), cuts it into **parts**, the components along those
  edges, and **links**, the other edges; each vertex lies in one part, at a local vertex
  (`PartPredicate.partOf`, `PartPredicate.localVertex`, `PartPredicate.partVertex`). Each part is a
  diagram for `S₀` (`PartPredicate.decompositionPartOver`), ray-injective and correct when the
  diagram is (`PartPredicate.decompositionPart_rayInjective`,
  `PartPredicate.decompositionPart_correct`). Its free ports are the diagram's available ports at
  its vertices that no edge in a part uses (`PartPredicate.decompositionPart_freePort_iff`). Parts
  and links form gluing data (`PartPredicate.decompose`) whose gluing is isomorphic to the diagram
  (`PartPredicate.decompose_isomorphism`, `PartPredicate.sourceDiagramOf_decompose`). This is
  `DiagramDecomposition`'s construction for any predicate; `DiagramDecomposition` is the case of
  the edges dual for `S₀`. An isomorphism that matches the predicates maps parts to parts
  (`PartPredicate.partOf_iso_iff`, `PartPredicate.partIso`, `PartPredicate.partOf_iso`).
- **Blocks.** On `Ψ′ ⊎ Ψ`, with `Ψ′` at the even labels and `Ψ` at the odd ones, the **odd
  predicate** takes the edges between two odd labels (`DiagramOver.oddPredicate`,
  `stagedParts`). Its parts are the blocks, at odd labels (`DiagramOver.IsBlock`,
  `DiagramOver.block_label_odd`), and the vertices at stars of `Ψ′`, one by one, with no edge
  (`DiagramOver.not_block_vertexCount`, `DiagramOver.not_block_edgeCount`). Isomorphisms keep the
  odd predicate (`DiagramOver.oddPredicate_iso`), so they map blocks to blocks. A block, relabelled
  onto `Ψ` (`blockDiagram`), is ray-injective and correct when the diagram is, and saturated under
  (Sep) (`blockDiagram_saturated`): a link of `Ψ` at a free port of the block is one of `Ψ′ ⊎ Ψ`,
  which the diagram's saturation forbids where none of its edges ends, and (Sep) where a link to
  `Ψ′` ends. So each block has a class (`blockClass`).
- **Contracted stars.** Each part contracts to a star of `Ψ′ ⊎ Ex(Ψ)` that is a variant of the
  part's output star (`ContractedStar`, `StagedContraction.contractedStar`): a block to the star of
  `Ex(Ψ)` at its class (`StagedContraction.blockContracted`), along a chosen isomorphism from its
  class's aligned diagram onto it (`StagedContraction.blockIso`); a vertex at a star of `Ψ′` to that
  star (`StagedContraction.singletonContracted`). The rays of a contracted star are the free ports
  of its part (`StagedContraction.contractedPort`, `StagedContraction.contractedPort_value`,
  `StagedContraction.blockContracted_port`).
- **The contraction**, on `Ψ′ ⊎ Ex(Ψ)` (`StagedContraction.contraction`): one vertex per part, at
  its contracted star, and one edge per link, between the positions of the link's ends. It is
  ray-injective (`StagedContraction.contraction_rayInjective`). Its edges are dual, as `Ψ′ ⊎ Ψ` is
  objective (`StagedContraction.contractionEdge_dual`). It is correct: a solution of the diagram,
  carried to the contracted stars, solves every link (`StagedContraction.exists_contractedSolution`,
  `StagedContraction.contractedSolution_solves`, `StagedContraction.contraction_correct`). It is
  saturated: a ray of `Ψ′ ⊎ Ex(Ψ)` is a renamed plain instance of a ray of `Ψ′ ⊎ Ψ`
  (`StagedContraction.stagedRay_instance`), so a link at a free port of the contraction gives one at
  a free port of the diagram (`StagedContraction.contraction_saturated`).
- **The entry.** The free ports of the contraction are those of the diagram
  (`StagedContraction.contractionFreePorts`), and the two outputs are equivalent along them
  (`StagedContraction.contraction_outputEquivalent`): a principal solution of either, carried to
  the other, solves it (`StagedContraction.contraction_output_instance`,
  `StagedContraction.union_output_instance`). So the contraction's class
  (`StagedContraction.contractionClass`) has the entry of the class the diagram represents
  (`StagedContraction.rayInjectiveExecution_contraction`), which proves the lift.

**For the round trip (M6).** The round trip, that expanding the contraction gives the diagram back
up to isomorphism, and the injectivity of the expansion on classes when the classes of `Ψ` are
rigid, are to use: the decomposition, which applies to any diagram over `Ψ′ ⊎ Ψ`, expansions
included (`PartPredicate.partOf`, `PartPredicate.partVertex`, `PartPredicate.localVertex`,
`PartPredicate.decompose_isomorphism`), and its invariance (`PartPredicate.partIso`,
`PartPredicate.partOf_iso`, `DiagramOver.oddPredicate_iso`); the blocks, their classes, occurrences
and chosen isomorphisms (`DiagramOver.IsBlock`, `blockDiagram`, `blockClass`,
`StagedContraction.blockOcc`, `StagedContraction.blockIso`); the rays of the contracted stars
(`StagedContraction.contractedStar`, `StagedContraction.contractedPort`,
`StagedContraction.contractedPort_value`, `StagedContraction.contractedStar_value`,
`StagedContraction.blockContracted_port`, `StagedContraction.singletonPorts`); and the ports of the
contraction (`StagedContraction.linkEndPos`, `StagedContraction.contraction_port`,
`StagedContraction.portOrigin`, `StagedContraction.portOrigin_linkEnd`,
`StagedContraction.portOrigin_injective`, `StagedContraction.contractionPortOf`,
`StagedContraction.contractionFreePorts`). Their docstrings say "For M6".

**Hypotheses.** Objectivity of `Ψ` and `Ψ′`, as that of `Ψ′ ⊎ Ψ`, is used only for the duality of
the contraction's edges, and (Sep) only for the saturation of the blocks. `OpClosed S` is not used:
`stagedContractionLift_holds` takes it because the target does.

**Not claimed.** The expansion lift (`StagedExpansionLift`), the round trip and the surjection
(`StagedExpansionSurjective`); that the blocks of an expansion are the classes it expands; anything
about multiplicities.

**Choices.**
- The contraction is a `PresentedDiagram`, built from a presentation on `Ψ′ ⊎ Ψ` that satisfies
  `StagedHypotheses`, not only an existential. The lift applies it to the class's representative on
  the raw constellation (`RayInjectiveCorrectSaturatedDiagram.onRaw`).
- A block is a part at an odd label (`DiagramOver.IsBlock`), so a vertex at a star of `Ψ` with no
  edge inside `Ψ` is a block of its own, contracted to the star of `Ex(Ψ)` at its class.
- Each block's isomorphism is chosen from its class's aligned diagram
  (`RayInjectiveCorrectSaturatedDiagram.aligned`), the diagram whose free ports number the rays of
  `Ex(Ψ)` (`execPort`), so that the round trip can invert it block by block.
- `StagedContraction.portOrigin` is total in the position: outside the positions of the contracted
  star, it gives a dummy port, at the part's first vertex.
- The decomposition is generic in the predicate, so it restates `DiagramDecomposition`'s
  construction instead of reusing it.

**`Classical.choice`.** The parts depend on it, through the library's components of a graph
(`FiniteMultigraph.component`), and so does every declaration about parts; so do the classes and
the execution (`rayInjectiveExecutionRaw`, `execClass`,
`RayInjectiveCorrectSaturatedDiagram.aligned`) and free rays (`DiagramOver.freeRay`). Here,
`StagedContraction.blockIso` chooses an isomorphism,
`PartPredicate.partEdgeBijection` decides the predicate classically, and
`StagedContraction.exists_contractedSolution` chooses factors of a solution through the parts'
principal solutions. Only the predicates and the hypotheses avoid it (`DiagramOver.PartPredicate`,
`PartPredicate.restrictEdge`, `DiagramOver.oddPredicate`, `DiagramOver.oddPredicate_inPart`,
`DiagramOver.oddPredicate_walk`, `DiagramOver.oddPredicate_iso`, `stagedParts`,
`StagedHypotheses`), with two helpers (`PresentedDiagram.PortMap.principalProblemSolutionBack`,
`RawStar.VariantMap.ofEq_rays_val`).

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's correctness
and saturation as maximality (`rayInjectiveSaturated_iff_freePort_not_linkable`), under `hMGU`.
The union is #174's `RawConstellation.disjointUnion`, and entries are α-classes of stars up to
reindexing. The result is original, not a source's claim (#58 record 7523996610).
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

/-- **A part is correct** when the diagram is: a solution, moved to the part's vertices,
solves the part's equations, which are some of the diagram's. As
`contractionPart_correct`, for any predicate. -/
theorem decompositionPart_correct (hc : δ.correct2022) (k : Fin B.partCount) :
    (B.decompositionPartOver k).correct2022 := by
  obtain ⟨θ, hθ⟩ := hc
  let κ : Fin δ.graph.vertexCount → Nat → ScopedTerm σ (Fin (B.partVertices k).length) :=
    fun _ y => .var (B.firstLocal k) y
  let θk : Fin (B.partVertices k).length → Nat → ScopedTerm σ (Fin (B.partVertices k).length) :=
    fun a x => ScopedTerm.substAcross κ (θ (B.partVertex k a) x)
  refine ⟨θk, fun f => ?_⟩
  have key : ∀ f' : Fin (B.partEdges k).length,
      ScopedTerm.subst θk (ScopedTerm.fromTerm ((B.partGraph k).source f')
        (Term.underlying (δ.diagram.presentation.map.edge (B.partEdgeAt k f')).left.value)) =
      ScopedTerm.subst θk (ScopedTerm.fromTerm ((B.partGraph k).target f')
        (Term.underlying (δ.diagram.presentation.map.edge (B.partEdgeAt k f')).right.value)) := by
    intro f'
    let e := B.partEdgeAt k f'
    let L := Term.underlying (δ.diagram.presentation.map.edge e).left.value
    let R := Term.underlying (δ.diagram.presentation.map.edge e).right.value
    exact ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        (B.partVertex_source k f'))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) R).trans
          (congrArg
            (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R)))
            (B.partVertex_target k f'))).symm)
  exact key f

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

/-! ## Blocks: the parts at odd labels (M2) -/

/-- **The odd predicate**: the edges whose two ends are at odd labels. Over `Ψ′ ⊎ Ψ`, which
has `Ψ`'s stars at the odd labels, these are the edges inside `Ψ`, so its parts are the
**blocks**, the components of the edges inside `Ψ` (`IsBlock`), and the vertices at stars
of `Ψ′`, one by one. -/
def oddPredicate (δ : DiagramOver Ψ S) : δ.PartPredicate S where
  inPart e := δ.diagram.presentation.map.vertex (δ.graph.source e) % 2 = 1 ∧
    δ.diagram.presentation.map.vertex (δ.graph.target e) % 2 = 1
  dual e _ := (δ.diagram.presentation.map.edge e).dual

variable {δ : DiagramOver Ψ S}

theorem oddPredicate_inPart {e : Fin δ.graph.edgeCount} :
    δ.oddPredicate.inPart e ↔ (δ.diagram.presentation.map.vertex (δ.graph.source e) % 2 = 1 ∧
      δ.diagram.presentation.map.vertex (δ.graph.target e) % 2 = 1) :=
  Iff.rfl

/-- **An isomorphism matches the odd predicates**: it keeps the labels, and sends the ends
of an edge to the ends of its image. So it maps blocks to blocks
(`PartPredicate.partOf_iso`). For M6. -/
theorem oddPredicate_iso {ε : DiagramOver Ψ S} (h : DiagramOverIsomorphism δ ε)
    (e : Fin δ.graph.edgeCount) :
    δ.oddPredicate.inPart e ↔ ε.oddPredicate.inPart (h.edge.forward e) := by
  rw [oddPredicate_inPart, oddPredicate_inPart, h.starLabel (δ.graph.source e),
    h.starLabel (δ.graph.target e)]
  rcases h.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rw [e1, e2]
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rw [e1, e2]
    exact and_comm

/-- A walk along edges between odd labels stays where it is, or joins two odd labels. -/
theorem oddPredicate_walk {u w : Fin δ.graph.vertexCount}
    (p : δ.graph.PWalk δ.oddPredicate.inPart u w) :
    u = w ∨ (δ.diagram.presentation.map.vertex u % 2 = 1 ∧
      δ.diagram.presentation.map.vertex w % 2 = 1) := by
  induction p with
  | refl v => exact Or.inl rfl
  | @step e he u v w adj _ ih =>
      have he' := oddPredicate_inPart.mp he
      have hu : δ.diagram.presentation.map.vertex u % 2 = 1 := by
        rcases adj with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact he'.1
        · rw [h1]; exact he'.2
      have hv : δ.diagram.presentation.map.vertex v % 2 = 1 := by
        rcases adj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact he'.2
        · rw [h2]; exact he'.1
      rcases ih with h | h
      · exact Or.inr ⟨hu, h ▸ hv⟩
      · exact Or.inr ⟨hu, h.2⟩

/-- Two vertices of one part of the odd predicate are equal, or both at odd labels. -/
theorem oddPredicate_partOf {v w : Fin δ.graph.vertexCount}
    (h : δ.oddPredicate.partOf v = δ.oddPredicate.partOf w) :
    v = w ∨ (δ.diagram.presentation.map.vertex v % 2 = 1 ∧
      δ.diagram.presentation.map.vertex w % 2 = 1) :=
  oddPredicate_walk (FiniteMultigraph.component_eq_iff.mp h)

/-- A **block**: a part of the odd predicate whose first vertex is at an odd label. Then all
its labels are odd (`block_label_odd`). Any other part is one vertex at an even label
(`not_block_vertex`, `not_block_label`, `not_block_vertexCount`) with no edge
(`not_block_edgeCount`). For M6. -/
abbrev IsBlock (k : Fin δ.oddPredicate.partCount) : Prop :=
  δ.diagram.presentation.map.vertex (δ.oddPredicate.partVertex k (δ.oddPredicate.firstLocal k))
    % 2 = 1

theorem block_label_odd {k : Fin δ.oddPredicate.partCount} (hk : δ.IsBlock k)
    (a : Fin (δ.oddPredicate.partVertices k).length) :
    δ.diagram.presentation.map.vertex (δ.oddPredicate.partVertex k a) % 2 = 1 := by
  rcases oddPredicate_partOf
      ((δ.oddPredicate.partOf_partVertex k (δ.oddPredicate.firstLocal k)).trans
        (δ.oddPredicate.partOf_partVertex k a).symm) with h | h
  · rw [← h]
    exact hk
  · exact h.2

theorem not_block_vertex {k : Fin δ.oddPredicate.partCount} (hk : ¬ δ.IsBlock k)
    (a : Fin (δ.oddPredicate.partVertices k).length) :
    δ.oddPredicate.partVertex k a = δ.oddPredicate.partVertex k (δ.oddPredicate.firstLocal k) := by
  rcases oddPredicate_partOf ((δ.oddPredicate.partOf_partVertex k a).trans
      (δ.oddPredicate.partOf_partVertex k (δ.oddPredicate.firstLocal k)).symm) with h | h
  · exact h
  · exact absurd h.2 hk

theorem not_block_label {k : Fin δ.oddPredicate.partCount} (hk : ¬ δ.IsBlock k)
    (a : Fin (δ.oddPredicate.partVertices k).length) :
    δ.diagram.presentation.map.vertex (δ.oddPredicate.partVertex k a) % 2 = 0 := by
  rw [not_block_vertex hk a]
  rcases Nat.mod_two_eq_zero_or_one (δ.diagram.presentation.map.vertex
    (δ.oddPredicate.partVertex k (δ.oddPredicate.firstLocal k))) with h | h
  · exact h
  · exact absurd h hk

theorem not_block_vertexCount {k : Fin δ.oddPredicate.partCount} (hk : ¬ δ.IsBlock k) :
    (δ.oddPredicate.partVertices k).length = 1 := by
  have hpos := δ.oddPredicate.partVertices_length_pos k
  rcases Nat.lt_or_ge 1 (δ.oddPredicate.partVertices k).length with h | h
  · have heq := δ.oddPredicate.partVertex_injective k (not_block_vertex hk ⟨1, h⟩)
    have hv : (1 : Nat) = 0 := congrArg Fin.val heq
    exact absurd hv (by decide)
  · omega

theorem not_block_edgeCount {k : Fin δ.oddPredicate.partCount} (hk : ¬ δ.IsBlock k) :
    (δ.oddPredicate.partEdges k).length = 0 := by
  rcases hl : δ.oddPredicate.partEdges k with _ | ⟨e, l⟩
  · rfl
  · exfalso
    have he : e ∈ δ.oddPredicate.partEdges k := by
      rw [hl]
      exact List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨hp, hsrc⟩ := FiniteMultigraph.mem_componentEdges.mp he
    have hmem : δ.graph.source e ∈ δ.oddPredicate.partVertices k :=
      FiniteMultigraph.mem_componentVertices.mpr hsrc
    have h0 := not_block_label hk (δ.oddPredicate.localIn k _ hmem)
    rw [δ.oddPredicate.partVertex_localIn] at h0
    have h1 := (oddPredicate_inPart.mp hp).1
    omega

end DiagramOver

section Blocks

variable {σ : Signature} {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  (δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S)

/-- **The parts of a diagram over `Ψ′ ⊎ Ψ`**, along the odd predicate: its blocks, the
components of its edges inside `Ψ`, and its vertices at stars of `Ψ′`, one by one. For M6,
which vertex lies in which part: `(stagedParts δ).partOf`. -/
abbrev stagedParts : (presentedDiagramOver δ).PartPredicate S :=
  (presentedDiagramOver δ).oddPredicate

/-- Part `k` of a diagram over `Ψ′ ⊎ Ψ`, over `Ψ′ ⊎ Ψ`. -/
noncomputable abbrev stagedPart (k : Fin (stagedParts δ).partCount) :
    DiagramOver (quotientOfRaw (Ψ'.disjointUnion Ψ)) S :=
  (stagedParts δ).decompositionPartOver k

/-- The map that takes block `k` to `Ψ`: each label `i`, odd, to `i / 2`. -/
noncomputable def blockMap (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    ((stagedParts δ).decompositionPart k).PortMap Ψ S :=
  ((stagedParts δ).decompositionPart k).relabelMap (fun i => i / 2) fun a =>
    (RawConstellation.disjointUnion_of_odd Ψ' Ψ (DiagramOver.block_label_odd hk a)).symm

/-- **Block `k`, over `Ψ`**: the part, relabelled by `blockMap`. For M6. -/
noncomputable def blockDiagram (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) : PresentedDiagram Ψ S :=
  (blockMap δ k hk).diagram

/-- **A block is ray-injective** when the diagram is. -/
theorem blockDiagram_rayInjective (hi : DiagramRayInjective (presentedDiagramOver δ))
    (k : Fin (stagedParts δ).partCount) (hk : (presentedDiagramOver δ).IsBlock k) :
    DiagramRayInjective (presentedDiagramOver (blockDiagram δ k hk)) :=
  (blockMap δ k hk).rayInjective_iff.mpr ((stagedParts δ).decompositionPart_rayInjective hi k)

/-- **A block is correct** when the diagram is. -/
theorem blockDiagram_correct (hc : (presentedDiagramOver δ).correct2022)
    (k : Fin (stagedParts δ).partCount) (hk : (presentedDiagramOver δ).IsBlock k) :
    (presentedDiagramOver (blockDiagram δ k hk)).correct2022 :=
  ((blockMap δ k hk).correct_iff fun _ _ => Iff.rfl).mpr
    ((stagedParts δ).decompositionPart_correct hc k)

/-- A port of a block that no edge of the block uses, at a ray dual to a ray of `Ψ`, gives a
contradiction: a link of the diagram there would make the ray dual to one of `Ψ′`, against
(Sep); with no edge there, the diagram is linkable at a free port. -/
private theorem block_not_linkable (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S))
    (hsep : Ψ.SeparatedFrom Ψ' S) (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k)
    (p : RayPort (blockDiagram δ k hk).presentation.graph)
    (hp : ¬ PortIncident (presentedDiagramOver (blockDiagram δ k hk)) p)
    (s : IndexedRay Ψ ((blockDiagram δ k hk).presentation.map.vertex p.vertex))
    (hs : s.index.val = p.position) {i : Nat} (t : IndexedRay Ψ i) (hst : Dual S s.value t.value)
    (hlink : (presentedDiagramOver δ).Linkable ((stagedParts δ).liftPort k p)) : False := by
  have hj : δ.presentation.map.vertex ((stagedParts δ).partVertex k p.vertex) % 2 = 1 :=
    DiagramOver.block_label_odd hk p.vertex
  let P := (stagedParts δ).liftPort k p
  let s' : IndexedRay (Ψ'.disjointUnion Ψ) (δ.presentation.map.vertex P.vertex) :=
    s.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ hj)
  have havail : PortAvailable (presentedDiagramOver δ) P := portAvailable_of_ray _ P s' hs
  by_cases hinc : PortIncident (presentedDiagramOver δ) P
  · -- An edge of the diagram uses the port. It is not in the block, so it is a link, whose
    -- other end is at a star of `Ψ′`.
    have hnot : ¬ PortIncident ((stagedParts δ).decompositionPartOver k) p :=
      fun h => hp (((blockMap δ k hk).portIncident_iff p).mpr h)
    have hnopart := (((stagedParts δ).decompositionPart_freePort_iff k p).mp ⟨havail, hnot⟩).2
    obtain ⟨e, he⟩ := hinc
    have hlinkE : ¬ (stagedParts δ).inPart e := hnopart e he
    rcases he with he | he
    · have hsrc : (δ.presentation.map.edge e).source = δ.presentation.map.vertex P.vertex := by
        rw [δ.presentation.map.preservesSource e]
        exact congrArg
          (fun q : RayPort δ.presentation.graph => δ.presentation.map.vertex q.vertex) he
      have hval : (δ.presentation.map.edge e).left.value = s.value :=
        IndexedRay.value_eq_of_position ((δ.presentation.map.edge e).left.castOcc hsrc) s'
          ((congrArg RayPort.position he).trans hs.symm)
      have hodd : δ.presentation.map.vertex (δ.presentation.graph.source e) % 2 = 1 := by
        rw [← δ.presentation.map.preservesSource e, hsrc]
        exact hj
      have heven : (δ.presentation.map.edge e).target % 2 = 0 := by
        rw [δ.presentation.map.preservesTarget e]
        rcases Nat.mod_two_eq_zero_or_one
          (δ.presentation.map.vertex (δ.presentation.graph.target e)) with h | h
        · exact h
        · exact absurd (DiagramOver.oddPredicate_inPart.mpr ⟨hodd, h⟩) hlinkE
      let t' : IndexedRay Ψ' ((δ.presentation.map.edge e).target / 2) :=
        (δ.presentation.map.edge e).right.relabel
          (RawConstellation.disjointUnion_of_even Ψ' Ψ heven).symm
      exact hsep s t t' hst (by rw [← hval]; exact (δ.presentation.map.edge e).dual)
    · have htgt : (δ.presentation.map.edge e).target = δ.presentation.map.vertex P.vertex := by
        rw [δ.presentation.map.preservesTarget e]
        exact congrArg
          (fun q : RayPort δ.presentation.graph => δ.presentation.map.vertex q.vertex) he
      have hval : (δ.presentation.map.edge e).right.value = s.value :=
        IndexedRay.value_eq_of_position ((δ.presentation.map.edge e).right.castOcc htgt) s'
          ((congrArg RayPort.position he).trans hs.symm)
      have hodd : δ.presentation.map.vertex (δ.presentation.graph.target e) % 2 = 1 := by
        rw [← δ.presentation.map.preservesTarget e, htgt]
        exact hj
      have heven : (δ.presentation.map.edge e).source % 2 = 0 := by
        rw [δ.presentation.map.preservesSource e]
        rcases Nat.mod_two_eq_zero_or_one
          (δ.presentation.map.vertex (δ.presentation.graph.source e)) with h | h
        · exact h
        · exact absurd (DiagramOver.oddPredicate_inPart.mpr ⟨h, hodd⟩) hlinkE
      let t' : IndexedRay Ψ' ((δ.presentation.map.edge e).source / 2) :=
        (δ.presentation.map.edge e).left.relabel
          (RawConstellation.disjointUnion_of_even Ψ' Ψ heven).symm
      exact hsep s t t' hst (by rw [← hval]; exact (δ.presentation.map.edge e).dual.symm)
  · -- No edge uses the port: it is free in the diagram, where it is linkable.
    exact (rayInjectiveSaturated_iff_freePort_not_linkable _ hi).mp hsat P ⟨havail, hinc⟩ hlink

/-- **A block is saturated**, under (Sep), when the diagram is: a link of `Ψ` at a free port
of the block is one of `Ψ′ ⊎ Ψ` at the odd labels, which the diagram's saturation forbids
where no edge of the diagram ends, and (Sep) where a link to `Ψ′` ends. -/
theorem blockDiagram_saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S))
    (hsep : Ψ.SeparatedFrom Ψ' S) (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (blockDiagram δ k hk)),
      blockDiagram_rayInjective δ hi k hk⟩ : RayInjectiveDiagram (quotientOfRaw Ψ) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro p hp ⟨out, d, hd, hpos⟩
  have hj : δ.presentation.map.vertex ((stagedParts δ).partVertex k p.vertex) % 2 = 1 :=
    DiagramOver.block_label_odd hk p.vertex
  have hd' : cond out d.source d.target =
      δ.presentation.map.vertex ((stagedParts δ).partVertex k p.vertex) / 2 := hd
  let d' : DependencyEdge (Ψ'.disjointUnion Ψ) S :=
    d.relabel (fun i => 2 * i + 1) (RawConstellation.disjointUnion_odd Ψ' Ψ d.source)
      (RawConstellation.disjointUnion_odd Ψ' Ψ d.target)
  have hlink : (presentedDiagramOver δ).Linkable ((stagedParts δ).liftPort k p) := by
    refine ⟨out, d', ?_, hpos⟩
    show cond out (2 * d.source + 1) (2 * d.target + 1) =
      δ.presentation.map.vertex ((stagedParts δ).partVertex k p.vertex)
    generalize δ.presentation.map.vertex ((stagedParts δ).partVertex k p.vertex) = j at hj hd'
    cases out <;> simp only [cond] at hd' ⊢ <;> omega
  cases out with
  | true =>
      exact block_not_linkable δ hi hsat hsep k hk p hp (d.left.castOcc hd) hpos d.right d.dual
        hlink
  | false =>
      exact block_not_linkable δ hi hsat hsep k hk p hp (d.right.castOcc hd) hpos d.left
        d.dual.symm hlink

/-- **The hypotheses of the staged contraction**, on a diagram presented on `Ψ′ ⊎ Ψ`: it is
ray-injective, correct and saturated, and `Ψ` is separated from `Ψ′` (Sep). -/
structure StagedHypotheses (δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S) : Prop where
  rayInjective : DiagramRayInjective (presentedDiagramOver δ)
  correct : (presentedDiagramOver δ).correct2022
  saturated : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), rayInjective⟩ :
    RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S)
  separated : Ψ.SeparatedFrom Ψ' S

/-- **The class of a block**, a correct saturated class of `Ψ` (M2). For M6: the block's
class. -/
noncomputable def blockClass {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
    (k : Fin (stagedParts δ).partCount) (hk : (presentedDiagramOver δ).IsBlock k) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented (blockDiagram δ k hk)
    (blockDiagram_rayInjective δ h.rayInjective k hk)
    (blockDiagram_saturated δ h.rayInjective h.saturated h.separated k hk)
    (blockDiagram_correct δ h.correct k hk)

end Blocks

/-! ## Contracted stars -/

/-- A principal solution of the diagram a port map moves `δ` to is one of `δ`, when the
equations have the same solutions: the converse of
`PresentedDiagram.PortMap.principalProblemSolution`. -/
def PresentedDiagram.PortMap.principalProblemSolutionBack {σ : Signature}
    {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {δ : PresentedDiagram R S}
    (m : δ.PortMap R' S') (hsol : m.SameSolutions)
    (u : (presentedDiagramOver m.diagram).PrincipalProblemSolution) :
    (presentedDiagramOver δ).PrincipalProblemSolution where
  substitution := u.substitution
  solves e := (hsol _ e).mp (u.solves e)
  principal η hη := u.principal η fun e => (hsol η e).mpr (hη e)

/-- Equal raw stars are variants by the identity on positions. -/
theorem RawStar.VariantMap.ofEq_rays_val {σ : Signature} {a b : RawStar σ} (h : a = b)
    (z : Fin a.1) : ((RawStar.VariantMap.ofEq h).rays.forward z).val = z.val := by
  subst h
  rfl

/-- **A contracted star** of a diagram `D`, in a raw constellation `V`: an occurrence of `V`,
a principal solution of `D`, and a variant map from the star of `V` there to `D`'s output
star under that solution (`outputRawStar`). For M6: what each part of a class over `Ψ′ ⊎ Ψ`
contracts to (`StagedContraction.contractedStar`). -/
structure ContractedStar {σ : Signature} {Ψ : Constellation σ} {S : Bool → Nat → Prop}
    (D : DiagramOver Ψ S) (V : RawConstellation σ) where
  /-- The occurrence of `V`. -/
  occurrence : V.Occurrence
  /-- The principal solution of `D`. -/
  solution : D.PrincipalProblemSolution
  /-- The star of `V` there, as a variant of `D`'s output star. -/
  variant : (V.starAt occurrence).VariantMap
    (outputRawStar D.freePortOrder (ScopeCode.forFin _) solution.actualisation)

namespace StagedContraction

/-! ### A block contracts to its class's star of `Ex(Ψ)` -/

section BlockStars

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)

/-- The occurrence of `Ex(Ψ)` at the class of a block. For M6. -/
noncomputable def blockOcc (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) : (rayInjectiveExecutionRaw hMGU Ψ S).Occurrence :=
  (rayInjectiveExecutionRaw_occurrences hMGU).backward (blockClass h k hk)

theorem blockOcc_class (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    execClass hMGU (blockOcc hMGU h k hk) = blockClass h k hk :=
  (rayInjectiveExecutionRaw_occurrences hMGU).rightInv _

/-- **The aligned diagram of a block's class is isomorphic to the block**, as both present
the class (`RayInjectiveCorrectSaturatedDiagram.aligned`): a chosen isomorphism, from the
aligned diagram onto the block. For M6: the block's chosen isomorphism. -/
noncomputable def blockIso (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    DiagramOverIsomorphism ((execClass hMGU (blockOcc hMGU h k hk)).aligned hMGU).diagram
      (presentedDiagramOver (blockDiagram δ k hk)) :=
  Classical.choice (Quotient.exact
    (((execClass hMGU (blockOcc hMGU h k hk)).aligned hMGU).represents.trans
      (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S => d.val.val)
        (blockOcc_class hMGU h k hk))))

/-- **The block presents its class**, with the aligned diagram's principal solution,
transported along the block's isomorphism. -/
noncomputable def blockPresentation (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) : (blockClass h k hk).Presentation where
  diagram := presentedDiagramOver (blockDiagram δ k hk)
  represents := rfl
  solution := (blockIso hMGU h k hk).principalProblemSolution_transport
    (fun _ => VariablePermutation.identity) (renameRawConstellation_identity Ψ)
    ((execClass hMGU (blockOcc hMGU h k hk)).aligned hMGU).solution

/-- **The star of `Ex(Ψ)` at a block's class is a variant of the block's output star**: of
the aligned diagram's (`execVariant`), which is a variant of the block's along the block's
isomorphism (`DiagramOverIsomorphism.outputVariantMap`). -/
noncomputable def blockVariant (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    ((rayInjectiveExecutionRaw hMGU Ψ S).starAt (blockOcc hMGU h k hk)).VariantMap
      (outputRawStar (presentedDiagramOver (blockDiagram δ k hk)).freePortOrder
        (ScopeCode.forFin _) (blockPresentation hMGU h k hk).output) :=
  (execVariant hMGU (blockOcc hMGU h k hk)).trans
    ((blockIso hMGU h k hk).outputVariantMap _ _ _ _ _)

/-- The block's principal solution, as one of the part: the block is the part relabelled,
with the same equations. -/
noncomputable def blockPartSolution (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) : (stagedPart δ k).PrincipalProblemSolution :=
  (blockMap δ k hk).principalProblemSolutionBack (fun _ _ => Iff.rfl)
    (blockPresentation hMGU h k hk).solution

/-- **The block's output star is a variant of the part's**: the same principal solution, the
free ports matched by `blockMap`, which keeps the rays. -/
noncomputable def blockPartVariant (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    (outputRawStar (presentedDiagramOver (blockDiagram δ k hk)).freePortOrder
        (ScopeCode.forFin _) (blockPresentation hMGU h k hk).output).VariantMap
      (outputRawStar (stagedPart δ k).freePortOrder (ScopeCode.forFin _)
        (blockPartSolution hMGU h k hk).actualisation) where
  rays := (presentedDiagramOver (blockDiagram δ k hk)).freePortOrder.trans
    ((blockMap δ k hk).freePortBijection.trans (stagedPart δ k).freePortOrder.symm)
  permutation := VariablePermutation.identity
  maps i := by
    let q := (presentedDiagramOver (blockDiagram δ k hk)).freePortOrder.forward i
    have hray := (blockMap δ k hk).freeRayTerm q.val
      (((blockMap δ k hk).freePort_iff q.val).mp q.property) q.property
      (fun r hr => ⟨r.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ
        (DiagramOver.block_label_odd hk q.val.vertex)).symm, hr, rfl⟩)
    change Term.rename id (((blockPresentation hMGU h k hk).output q).toSource _) =
      ((blockPartSolution hMGU h k hk).actualisation ((stagedPart δ k).freePortOrder.forward
        ((stagedPart δ k).freePortOrder.backward
          ((blockMap δ k hk).freePortBijection.forward q)))).toSource _
    rw [(stagedPart δ k).freePortOrder.rightInv ((blockMap δ k hk).freePortBijection.forward q),
      Term.rename_id]
    exact congrArg (fun t => (ScopedTerm.subst
      (blockPresentation hMGU h k hk).solution.substitution t).toSource (ScopeCode.forFin _)) hray

/-- **The contracted star of a block**: the star of `Ex(Ψ)` at its class, at the occurrence
`2o + 1` of `Ψ′ ⊎ Ex(Ψ)`. -/
noncomputable def blockContracted (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    ContractedStar (stagedPart δ k) (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) where
  occurrence := (RawConstellation.disjointUnionOccurrences Ψ' _).backward
    (.inr (blockOcc hMGU h k hk))
  solution := blockPartSolution hMGU h k hk
  variant := (RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr Ψ' _ _)).trans
    ((blockVariant hMGU h k hk).trans (blockPartVariant hMGU h k hk))

/-- **The rays of a block's contracted star are its free ports, as the expansion numbers
them**: a position goes to the free port of the aligned diagram there (`execPort`), carried
to the block by its isomorphism. For M6: the correspondence between the rays of a
contracted star and the free ports of its block. -/
theorem blockContracted_port (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k)
    (z : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (blockContracted hMGU h k hk).occurrence).1) :
    (((blockContracted hMGU h k hk).variant.rays.trans
        (stagedPart δ k).freePortOrder).forward z).val =
      ((blockIso hMGU h k hk).freePortBijection.forward
        ((execPort hMGU (blockOcc hMGU h k hk)).forward
          ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr Ψ' _ _)).rays.forward
            z))).val := by
  let W := (blockIso hMGU h k hk).freePortBijection.forward
    ((execPort hMGU (blockOcc hMGU h k hk)).forward
      ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr Ψ' _ _)).rays.forward z))
  have h1 := (stagedPart δ k).freePortOrder.rightInv ((blockMap δ k hk).freePortBijection.forward
    ((presentedDiagramOver (blockDiagram δ k hk)).freePortOrder.forward
      ((presentedDiagramOver (blockDiagram δ k hk)).freePortOrder.backward W)))
  have h2 := (presentedDiagramOver (blockDiagram δ k hk)).freePortOrder.rightInv W
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2)

end BlockStars

/-! ### A vertex at a star of `Ψ′` contracts to that star -/

section SingletonStars

variable {σ : Signature} {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  (δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S)

/-- The label of the first vertex of a part. -/
noncomputable abbrev firstLabel (k : Fin (stagedParts δ).partCount) : Nat :=
  δ.presentation.map.vertex ((stagedParts δ).partVertex k ((stagedParts δ).firstLocal k))

variable {δ} in
theorem firstLabel_even {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) : firstLabel δ k % 2 = 0 :=
  DiagramOver.not_block_label hk _

variable {δ} in
/-- A part that is not a block has one vertex. -/
theorem singleton_local {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) (a : Fin ((stagedParts δ).partVertices k).length) :
    a = (stagedParts δ).firstLocal k :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq a.isLt (DiagramOver.not_block_vertexCount hk)))

/-- The occurrence of `Ψ′` at a part that is not a block: the star of its vertex. -/
noncomputable def singletonOcc {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    Ψ'.Occurrence :=
  ⟨firstLabel δ k / 2, by
    have hd : (Ψ'.disjointUnion Ψ (firstLabel δ k)).isSome := δ.presentation.map.vertexDefined _
    rwa [RawConstellation.disjointUnion_of_even Ψ' Ψ (firstLabel_even hk)] at hd⟩

/-- The ray at a position of that star, as a ray of `Ψ′ ⊎ Ψ` at the part's vertex. -/
noncomputable def singletonRay {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) (z : Fin (Ψ'.starAt (singletonOcc δ hk)).1) :
    IndexedRay (Ψ'.disjointUnion Ψ) (firstLabel δ k) :=
  (Ψ'.rayAt (singletonOcc δ hk) z).relabel
    (RawConstellation.disjointUnion_of_even Ψ' Ψ (firstLabel_even hk))

/-- Every position of that star is a free port of the part, which has no edge. -/
theorem singleton_free {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k)
    (z : Fin (Ψ'.starAt (singletonOcc δ hk)).1) :
    FreePort (stagedPart δ k) ⟨(stagedParts δ).firstLocal k, z.val⟩ :=
  ⟨portAvailable_of_ray _ _ (singletonRay δ hk z) rfl, fun ⟨e, _⟩ =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt (DiagramOver.not_block_edgeCount hk))⟩

private theorem singleton_position_lt {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) (p : {p // FreePort (stagedPart δ k) p}) :
    p.val.position < (Ψ'.starAt (singletonOcc δ hk)).1 := by
  obtain ⟨r, hr⟩ := (stagedPart δ k).rawRayAtAvailablePort p.val p.property.1
  let r' : IndexedRay (Ψ'.disjointUnion Ψ) (firstLabel δ k) :=
    r.castOcc (congrArg (fun a => δ.presentation.map.vertex ((stagedParts δ).partVertex k a))
      (singleton_local hk p.val.vertex))
  have hs : Ψ'.starAt (singletonOcc δ hk) = ⟨r'.count, r'.star⟩ :=
    Option.get_of_eq_some _
      ((RawConstellation.disjointUnion_of_even Ψ' Ψ (firstLabel_even hk)).symm.trans r'.found)
  rw [hs]
  rw [← hr]
  exact r.index.isLt

/-- **The ray positions of that star are the part's free ports.** For M6. -/
noncomputable def singletonPorts {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    IndexBijection (Fin (Ψ'.starAt (singletonOcc δ hk)).1) {p // FreePort (stagedPart δ k) p} where
  forward z := ⟨⟨(stagedParts δ).firstLocal k, z.val⟩, singleton_free δ hk z⟩
  backward p := ⟨p.val.position, singleton_position_lt δ hk p⟩
  leftInv _ := rfl
  rightInv p := Subtype.ext (RayPort.ext (singleton_local hk p.val.vertex).symm rfl)

/-- **The star of `Ψ′` at a part that is not a block is a variant of the part's output
star**, with no edge to solve (`PrincipalProblemSolution.ofNoEdges`): the same rays, at the
part's free ports, with the identity renaming, as the part has one vertex. -/
noncomputable def singletonVariant {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    (Ψ'.starAt (singletonOcc δ hk)).VariantMap
      (outputRawStar (stagedPart δ k).freePortOrder (ScopeCode.forFin _)
        (DiagramOver.PrincipalProblemSolution.ofNoEdges (stagedPart δ k)
          (DiagramOver.not_block_edgeCount hk)).actualisation) where
  rays := (singletonPorts δ hk).trans (stagedPart δ k).freePortOrder.symm
  permutation := VariablePermutation.identity
  maps z := by
    have hcode : ∀ t : Term σ,
        Term.rename ((ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode
          ((stagedParts δ).firstLocal k)) t = t := by
      intro t
      have h1 : (ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode
          ((stagedParts δ).firstLocal k) = id := funext fun x => by
        show (stagedPart δ k).graph.vertexCount * x + 0 = x
        rw [show (stagedPart δ k).graph.vertexCount = 1 from DiagramOver.not_block_vertexCount hk]
        omega
      rw [h1, Term.rename_id]
    have hfree : (stagedPart δ k).freeRayTerm ((singletonPorts δ hk).forward z) =
        ScopedTerm.fromTerm (ι := Fin (stagedPart δ k).graph.vertexCount)
          ((stagedParts δ).firstLocal k) (singletonRay δ hk z).value :=
      DiagramOver.freeRayTerm_witness (δ := stagedPart δ k)
        ⟨⟨(stagedParts δ).firstLocal k, z.val⟩, singletonRay δ hk z, rfl, singleton_free δ hk z⟩
    change Term.rename id ((Ψ'.starAt (singletonOcc δ hk)).2 z) =
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges (stagedPart δ k)
        (DiagramOver.not_block_edgeCount hk)).actualisation ((stagedPart δ k).freePortOrder.forward
          ((stagedPart δ k).freePortOrder.backward ((singletonPorts δ hk).forward z)))).toSource
        (ScopeCode.forFin _)
    rw [(stagedPart δ k).freePortOrder.rightInv ((singletonPorts δ hk).forward z), Term.rename_id,
      DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation (stagedPart δ k)
        (DiagramOver.not_block_edgeCount hk) ((singletonPorts δ hk).forward z), hfree,
      ScopedTerm.toSource_fromTerm (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)
        ((stagedParts δ).firstLocal k) (singletonRay δ hk z).value, hcode]
    rfl

/-- **The contracted star of a part that is not a block**: its own star of `Ψ′`, at the
occurrence `2i` of `Ψ′ ⊎ Ex(Ψ)`. -/
noncomputable def singletonContracted
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (stagedParts δ).partCount} (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    ContractedStar (stagedPart δ k) (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) where
  occurrence := (RawConstellation.disjointUnionOccurrences Ψ' _).backward (.inl (singletonOcc δ hk))
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges (stagedPart δ k)
    (DiagramOver.not_block_edgeCount hk)
  variant := (RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inl Ψ' _ _)).trans
    (singletonVariant δ hk)

end SingletonStars

/-! ### The contracted star of each part -/

section Stars

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)

/-- **The contracted star of part `k`**: for a block, the star of `Ex(Ψ)` at its class
(`blockContracted`); otherwise its own star of `Ψ′` (`singletonContracted`). For M6. -/
noncomputable def contractedStar (k : Fin (stagedParts δ).partCount) :
    ContractedStar (stagedPart δ k) (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) :=
  if hk : (presentedDiagramOver δ).IsBlock k then blockContracted hMGU h k hk
  else singletonContracted δ hMGU hk

theorem contractedStar_of_block {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    contractedStar hMGU h k = blockContracted hMGU h k hk :=
  dite_eq_left hk

theorem contractedStar_of_not_block {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    contractedStar hMGU h k = singletonContracted δ hMGU hk :=
  dite_eq_right hk

/-- **The ray positions of a contracted star are the free ports of its part.** For M6. -/
noncomputable def contractedPort (k : Fin (stagedParts δ).partCount) :
    IndexBijection (Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) {p // FreePort (stagedPart δ k) p} :=
  (contractedStar hMGU h k).variant.rays.trans (stagedPart δ k).freePortOrder

/-- **The ray at a position, renamed by the variant, is the free ray of the part there with
the part's principal solution substituted.** For M6. -/
theorem contractedPort_value (k : Fin (stagedParts δ).partCount)
    (z : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) :
    Term.rename (contractedStar hMGU h k).variant.permutation.forward
        (((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h k).occurrence).2 z) =
      Term.subst (fun x => ((contractedStar hMGU h k).solution.substitution
          ((contractedPort hMGU h k).forward z).val.vertex x).toSource (ScopeCode.forFin _))
        ((stagedPart δ k).freeRay ((contractedPort hMGU h k).forward z)).value :=
  ((contractedStar hMGU h k).variant.maps z).trans
    (SourceDualDescent.toSource_subst_fromTerm _ _ _ _)

end Stars

/-! ### The ends of the links -/

section Links

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)

/-- The vertex of `δ` at an end of link `j`: its source end (`true`) or its target end
(`false`). -/
noncomputable abbrev linkEndVertex (j : Fin (stagedParts δ).links.length) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source ((stagedParts δ).linkAt j))
    (δ.presentation.graph.target ((stagedParts δ).linkAt j))

/-- The ray of `δ` at an end of a link, at its vertex. -/
noncomputable def linkEndRay (j : Fin (stagedParts δ).links.length) :
    (b : Bool) → IndexedRay (Ψ'.disjointUnion Ψ) (δ.presentation.map.vertex (linkEndVertex j b))
  | true => (δ.presentation.map.edge ((stagedParts δ).linkAt j)).left.castOcc
      (δ.presentation.map.preservesSource _)
  | false => (δ.presentation.map.edge ((stagedParts δ).linkAt j)).right.castOcc
      (δ.presentation.map.preservesTarget _)

/-- The port of `δ` at an end of a link. -/
theorem linkEndPort (j : Fin (stagedParts δ).links.length) (b : Bool) :
    cond b (δ.presentation.leftPort ((stagedParts δ).linkAt j))
        (δ.presentation.rightPort ((stagedParts δ).linkAt j)) =
      ⟨linkEndVertex j b, (linkEndRay j b).index.val⟩ := by
  cases b <;> rfl

/-- The part at an end of a link. -/
noncomputable abbrev linkEndPart (j : Fin (stagedParts δ).links.length) (b : Bool) :
    Fin (stagedParts δ).partCount :=
  (stagedParts δ).partOf (linkEndVertex j b)

/-- The port of a part at an end of a link. -/
noncomputable def linkEndLocal (j : Fin (stagedParts δ).links.length) (b : Bool) :
    RayPort ((stagedParts δ).partGraph (linkEndPart j b)) :=
  ⟨(stagedParts δ).localVertex (linkEndVertex j b), (linkEndRay j b).index.val⟩

/-- Lifted to `δ`, it is the end's port. -/
theorem liftPort_linkEndLocal (j : Fin (stagedParts δ).links.length) (b : Bool) :
    (stagedParts δ).liftPort (linkEndPart j b) (linkEndLocal j b) =
      cond b (δ.presentation.leftPort ((stagedParts δ).linkAt j))
        (δ.presentation.rightPort ((stagedParts δ).linkAt j)) :=
  (show (stagedParts δ).liftPort (linkEndPart j b) (linkEndLocal j b) =
      ⟨linkEndVertex j b, (linkEndRay j b).index.val⟩ from
    RayPort.ext ((stagedParts δ).partVertex_localVertex _) rfl).trans (linkEndPort j b).symm

/-- The link uses the end's port. -/
theorem linkAt_usedBy (j : Fin (stagedParts δ).links.length) (b : Bool) :
    PortUsedBy (presentedDiagramOver δ)
      (cond b (δ.presentation.leftPort ((stagedParts δ).linkAt j))
        (δ.presentation.rightPort ((stagedParts δ).linkAt j)))
      ((stagedParts δ).linkAt j) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

include h in
/-- **An end of a link is a free port of its part**: it is available, and only the link
uses it, by ray-injectivity, and the link is not an edge of a part. -/
theorem linkEndLocal_free (j : Fin (stagedParts δ).links.length) (b : Bool) :
    FreePort (stagedPart δ (linkEndPart j b)) (linkEndLocal j b) := by
  refine ((stagedParts δ).decompositionPart_freePort_iff _ _).mpr ⟨?_, ?_⟩
  · rw [liftPort_linkEndLocal, linkEndPort]
    exact portAvailable_of_ray _ _ (linkEndRay j b) rfl
  · intro e he
    rw [liftPort_linkEndLocal] at he
    have heq : e = (stagedParts δ).linkAt j := h.rayInjective _ e _ he (linkAt_usedBy j b)
    rw [heq]
    exact (stagedParts δ).not_partEdge_linkAt j

/-- The free port of a part at an end of a link. -/
noncomputable abbrev linkEndFree (j : Fin (stagedParts δ).links.length) (b : Bool) :
    {p // FreePort (stagedPart δ (linkEndPart j b)) p} :=
  ⟨linkEndLocal j b, linkEndLocal_free h j b⟩

/-- The position of an end of a link in the contracted star of its part. For M6. -/
noncomputable def linkEndPos (j : Fin (stagedParts δ).links.length) (b : Bool) :
    Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h (linkEndPart j b)).occurrence).1 :=
  (contractedPort hMGU h (linkEndPart j b)).backward (linkEndFree h j b)

/-- The ray of `δ` at an end of a link, at its part's vertex. -/
noncomputable def linkEndSource (j : Fin (stagedParts δ).links.length) (b : Bool) :
    IndexedRay (Ψ'.disjointUnion Ψ)
      ((stagedPart δ (linkEndPart j b)).diagram.presentation.map.vertex
        (linkEndLocal j b).vertex) :=
  (linkEndRay j b).castOcc
    (congrArg δ.presentation.map.vertex ((stagedParts δ).partVertex_localVertex _).symm)

/-- The free ray at an end of a link is the link's ray there. -/
theorem freeRay_linkEnd (j : Fin (stagedParts δ).links.length) (b : Bool) :
    ((stagedPart δ (linkEndPart j b)).freeRay (linkEndFree h j b)).value =
      (linkEndRay j b).value :=
  IndexedRay.value_eq_of_position _ (linkEndSource j b)
    (((stagedPart δ (linkEndPart j b)).freeRay_index (linkEndFree h j b)).trans rfl)

/-- **The ray of `Ψ′ ⊎ Ex(Ψ)` at an end of a link is the link's ray there**, with the part's
principal solution substituted, as plain terms, and renamed back by the variant. -/
theorem linkEnd_value_subst (j : Fin (stagedParts δ).links.length) (b : Bool) :
    ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _ (linkEndPos hMGU h j b)).value =
      Term.rename (contractedStar hMGU h (linkEndPart j b)).variant.permutation.backward
        (Term.subst (fun x => ((contractedStar hMGU h (linkEndPart j b)).solution.substitution
          (linkEndLocal j b).vertex x).toSource (ScopeCode.forFin _)) (linkEndRay j b).value) := by
  have hv := contractedPort_value hMGU h (linkEndPart j b) (linkEndPos hMGU h j b)
  have hp : (contractedPort hMGU h (linkEndPart j b)).forward (linkEndPos hMGU h j b) =
      linkEndFree h j b :=
    (contractedPort hMGU h (linkEndPart j b)).rightInv _
  rw [hp, freeRay_linkEnd] at hv
  exact (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _) hv)

/-- Without colours, the same: the link's ray without colours, tagged at its part's vertex,
under the part's principal solution, reified and renamed back. -/
theorem linkEnd_underlying (j : Fin (stagedParts δ).links.length) (b : Bool) :
    Term.underlying ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
        (linkEndPos hMGU h j b)).value =
      Term.rename (contractedStar hMGU h (linkEndPart j b)).variant.permutation.backward
        ((ScopedTerm.subst (contractedStar hMGU h (linkEndPart j b)).solution.substitution
          (ScopedTerm.fromTerm (ι := Fin (stagedPart δ (linkEndPart j b)).graph.vertexCount)
            (linkEndLocal j b).vertex (Term.underlying (linkEndRay j b).value))).toSource
          (ScopeCode.forFin _)) := by
  let u := (contractedStar hMGU h (linkEndPart j b)).solution
  let c := ScopeCode.forFin (stagedPart δ (linkEndPart j b)).graph.vertexCount
  let a : Fin (stagedPart δ (linkEndPart j b)).graph.vertexCount := (linkEndLocal j b).vertex
  let r := (linkEndRay j b).value
  have hray := (linkEnd_value_subst hMGU h j b).trans (congrArg
    (Term.rename (contractedStar hMGU h (linkEndPart j b)).variant.permutation.backward)
    (SourceDualDescent.toSource_subst_fromTerm c u.substitution a r).symm)
  exact (congrArg Term.underlying hray).trans ((Term.underlying_rename _ _).trans
    (congrArg (Term.rename _) ((ScopedTerm.toSource_underlying c _).trans
      (congrArg (ScopedTerm.toSource c)
        ((ScopedTerm.underlying_subst_plain _ u.plain_substitution _).trans
          (congrArg (ScopedTerm.subst u.substitution)
            (ScopedTerm.fromTerm_underlying a r).symm))))))

/-- The rays of `δ` at the two ends of a link are dual. -/
theorem linkEnd_dual (j : Fin (stagedParts δ).links.length) :
    Dual S (linkEndRay j true).value (linkEndRay j false).value :=
  (δ.presentation.map.edge ((stagedParts δ).linkAt j)).dual

end Links

/-! ### One solution at every link -/

section Solutions

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)

/-- **A solution of `δ`, carried to the contracted stars.** A solution `θ` of `δ`, followed by
`κ` into a finite scope and moved to a part, solves the part's equations, so it factors
through the part's principal solution
(`ScopedEquation.PrincipalFamilySolution.factor_substAcross`); the factors, read through the
variants of the contracted stars, give `τ`. A term `t` at vertex `a` of part `k`, under the
part's principal solution, reified, renamed back by the variant and tagged at `k`, goes under
`τ` to `t` at the vertex of `δ`, under `θ` and `κ`. -/
theorem exists_contractedSolution
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n)) :
    ∃ τ : Fin (stagedParts δ).partCount → Nat → ScopedTerm σ (Fin n),
      ∀ (k : Fin (stagedParts δ).partCount) (a : Fin (stagedPart δ k).graph.vertexCount)
        (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (contractedStar hMGU h k).variant.permutation.backward
            ((ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm ((stagedParts δ).partVertex k a) t)) := by
  let ζ : (k : Fin (stagedParts δ).partCount) → Fin (stagedPart δ k).graph.vertexCount →
      Nat → ScopedTerm σ (Fin n) :=
    fun k a x => ScopedTerm.substAcross κ (θ ((stagedParts δ).partVertex k a) x)
  -- `ζ k` solves part `k`'s equations.
  have hζ : ∀ k (f : Fin (stagedPart δ k).graph.edgeCount),
      ScopedTerm.substAcross (ζ k) ((stagedPart δ k).underlyingEquation f).lhs =
        ScopedTerm.substAcross (ζ k) ((stagedPart δ k).underlyingEquation f).rhs := by
    intro k f
    let e := (stagedParts δ).partEdgeAt k f
    let L := Term.underlying (δ.presentation.map.edge e).left.value
    let R := Term.underlying (δ.presentation.map.edge e).right.value
    exact ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        ((stagedParts δ).partVertex_source k f))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) R).trans
          (congrArg
            (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R)))
            ((stagedParts δ).partVertex_target k f))).symm)
  -- It factors through the part's principal solution.
  have hfactor : ∀ k, ∃ ρ : Fin (stagedPart δ k).graph.vertexCount → Nat → ScopedTerm σ (Fin n),
      ∀ v x, ζ k v x =
        ScopedTerm.substAcross ρ ((contractedStar hMGU h k).solution.substitution v x) :=
    fun k => (contractedStar hMGU h k).solution.factor_substAcross ((stagedParts δ).firstLocal k)
      (ζ k) (hζ k)
  let ρ := fun k => Classical.choose (hfactor k)
  have hρ : ∀ k v x, ζ k v x =
      ScopedTerm.substAcross (ρ k) ((contractedStar hMGU h k).solution.substitution v x) :=
    fun k => Classical.choose_spec (hfactor k)
  -- The factors, read through the variants.
  let dec := fun k (z : Nat) => ScopeCode.forFinDecode (stagedPart δ k).graph.vertexCount
    ((stagedParts δ).partVertices_length_pos k)
    ((contractedStar hMGU h k).variant.permutation.forward z)
  let τ : Fin (stagedParts δ).partCount → Nat → ScopedTerm σ (Fin n) := fun k z =>
    ρ k (dec k z).1 (dec k z).2
  refine ⟨τ, fun k a t => ?_⟩
  have hfun : (fun (b : Fin (stagedPart δ k).graph.vertexCount) y =>
      τ k ((contractedStar hMGU h k).variant.permutation.backward
        ((ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode b y))) = ρ k := by
    funext b y
    show ρ k (ScopeCode.forFinDecode (stagedPart δ k).graph.vertexCount
          ((stagedParts δ).partVertices_length_pos k)
          ((contractedStar hMGU h k).variant.permutation.forward
            ((contractedStar hMGU h k).variant.permutation.backward
              ((ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode b y)))).1
        (ScopeCode.forFinDecode (stagedPart δ k).graph.vertexCount
          ((stagedParts δ).partVertices_length_pos k)
          ((contractedStar hMGU h k).variant.permutation.forward
            ((contractedStar hMGU h k).variant.permutation.backward
              ((ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode b y)))).2 = ρ k b y
    rw [(contractedStar hMGU h k).variant.permutation.rightInv,
      ScopeCode.forFinDecode_encode (stagedPart δ k).graph.vertexCount
        ((stagedParts δ).partVertices_length_pos k)]
  have hfun' : (fun v x => ScopedTerm.substAcross (ρ k)
      ((contractedStar hMGU h k).solution.substitution v x)) = ζ k := by
    funext v x
    exact (hρ k v x).symm
  rw [ScopedTerm.substAcross_fromTerm_rename_toSource, hfun, ScopedTerm.substAcross_comp, hfun']
  exact ScopedTerm.substAcross_fromTerm_of_eq (ζ k) a θ ((stagedParts δ).partVertex k a) κ
    (fun _ => rfl) t

/-- **The carried solution solves every link**: a family `τ` with the property of
`exists_contractedSolution`, for a solution `θ` of `δ`, unifies the underlying rays of
`Ψ′ ⊎ Ex(Ψ)` at the two ends of every link (`linkEnd_underlying`), in any finite scope. -/
theorem contractedSolution_solves
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n))
    (τ : Fin (stagedParts δ).partCount → Nat → ScopedTerm σ (Fin n))
    (hτ : ∀ (k : Fin (stagedParts δ).partCount) (a : Fin (stagedPart δ k).graph.vertexCount)
        (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (contractedStar hMGU h k).variant.permutation.backward
            ((ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm ((stagedParts δ).partVertex k a) t)))
    (j : Fin (stagedParts δ).links.length) :
    ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart j true) (Term.underlying
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
          (linkEndPos hMGU h j true)).value)) =
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart j false) (Term.underlying
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
          (linkEndPos hMGU h j false)).value)) := by
  have side : ∀ b : Bool,
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart j b) (Term.underlying
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
          (linkEndPos hMGU h j b)).value)) =
        ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm (linkEndVertex j b)
          (Term.underlying (linkEndRay j b).value))) := fun b =>
    (congrArg (fun T => ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart j b) T))
      (linkEnd_underlying hMGU h j b)).trans
      ((hτ (linkEndPart j b) (linkEndLocal j b).vertex
        (Term.underlying (linkEndRay j b).value)).trans
        (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ
          (ScopedTerm.fromTerm v (Term.underlying (linkEndRay j b).value))))
          ((stagedParts δ).partVertex_localVertex _)))
  exact (side true).trans ((congrArg (ScopedTerm.substAcross κ)
    (hθ ((stagedParts δ).linkAt j))).trans (side false).symm)

/-- **One solution at every link**: a solution of `δ`, carried to the contracted stars
(`exists_contractedSolution`), unifies the underlying rays at the two ends of every link
(`contractedSolution_solves`). -/
theorem exists_linkSolution :
    ∃ τ : Fin (stagedParts δ).partCount → Nat → ScopedTerm σ (Fin (stagedParts δ).partCount),
      ∀ j : Fin (stagedParts δ).links.length,
        ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart j true) (Term.underlying
            ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
              (linkEndPos hMGU h j true)).value)) =
          ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart j false) (Term.underlying
            ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
              (linkEndPos hMGU h j false)).value)) := by
  obtain ⟨θ, hθ⟩ := h.correct
  have hm : 0 < (stagedParts δ).partCount :=
    ((stagedParts δ).decompositionData_skeleton_connected fun _ _ hs => hs).1
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (stagedParts δ).partCount) := fun _ y => .var ⟨0, hm⟩ y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution hMGU h θ hθ κ
  exact ⟨τ, fun j => (ScopedTerm.substAcross_sameScope τ _).symm.trans
    ((contractedSolution_solves hMGU h θ hθ κ τ hτ j).trans
      (ScopedTerm.substAcross_sameScope τ _))⟩

/-- **The rays of `Ψ′ ⊎ Ex(Ψ)` at the two ends of a link are dual**, with `Ψ′ ⊎ Ψ` objective:
they are plain instances of the link's rays, renamed (`linkEnd_value_subst`), which are a
colour and its opposite applied to plain arguments (`ObjectiveRay.dual_prefix`), and one
solution unifies their underlying terms (`exists_linkSolution`,
`dual_prefix_of_erased_instances`). -/
theorem contractionEdge_dual (hobj : (Ψ'.disjointUnion Ψ).Objective)
    (j : Fin (stagedParts δ).links.length) :
    Dual S ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
        (linkEndPos hMGU h j true)).value
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
        (linkEndPos hMGU h j false)).value := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution hMGU h
  obtain ⟨pol, f, hf, u, v, hu, hv, hpu, hpv, hp, hn⟩ :=
    ObjectiveRay.dual_prefix (hobj (linkEndRay j true)) (hobj (linkEndRay j false)) (linkEnd_dual j)
  have hlink := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) (hτ j)
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm,
    linkEnd_value_subst hMGU h j true, linkEnd_value_subst hMGU h j false, hu, hv] at hlink
  rw [linkEnd_value_subst hMGU h j true, linkEnd_value_subst hMGU h j false, hu, hv]
  refine dual_prefix_of_erased_instances S pol f hf _ _ ?_ ?_ hp hn _ _ hlink
  · exact fun i => ((hpu i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _
        ((contractedStar hMGU h _).solution.plain_substitution _ x)).rename _
  · exact fun i => ((hpv i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _
        ((contractedStar hMGU h _).solution.plain_substitution _ x)).rename _

end Solutions

/-! ### The contraction -/

section Contraction

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
  (hobj : (Ψ'.disjointUnion Ψ).Objective)

/-- The edge of the contraction at a link. -/
noncomputable def contractionEdge (j : Fin (stagedParts δ).links.length) :
    DependencyEdge (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S where
  source := (contractedStar hMGU h (linkEndPart j true)).occurrence.val
  target := (contractedStar hMGU h (linkEndPart j false)).occurrence.val
  left := (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _ (linkEndPos hMGU h j true)
  right := (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
    (linkEndPos hMGU h j false)
  dual := contractionEdge_dual hMGU h hobj j

/-- The skeleton of the decomposition: one vertex per part, one edge per link. -/
noncomputable abbrev contractionGraph : FiniteMultigraph :=
  ((stagedParts δ).decompositionData fun _ _ hs => hs).skeleton

/-- **The contraction's map into `Ψ′ ⊎ Ex(Ψ)`**: each part to the occurrence of its
contracted star, each link to its edge. -/
noncomputable def contractionHomomorphism :
    GraphHomomorphism (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
      (contractionGraph (δ := δ)) where
  vertex k := (contractedStar hMGU h k).occurrence.val
  vertexDefined k := (contractedStar hMGU h k).occurrence.property
  edge j := contractionEdge hMGU h hobj j
  preservesSource _ := rfl
  preservesTarget _ := rfl

/-- The contraction's presentation. -/
noncomputable def contractionDiagramPresentation :
    DiagramPresentation (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S :=
  ⟨contractionGraph (δ := δ), contractionHomomorphism hMGU h hobj⟩

/-- The ports of the contraction at the ends of a link: the positions of the link's ends in
the contracted stars of their parts. For M6. -/
theorem contraction_port (j : Fin (stagedParts δ).links.length) (b : Bool) :
    cond b ((contractionDiagramPresentation hMGU h hobj).leftPort j)
        ((contractionDiagramPresentation hMGU h hobj).rightPort j) =
      ⟨linkEndPart j b, (linkEndPos hMGU h j b).val⟩ := by
  cases b <;> rfl

/-- The port of `δ` at a position of a contracted star: the free port of the part that the
position corresponds to (`contractedPort`), lifted to `δ`. -/
noncomputable def positionOrigin (k : Fin (stagedParts δ).partCount)
    (z : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) :
    RayPort δ.presentation.graph :=
  (stagedParts δ).liftPort k ((contractedPort hMGU h k).forward z).val

/-- **The port of `δ` a port of the contraction comes from**: `positionOrigin` at the
positions of the contracted star, and a dummy port at the first vertex of the part
elsewhere. For M6. -/
noncomputable def portOrigin (k : Fin (stagedParts δ).partCount) (z : Nat) :
    RayPort δ.presentation.graph :=
  if hz : z < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1 then
    positionOrigin hMGU h k ⟨z, hz⟩
  else ⟨(stagedParts δ).partVertex k ((stagedParts δ).firstLocal k), z⟩

/-- At a position of the contracted star, `portOrigin` is `positionOrigin`. -/
theorem portOrigin_of_lt (k : Fin (stagedParts δ).partCount) {z : Nat}
    (hz : z < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) :
    portOrigin hMGU h k z = positionOrigin hMGU h k ⟨z, hz⟩ := by
  unfold portOrigin
  exact dite_eq_left hz

/-- The port of `δ` an end of a link of the contraction comes from is the link's end. For
M6. -/
theorem portOrigin_linkEnd (j : Fin (stagedParts δ).links.length) (b : Bool) :
    portOrigin hMGU h (linkEndPart j b) (linkEndPos hMGU h j b).val =
      cond b (δ.presentation.leftPort ((stagedParts δ).linkAt j))
        (δ.presentation.rightPort ((stagedParts δ).linkAt j)) := by
  unfold portOrigin
  rw [dite_eq_left (linkEndPos hMGU h j b).isLt]
  exact (congrArg (fun q : {p // FreePort (stagedPart δ (linkEndPart j b)) p} =>
      (stagedParts δ).liftPort (linkEndPart j b) q.val)
    ((contractedPort hMGU h (linkEndPart j b)).rightInv (linkEndFree h j b))).trans
    (liftPort_linkEndLocal j b)

/-- **No two ends of links of the contraction are at one port**, as `δ` is ray-injective. -/
theorem contraction_ends_distinct (j : Fin (stagedParts δ).links.length) (b : Bool)
    (j' : Fin (stagedParts δ).links.length) (b' : Bool)
    (heq : cond b ((contractionDiagramPresentation hMGU h hobj).leftPort j)
        ((contractionDiagramPresentation hMGU h hobj).rightPort j) =
      cond b' ((contractionDiagramPresentation hMGU h hobj).leftPort j')
        ((contractionDiagramPresentation hMGU h hobj).rightPort j')) :
    j = j' ∧ b = b' := by
  rw [contraction_port, contraction_port] at heq
  have ho := congrArg (fun q : RayPort (contractionGraph (δ := δ)) =>
    portOrigin hMGU h q.vertex q.position) heq
  simp only at ho
  rw [portOrigin_linkEnd, portOrigin_linkEnd] at ho
  have hj : (stagedParts δ).linkAt j = (stagedParts δ).linkAt j' :=
    h.rayInjective _ _ _ (linkAt_usedBy j b) (ho ▸ linkAt_usedBy j' b')
  have hj' := (stagedParts δ).linkAt_injective hj
  subst hj'
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd ho.symm (δ.rayLinksSimple.1 _)
  · exact absurd ho (δ.rayLinksSimple.1 _)
  · rfl

/-- **The contraction's ray links are simple**: no two ends of links share a port. -/
theorem contraction_simple : SimpleRayLinks (contractionDiagramPresentation hMGU h hobj) := by
  constructor
  · intro j hj
    exact absurd (contraction_ends_distinct hMGU h hobj j true j false hj).2 (by decide)
  · intro j j' hne hlink
    rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (contraction_ends_distinct hMGU h hobj j true j' true h1).1
    · exact hne (contraction_ends_distinct hMGU h hobj j true j' false h1).1

/-- **The contraction**, presented on `Ψ′ ⊎ Ex(Ψ)`: one vertex per part, at the occurrence
of its contracted star (`contractedStar`), and one edge per link, between the positions of
the link's ends (`linkEndPos`). For M6: its graph is the skeleton of the decomposition. -/
noncomputable def contraction :
    PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S where
  presentation := contractionDiagramPresentation hMGU h hobj
  connected := (stagedParts δ).decompositionData_skeleton_connected _
  rayLinksSimple := contraction_simple hMGU h hobj

/-- **The contraction is ray-injective.** -/
theorem contraction_rayInjective :
    DiagramRayInjective (presentedDiagramOver (contraction hMGU h hobj)) := by
  intro p e f he hf
  have key : ∀ e' : Fin (stagedParts δ).links.length,
      PortUsedBy (presentedDiagramOver (contraction hMGU h hobj)) p e' →
        ∃ b, cond b ((contractionDiagramPresentation hMGU h hobj).leftPort e')
          ((contractionDiagramPresentation hMGU h hobj).rightPort e') = p := by
    intro e' he'
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b, hb⟩ := key e he
  obtain ⟨b', hb'⟩ := key f hf
  exact (contraction_ends_distinct hMGU h hobj e b f b' (hb.trans hb'.symm)).1

/-- **The contraction is correct**: the substitution of `exists_linkSolution` solves its
equations, one at each link. -/
theorem contraction_correct : (presentedDiagramOver (contraction hMGU h hobj)).correct2022 := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution hMGU h
  exact ⟨τ, hτ⟩

end Contraction

/-! ### Saturation -/

section Saturation

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A ray of `Ψ′ ⊎ Ex(Ψ)` is a renamed plain instance of a ray of `Ψ′ ⊎ Ψ`**: a ray of
`Ψ′` is a ray of `Ψ′ ⊎ Ψ` at the same label; a ray of `Ex(Ψ)` is a renamed plain instance
of a free ray of a class of `Ψ` (`rayInjectiveExecutionRaw_ray`), a ray of `Ψ` renamed,
at an odd label of `Ψ′ ⊎ Ψ`. -/
theorem stagedRay_instance {j : Nat}
    (r : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) j) :
    ∃ (j' : Nat) (r' : IndexedRay (Ψ'.disjointUnion Ψ) j') (ρ : VariablePermutation)
      (μ : Nat → Term σ), (∀ x, PlainTerm (μ x)) ∧
        Term.rename ρ.forward r.value = Term.subst μ r'.value := by
  rcases Nat.mod_two_eq_zero_or_one j with he | ho
  · refine ⟨j, r.relabel ((RawConstellation.disjointUnion_of_even Ψ' Ψ he).trans
      (RawConstellation.disjointUnion_of_even Ψ' (rayInjectiveExecutionRaw hMGU Ψ S) he).symm),
      VariablePermutation.identity, fun x => .var x, fun x => PlainTerm.var x, ?_⟩
    exact (Term.rename_id _).trans (Term.subst_var _).symm
  · obtain ⟨_, P₂, p₂, r₂, _, ρ₂, μ₂, hμ₂, h₂⟩ := rayInjectiveExecutionRaw_ray hMGU
      (r.relabel (RawConstellation.disjointUnion_of_odd Ψ'
        (rayInjectiveExecutionRaw hMGU Ψ S) ho).symm)
    obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming P₂.diagram.raw Ψ).mp P₂.diagram.identifies
    let i := P₂.diagram.diagram.presentation.map.vertex p₂.val.vertex
    let r' : IndexedRay Ψ i :=
      { count := r₂.count
        star := renameStar (ρ i).forward r₂.star
        found := (congrFun hρ i).symm.trans (r₂.rename P₂.diagram.raw ρ).found
        index := r₂.index }
    have hlab : (Ψ'.disjointUnion Ψ) (2 * i + 1) = Ψ i :=
      (RawConstellation.disjointUnion_of_odd Ψ' Ψ (by omega)).trans (congrArg Ψ (by omega))
    refine ⟨2 * i + 1, r'.relabel hlab, ρ₂, fun x => μ₂ ((ρ i).backward x), fun x => hμ₂ _, ?_⟩
    exact h₂.trans
      ((congrArg (Term.subst μ₂) (Term.rename_backward_forward (ρ i) r₂.value).symm).trans
        (Term.subst_rename _ (ρ i).backward μ₂))

variable {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
  (hobj : (Ψ'.disjointUnion Ψ).Objective)

/-- **`portOrigin` tells the ports of the contraction apart**: positions of the contracted
stars go to distinct ports of `δ`. For M6. -/
theorem portOrigin_injective {k k' : Fin (stagedParts δ).partCount} {z z' : Nat}
    (hz : z < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1)
    (hz' : z' < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k').occurrence).1)
    (heq : portOrigin hMGU h k z = portOrigin hMGU h k' z') : k = k' ∧ z = z' := by
  unfold portOrigin at heq
  rw [dite_eq_left hz, dite_eq_left hz'] at heq
  have hk : k = k' := by
    have hv :=
      congrArg (fun P : RayPort δ.presentation.graph => (stagedParts δ).partOf P.vertex) heq
    exact ((stagedParts δ).partOf_partVertex k _).symm.trans
      (hv.trans ((stagedParts δ).partOf_partVertex k' _))
  subst hk
  have hq := (stagedParts δ).liftPort_injective k heq
  have hq' := (contractedPort hMGU h k).forward_injective (Subtype.ext hq)
  exact ⟨rfl, congrArg Fin.val hq'⟩

/-- **The port of `δ` behind a position of a contracted star is free** when no link of the
contraction ends there: it is available, the part's free port being so; no edge of a part
uses it, the part's port being free; and a link of `δ` using it would end at that position
of the contraction (`portOrigin_linkEnd`, `portOrigin_injective`). -/
theorem positionOrigin_free (k : Fin (stagedParts δ).partCount) (z : Nat)
    (hz : z < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1)
    (hnotinc : ¬ PortIncident (presentedDiagramOver (contraction hMGU h hobj)) ⟨k, z⟩) :
    FreePort (presentedDiagramOver δ) (positionOrigin (δ := δ) hMGU h k ⟨z, hz⟩) := by
  let fp := (contractedPort hMGU h k).forward ⟨z, hz⟩
  have hnopart := (((stagedParts δ).decompositionPart_freePort_iff k fp.val).mp fp.property).2
  refine ⟨portAvailable_of_ray _ _ ((stagedPart δ k).freeRay fp)
    ((stagedPart δ k).freeRay_index fp), ?_⟩
  rintro ⟨e', he'⟩
  have hmem : e' ∈ (stagedParts δ).links := (stagedParts δ).mem_links.mpr (hnopart e' he')
  let j' := (stagedParts δ).linkNumbering.backward ⟨e', hmem⟩
  have hj' : (stagedParts δ).linkAt j' = e' := (stagedParts δ).linkAt_backward e' hmem
  have hend : ∃ b', cond b' (δ.presentation.leftPort ((stagedParts δ).linkAt j'))
      (δ.presentation.rightPort ((stagedParts δ).linkAt j')) =
        positionOrigin hMGU h k ⟨z, hz⟩ := by
    rw [hj']
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b', hb'⟩ := hend
  have ho := (portOrigin_linkEnd hMGU h j' b').trans
    (hb'.trans (portOrigin_of_lt hMGU h k hz).symm)
  obtain ⟨hk', hz'⟩ := portOrigin_injective hMGU h (linkEndPos hMGU h j' b').isLt hz ho
  apply hnotinc
  refine ⟨j', ?_⟩
  have hport := contraction_port hMGU h hobj j' b'
  cases b'
  · exact Or.inr (hport.trans (RayPort.ext hk' hz'))
  · exact Or.inl (hport.trans (RayPort.ext hk' hz'))

/-- A ray of `Ψ′ ⊎ Ex(Ψ)` at a port of the contraction where no link ends, linked to some
ray, contradicts the saturation of `δ`: the free ray of the part it actualises is linked, in
`Ψ′ ⊎ Ψ`, to the ray of which the other one is an instance (`stagedRay_instance`). -/
private theorem contraction_not_linkable (k : Fin (stagedParts δ).partCount)
    (z : Nat) (hnotinc : ¬ PortIncident (presentedDiagramOver (contraction hMGU h hobj)) ⟨k, z⟩)
    (near : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))
      (contractedStar hMGU h k).occurrence.val)
    (hnear : near.index.val = z) {j₂ : Nat}
    (far : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) j₂) (out : Bool)
    (hdual : cond out (Dual S near.value far.value) (Dual S far.value near.value)) : False := by
  let zz : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1 := near.position
  have hzz : zz.val = z := hnear
  let fp := (contractedPort hMGU h k).forward zz
  have hnearval : Term.rename (contractedStar hMGU h k).variant.permutation.forward near.value =
      Term.subst (fun x =>
          ((contractedStar hMGU h k).solution.substitution fp.val.vertex x).toSource
            (ScopeCode.forFin _))
        ((stagedPart δ k).freeRay fp).value := by
    rw [IndexedRay.value_eq near]
    exact contractedPort_value hMGU h k zz
  have hμ : ∀ x, PlainTerm
      (((contractedStar hMGU h k).solution.substitution fp.val.vertex x).toSource
        (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)) :=
    fun x => PlainScopedTerm.toSource _ ((contractedStar hMGU h k).solution.plain_substitution _ x)
  obtain ⟨j₃, far', ρ₂, μ₂, hμ₂, h₂⟩ := stagedRay_instance hMGU far
  -- The port of `δ`, free since no link of the contraction ends here.
  let Pt := (stagedParts δ).liftPort k fp.val
  have hfree : FreePort (presentedDiagramOver δ) Pt :=
    positionOrigin_free hMGU h hobj k zz.val zz.isLt (by rw [hzz]; exact hnotinc)
  -- The free ray there is linked to the ray `far'`, in `Ψ′ ⊎ Ψ`.
  apply (rayInjectiveSaturated_iff_freePort_not_linkable _ h.rayInjective).mp h.saturated Pt hfree
  cases out with
  | true =>
      have hd1 := dual_rename S _ _ (contractedStar hMGU h k).variant.permutation ρ₂ hdual
      rw [hnearval, h₂] at hd1
      have hd2 := SourceDualDescent.dual_of_subst S _ _ _ _
        (HasSelectedColour.of_subst_plain hμ hd1.1) (HasSelectedColour.of_subst_plain hμ₂ hd1.2.1)
        hd1
      exact ⟨true,
        { source := δ.presentation.map.vertex Pt.vertex, target := j₃,
          left := (stagedPart δ k).freeRay fp, right := far', dual := hd2 },
        rfl, (stagedPart δ k).freeRay_index fp⟩
  | false =>
      have hd1 := dual_rename S _ _ ρ₂ (contractedStar hMGU h k).variant.permutation hdual
      rw [hnearval, h₂] at hd1
      have hd2 := SourceDualDescent.dual_of_subst S _ _ _ _
        (HasSelectedColour.of_subst_plain hμ₂ hd1.1) (HasSelectedColour.of_subst_plain hμ hd1.2.1)
        hd1
      exact ⟨false,
        { source := j₃, target := δ.presentation.map.vertex Pt.vertex,
          left := far', right := (stagedPart δ k).freeRay fp, dual := hd2 },
        rfl, (stagedPart δ k).freeRay_index fp⟩

/-- **The contraction is saturated**: no free port of it can be linked
(`rayInjectiveSaturated_of_not_linkable`), since a link there gives one at a free port of
`δ` (`contraction_not_linkable`). (Sep) is not needed here: it enters through the blocks'
saturation (`blockDiagram_saturated`). -/
theorem contraction_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (contraction hMGU h hobj)),
      contraction_rayInjective hMGU h hobj⟩ : RayInjectiveDiagram _ S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨k, z⟩ hnotinc ⟨out, e, he, hpos⟩
  cases out with
  | true =>
      exact contraction_not_linkable hMGU h hobj k z hnotinc (e.left.castOcc he) hpos e.right true
        e.dual
  | false =>
      exact contraction_not_linkable hMGU h hobj k z hnotinc (e.right.castOcc he) hpos e.left false
        e.dual

end Saturation

/-! ### The entry -/

section Entry

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
  (hobj : (Ψ'.disjointUnion Ψ).Objective)

/-- The free ray term at a free port is that of any ray at the port's vertex and position. -/
private theorem freeRayTerm_of_ray {Φ : Constellation σ} {A : Bool → Nat → Prop}
    (D : DiagramOver Φ A) (p : {p // FreePort D p}) {v : Fin D.graph.vertexCount}
    (r : IndexedRay D.raw (D.diagram.presentation.map.vertex v)) (hv : p.val.vertex = v)
    (hr : r.index.val = p.val.position) :
    D.freeRayTerm p = ScopedTerm.fromTerm v r.value := by
  subst hv
  exact DiagramOver.freeRayTerm_witness ⟨p.val, r, hr, p.property⟩

/-- An available port of the contraction is a position of its contracted star. -/
theorem contraction_position_lt {q : RayPort (contractionGraph (δ := δ))}
    (hq : PortAvailable (presentedDiagramOver (contraction hMGU h hobj)) q) :
    q.position < ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h q.vertex).occurrence).1 := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver (contraction hMGU h hobj)).rawRayAtAvailablePort q hq
  have hs : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h q.vertex).occurrence = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  rw [hs, ← hr]
  exact r.index.isLt

/-- **The port of `δ` a free port of the contraction comes from is free**
(`positionOrigin_free`). -/
theorem portOrigin_free (q : {q // FreePort (presentedDiagramOver (contraction hMGU h hobj)) q}) :
    FreePort (presentedDiagramOver δ) (portOrigin (δ := δ) hMGU h q.val.vertex q.val.position) := by
  have hz := contraction_position_lt hMGU h hobj q.property.1
  rw [portOrigin_of_lt hMGU h q.val.vertex hz]
  exact positionOrigin_free hMGU h hobj q.val.vertex q.val.position hz q.property.2

/-- The port of its part at a free port of `δ` is free. -/
theorem stagedPort_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (stagedPart δ ((stagedParts δ).partOf p.val.vertex))
      ⟨(stagedParts δ).localVertex p.val.vertex, p.val.position⟩ := by
  have hlift : (stagedParts δ).liftPort ((stagedParts δ).partOf p.val.vertex)
      ⟨(stagedParts δ).localVertex p.val.vertex, p.val.position⟩ = p.val :=
    RayPort.ext ((stagedParts δ).partVertex_localVertex _) rfl
  exact ((stagedParts δ).decompositionPart_freePort_iff _ _).mpr
    ⟨(congrArg (PortAvailable (presentedDiagramOver δ)) hlift).mpr p.property.1,
      fun e he _ => p.property.2
        ⟨e, (congrArg (fun x => PortUsedBy (presentedDiagramOver δ) x e) hlift).mp he⟩⟩

/-- **The port of the contraction at a free port of `δ`**: at the part of its vertex, at the
position of the contracted star that corresponds to the part's free port there
(`contractedPort`). For M6. -/
noncomputable def contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    RayPort (contractionGraph (δ := δ)) :=
  ⟨(stagedParts δ).partOf p.val.vertex,
    ((contractedPort hMGU h ((stagedParts δ).partOf p.val.vertex)).backward
      ⟨_, stagedPort_free p⟩).val⟩

/-- `portOrigin` undoes `contractionPortOf`. -/
theorem portOrigin_contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    portOrigin hMGU h (contractionPortOf hMGU h p).vertex (contractionPortOf hMGU h p).position =
      p.val :=
  (portOrigin_of_lt hMGU h ((stagedParts δ).partOf p.val.vertex)
    ((contractedPort hMGU h ((stagedParts δ).partOf p.val.vertex)).backward
      ⟨_, stagedPort_free p⟩).isLt).trans
    ((congrArg (fun q : {q // FreePort (stagedPart δ ((stagedParts δ).partOf p.val.vertex)) q} =>
        (stagedParts δ).liftPort ((stagedParts δ).partOf p.val.vertex) q.val)
      ((contractedPort hMGU h ((stagedParts δ).partOf p.val.vertex)).rightInv
        ⟨_, stagedPort_free p⟩)).trans
      (RayPort.ext ((stagedParts δ).partVertex_localVertex _) rfl))

/-- The port of the contraction at a free port of `δ` is free: it is a position of its
contracted star, and a link ending there would use the free port of `δ`
(`portOrigin_linkEnd`). -/
theorem contractionPortOf_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (presentedDiagramOver (contraction hMGU h hobj)) (contractionPortOf hMGU h p) := by
  refine ⟨portAvailable_of_ray _ _ ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt
    (contractedStar hMGU h ((stagedParts δ).partOf p.val.vertex)).occurrence
    ((contractedPort hMGU h ((stagedParts δ).partOf p.val.vertex)).backward
      ⟨_, stagedPort_free p⟩)) rfl, ?_⟩
  rintro ⟨j, hj⟩
  have hend : ∃ b, cond b ((contractionDiagramPresentation hMGU h hobj).leftPort j)
      ((contractionDiagramPresentation hMGU h hobj).rightPort j) = contractionPortOf hMGU h p := by
    rcases hj with hj | hj
    · exact ⟨true, hj⟩
    · exact ⟨false, hj⟩
  obtain ⟨b, hb⟩ := hend
  have hb' : (⟨linkEndPart j b, (linkEndPos hMGU h j b).val⟩ :
      RayPort (contractionGraph (δ := δ))) = contractionPortOf hMGU h p :=
    (contraction_port hMGU h hobj j b).symm.trans hb
  have ho : cond b (δ.presentation.leftPort ((stagedParts δ).linkAt j))
      (δ.presentation.rightPort ((stagedParts δ).linkAt j)) = p.val :=
    (portOrigin_linkEnd hMGU h j b).symm.trans
      ((congrArg (fun q : RayPort (contractionGraph (δ := δ)) =>
        portOrigin hMGU h q.vertex q.position) hb').trans (portOrigin_contractionPortOf hMGU h p))
  apply p.property.2
  refine ⟨(stagedParts δ).linkAt j, ?_⟩
  cases b
  · exact Or.inr ho
  · exact Or.inl ho

/-- **The free ports of the contraction are those of `δ`**: forwards through `portOrigin`,
backwards through `contractionPortOf`. For M6. -/
noncomputable def contractionFreePorts :
    IndexBijection {q // FreePort (presentedDiagramOver (contraction hMGU h hobj)) q}
      {p // FreePort (presentedDiagramOver δ) p} where
  forward q :=
    ⟨portOrigin (δ := δ) hMGU h q.val.vertex q.val.position, portOrigin_free hMGU h hobj q⟩
  backward p := ⟨contractionPortOf hMGU h p, contractionPortOf_free hMGU h hobj p⟩
  leftInv q := by
    apply Subtype.ext
    let p : {p // FreePort (presentedDiagramOver δ) p} :=
      ⟨portOrigin hMGU h q.val.vertex q.val.position, portOrigin_free hMGU h hobj q⟩
    have hz : (contractionPortOf hMGU h p).position <
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h (contractionPortOf hMGU h p).vertex).occurrence).1 :=
      ((contractedPort hMGU h ((stagedParts δ).partOf p.val.vertex)).backward
        ⟨_, stagedPort_free p⟩).isLt
    obtain ⟨hk, hz'⟩ := portOrigin_injective hMGU h hz
      (contraction_position_lt hMGU h hobj q.property.1) (portOrigin_contractionPortOf hMGU h p)
    exact RayPort.ext hk hz'
  rightInv p := Subtype.ext (portOrigin_contractionPortOf hMGU h p)

/-- **The ray of a contracted star at a position**: the free ray of the part there, under the
part's principal solution, reified and renamed back by the variant. For M6. -/
theorem contractedStar_value (k : Fin (stagedParts δ).partCount)
    (z : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) :
    ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
        (contractedStar hMGU h k).occurrence).2 z =
      Term.rename (contractedStar hMGU h k).variant.permutation.backward
        ((ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
          (ScopedTerm.fromTerm ((contractedPort hMGU h k).forward z).val.vertex
            ((stagedPart δ k).freeRay ((contractedPort hMGU h k).forward z)).value)).toSource
          (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)) :=
  (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _)
    ((contractedPort_value hMGU h k z).trans (SourceDualDescent.toSource_subst_fromTerm
      (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)
      (contractedStar hMGU h k).solution.substitution
      ((contractedPort hMGU h k).forward z).val.vertex
      ((stagedPart δ k).freeRay ((contractedPort hMGU h k).forward z)).value).symm))

/-- The free ray term of the contraction at a free port: the ray of the contracted star at
its position. -/
theorem freeRayTerm_contraction
    (q : {q // FreePort (presentedDiagramOver (contraction hMGU h hobj)) q}) :
    (presentedDiagramOver (contraction hMGU h hobj)).freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex
        (((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h q.val.vertex).occurrence).2
          ⟨q.val.position, contraction_position_lt hMGU h hobj q.property.1⟩) :=
  freeRayTerm_of_ray _ q (v := q.val.vertex)
    ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt
      (contractedStar hMGU h q.val.vertex).occurrence
      ⟨q.val.position, contraction_position_lt hMGU h hobj q.property.1⟩) rfl rfl

/-- The free ray term of `δ` at the lift of a free port of a part: the part's free ray, at the
part's vertex. -/
theorem freeRayTerm_union (p : {p // FreePort (presentedDiagramOver δ) p})
    (k : Fin (stagedParts δ).partCount) (fq : {q // FreePort (stagedPart δ k) q})
    (hp : p.val = (stagedParts δ).liftPort k fq.val) :
    (presentedDiagramOver δ).freeRayTerm p =
      ScopedTerm.fromTerm ((stagedParts δ).partVertex k fq.val.vertex)
        ((stagedPart δ k).freeRay fq).value :=
  freeRayTerm_of_ray _ p (v := (stagedParts δ).partVertex k fq.val.vertex)
    ((stagedPart δ k).freeRay fq) (congrArg RayPort.vertex hp)
    (((stagedPart δ k).freeRay_index fq).trans (congrArg RayPort.position hp).symm)

/-- **The contraction's output goes to `δ`'s.** A principal solution of `δ`, carried to the
contracted stars (`exists_contractedSolution`), solves the contraction
(`contractedSolution_solves`), so it factors through the contraction's principal solution;
at a free port of the contraction, it gives `δ`'s output at the corresponding free port. -/
theorem contraction_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction hMGU h hobj)).PrincipalProblemSolution) :
    ∃ μ : Fin (stagedParts δ).partCount → Nat →
        ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      ∀ q, ScopedTerm.substAcross μ (uE.actualisation q) =
        uD.actualisation ((contractionFreePorts hMGU h hobj).forward q) := by
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) := fun v y => .var v y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution hMGU h uD.substitution uD.solves κ
  obtain ⟨μ, hμ⟩ := uE.factor_substAcross ⟨0, (contraction hMGU h hobj).connected.1⟩ τ
    (contractedSolution_solves hMGU h uD.substitution uD.solves κ τ hτ)
  refine ⟨μ, fun q => ?_⟩
  have hz := contraction_position_lt hMGU h hobj q.property.1
  have hμ' : (fun k z => ScopedTerm.substAcross μ (uE.substitution k z)) = τ :=
    funext fun k => funext fun z => (hμ k z).symm
  have hL : ScopedTerm.substAcross μ (uE.actualisation q) =
      ScopedTerm.subst uD.substitution (ScopedTerm.fromTerm
        ((stagedParts δ).partVertex q.val.vertex
          ((contractedPort hMGU h q.val.vertex).forward ⟨q.val.position, hz⟩).val.vertex)
        ((stagedPart δ q.val.vertex).freeRay
          ((contractedPort hMGU h q.val.vertex).forward ⟨q.val.position, hz⟩)).value) := by
    refine (ScopedTerm.substAcross_comp uE.substitution μ _).trans ?_
    rw [hμ', freeRayTerm_contraction hMGU h hobj q,
      contractedStar_value hMGU h q.val.vertex ⟨q.val.position, hz⟩]
    exact (hτ _ _ _).trans (ScopedTerm.substAcross_var _)
  exact hL.trans (congrArg (ScopedTerm.subst uD.substitution)
    (freeRayTerm_union ((contractionFreePorts hMGU h hobj).forward q) q.val.vertex
      ((contractedPort hMGU h q.val.vertex).forward ⟨q.val.position, hz⟩)
      (portOrigin_of_lt hMGU h q.val.vertex hz))).symm

/-- **`δ`'s output goes to the contraction's.** The contraction's principal solution, read on
each part's variables through the variant of its contracted star, after the part's principal
solution, solves `δ`: the edges of a part by the part's solution, the links by the
contraction's (`linkEnd_underlying`). So it factors through `δ`'s principal solution; at a
free port of `δ`, it gives the contraction's output at the corresponding free port. -/
theorem union_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction hMGU h hobj)).PrincipalProblemSolution) :
    ∃ ν : Fin δ.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin (stagedParts δ).partCount),
      ∀ p, ScopedTerm.substAcross ν (uD.actualisation p) =
        uE.actualisation ((contractionFreePorts hMGU h hobj).backward p) := by
  -- The contraction's solution, read on the variables of part `k` through its variant.
  let G : (k : Fin (stagedParts δ).partCount) → Fin (stagedPart δ k).graph.vertexCount → Nat →
      ScopedTerm σ (Fin (stagedParts δ).partCount) := fun k b y =>
    uE.substitution k ((contractedStar hMGU h k).variant.permutation.backward
      ((ScopeCode.forFin (stagedPart δ k).graph.vertexCount).encode b y))
  let F : (Σ k : Fin (stagedParts δ).partCount, Fin ((stagedParts δ).partVertices k).length) →
      Nat → ScopedTerm σ (Fin (stagedParts δ).partCount) := fun s x =>
    ScopedTerm.substAcross (G s.1) ((contractedStar hMGU h s.1).solution.substitution s.2 x)
  let ζ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (stagedParts δ).partCount) := fun v x =>
    F ⟨(stagedParts δ).partOf v, (stagedParts δ).localVertex v⟩ x
  have hZ : ∀ (k : Fin (stagedParts δ).partCount)
      (a : Fin ((stagedParts δ).partVertices k).length) (t : Term σ),
      ScopedTerm.substAcross ζ (ScopedTerm.fromTerm ((stagedParts δ).partVertex k a) t) =
        ScopedTerm.substAcross (G k) (ScopedTerm.subst
          (contractedStar hMGU h k).solution.substitution (ScopedTerm.fromTerm a t)) :=
    fun k a t => ScopedTerm.substAcross_fromTerm_of_eq ζ _
      (contractedStar hMGU h k).solution.substitution a (G k)
      (fun x => congrArg (fun s => F s x) ((stagedParts δ).sigma_partVertex k a)) t
  -- `ζ` solves the equations of the edges of the parts...
  have hpart : ∀ (k : Fin (stagedParts δ).partCount)
      (f : Fin ((stagedParts δ).partEdges k).length),
      ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation ((stagedParts δ).partEdgeAt k f)).lhs =
        ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation ((stagedParts δ).partEdgeAt k f)).rhs := by
    intro k f
    let L := Term.underlying (δ.presentation.map.edge ((stagedParts δ).partEdgeAt k f)).left.value
    let R := Term.underlying (δ.presentation.map.edge ((stagedParts δ).partEdgeAt k f)).right.value
    exact ((congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v L))
      ((stagedParts δ).partVertex_source k f).symm).trans
      ((hZ k _ L).trans
        ((congrArg (ScopedTerm.substAcross (G k))
          ((contractedStar hMGU h k).solution.solves f)).trans
          (hZ k _ R).symm))).trans
      (congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v R))
        ((stagedParts δ).partVertex_target k f))
  -- ...and those of the links, as the contraction's solution solves the contraction.
  have hlink : ∀ j : Fin (stagedParts δ).links.length,
      ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation ((stagedParts δ).linkAt j)).lhs =
        ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation ((stagedParts δ).linkAt j)).rhs := by
    intro j
    have side : ∀ b : Bool, ScopedTerm.substAcross ζ (ScopedTerm.fromTerm (linkEndVertex j b)
        (Term.underlying (linkEndRay j b).value)) =
          ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm (linkEndPart j b) (Term.underlying
            ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt _
              (linkEndPos hMGU h j b)).value)) := fun b =>
      (ScopedTerm.substAcross_fromTerm_of_eq ζ (linkEndVertex j b)
        (contractedStar hMGU h (linkEndPart j b)).solution.substitution (linkEndLocal j b).vertex
        (G (linkEndPart j b)) (fun _ => rfl) _).trans
        ((ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution (linkEndPart j b)
          (contractedStar hMGU h (linkEndPart j b)).variant.permutation.backward
          (ScopeCode.forFin (stagedPart δ (linkEndPart j b)).graph.vertexCount)
          (ScopedTerm.subst (contractedStar hMGU h (linkEndPart j b)).solution.substitution
            (ScopedTerm.fromTerm (linkEndLocal j b).vertex
              (Term.underlying (linkEndRay j b).value)))).symm.trans
          ((ScopedTerm.substAcross_sameScope uE.substitution _).trans
            (congrArg (fun T => ScopedTerm.subst uE.substitution
              (ScopedTerm.fromTerm (linkEndPart j b) T)) (linkEnd_underlying hMGU h j b).symm)))
    exact (side true).trans ((uE.solves j).trans (side false).symm)
  have hζ : ∀ e, ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).lhs =
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).rhs := by
    intro e
    by_cases he : (stagedParts δ).inPart e
    · have hmem : e ∈ (stagedParts δ).partEdges
          ((stagedParts δ).partOf (δ.presentation.graph.source e)) :=
        FiniteMultigraph.mem_componentEdges.mpr ⟨he, rfl⟩
      rw [← (stagedParts δ).partEdgeAt_backward _ e hmem]
      exact hpart _ _
    · rw [← (stagedParts δ).linkAt_backward e ((stagedParts δ).mem_links.mpr he)]
      exact hlink _
  -- It factors through `δ`'s principal solution.
  obtain ⟨ν, hν⟩ := uD.factor_substAcross ⟨0, δ.connected.1⟩ ζ hζ
  refine ⟨ν, fun p => ?_⟩
  have hν' : (fun v x => ScopedTerm.substAcross ν (uD.substitution v x)) = ζ :=
    funext fun v => funext fun x => (hν v x).symm
  let k := (stagedParts δ).partOf p.val.vertex
  let fq : {q // FreePort (stagedPart δ k) q} := ⟨_, stagedPort_free p⟩
  have hL : ScopedTerm.substAcross ν (uD.actualisation p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((stagedPart δ k).freeRay fq).value)) := by
    refine (ScopedTerm.substAcross_comp uD.substitution ν _).trans ?_
    rw [hν', freeRayTerm_union p k fq
      (RayPort.ext ((stagedParts δ).partVertex_localVertex _).symm rfl)]
    exact hZ k fq.val.vertex _
  have h1 := freeRayTerm_contraction hMGU h hobj ((contractionFreePorts hMGU h hobj).backward p)
  have h2 := contractedStar_value hMGU h k ((contractedPort hMGU h k).backward fq)
  have h3 : (contractedPort hMGU h k).forward ((contractedPort hMGU h k).backward fq) = fq :=
    (contractedPort hMGU h k).rightInv fq
  have hR : uE.actualisation ((contractionFreePorts hMGU h hobj).backward p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((stagedPart δ k).freeRay fq).value)) := by
    calc uE.actualisation ((contractionFreePorts hMGU h hobj).backward p)
        = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            (((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
              (contractedStar hMGU h k).occurrence).2 ((contractedPort hMGU h k).backward fq))) :=
          congrArg (ScopedTerm.subst uE.substitution) h1
      _ = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            (Term.rename (contractedStar hMGU h k).variant.permutation.backward
              ((ScopedTerm.subst (contractedStar hMGU h k).solution.substitution
                (ScopedTerm.fromTerm fq.val.vertex ((stagedPart δ k).freeRay fq).value)).toSource
                (ScopeCode.forFin (stagedPart δ k).graph.vertexCount)))) := by
          rw [h2, h3]
      _ = _ := (ScopedTerm.substAcross_sameScope uE.substitution _).symm.trans
          (ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution k
            (contractedStar hMGU h k).variant.permutation.backward
            (ScopeCode.forFin (stagedPart δ k).graph.vertexCount) _)
  exact hL.trans hR.symm

/-- **The two outputs are equivalent along the bijection of free ports**, whichever principal
solutions are chosen. -/
theorem contraction_outputEquivalent (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction hMGU h hobj)).PrincipalProblemSolution) :
    OutputEquivalentAlong (contractionFreePorts hMGU h hobj) uE.actualisation uD.actualisation :=
  ⟨contraction_output_instance hMGU h hobj uD uE, union_output_instance hMGU h hobj uD uE⟩

/-- **The contraction's class**, a correct saturated class over `Ψ′ ⊎ Ex(Ψ)`. -/
noncomputable def contractionClass :
    RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented (contraction hMGU h hobj)
    (contraction_rayInjective hMGU h hobj) (contraction_saturated hMGU h hobj)
    (contraction_correct hMGU h hobj)

/-- **The contraction keeps the entry**: the contraction's class has the entry of the class
that `δ` represents, their outputs being equivalent
(`rayInjectiveExecution_eq_of_outputEquivalent`). -/
theorem rayInjectiveExecution_contraction
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S)
    (hd : sourceDiagramOf (presentedDiagramOver δ) = d.val.val) :
    rayInjectiveExecution hMGU (contractionClass hMGU h hobj) = rayInjectiveExecution hMGU d := by
  obtain ⟨uD⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU _ h.correct (hMGU _)
  obtain ⟨uE⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU _
    (contraction_correct hMGU h hobj) (hMGU _)
  exact rayInjectiveExecution_eq_of_outputEquivalent hMGU (d := d)
    (d' := contractionClass hMGU h hobj) ⟨presentedDiagramOver δ, hd, uD⟩
    ⟨presentedDiagramOver (contraction hMGU h hobj), rfl, uE⟩
    ⟨_, contraction_outputEquivalent hMGU h hobj uD uE⟩

end Entry

end StagedContraction

/-- **The contraction lift** (PR 590's target `StagedContractionLift`): with `Ψ` and `Ψ′`
objective and (Sep), every correct saturated class over `Ψ′ ⊎ Ψ` has a correct saturated class
over `Ψ′ ⊎ Ex(Ψ)` with the same entry: the class of the contraction of its representative on
`Ψ′ ⊎ Ψ` (`contractionClass`, `rayInjectiveExecution_contraction`). `OpClosed S` is not used. -/
theorem stagedContractionLift_holds : StagedContractionLift := by
  intro σ hMGU Ψ Ψ' S hΨ hΨ' _ hsep d
  have h : StagedHypotheses d.onRaw :=
    ⟨d.onRaw_rayInjective, d.onRaw_correct, d.onRaw_saturated, hsep⟩
  exact ⟨StagedContraction.contractionClass hMGU h (hΨ'.disjointUnion hΨ),
    StagedContraction.rayInjectiveExecution_contraction hMGU h (hΨ'.disjointUnion hΨ) d
      d.onRaw_class⟩

end TranscendentalSyntax.SourceStellar
