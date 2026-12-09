import TranscendentalSyntax.ExecutionSplitting
import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.PartialExecutionEntries

/-!
# Blocks for stars, and expanding a diagram along them

A diagram over a constellation `R` expands into one over a constellation `Φ` when each of its
stars comes with a diagram over `Φ` that stands for it. This module holds that expansion, for any
constellations `R` and `Φ`:
- **Blocks.** A *block* for a star (`StarBlock`) is a ray-injective diagram over `Φ` with a
  principal solution and a bijection of the star's positions with its free ports, along which the
  star, renamed by one permutation, is the block's output (`StarBlock.actualisation_toSource`);
  the principal solution's terms are plain (`StarBlock.substitution_plain`). The other way, a
  *contracted star* of a diagram in a raw constellation (`ContractedStar`) is an occurrence, a
  principal solution of the diagram, and a variant map from the star at the occurrence to the
  diagram's output star.
- **Blocks for equal stars, and the one-vertex block**, moved here from
  `EnrichedExecutionExpansion` by #58 record 7552934197. A block for a star is a block for an
  equal star (`StarBlock.cast`), and a star at an occurrence has the one-vertex block, with no
  edge to solve (`StarBlock.single`).
- **Expanding along blocks.** A ray-injective diagram `Δ` over `R` with a block for each star
  glues into a diagram over `Φ`, with the block of each vertex's star at that vertex and a link
  for each edge, attached at the blocks' free ports for the edge's ends (`BlockExpansion.gluing`,
  `BlockExpansion.expanded`, `BlockExpansion.linkEnd_of_port`, `BlockExpansion.linkPort_eq`).
  - The links are dual (`BlockExpansion.endSource_dual`): an edge's rays are renamed plain
    instances of the blocks' rays, and duality descends from instances
    (`SourceDualDescent.dual_of_subst`, (F1) of agent CMP's note, #58 record 7523996610).
  - The expansion is ray-injective (`BlockExpansion.expanded_rayInjective`), and correct when `Δ`
    is (`BlockExpansion.expanded_correct`): the blocks' principal solutions followed by `Δ`'s
    solve it (`BlockExpansion.liftSolution_solves`).
  - It is saturated when `Δ` is and each free port of a block that is linkable in `Φ` comes from
    a ray of its star that is linkable in `R` (`BlockExpansion.expanded_saturated`).
  - **It keeps the entry** (`BlockExpansion.rayInjectiveExecution_expanded`). The free ports of
    `Δ` are those of the expansion (`BlockExpansion.freePorts`), and along them each output is an
    instance of the other: the expansion's principal solution factors through the blocks'
    (`ScopedEquation.PrincipalFamilySolution.factor_substAcross`, the note's (F2);
    `BlockExpansion.expansion_output_instance`), and `liftSolution` with `Δ`'s solves the
    expansion (`BlockExpansion.presented_output_instance`). So the outputs are variants
    (`BlockExpansion.expansion_outputVariant`). This is `PartialExecutionEntries`'s argument,
    whose blocks are the aligned classes of `Ex_B(Φ)`, for any blocks.
- **Isomorphic diagrams have isomorphic expansions** along any blocks, with no hypothesis
  (`BlockExpansion.gluingIsomorphism`, `BlockExpansion.expandedIsomorphism`): corresponding
  vertices are at one occurrence (`BlockExpansion.occ_iso`), so they get one block, and
  corresponding ends of edges give corresponding ends of links (`BlockExpansion.linkEnd_iso`).

These declarations were moved here from the staged-execution stack (PRs 590 to 595) by #58
record 7540818610: the blocks and the expansion along them from `StagedExecutionExpansion`,
`ContractedStar` from `StagedExecutionContraction`, and the isomorphisms and
`BlockExpansion.linkPort_eq` from `StagedExecutionClasses`. Those modules apply them to the
staged constellation `Ψ′ ⊎ Ex(Ψ)` (`stagedBlock`, `StagedContraction.contractedStar`).

**Choices.** Blocks are data (`StarBlock`), over any constellations, so one gluing serves every
expansion of stars into diagrams.

**Not claimed.** That an expansion determines its blocks, or which diagrams over `Φ` are
expansions. For the staged constellation, `StagedExecutionExpansion` recovers the blocks as
components, and `StagedExecutionClasses` shows, under its hypotheses, that the expansion on
classes is onto, and one-to-one under (Rig).

**`Classical.choice`.** Every declaration depends on it except `BlockExpansion.occ`,
`BlockExpansion.endVertex`, `BlockExpansion.endRay`, `BlockExpansion.endRay_index`,
`BlockExpansion.freePosition`, `BlockExpansion.position_lt_of_available`,
`BlockExpansion.occ_iso` and `BlockExpansion.edgePort_vertex`. It enters through the library's
notions the declarations mention, such as `presentedDiagramOver`, the ray at a free port
(`DiagramOver.freeRay`) and the execution. The module's own uses: `BlockExpansion.portPosition`
decides whether a port is free, and `BlockExpansion.expansion_output_instance` chooses a factor
for each block.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality (`rayInjectiveSaturated_iff_freePort_not_linkable`),
under `hMGU` for the entries. The results are original, not a source's claim (#58 record
7523996610).
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Blocks for stars -/

section Blocks

variable {σ : Signature} {Φ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A block for a star `s`** over `Φ`: a ray-injective diagram over `Φ` for `S`, a
principal solution of its equations, and a bijection of the positions of `s` with the
diagram's free ports along which `s`, renamed by one permutation, is the diagram's
output. A star of an execution has one, its class's aligned diagram (`execPort`,
`execVariant`), and so has any star, the one-vertex diagram on it. -/
structure StarBlock (Φ : RawConstellation σ) (S : Bool → Nat → Prop) (s : RawStar σ) where
  /-- The block's diagram. -/
  diagram : PresentedDiagram Φ S
  /-- It is ray-injective. -/
  rayInjective : DiagramRayInjective (presentedDiagramOver diagram)
  /-- A principal solution of its equations. -/
  solution : (presentedDiagramOver diagram).PrincipalProblemSolution
  /-- The positions of `s` are the block's free ports. -/
  port : IndexBijection (Fin s.1) {p // FreePort (presentedDiagramOver diagram) p}
  /-- The renaming of the variables of `s`. -/
  permutation : VariablePermutation
  /-- Renamed, each ray of `s` is the block's output at the corresponding free port. -/
  value : ∀ k, Term.rename permutation.forward (s.2 k) =
    (solution.actualisation (port.forward k)).toSource (ScopeCode.forFin _)

/-- **An output of a block is its free ray with the principal solution's terms
substituted.** -/
theorem StarBlock.actualisation_toSource {s : RawStar σ} (b : StarBlock Φ S s)
    (q : {p // FreePort (presentedDiagramOver b.diagram) p}) :
    (b.solution.actualisation q).toSource (ScopeCode.forFin _) =
      Term.subst (fun x => (b.solution.substitution q.val.vertex x).toSource
        (ScopeCode.forFin _)) ((presentedDiagramOver b.diagram).freeRay q).value :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

/-- Those terms are plain. -/
theorem StarBlock.substitution_plain {s : RawStar σ} (b : StarBlock Φ S s)
    (v : Fin b.diagram.presentation.graph.vertexCount) (x : Nat) :
    PlainTerm ((b.solution.substitution v x).toSource
      (ScopeCode.forFin b.diagram.presentation.graph.vertexCount)) :=
  PlainScopedTerm.toSource _ (b.solution.plain_substitution v x)

namespace StarBlock

/-- **A block for a star is a block for an equal star**: the same diagram, solution and
permutation, with the positions matched by `Fin.cast`. -/
def cast {s t : RawStar σ} (h : t = s) (b : StarBlock Φ S s) : StarBlock Φ S t where
  diagram := b.diagram
  rayInjective := b.rayInjective
  solution := b.solution
  port := (IndexBijection.finCast (congrArg Sigma.fst h)).trans b.port
  permutation := b.permutation
  value k := (congrArg (Term.rename b.permutation.forward) (RawStar.ray_cast h k)).symm.trans
    (b.value _)

variable (S) in
/-- **The one-vertex block of a star** (`PresentedDiagram.single`): its positions are the free
ports (`PresentedDiagram.singleFreePorts`), with no edge to solve
(`DiagramOver.PrincipalProblemSolution.ofNoEdges`) and the identity permutation. -/
noncomputable def single (o : Φ.Occurrence) : StarBlock Φ S (Φ.starAt o) where
  diagram := PresentedDiagram.single S o
  rayInjective := DiagramOver.single_rayInjective o
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl
  port := PresentedDiagram.singleFreePorts S o
  permutation := VariablePermutation.identity
  value k := by
    let D := presentedDiagramOver (PresentedDiagram.single S o)
    let q := (PresentedDiagram.singleFreePorts S o).forward k
    have hray : D.freeRayTerm q = ScopedTerm.fromTerm q.val.vertex ((Φ.starAt o).2 k) :=
      DiagramOver.freeRayTerm_witness (δ := D) ⟨q.val, Φ.rayAt o k, rfl, q.property⟩
    show Term.rename id ((Φ.starAt o).2 k) = ScopedTerm.toSource (ScopeCode.forFin _)
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges D rfl).actualisation q)
    refine Eq.trans ?_ (congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation D rfl q).trans hray)).symm
    refine Eq.trans ?_ (ScopedTerm.toSource_fromTerm _ _ _).symm
    exact congrArg (fun f => Term.rename f _) (funext fun x => by show x = 1 * x + 0; omega)

end StarBlock

end Blocks

/-! ## Contracted stars -/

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

/-! ## Expanding a diagram along blocks -/

namespace BlockExpansion

variable {σ : Signature} {R Φ : RawConstellation σ} {S : Bool → Nat → Prop}
  (block : ∀ o : R.Occurrence, StarBlock Φ S (R.starAt o)) (δ : PresentedDiagram R S)

/-- The occurrence at a vertex. -/
abbrev occ (v : Fin δ.presentation.graph.vertexCount) : R.Occurrence :=
  RawConstellation.PresentationEquiv.vertexOccurrence δ.presentation.map v

/-- The block at a vertex. -/
abbrev atVertex (v : Fin δ.presentation.graph.vertexCount) :
    StarBlock Φ S (R.starAt (occ δ v)) :=
  block (occ δ v)

/-- The number of vertices of the block at a vertex. -/
abbrev partSize (v : Fin δ.presentation.graph.vertexCount) : Nat :=
  (presentedDiagramOver (atVertex block δ v).diagram).graph.vertexCount

/-- The vertex of an end of an edge: its source end (`true`) or its target end
(`false`). -/
abbrev endVertex (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source g) (δ.presentation.graph.target g)

/-- The ray at an end of an edge, at the end's vertex. -/
def endRay (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → IndexedRay R (δ.presentation.map.vertex (endVertex δ g b))
  | true => (δ.presentation.map.edge g).left.castOcc (δ.presentation.map.preservesSource g)
  | false => (δ.presentation.map.edge g).right.castOcc (δ.presentation.map.preservesTarget g)

/-- The free port of the block at an end of an edge. -/
def endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    {p // FreePort (presentedDiagramOver (atVertex block δ (endVertex δ g b)).diagram) p} :=
  (atVertex block δ (endVertex δ g b)).port.forward (endRay δ g b).position

/-- The ray of the block's diagram at that free port. -/
noncomputable def endSource (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    IndexedRay Φ ((atVertex block δ (endVertex δ g b)).diagram.presentation.map.vertex
      (endPort block δ g b).val.vertex) :=
  (presentedDiagramOver (atVertex block δ (endVertex δ g b)).diagram).freeRay (endPort block δ g b)

/-- An edge's ray at its end, renamed by the block's permutation, is the block's source
ray there with the principal solution's terms substituted. -/
theorem endRay_value (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Term.rename (atVertex block δ (endVertex δ g b)).permutation.forward (endRay δ g b).value =
      Term.subst (fun x => ((atVertex block δ (endVertex δ g b)).solution.substitution
          (endPort block δ g b).val.vertex x).toSource (ScopeCode.forFin _))
        (endSource block δ g b).value := by
  rw [(endRay δ g b).value_eq]
  exact ((atVertex block δ _).value _).trans ((atVertex block δ _).actualisation_toSource _)

/-- **The source rays at the two ends of an edge are dual** (the note's (F1)): the edge's
rays are renamed plain instances of them, and duality descends from instances
(`SourceDualDescent.dual_of_subst`). -/
theorem endSource_dual (g : Fin δ.presentation.graph.edgeCount) :
    Dual S (endSource block δ g true).value (endSource block δ g false).value := by
  have h := dual_rename _ _ _ (atVertex block δ (endVertex δ g true)).permutation
    (atVertex block δ (endVertex δ g false)).permutation (δ.presentation.map.edge g).dual
  change Dual _ (Term.rename _ (endRay δ g true).value)
    (Term.rename _ (endRay δ g false).value) at h
  rw [endRay_value, endRay_value] at h
  exact SourceDualDescent.dual_of_subst _ _ _ _ _
    (HasSelectedColour.of_subst_plain ((atVertex block δ _).substitution_plain _) h.1)
    (HasSelectedColour.of_subst_plain ((atVertex block δ _).substitution_plain _) h.2.1) h

/-- The link at an edge: the two source rays. -/
noncomputable def link (g : Fin δ.presentation.graph.edgeCount) : DependencyEdge Φ S where
  source := _
  target := _
  left := endSource block δ g true
  right := endSource block δ g false
  dual := endSource_dual block δ g

/-- **The expansion's gluing data**: the blocks at `Δ`'s vertices, and a link for each of
`Δ`'s edges. -/
noncomputable def gluingData : GluingData Φ S S where
  mono := fun _ _ h => h
  parts := δ.presentation.graph.vertexCount
  part := fun v => (atVertex block δ v).diagram
  links := δ.presentation.graph.edgeCount
  linkSource := δ.presentation.graph.source
  linkTarget := δ.presentation.graph.target
  sourceVertex := fun g => (endPort block δ g true).val.vertex
  targetVertex := fun g => (endPort block δ g false).val.vertex
  link := link block δ
  link_source := fun _ => rfl
  link_target := fun _ => rfl

theorem endSource_index (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    (endSource block δ g b).index.val = (endPort block δ g b).val.position :=
  DiagramOver.freeRay_index _ _

theorem endRay_index (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (endRay δ g b).index.val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position
  | true => rfl
  | false => rfl

/-- **The ends of the link at an edge are the free ports of the blocks at the edge's
ends.** -/
theorem linkEnd_eq (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (gluingData block δ).linkEnd g b =
      (⟨endVertex δ g b, (endPort block δ g b).val.vertex⟩, (endPort block δ g b).val.position)
  | true => by
      change (_, (endSource block δ g true).index.val) = _
      rw [endSource_index]
      rfl
  | false => by
      change (_, (endSource block δ g false).index.val) = _
      rw [endSource_index]
      rfl

/-- **No block edge uses an end of a link**: the ends are free ports. -/
theorem ends_free (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ¬ (gluingData block δ).PartPortUsed ((gluingData block δ).linkEnd g b).1.1
      ((gluingData block δ).linkEnd g b).1.2 ((gluingData block δ).linkEnd g b).2 := by
  rw [linkEnd_eq]
  rintro ⟨f, hf⟩
  exact (endPort block δ g b).property.2 ⟨f, hf⟩

open Classical in
/-- The position, in the star at a vertex, of a free port of its block, and `0` at any
other port. -/
noncomputable def portPosition (v : Fin δ.presentation.graph.vertexCount)
    (q : RayPort (atVertex block δ v).diagram.presentation.graph) : Nat :=
  if h : FreePort (presentedDiagramOver (atVertex block δ v).diagram) q then
    ((atVertex block δ v).port.backward ⟨q, h⟩).val
  else 0

theorem portPosition_endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    portPosition block δ (endVertex δ g b) (endPort block δ g b).val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position := by
  unfold portPosition
  rw [dite_eq_left (endPort block δ g b).property]
  exact (congrArg Fin.val ((atVertex block δ (endVertex δ g b)).port.leftInv _)).trans
    (endRay_index δ g b)

/-- The port of `Δ` an end of a link comes from. -/
noncomputable def endOrigin (e : (gluingData block δ).Vertex × Nat) :
    Fin δ.presentation.graph.vertexCount × Nat :=
  (e.1.1, portPosition block δ e.1.1 ⟨e.1.2, e.2⟩)

theorem endOrigin_linkEnd (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    endOrigin block δ ((gluingData block δ).linkEnd g b) =
      (endVertex δ g b,
        (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) := by
  rw [linkEnd_eq]
  exact Prod.ext rfl (portPosition_endPort block δ g b)

/-- **No two ends of links are at one port**, as `Δ` is ray-injective. -/
theorem ends_distinct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (g' : Fin δ.presentation.graph.edgeCount) (b' : Bool)
    (h : (gluingData block δ).linkEnd g b = (gluingData block δ).linkEnd g' b') :
    g = g' ∧ b = b' := by
  have h' := congrArg (endOrigin block δ) h
  rw [endOrigin_linkEnd, endOrigin_linkEnd] at h'
  have hport : ∀ (e : Fin δ.presentation.graph.edgeCount) (c : Bool),
      cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e) =
        ⟨endVertex δ e c,
          (cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e)).position⟩ := by
    intro e c
    cases c <;> rfl
  have hused : ∀ (e : Fin δ.presentation.graph.edgeCount) (c : Bool),
      PortUsedBy (presentedDiagramOver δ)
        (cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e)) e := by
    intro e c
    cases c
    · exact Or.inr rfl
    · exact Or.inl rfl
  have heq : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) =
      cond b' (δ.presentation.leftPort g') (δ.presentation.rightPort g') := by
    rw [hport g b, hport g' b']
    exact RayPort.ext (congrArg Prod.fst h') (congrArg Prod.snd h')
  have hg : g = g' := hi _ g g' (hused g b) (heq ▸ hused g' b')
  subst hg
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd heq.symm (δ.rayLinksSimple.1 g)
  · exact absurd heq (δ.rayLinksSimple.1 g)
  · rfl

/-- **The expansion, as a gluing.** -/
noncomputable def gluing (hi : DiagramRayInjective (presentedDiagramOver δ)) : Gluing Φ S S where
  toGluingData := gluingData block δ
  skeleton_connected := δ.connected
  ends_free := ends_free block δ
  ends_distinct := ends_distinct block δ hi

/-- **The expanded diagram**, presented on `Φ` (M6's and M7's interface). -/
noncomputable def expanded (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    PresentedDiagram Φ S :=
  (gluing block δ hi).glued

/-- **The block at each vertex of `Δ` is a part of the expansion** (M6's and M7's interface):
vertex `a` of the block at `v` is `(gluing block δ hi).embed v a`, every vertex of the
expansion is one (`GluingData.vertex_cases`), and `Gluing.vertexPart` reads `v` back
(`Gluing.vertexPart_embed`). The links attach at the blocks' free ports (`linkEnd_eq`,
`linkEnd_of_port`). -/
theorem gluing_part (hi : DiagramRayInjective (presentedDiagramOver δ))
    (v : Fin δ.presentation.graph.vertexCount) :
    (gluing block δ hi).part v = (atVertex block δ v).diagram :=
  rfl

/-- **It is ray-injective**, as the blocks are. -/
theorem expanded_rayInjective (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    DiagramRayInjective (presentedDiagramOver (expanded block δ hi)) :=
  (gluing block δ hi).rayInjective rfl fun v => (atVertex block δ v).rayInjective

/-! ### Correctness -/

/-- A substitution on `Δ`'s vertices, read at a block through its permutation, and moved
to another scope by `κ`. -/
noncomputable def partLift {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (v : Fin δ.presentation.graph.vertexCount) :
    Fin (partSize block δ v) → Nat → ScopedTerm σ W :=
  fun b y => ScopedTerm.substAcross κ (τ v
    ((atVertex block δ v).permutation.backward
      ((ScopeCode.forFin (partSize block δ v)).encode b y)))

/-- An edge's ray at its end, without colours, is the block's source ray there, without
colours, under the block's principal solution, renamed back. -/
theorem endRay_underlying (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Term.underlying (endRay δ g b).value = Term.rename
      (atVertex block δ (endVertex δ g b)).permutation.backward
      ((ScopedTerm.subst (atVertex block δ (endVertex δ g b)).solution.substitution
        (ScopedTerm.fromTerm (endPort block δ g b).val.vertex
          (Term.underlying (endSource block δ g b).value))).toSource
        (ScopeCode.forFin (partSize block δ (endVertex δ g b)))) := by
  let P := atVertex block δ (endVertex δ g b)
  let ρ := P.permutation
  let c := ScopeCode.forFin (partSize block δ (endVertex δ g b))
  let a := (endPort block δ g b).val.vertex
  have hray : (endRay δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm a (endSource block δ g b).value)).toSource c) := by
    rw [← Term.rename_backward_forward ρ (endRay δ g b).value, endRay_value,
      SourceDualDescent.toSource_subst_fromTerm]
  rw [hray, Term.underlying_rename, ScopedTerm.toSource_underlying,
    ScopedTerm.underlying_subst_plain _ P.solution.plain_substitution,
    ScopedTerm.fromTerm_underlying]

/-- At an end of an edge, `Δ`'s equation side, moved by `κ`, is the block's output side
with `partLift` substituted. -/
theorem endEquation_side {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ScopedTerm.substAcross κ (ScopedTerm.subst τ (ScopedTerm.fromTerm (endVertex δ g b)
        (Term.underlying (endRay δ g b).value))) =
      ScopedTerm.substAcross (partLift block δ τ κ (endVertex δ g b))
        (ScopedTerm.subst (atVertex block δ (endVertex δ g b)).solution.substitution
          (ScopedTerm.fromTerm (endPort block δ g b).val.vertex
            (Term.underlying (endSource block δ g b).value))) := by
  rw [endRay_underlying, ScopedTerm.subst_fromTerm_rename_toSource,
    ScopedTerm.substAcross_substAcross]
  rfl

/-- **The blocks' principal solutions, followed by a substitution `τ` on `Δ`'s vertices**
read through the blocks' permutations and moved to the expansion's scope by `κ`: at a
vertex of a block, the block's principal solution, then `τ`. -/
noncomputable def liftSolution (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount)) :
    Fin (expanded block δ hi).presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount) :=
  fun w x => ScopedTerm.substAcross
    (partLift block δ τ κ ((gluing block δ hi).vertexNumbering.forward w).1)
    ((atVertex block δ ((gluing block δ hi).vertexNumbering.forward w).1).solution.substitution
      ((gluing block δ hi).vertexNumbering.forward w).2 x)

/-- At a vertex of a block, it is the block's principal solution followed by
`partLift`. -/
theorem liftSolution_embed (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount))
    (v : Fin δ.presentation.graph.vertexCount) (a : Fin (partSize block δ v)) (x : Nat) :
    liftSolution block δ hi τ κ ((gluing block δ hi).embed v a) x =
      ScopedTerm.substAcross (partLift block δ τ κ v)
        ((atVertex block δ v).solution.substitution a x) := by
  show ScopedTerm.substAcross
      (partLift block δ τ κ ((gluing block δ hi).vertexNumbering.forward
        ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).1)
      ((atVertex block δ ((gluing block δ hi).vertexNumbering.forward
        ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).1).solution.substitution
        ((gluing block δ hi).vertexNumbering.forward
          ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).2 x) = _
  rw [(gluing block δ hi).vertexNumbering.rightInv]

/-- **It solves the expansion** when `τ` solves `Δ`, whatever `κ` is. -/
theorem liftSolution_solves (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hτ : ∀ g, ScopedEquation.Satisfied τ ((presentedDiagramOver δ).underlyingEquation g))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount)) :
    ∀ e, ScopedEquation.Satisfied (liftSolution block δ hi τ κ)
      ((presentedDiagramOver (expanded block δ hi)).underlyingEquation e) := by
  let G := gluing block δ hi
  let θ := fun v : Fin δ.presentation.graph.vertexCount =>
    (atVertex block δ v).solution.substitution
  have hΘ := liftSolution_embed block δ hi τ κ
  refine (G.satisfied_iff rfl _).mpr ⟨fun v f => ?_, fun g => ?_⟩
  · have hfun : (fun a x => liftSolution block δ hi τ κ (G.embed v a) x) =
        fun a x => ScopedTerm.substAcross (partLift block δ τ κ v) (θ v a x) := by
      funext a x
      exact hΘ v a x
    rw [hfun]
    exact (ScopedTerm.substAcross_comp (θ v) (partLift block δ τ κ v) _).symm.trans
      ((congrArg (ScopedTerm.substAcross (partLift block δ τ κ v))
        ((atVertex block δ v).solution.solves f)).trans
        (ScopedTerm.substAcross_comp (θ v) (partLift block δ τ κ v) _))
  · rw [G.underlyingEquation_linkEdge rfl g]
    change ScopedTerm.subst (liftSolution block δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort block δ g true).val.vertex)
          (Term.underlying (endSource block δ g true).value)) =
      ScopedTerm.subst (liftSolution block δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort block δ g false).val.vertex)
          (Term.underlying (endSource block δ g false).value))
    exact (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).trans
      ((endEquation_side block δ τ κ g true).symm.trans
        ((congrArg (ScopedTerm.substAcross κ) (hτ g)).trans
          ((endEquation_side block δ τ κ g false).trans
            (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).symm)))

/-- **If `Δ` is correct, so is its expansion**: the blocks' principal solutions, followed by
`Δ`'s solution read through the blocks' permutations, solve the expansion's equations
(`liftSolution_solves`). -/
theorem expanded_correct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022) :
    (presentedDiagramOver (expanded block δ hi)).correct2022 := by
  obtain ⟨τ, hτ⟩ := hc
  have hN : 0 < (gluing block δ hi).graph.vertexCount :=
    ((gluing block δ hi).graph_connected (gluing block δ hi).skeleton_connected).1
  exact ⟨liftSolution block δ hi τ (fun _ y => .var ⟨0, hN⟩ y),
    liftSolution_solves block δ hi τ hτ _⟩

/-! ### Saturation -/

/-- **The end of a link at a port of `Δ` is the corresponding free port of the block
there** (M6's interface): the block's port for the position of the star (`StarBlock.port`). -/
theorem linkEnd_of_port (v : Fin δ.presentation.graph.vertexCount)
    (k : Fin (R.starAt (occ δ v)).1) (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (h : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) = ⟨v, k.val⟩) :
    (gluingData block δ).linkEnd g b =
      (⟨v, ((atVertex block δ v).port.forward k).val.vertex⟩,
        ((atVertex block δ v).port.forward k).val.position) := by
  rw [linkEnd_eq]
  have hv : endVertex δ g b = v := by
    have := congrArg RayPort.vertex h
    cases b <;> exact this
  have hk : (endRay δ g b).position.val = k.val :=
    (endRay_index δ g b).trans (congrArg RayPort.position h)
  have gen : ∀ (w : Fin δ.presentation.graph.vertexCount) (k' : Fin (R.starAt (occ δ w)).1),
      w = v → k'.val = k.val →
      ((⟨w, ((atVertex block δ w).port.forward k').val.vertex⟩,
          ((atVertex block δ w).port.forward k').val.position) :
        (gluingData block δ).Vertex × Nat) =
        (⟨v, ((atVertex block δ v).port.forward k).val.vertex⟩,
          ((atVertex block δ v).port.forward k).val.position) := by
    rintro w k' rfl hk'
    rw [Fin.ext hk']
  exact gen _ (endRay δ g b).position hv hk

/-- **A free port of a block that no link uses comes from a port of `Δ` that no edge
uses.** -/
theorem port_free_of_noLink (v : Fin δ.presentation.graph.vertexCount)
    (q : {p // FreePort (presentedDiagramOver (atVertex block δ v).diagram) p})
    (hnolink : ∀ g b, (gluingData block δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position)) :
    ¬ PortIncident (presentedDiagramOver δ) ⟨v, ((atVertex block δ v).port.backward q).val⟩ := by
  rintro ⟨g, hg⟩
  have hq : (atVertex block δ v).port.forward ((atVertex block δ v).port.backward q) = q :=
    (atVertex block δ v).port.rightInv q
  rcases hg with hg | hg
  · apply hnolink g true
    rw [linkEnd_of_port block δ v _ g true hg, hq]
  · apply hnolink g false
    rw [linkEnd_of_port block δ v _ g false hg, hq]

/-- **If `Δ` is saturated, so is its expansion**, when a free port of a block that is
linkable in `Φ` comes from a ray of its star that is linkable in `R` (`hlink`): a linkable
free port of the expansion is a free port of its block that no link uses
(`Gluing.freePort_embed_iff`), so it would give a linkable port of `Δ` that no edge uses
(`rayInjectiveSaturated_iff_not_linkable`). -/
theorem expanded_saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (hlink : ∀ (o : R.Occurrence)
      (q : {p // FreePort (presentedDiagramOver (block o).diagram) p}),
      Φ.RayLinkableAt S ((block o).diagram.presentation.map.vertex q.val.vertex) q.val.position →
        R.RayLinkableAt S o.val ((block o).port.backward q).val) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (expanded block δ hi)),
      expanded_rayInjective block δ hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨w, pos⟩ hninc hl
  obtain ⟨v, a, rfl⟩ := (gluing block δ hi).vertex_cases w
  have hfree : FreePort ((gluing block δ hi).diagramOver rfl)
      ⟨(gluing block δ hi).embed v a, pos⟩ := ⟨hl.portAvailable, hninc⟩
  obtain ⟨hpart, hnolink⟩ := ((gluing block δ hi).freePort_embed_iff rfl v a pos).mp hfree
  have hl' : Φ.RayLinkableAt S ((atVertex block δ v).diagram.presentation.map.vertex a) pos := by
    have h := (PresentedDiagram.linkable_iff (expanded block δ hi) _).mp hl
    rwa [show (expanded block δ hi).presentation.map.vertex ((gluing block δ hi).embed v a) =
      (atVertex block δ v).diagram.presentation.map.vertex a from
        (gluing block δ hi).label_embed v a] at h
  exact (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat _
    (port_free_of_noLink block δ v ⟨⟨a, pos⟩, hpart⟩ hnolink)
    ((PresentedDiagram.linkable_iff δ _).mpr (hlink (occ δ v) ⟨⟨a, pos⟩, hpart⟩ hl'))

/-! ### Free ports -/

/-- An available port of `Δ` is a position of the star at its vertex. -/
theorem position_lt_of_available {v : Fin δ.presentation.graph.vertexCount} {k : Nat}
    (h : PortAvailable (presentedDiagramOver δ) ⟨v, k⟩) : k < (R.starAt (occ δ v)).1 :=
  ((presentedDiagramOver δ).portAvailable_iff ⟨v, k⟩).mp h

/-- The position of the star at a free port of `Δ`. -/
def freePosition (p : {p // FreePort (presentedDiagramOver δ) p}) :
    Fin (R.starAt (occ δ p.val.vertex)).1 :=
  ⟨p.val.position, position_lt_of_available δ p.property.1⟩

/-- **The free port of the block at a free port of `Δ`** (M6's interface): the block's
port for the position of the star there. -/
def blockPort (p : {p // FreePort (presentedDiagramOver δ) p}) :
    {q // FreePort (presentedDiagramOver (atVertex block δ p.val.vertex).diagram) q} :=
  (atVertex block δ p.val.vertex).port.forward (freePosition δ p)

/-- The origin of an end at a free port of a block is the position of that free port. -/
theorem endOrigin_port (v : Fin δ.presentation.graph.vertexCount)
    (q : {q // FreePort (presentedDiagramOver (atVertex block δ v).diagram) q}) :
    endOrigin block δ (⟨v, q.val.vertex⟩, q.val.position) =
      (v, ((atVertex block δ v).port.backward q).val) := by
  change (v, portPosition block δ v ⟨q.val.vertex, q.val.position⟩) = _
  unfold portPosition
  split
  · rfl
  · exact absurd q.property ‹_›

/-- **A free port of `Δ` gives a free port of its expansion**: the free port of the block
at its vertex, which no link uses. -/
noncomputable def expansionPort (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    {q // FreePort (presentedDiagramOver (expanded block δ hi)) q} :=
  ⟨⟨(gluing block δ hi).embed p.val.vertex (blockPort block δ p).val.vertex,
      (blockPort block δ p).val.position⟩,
    ((gluing block δ hi).freePort_embed_iff rfl _ _ _).mpr ⟨(blockPort block δ p).property,
      fun g b hg => by
        have h' : (endVertex δ g b,
            (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) =
            (p.val.vertex, ((atVertex block δ p.val.vertex).port.backward
              (blockPort block δ p)).val) :=
          (endOrigin_linkEnd block δ g b).symm.trans
            ((congrArg (endOrigin block δ) hg).trans (endOrigin_port block δ _ _))
        have hk : ((atVertex block δ p.val.vertex).port.backward (blockPort block δ p)).val =
            p.val.position := by
          unfold blockPort
          rw [(atVertex block δ p.val.vertex).port.leftInv]
          rfl
        have h : (endVertex δ g b,
            (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) =
            (p.val.vertex, p.val.position) := h'.trans (congrArg (Prod.mk _) hk)
        apply p.property.2
        refine ⟨g, ?_⟩
        have hport : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) = p.val :=
          RayPort.ext (by cases b <;> exact congrArg Prod.fst h) (congrArg Prod.snd h)
        cases b
        · exact Or.inr hport
        · exact Or.inl hport⟩⟩

/-- The free port of `Δ` behind a free port of a block that no link uses. -/
theorem back_free (v : Fin δ.presentation.graph.vertexCount)
    (q : {q // FreePort (presentedDiagramOver (atVertex block δ v).diagram) q})
    (hnolink : ∀ g b, (gluingData block δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position)) :
    FreePort (presentedDiagramOver δ) ⟨v, ((atVertex block δ v).port.backward q).val⟩ :=
  ⟨portAvailable_of_ray _ _ (R.rayAt (occ δ v) ((atVertex block δ v).port.backward q)) rfl,
    port_free_of_noLink block δ v q hnolink⟩

/-- **A free port of the expansion comes from a free port of `Δ`.** -/
noncomputable def expansionPortBack (hi : DiagramRayInjective (presentedDiagramOver δ))
    (q : {q // FreePort (presentedDiagramOver (expanded block δ hi)) q}) :
    {p // FreePort (presentedDiagramOver δ) p} :=
  let x := (gluing block δ hi).vertexNumbering.forward q.val.vertex
  have hx : (gluing block δ hi).embed x.1 x.2 = q.val.vertex :=
    (gluing block δ hi).vertexNumbering.leftInv q.val.vertex
  have hq : FreePort (presentedDiagramOver (expanded block δ hi))
      ⟨(gluing block δ hi).embed x.1 x.2, q.val.position⟩ := hx ▸ q.property
  have hparts := ((gluing block δ hi).freePort_embed_iff rfl x.1 x.2 q.val.position).mp hq
  ⟨⟨x.1, ((atVertex block δ x.1).port.backward ⟨⟨x.2, q.val.position⟩, hparts.1⟩).val⟩,
    back_free block δ x.1 ⟨⟨x.2, q.val.position⟩, hparts.1⟩ hparts.2⟩

/-- Reading a free port back at a glued vertex, known to be a given block's vertex. -/
private theorem back_eq (hi : DiagramRayInjective (presentedDiagramOver δ))
    (x : (gluing block δ hi).Vertex) (v : Fin δ.presentation.graph.vertexCount)
    (a : Fin (partSize block δ v)) (hx : x = ⟨v, a⟩) (pos : Nat)
    (h₁ : FreePort (presentedDiagramOver (atVertex block δ x.1).diagram) ⟨x.2, pos⟩)
    (h₂ : FreePort (presentedDiagramOver (atVertex block δ v).diagram) ⟨a, pos⟩) :
    (⟨x.1, ((atVertex block δ x.1).port.backward ⟨⟨x.2, pos⟩, h₁⟩).val⟩ :
      RayPort δ.presentation.graph) =
      ⟨v, ((atVertex block δ v).port.backward ⟨⟨a, pos⟩, h₂⟩).val⟩ := by
  subst hx
  rfl

theorem expansionPortBack_expansionPort (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    expansionPortBack block δ hi (expansionPort block δ hi p) = p := by
  apply Subtype.ext
  have hx : (gluing block δ hi).vertexNumbering.forward
      ((gluing block δ hi).embed p.val.vertex (blockPort block δ p).val.vertex) =
      ⟨p.val.vertex, (blockPort block δ p).val.vertex⟩ :=
    (gluing block δ hi).vertexNumbering.rightInv _
  refine (back_eq block δ hi _ _ _ hx _ _ (blockPort block δ p).property).trans ?_
  have hk : (atVertex block δ p.val.vertex).port.backward
      ⟨⟨(blockPort block δ p).val.vertex, (blockPort block δ p).val.position⟩,
        (blockPort block δ p).property⟩ = freePosition δ p :=
    (atVertex block δ p.val.vertex).port.leftInv _
  exact RayPort.ext rfl (congrArg Fin.val hk)

theorem expansionPort_expansionPortBack (hi : DiagramRayInjective (presentedDiagramOver δ))
    (q : {q // FreePort (presentedDiagramOver (expanded block δ hi)) q}) :
    expansionPort block δ hi (expansionPortBack block δ hi q) = q := by
  apply Subtype.ext
  let x := (gluing block δ hi).vertexNumbering.forward q.val.vertex
  have hx : (gluing block δ hi).embed x.1 x.2 = q.val.vertex :=
    (gluing block δ hi).vertexNumbering.leftInv _
  have hq : FreePort (presentedDiagramOver (expanded block δ hi))
      ⟨(gluing block δ hi).embed x.1 x.2, q.val.position⟩ := by
    rw [hx]
    exact q.property
  have hp := (((gluing block δ hi).freePort_embed_iff rfl x.1 x.2 q.val.position).mp hq).1
  have hval : (blockPort block δ (expansionPortBack block δ hi q)).val = ⟨x.2, q.val.position⟩ :=
    congrArg Subtype.val ((atVertex block δ x.1).port.rightInv ⟨⟨x.2, q.val.position⟩, hp⟩)
  have hv := (congrArg ((gluing block δ hi).embed x.1) (congrArg RayPort.vertex hval)).trans hx
  have hpos := congrArg RayPort.position hval
  exact RayPort.ext hv hpos

/-- **The free ports of `Δ` are those of its expansion** (M6's interface): a free port
of `Δ` goes to the block's free port for its position (`blockPort`), which no link uses. -/
noncomputable def freePorts (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    IndexBijection {p // FreePort (presentedDiagramOver δ) p}
      {q // FreePort (presentedDiagramOver (expanded block δ hi)) q} where
  forward := expansionPort block δ hi
  backward := expansionPortBack block δ hi
  leftInv := expansionPortBack_expansionPort block δ hi
  rightInv := expansionPort_expansionPortBack block δ hi

/-! ### Free rays and outputs -/

/-- **A free ray of `Δ` is the block's output there, renamed back.** -/
theorem freeRayTerm_presented (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (presentedDiagramOver δ).freeRayTerm p = ScopedTerm.fromTerm p.val.vertex
      (Term.rename (atVertex block δ p.val.vertex).permutation.backward
        (((atVertex block δ p.val.vertex).solution.actualisation (blockPort block δ p)).toSource
          (ScopeCode.forFin _))) := by
  have hval : ((presentedDiagramOver δ).freeRay p).value =
      (R.starAt (occ δ p.val.vertex)).2 (freePosition δ p) :=
    IndexedRay.value_eq_of_position _ (R.rayAt _ (freePosition δ p))
      ((presentedDiagramOver δ).freeRay_index p)
  change ScopedTerm.fromTerm p.val.vertex ((presentedDiagramOver δ).freeRay p).value = _
  rw [hval]
  exact congrArg (ScopedTerm.fromTerm p.val.vertex)
    ((Term.rename_backward_forward _ _).symm.trans
      (congrArg (Term.rename _) ((atVertex block δ p.val.vertex).value (freePosition δ p))))

/-- **A free ray of the expansion is the block's free ray** at the corresponding free
port. -/
theorem freeRayTerm_expanded (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (presentedDiagramOver (expanded block δ hi)).freeRayTerm (expansionPort block δ hi p) =
      ScopedTerm.fromTerm
        ((gluing block δ hi).embed p.val.vertex (blockPort block δ p).val.vertex)
        ((presentedDiagramOver (atVertex block δ p.val.vertex).diagram).freeRay
          (blockPort block δ p)).value := by
  have hlabel := (gluing block δ hi).label_embed p.val.vertex (blockPort block δ p).val.vertex
  have hval : ((presentedDiagramOver (expanded block δ hi)).freeRay
      (expansionPort block δ hi p)).value =
      ((presentedDiagramOver (atVertex block δ p.val.vertex).diagram).freeRay
        (blockPort block δ p)).value :=
    IndexedRay.value_eq_of_position _
      (IndexedRay.castOcc hlabel.symm
        ((presentedDiagramOver (atVertex block δ p.val.vertex).diagram).freeRay
          (blockPort block δ p)))
      (((presentedDiagramOver (expanded block δ hi)).freeRay_index
        (expansionPort block δ hi p)).trans
        (DiagramOver.freeRay_index _ (blockPort block δ p)).symm)
  change ScopedTerm.fromTerm _
    ((presentedDiagramOver (expanded block δ hi)).freeRay (expansionPort block δ hi p)).value = _
  rw [hval]
  rfl

/-- **The expansion's output is an instance of `Δ`'s.** A principal solution of the
expansion, moved to a block, factors through the block's principal solution (the note's
(F2)); the factors, read through the blocks' permutations, solve `Δ`, so they are an
instance of `Δ`'s principal solution, and so is the expansion's output of `Δ`'s. -/
theorem expansion_output_instance (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (presentedDiagramOver (expanded block δ hi)).PrincipalProblemSolution) :
    ∃ l : Fin δ.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross l (uD.actualisation p) =
        uX.actualisation (expansionPort block δ hi p) := by
  classical
  let G := gluing block δ hi
  have hsol := (G.satisfied_iff rfl uX.substitution).mp uX.solves
  have hfac : ∀ v : Fin δ.presentation.graph.vertexCount,
      ∃ μ : Fin (partSize block δ v) → Nat → ScopedTerm σ (Fin G.graph.vertexCount),
        ∀ a x, uX.substitution (G.embed v a) x = ScopedTerm.substAcross μ
          ((atVertex block δ v).solution.substitution a x) := by
    intro v
    exact (atVertex block δ v).solution.factor_substAcross
      ⟨0, (atVertex block δ v).diagram.connected.1⟩
      (fun a x => uX.substitution (G.embed v a) x) (fun f => hsol.1 v f)
  let μ := fun v => Classical.choose (hfac v)
  have hμ : ∀ v a x, uX.substitution (G.embed v a) x = ScopedTerm.substAcross (μ v)
      ((atVertex block δ v).solution.substitution a x) :=
    fun v => Classical.choose_spec (hfac v)
  have hpos : ∀ v, 0 < partSize block δ v :=
    fun v => (atVertex block δ v).diagram.connected.1
  let ν : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin G.graph.vertexCount) :=
    fun v z => μ v
      (ScopeCode.forFinDecode (partSize block δ v) (hpos v)
        ((atVertex block δ v).permutation.forward z)).1
      (ScopeCode.forFinDecode (partSize block δ v) (hpos v)
        ((atVertex block δ v).permutation.forward z)).2
  have hA : ∀ v (U : ScopedTerm σ (Fin (partSize block δ v))),
      ScopedTerm.substAcross
        (fun b y => ν v ((atVertex block δ v).permutation.backward
          ((ScopeCode.forFin (partSize block δ v)).encode b y))) U =
        ScopedTerm.substAcross (μ v) U := by
    intro v U
    congr 1
    funext b y
    simp only [ν, VariablePermutation.rightInv, ScopeCode.forFinDecode_encode]
  have hB : ∀ g, ScopedTerm.substAcross ν ((presentedDiagramOver δ).underlyingEquation g).lhs =
      ScopedTerm.substAcross ν ((presentedDiagramOver δ).underlyingEquation g).rhs := by
    intro g
    have side : ∀ b, ScopedTerm.substAcross ν (ScopedTerm.fromTerm (endVertex δ g b)
          (Term.underlying (endRay δ g b).value)) =
        ScopedTerm.subst uX.substitution (ScopedTerm.fromTerm
          (G.embed (endVertex δ g b) (endPort block δ g b).val.vertex)
          (Term.underlying (endSource block δ g b).value)) := by
      intro b
      refine (congrArg
        (fun t => ScopedTerm.substAcross ν (ScopedTerm.fromTerm (endVertex δ g b) t))
        (endRay_underlying block δ g b)).trans ?_
      refine (ScopedTerm.substAcross_fromTerm_rename_toSource _ _ _ _ _).trans ?_
      refine (hA _ _).trans ?_
      exact (ScopedTerm.subst_fromTerm_of_eq uX.substitution _ _ _ (μ _) (hμ _ _) _).symm
    have hlink := hsol.2 g
    rw [G.underlyingEquation_linkEdge rfl g] at hlink
    exact (side true).trans (hlink.trans (side false).symm)
  obtain ⟨l, hl⟩ := uD.factor_substAcross ⟨0, δ.connected.1⟩ ν hB
  refine ⟨l, fun p => ?_⟩
  have hν : (fun v x => ScopedTerm.substAcross l (uD.substitution v x)) = ν :=
    funext fun v => funext fun x => (hl v x).symm
  refine (ScopedTerm.substAcross_comp uD.substitution l _).trans ?_
  rw [hν]
  refine (congrArg (ScopedTerm.substAcross ν) (freeRayTerm_presented block δ p)).trans ?_
  refine (ScopedTerm.substAcross_fromTerm_rename_toSource _ _ _ _ _).trans ?_
  refine (hA _ _).trans ?_
  refine Eq.trans ?_
    (congrArg (ScopedTerm.subst uX.substitution) (freeRayTerm_expanded block δ hi p)).symm
  exact (ScopedTerm.subst_fromTerm_of_eq uX.substitution _ _ _ (μ _) (hμ _ _) _).symm

/-- **`Δ`'s output is an instance of the expansion's.** The blocks' principal solutions
followed by `Δ`'s, moved to one vertex of the expansion by an injective code of `Δ`'s
variables, solve the expansion (`liftSolution_solves`), so they are an instance of its
principal solution; decoding gives `Δ`'s output back. -/
theorem presented_output_instance (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (presentedDiagramOver (expanded block δ hi)).PrincipalProblemSolution) :
    ∃ l : Fin (expanded block δ hi).presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross l (uX.actualisation (expansionPort block δ hi p)) =
        uD.actualisation p := by
  let G := gluing block δ hi
  have hN : 0 < (expanded block δ hi).presentation.graph.vertexCount :=
    (G.graph_connected G.skeleton_connected).1
  have hm : 0 < δ.presentation.graph.vertexCount := δ.connected.1
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount) :=
    fun v z => .var ⟨0, hN⟩ ((ScopeCode.forFin δ.presentation.graph.vertexCount).encode v z)
  let κ' : Fin (expanded block δ hi).presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) :=
    fun _ k => .var (ScopeCode.forFinDecode _ hm k).1 (ScopeCode.forFinDecode _ hm k).2
  obtain ⟨μ, hμ⟩ := uX.principal (liftSolution block δ hi uD.substitution κ)
    (liftSolution_solves block δ hi uD.substitution uD.solves κ)
  refine ⟨fun w x => ScopedTerm.substAcross κ' (μ w x), fun p => ?_⟩
  have hE : ScopedTerm.substAcross κ (uD.actualisation p) =
      ScopedTerm.subst μ (uX.actualisation (expansionPort block δ hi p)) := by
    have lhs : ScopedTerm.substAcross κ (uD.actualisation p) =
        ScopedTerm.substAcross (partLift block δ uD.substitution κ p.val.vertex)
          ((atVertex block δ p.val.vertex).solution.actualisation (blockPort block δ p)) := by
      refine (congrArg (fun t => ScopedTerm.substAcross κ (ScopedTerm.subst uD.substitution t))
        (freeRayTerm_presented block δ p)).trans ?_
      exact (congrArg (ScopedTerm.substAcross κ)
        (ScopedTerm.subst_fromTerm_rename_toSource _ _ _ _ _)).trans
        (ScopedTerm.substAcross_substAcross _ _ _)
    have rhs : ScopedTerm.subst μ (uX.actualisation (expansionPort block δ hi p)) =
        ScopedTerm.substAcross (partLift block δ uD.substitution κ p.val.vertex)
          ((atVertex block δ p.val.vertex).solution.actualisation (blockPort block δ p)) := by
      refine (congrArg (fun t => ScopedTerm.subst μ (ScopedTerm.subst uX.substitution t))
        (freeRayTerm_expanded block δ hi p)).trans ?_
      refine (ScopedTerm.subst_comp uX.substitution μ _).trans ?_
      exact ScopedTerm.subst_fromTerm_of_eq _ _ _ _ _
        (fun x => (hμ _ x).symm.trans (liftSolution_embed block δ hi _ κ _ _ x)) _
    exact lhs.trans rhs.symm
  refine (ScopedTerm.substAcross_comp μ κ' _).symm.trans ?_
  rw [← hE]
  exact ScopedTerm.substAcross_encode_decode hm _ _

/-- **The two outputs are equivalent along the bijection of free ports**, whichever
principal solutions are chosen. -/
theorem expansion_outputEquivalent (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (presentedDiagramOver (expanded block δ hi)).PrincipalProblemSolution) :
    OutputEquivalentAlong (freePorts block δ hi) uD.actualisation uX.actualisation := by
  obtain ⟨l, hl⟩ := expansion_output_instance block δ hi uD uX
  obtain ⟨l', hl'⟩ := presented_output_instance block δ hi uD uX
  exact ⟨⟨l, hl⟩, ⟨l', fun q =>
    (congrArg (fun q => ScopedTerm.substAcross l' (uX.actualisation q))
      ((freePorts block δ hi).rightInv q)).symm.trans (hl' _)⟩⟩

/-- **So they are variants.** -/
theorem expansion_outputVariant (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (presentedDiagramOver (expanded block δ hi)).PrincipalProblemSolution) :
    OutputVariant uD.actualisation uX.actualisation :=
  OutputEquivalent.variant ⟨_, expansion_outputEquivalent block δ hi uD uX⟩

/-- **The expansion keeps the entry** (M6's and M7's interface): a class that `Δ` presents
and one that its expansion presents have the same entry in `rayInjectiveExecution`, as
α-classes of stars up to reindexing. Neither class's saturation is used beyond its
existence. -/
theorem rayInjectiveExecution_expanded
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    {c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    {c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S}
    (hc' : sourceDiagramOf (presentedDiagramOver (expanded block δ hi)) = c'.val.val) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c := by
  obtain ⟨uD⟩ := (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU
    (c.correct_of_class hc) (hMGU _)
  obtain ⟨uX⟩ :=
    (presentedDiagramOver (expanded block δ hi)).principalProblemSolution_exists_of_singleMGU
      (c'.correct_of_class hc') (hMGU _)
  exact ((rayInjectiveExecution_eq hMGU (d := c) ⟨presentedDiagramOver δ, hc, uD⟩).trans
    ((Quotient.sound
      ((expansion_outputVariant block δ hi uD uX).outputRawStar_variant _ _ _ _)).trans
      (rayInjectiveExecution_eq hMGU (d := c')
        ⟨presentedDiagramOver (expanded block δ hi), hc', uX⟩).symm)).symm

end BlockExpansion

/-! ## The ends of the links, as ports of the expansion -/

namespace BlockExpansion

variable {σ : Signature} {R Φ : RawConstellation σ} {S : Bool → Nat → Prop}
  (block : ∀ o : R.Occurrence, StarBlock Φ S (R.starAt o)) (δ : PresentedDiagram R S)

/-- **The ends of the link at an edge are the free ports of the blocks at the edge's ends**, as
ports of the expansion (`linkEnd_eq`). -/
theorem linkPort_eq (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    cond b ((gluing block δ hi).presentation.leftPort ((gluing block δ hi).linkEdge g))
        ((gluing block δ hi).presentation.rightPort ((gluing block δ hi).linkEdge g)) =
      ⟨(gluing block δ hi).embed (endVertex δ g b) (endPort block δ g b).val.vertex,
        (endPort block δ g b).val.position⟩ := by
  apply (gluing block δ hi).portOf_injective
  refine Eq.trans ?_ ((gluing block δ hi).portOf_embed _ _ _).symm
  have hE : (gluing block δ hi).edgeNumbering.forward ((gluing block δ hi).linkEdge g) = .inr g :=
    (gluing block δ hi).edgeNumbering.rightInv _
  cases b
  · exact ((gluing block δ hi).portOf_rightPort _).trans
      ((congrArg (fun E => (gluing block δ hi).edgeEnd E false) hE).trans
        (((gluing block δ hi).edgeEnd_inr g false).trans (linkEnd_eq block δ g false)))
  · exact ((gluing block δ hi).portOf_leftPort _).trans
      ((congrArg (fun E => (gluing block δ hi).edgeEnd E true) hE).trans
        (((gluing block δ hi).edgeEnd_inr g true).trans (linkEnd_eq block δ g true)))

end BlockExpansion

/-! ## Isomorphic diagrams have isomorphic expansions -/

namespace BlockExpansion

variable {σ : Signature} {R Φ : RawConstellation σ} {S : Bool → Nat → Prop}
  (block : ∀ o : R.Occurrence, StarBlock Φ S (R.starAt o))
  {δ δ' : PresentedDiagram R S}
  (iso : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver δ'))

/-- **Corresponding vertices are at one occurrence.** -/
theorem occ_iso (v : Fin δ.presentation.graph.vertexCount) :
    occ δ v = occ δ' (iso.vertex.forward v) :=
  Subtype.ext (iso.starLabel v)

/-- So their blocks are one diagram. -/
theorem partOver_iso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (v : Fin δ.presentation.graph.vertexCount) :
    (gluing block δ hi).partOver rfl v = (gluing block δ' hi').partOver rfl (iso.vertex.forward v) := by
  show (⟨Φ, rfl, (block (occ δ v)).diagram⟩ : DiagramOver (quotientOfRaw Φ) S) =
    ⟨Φ, rfl, (block (occ δ' (iso.vertex.forward v))).diagram⟩
  rw [occ_iso iso v]

/-- The isomorphisms of the blocks: identities. -/
noncomputable def partIsoOfIso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (v : Fin δ.presentation.graph.vertexCount) :
    DiagramOverIsomorphism ((gluing block δ hi).partOver rfl v)
      ((gluing block δ' hi').partOver rfl (iso.vertex.forward v)) :=
  DiagramOverIsomorphism.ofEq (partOver_iso block iso hi hi' v)

/-- **Equal positions of the stars at equal occurrences are one free port of one block**: the
same vertex and the same position. -/
theorem port_congr {o o' : R.Occurrence} (ho : o = o') {k : Fin (R.starAt o).1}
    {k' : Fin (R.starAt o').1} (hk : k.val = k'.val) :
    ((block o).port.forward k).val.vertex.val = ((block o').port.forward k').val.vertex.val ∧
      ((block o).port.forward k).val.position = ((block o').port.forward k').val.position := by
  subst ho
  obtain rfl : k = k' := Fin.ext hk
  exact ⟨rfl, rfl⟩

/-- The port of an edge at an end is at the end's vertex. -/
theorem edgePort_vertex (δ : PresentedDiagram R S) (g : Fin δ.presentation.graph.edgeCount)
    (b : Bool) :
    (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).vertex = endVertex δ g b := by
  cases b <;> rfl

/-- **Corresponding ends of edges give corresponding ends of links**: one position of one star is
one free port of its block. -/
theorem linkEnd_iso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (g : Fin δ.presentation.graph.edgeCount)
    (g' : Fin δ'.presentation.graph.edgeCount) (b b' : Bool)
    (h : mapRayPort iso.vertex (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)) =
      cond b' (δ'.presentation.leftPort g') (δ'.presentation.rightPort g')) :
    Gluing.mapEnd iso.vertex (partIsoOfIso block iso hi hi') ((gluing block δ hi).linkEnd g b) =
      (gluing block δ' hi').linkEnd g' b' := by
  have hv : iso.vertex.forward (endVertex δ g b) = endVertex δ' g' b' :=
    (congrArg iso.vertex.forward (edgePort_vertex δ g b).symm).trans
      ((congrArg RayPort.vertex h).trans (edgePort_vertex δ' g' b'))
  have hpos := congrArg RayPort.position h
  have ho : occ δ (endVertex δ g b) = occ δ' (endVertex δ' g' b') :=
    (occ_iso iso _).trans (congrArg (occ δ') hv)
  obtain ⟨hvert, hposn⟩ := port_congr block ho (k := (endRay δ g b).position)
    (k' := (endRay δ' g' b').position)
    ((endRay_index δ g b).trans (hpos.trans (endRay_index δ' g' b').symm))
  refine (congrArg (Gluing.mapEnd (G := gluing block δ hi) (G' := gluing block δ' hi') iso.vertex
    (partIsoOfIso block iso hi hi')) (linkEnd_eq block δ g b)).trans
      (Eq.trans ?_ (linkEnd_eq block δ' g' b').symm)
  exact Prod.ext (sigmaFin_ext (n := (gluing block δ' hi').vertexCount) hv
    ((DiagramOverIsomorphism.ofEq_vertex _ _).trans hvert)) hposn

/-- **The expansions of isomorphic diagrams are isomorphic gluings**: the same blocks at
corresponding vertices, and the links at corresponding edges. -/
noncomputable def gluingIsomorphism (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) :
    GluingIsomorphism (gluing block δ hi) (gluing block δ' hi') where
  part := iso.vertex
  partIso := partIsoOfIso block iso hi hi'
  link := iso.edge
  linkEnd g := by
    rcases iso.rayLink g with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨linkEnd_iso block iso hi hi' g _ true true h1,
        linkEnd_iso block iso hi hi' g _ false false h2⟩
    · exact Or.inr ⟨linkEnd_iso block iso hi hi' g _ true false h1,
        linkEnd_iso block iso hi hi' g _ false true h2⟩

/-- **Isomorphic diagrams have isomorphic expansions**, along any blocks
(`GluingIsomorphism.glued`). -/
noncomputable def expandedIsomorphism (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) :
    DiagramOverIsomorphism (presentedDiagramOver (expanded block δ hi))
      (presentedDiagramOver (expanded block δ' hi')) :=
  (gluingIsomorphism block iso hi hi').glued rfl

end BlockExpansion

end TranscendentalSyntax.SourceStellar
