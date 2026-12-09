import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.StagedExecutionContraction
import TranscendentalSyntax.StagedExecutionExpansion

/-!
# Staged execution on classes: the round trip, the surjection and rigidity

`StagedExecutionContraction` and `StagedExecutionExpansion` prove the two lifts of agent CMP's
Theorem A1 (#58 record 7523996610, as #58 records 7524947836 and 7525354140 correct and set it).
This module proves, on classes, the paper's Theorem `thm:surjection`: the expansion on classes
(`stagedExpansionClass`) is well defined, keeps entries, is onto under objectivity, (Sep), (L1)
and (L2), and is one-to-one under (L1), (L2) and (Rig).
- **Equal entries (T1)** (`stagedEntriesAgree_holds`): `StagedExecution`'s target
  `StagedEntriesAgree`, from the two lifts.
- **Well defined** (`stagedExpansionClass_eq`): the expansion of a class is the class of the
  staged expansion of any presentation of it on the raw `Ψ′ ⊎ Ex(Ψ)`. Isomorphic diagrams have
  isomorphic expansions along any blocks, with no hypothesis (`BlockExpansion.gluingIsomorphism`,
  `BlockExpansion.expandedIsomorphism`, `stagedExpansionIsomorphism`).
- **The round trip (M6)** (`StagedRoundTrip`, `stagedRoundTrip_holds`): the expansion of the class
  of the contraction of a presentation `δ` is the class `δ` presents
  (`StagedContraction.stagedExpansionClass_contractionClass`).
  - The expansion of the contraction and the decomposition of `δ` along the odd predicate are
    isomorphic gluings (`StagedContraction.contractionGluingIsomorphism`). Part by part
    (`StagedContraction.expansionPartIso`): at a block, its chosen isomorphism with its class's
    representative (`StagedContraction.blockPartIso`); at a star of `Ψ′`, the one-vertex diagram
    (`StagedContraction.singletonPartIso`). The links' ends correspond
    (`StagedContraction.expansionPartIso_port`, `StagedContraction.mapEnd_contraction`).
  - Gluing the decomposition gives `δ` back (`DiagramOver.PartPredicate.decompose_isomorphism`;
    `StagedContraction.expansionContractionIsomorphism`).
- **The surjection** (`StagedExpansionClassSurjective`, `stagedExpansionClassSurjective_holds`):
  the expansion on classes keeps entries and is onto (`stagedExpansionClass_surjective`), the
  preimage of a class being the class of the contraction of its presentation on the raw
  `Ψ′ ⊎ Ψ`. So `StagedExecution`'s target `StagedExpansionSurjective` holds with
  `stagedExpansionClass` as the map (`stagedExpansionSurjective_holds`).
- **Rigidity** (`RawConstellation.Rigid`), the paper's (Rig): every automorphism of the aligned
  diagram of a class of `Ψ` whose star labels a vertex of some correct saturated diagram over
  `Ψ′ ⊎ Ex(Ψ)` fixes each of its free ports. Its strong form, for every class, suffices
  (`RawConstellation.rigid_of_forall`).
- **Injectivity under (Rig) (M7)** (`StagedExpansionInjective`, `stagedExpansionInjective_holds`,
  `stagedExpansionClass_injective`), the paper's proof:
  - An isomorphism of glued diagrams under which two vertices are in one part exactly when their
    images are maps parts onto parts (`Gluing.isoParts`). When it and its inverse map edges of
    parts to edges of parts, it sends those of a part to those of the corresponding part
    (`Gluing.exists_embedEdge_of_parts`) and restricts to an isomorphism of corresponding parts
    (`Gluing.isoPart`); when they map links to links, it matches the links (`Gluing.isoLinks`).
    The parts are read back from the glued diagram through the gluing's numberings
    (`Gluing.localVertexOf`, `Gluing.localEdgeOf`, `Gluing.linkOf`).
  - An isomorphism of staged expansions keeps the odd predicate (`DiagramOver.oddPredicate_iso`),
    whose parts are the blocks (`stagedExpansion_partOf_iff`, by
    `stagedExpansion_component_eq_iff`). So it maps blocks onto blocks (`stagedVertexMap`,
    `stagedBlockIso`), the edges of blocks to edges of blocks (`stagedEmbedEdge_iso`), and links
    onto links (`stagedLinkEdge_iso`, `stagedEdgeMap`).
  - Isomorphic blocks are at one occurrence (`stagedBlock_occ_eq`, `stagedOcc_eq`): labels keep
    their parity, and the representatives of two classes, moved into the union, are isomorphic
    only if the classes are equal (`classMapIsoBack`, `classMap_eq_of_iso`).
  - Under (Rig), an isomorphism of the blocks at one star of `Ex(Ψ)`, moved back, is an
    automorphism of the class's aligned diagram, so it keeps the positions of the star
    (`stagedBlock_port_rigid`, `stagedPosition_eq`). So the ends of links correspond
    (`BlockExpansion.linkPort_eq`, `stagedPort_iso`), and the isomorphism descends to one of the
    staged diagrams (`stagedIsoOfExpansions`). The first diagram presents a class, which gives
    (Rig)'s premise at each of its vertices.
- **The bijection** (`StagedExpansionBijective`, `stagedExpansionBijective_holds`,
  `stagedExpansionClass_bijective`): the paper's Theorem `thm:surjection` in full.

**Hypotheses used.** Each lemma takes only the hypotheses it uses.
- Equal entries and well-definedness use none beyond the lifts' and the presentations'
  ray-injectivity.
- The round trip uses the contraction's hypotheses (`StagedHypotheses`: ray-injective, correct,
  saturated, and (Sep)) and objectivity of `Ψ′ ⊎ Ψ`; (L1) and (L2) only for the expansion on
  classes to be defined.
- The surjection uses objectivity of `Ψ` and `Ψ′`, (Sep), (L1) and (L2).
- Injectivity uses (L1) and (L2), only for the expansion on classes to be defined, and (Rig).
  Neither (Sep) nor objectivity is used.
- `OpClosed S`, which `StagedExecution`'s targets carry, is used nowhere.

**Not claimed.**
- Proposition `prop:split`(2): the fibre of the expansion over the class of `exp(ε)` as the
  classes of the reattachments of `ε`, and injectivity at `ε` exactly under (Rig′) at `ε`. It
  needs reattachments, and their correctness and saturation, which rest on the blocks' principal
  solutions being invariant under their automorphisms.
- The counts per entry (`cor:surjection`(2) and (3), `prop:split`(1) and the count of
  `prop:split`(2)), and the contraction on classes beyond the round trip:
  `StagedExecutionCounts` proves them. `prop:split`(3) is not formalised.

**Choices.**
- (Rig)'s premise, "`x_κ` labels a vertex of some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)`",
  reads: some presentation, on the raw `Ψ′ ⊎ Ex(Ψ)`, of a ray-injective correct saturated class
  (the diagrams this reconstruction's execution counts) has a vertex labelled `2o + 1`, where `o`
  is `κ`'s occurrence in `Ex(Ψ)`. An automorphism fixes a free port when it maps the port's
  vertex to itself (`mapRayPort` keeps positions).
- The blocks of a staged expansion are recovered by restricting the isomorphism to the gluing's
  parts (`Gluing.isoPart`), not by decomposing the expansion along the odd predicate
  (`DiagramDecomposition`'s `Gluing.partIsomorphism`, generalised): the odd predicate is used only
  to show that the isomorphism keeps the gluing's partition.
- (Rig) is applied to the restriction of the isomorphism to a block, moved back to the class's
  aligned diagram (`classMapIsoBack`), which moves vertices as the restriction does
  (`classMapIsoBack_vertex`).
- The round trip goes through `GluingIsomorphism`, which is generic in the gluing: it relates
  `BlockExpansion.gluing` to `DiagramOver.PartPredicate.decompose`.

**`Classical.choice`.** Every declaration depends on it except `BlockExpansion.occ_iso`,
`BlockExpansion.edgePort_vertex` and the `Gluing` lemmas of the injectivity part
(`Gluing.localVertexOf`, `Gluing.embed_localVertexOf`, `Gluing.localEdgeOf`,
`Gluing.localEdgeOf_embedEdge`, `Gluing.embedEdge_localEdgeOf`, `Gluing.linkOf`,
`Gluing.linkOf_linkEdge`, `Gluing.linkEdge_linkOf`, `Gluing.leftPort_embedEdge`,
`Gluing.rightPort_embedEdge`, `Gluing.isoPartVertices`, `Gluing.isoPartEdges`, `Gluing.isoPart`,
`Gluing.embed_isoPart`, `Gluing.isoParts`, `Gluing.vertexPart_isoParts`,
`Gluing.vertexPart_isoParts_symm`, `Gluing.exists_embedEdge_of_parts`, `Gluing.isoLinks`,
`Gluing.linkEdge_isoLinks`). It enters through the library's notions the declarations mention:
`presentedDiagramOver`, the classes and their presentations (`onRaw`, `aligned`), the execution,
the staged blocks, and the contraction with its blocks' chosen isomorphisms (`blockIso`). The
module makes no choice of its own.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd ones. The
results are original, not a source's claim (#58 record 7523996610).
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Rigidity -/

section Rigidity

variable {σ : Signature}

/-- **(Rig): the classes of `Ψ` that the staged side uses are rigid at their free ports**, the
paper's condition: for every correct saturated class `κ` of `Ψ` whose star `x_κ` labels a vertex
of some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)`, every automorphism of `δ_κ` fixes each free
port of `δ_κ`.
- The star `x_κ` is the star of `Ex(Ψ)` at the occurrence of `κ`
  (`rayInjectiveExecutionRaw_occurrences`), which `Ψ′ ⊎ Ex(Ψ)` has at the index `2o + 1`.
- It labels a vertex of a correct saturated class `e` over `Ψ′ ⊎ Ex(Ψ)` when some presentation of
  `e` on the raw `Ψ′ ⊎ Ex(Ψ)` has a vertex with that label; isomorphisms over one raw
  constellation keep labels, so one presentation has such a vertex exactly when all do.
- `δ_κ` is the class's aligned diagram (`RayInjectiveCorrectSaturatedDiagram.aligned`), the
  diagram whose free ports number the rays of `x_κ` (`execPort`).
- An automorphism is a `DiagramOverIsomorphism` of `δ_κ` onto itself, the isomorphisms that
  classes are taken up to, and it fixes a free port `p` when it maps `p`'s vertex to itself
  (`mapRayPort`, which keeps the position). -/
def RawConstellation.Rigid
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S,
    (∃ (e : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
        (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S),
        sourceDiagramOf (presentedDiagramOver δ) = e.val.val ∧
          ∃ v, δ.presentation.map.vertex v =
            2 * ((rayInjectiveExecutionRaw_occurrences hMGU).backward κ).val + 1) →
    ∀ (α : DiagramOverIsomorphism (κ.aligned hMGU).diagram (κ.aligned hMGU).diagram)
      (p : RayPort (κ.aligned hMGU).diagram.graph),
      FreePort (κ.aligned hMGU).diagram p → mapRayPort α.vertex p = p

/-- **The strong form of (Rig) suffices**: if every automorphism of the aligned diagram of every
class of `Ψ` fixes each of its free ports, (Rig) holds, for any `Ψ′`. -/
theorem RawConstellation.rigid_of_forall
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ : RawConstellation σ} (Ψ' : RawConstellation σ) {S : Bool → Nat → Prop}
    (h : ∀ (κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S)
      (α : DiagramOverIsomorphism (κ.aligned hMGU).diagram (κ.aligned hMGU).diagram)
      (p : RayPort (κ.aligned hMGU).diagram.graph),
      FreePort (κ.aligned hMGU).diagram p → mapRayPort α.vertex p = p) :
    Ψ.Rigid hMGU Ψ' S :=
  fun κ _ => h κ

end Rigidity

/-! ## The targets -/

/-- **The round trip (M6)** (target): with `Ψ′ ⊎ Ψ` objective, (L1) and (L2), the expansion on
classes sends the class of the contraction of a presentation `δ` on `Ψ′ ⊎ Ψ` that satisfies the
contraction's hypotheses (ray-injective, correct, saturated, and (Sep): `StagedHypotheses`) back
to the class `d` that `δ` presents. -/
def StagedRoundTrip : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
    (hobj : (Ψ'.disjointUnion Ψ).Objective) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S),
    sourceDiagramOf (presentedDiagramOver δ) = d.val.val →
      stagedExpansionClass hMGU hL1 hL2 (StagedContraction.contractionClass hMGU h hobj) = d

/-- **The expansion on classes is an entry-preserving surjection** (target, the first half of the
paper's Theorem `thm:surjection`): with `Ψ` and `Ψ′` objective, (Sep), (L1) and (L2),
`stagedExpansionClass` keeps entries and is onto the correct saturated classes over `Ψ′ ⊎ Ψ`. -/
def StagedExpansionClassSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
      (∀ e, rayInjectiveExecution hMGU (stagedExpansionClass hMGU hL1 hL2 e) =
          rayInjectiveExecution hMGU e) ∧
        Function.Surjective (stagedExpansionClass hMGU hL1 hL2)

/-- **Injectivity under rigidity (M7)** (target): with (L1), (L2) and (Rig), the expansion on
classes is injective: two classes over `Ψ′ ⊎ Ex(Ψ)` with isomorphic expansions are equal. -/
def StagedExpansionInjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    Ψ.Rigid hMGU Ψ' S → Function.Injective (stagedExpansionClass hMGU hL1 hL2)

/-- **The bijection** (target, the paper's Theorem `thm:surjection` with (Rig)): with `Ψ` and `Ψ′`
objective, (Sep), (L1), (L2) and (Rig), the expansion on classes is a bijection from the correct
saturated classes over `Ψ′ ⊎ Ex(Ψ)` onto those over `Ψ′ ⊎ Ψ` that keeps entries. -/
def StagedExpansionBijective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
      Ψ.Rigid hMGU Ψ' S →
      (∀ e, rayInjectiveExecution hMGU (stagedExpansionClass hMGU hL1 hL2 e) =
          rayInjectiveExecution hMGU e) ∧
        Function.Injective (stagedExpansionClass hMGU hL1 hL2) ∧
        Function.Surjective (stagedExpansionClass hMGU hL1 hL2)

/-! ## Equal entries (T1) -/

/-- **Theorem A1 on sets of entries** (`StagedEntriesAgree`, PR 590's target): from the two lifts
(`stagedEntriesAgree_of_lifts`, `stagedContractionLift_holds`, `stagedExpansionLift_holds`). -/
theorem stagedEntriesAgree_holds : StagedEntriesAgree :=
  stagedEntriesAgree_of_lifts stagedContractionLift_holds stagedExpansionLift_holds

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

section WellDefined

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Isomorphic diagrams over `Ψ′ ⊎ Ex(Ψ)` have isomorphic staged expansions**, with no
hypothesis (`BlockExpansion.expandedIsomorphism`): the staged block at a vertex depends only on
its occurrence. -/
noncomputable def stagedExpansionIsomorphism
    {δ δ' : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S}
    (iso : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver δ'))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) :
    DiagramOverIsomorphism (presentedDiagramOver (stagedExpansion hMGU δ hi))
      (presentedDiagramOver (stagedExpansion hMGU δ' hi')) :=
  BlockExpansion.expandedIsomorphism (stagedBlock hMGU) iso hi hi'

/-- **The expansion on classes is well defined**: the staged expansion of a class is the class of
the staged expansion of any presentation of it on the raw `Ψ′ ⊎ Ex(Ψ)`, not only of the one it is
defined with (`RayInjectiveCorrectSaturatedDiagram.onRaw`). -/
theorem stagedExpansionClass_eq (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (e : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
    (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S)
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = e.val.val)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    (stagedExpansionClass hMGU hL1 hL2 e).val.val =
      sourceDiagramOf (presentedDiagramOver (stagedExpansion hMGU δ hi)) := by
  obtain ⟨iso⟩ := Quotient.exact (e.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (stagedExpansionIsomorphism hMGU iso e.onRaw_rayInjective hi)

end WellDefined

/-! ## Expanding the contraction (M6) -/

/-- An odd number is twice its half, plus one. -/
private theorem two_mul_div_two_add_one {n : Nat} (h : n % 2 = 1) : 2 * (n / 2) + 1 = n := by
  omega

namespace StagedContraction

section RoundTrip

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
  (hobj : (Ψ'.disjointUnion Ψ).Objective)

/-- The staged expansion of the contraction, as a gluing. -/
noncomputable abbrev contractionExpansion : Gluing (Ψ'.disjointUnion Ψ) S S :=
  BlockExpansion.gluing (stagedBlock hMGU) (contraction hMGU h hobj)
    (contraction_rayInjective hMGU h hobj)

/-- The decomposition of `δ` into its parts along the odd predicate, as a gluing. -/
noncomputable abbrev contractionDecomposition : Gluing (Ψ'.disjointUnion Ψ) S S :=
  (stagedParts δ).decompose (fun _ _ hs => hs) h.rayInjective

/-- The contracted star of a block is at an odd index, twice its class's occurrence plus one. -/
theorem contractedStar_val_of_block {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    (contractedStar hMGU h k).occurrence.val = 2 * (blockOcc hMGU h k hk).val + 1 := by
  rw [contractedStar_of_block hMGU h hk]
  rfl

/-- The contracted star of a part that is not a block is at the label of its vertex. -/
theorem contractedStar_val_of_not_block {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    (contractedStar hMGU h k).occurrence.val = firstLabel δ k := by
  rw [contractedStar_of_not_block hMGU h hk]
  show 2 * (firstLabel δ k / 2) = firstLabel δ k
  have := firstLabel_even hk
  omega

theorem contractedStar_odd {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    (contractedStar hMGU h k).occurrence.val % 2 = 1 := by
  have := contractedStar_val_of_block hMGU h hk
  omega

theorem contractedStar_even {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    (contractedStar hMGU h k).occurrence.val % 2 = 0 := by
  have := contractedStar_val_of_not_block hMGU h hk
  have := firstLabel_even hk
  omega

/-- **The contracted star of a block is the star of `Ex(Ψ)` at the block's class.** -/
theorem execOcc_contractedStar {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    StagedExpansion.execOcc hMGU (contractedStar hMGU h k).occurrence (contractedStar_odd hMGU h hk) =
      blockOcc hMGU h k hk :=
  Subtype.ext (by
    show (contractedStar hMGU h k).occurrence.val / 2 = (blockOcc hMGU h k hk).val
    have := contractedStar_val_of_block hMGU h hk
    omega)

/-- **The expansion's block at a block of `δ` is the representative of the block's class**, moved
into the union. -/
theorem expansionPart_block {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    (stagedBlock hMGU (contractedStar hMGU h k).occurrence).diagram =
      (StagedExpansion.classMap hMGU Ψ' (execClass hMGU (blockOcc hMGU h k hk))).diagram :=
  (congrArg StarBlock.diagram (stagedBlock_odd hMGU _ (contractedStar_odd hMGU h hk))).trans
    (congrArg (fun x => (StagedExpansion.classMap hMGU Ψ' (execClass hMGU x)).diagram)
      (execOcc_contractedStar hMGU h hk))

/-- **The expansion's block at a vertex at a star of `Ψ′` is the one-vertex diagram on it.** -/
theorem expansionPart_singleton {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    (stagedBlock hMGU (contractedStar hMGU h k).occurrence).diagram =
      PresentedDiagram.single S (StagedExpansion.unionOcc hMGU (contractedStar hMGU h k).occurrence
        (contractedStar_even hMGU h hk)) :=
  congrArg StarBlock.diagram (stagedBlock_even hMGU _ (contractedStar_even hMGU h hk))

/-- **A block is isomorphic to the representative of its class, moved into the union**: the
block's chosen isomorphism (`blockIso`), moved to the odd indices
(`DiagramOverIsomorphism.relabel`), followed by moving the block back from `Ψ`
(`PresentedDiagram.relabelBackIsomorphism`). -/
noncomputable def blockPartIso (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k) :
    DiagramOverIsomorphism
      (presentedDiagramOver
        (StagedExpansion.classMap hMGU Ψ' (execClass hMGU (blockOcc hMGU h k hk))).diagram)
      (stagedPart δ k) :=
  (DiagramOverIsomorphism.relabel (R' := Ψ'.disjointUnion Ψ)
      (δ := (execClass hMGU (blockOcc hMGU h k hk)).alignedDiagram hMGU)
      (ε := blockDiagram δ k hk) (blockIso hMGU h k hk) (fun i => 2 * i + 1)
      (fun _ => RawConstellation.disjointUnion_odd Ψ' Ψ _)
      (fun _ => RawConstellation.disjointUnion_odd Ψ' Ψ _)).trans
    (((stagedParts δ).decompositionPart k).relabelBackIsomorphism (fun i => i / 2)
      (fun i => 2 * i + 1)
      (fun a => (RawConstellation.disjointUnion_of_odd Ψ' Ψ (DiagramOver.block_label_odd hk a)).symm)
      (fun _ => RawConstellation.disjointUnion_odd Ψ' Ψ _)
      (fun a => two_mul_div_two_add_one (DiagramOver.block_label_odd hk a)))

/-- It moves vertices as the block's chosen isomorphism does. -/
theorem blockPartIso_vertex (k : Fin (stagedParts δ).partCount)
    (hk : (presentedDiagramOver δ).IsBlock k)
    (a : Fin ((execClass hMGU (blockOcc hMGU h k hk)).aligned hMGU).diagram.graph.vertexCount) :
    (blockPartIso hMGU h k hk).vertex.forward a = (blockIso hMGU h k hk).vertex.forward a :=
  rfl

variable {hMGU h} in
/-- **A part that is not a block is the one-vertex diagram on its star**: both have one vertex,
with the same label, and no edge. -/
def singletonPartIso {k : Fin (stagedParts δ).partCount} (hk : ¬ (presentedDiagramOver δ).IsBlock k)
    (u : (Ψ'.disjointUnion Ψ).Occurrence) (hu : u.val = firstLabel δ k) :
    DiagramOverIsomorphism (presentedDiagramOver (PresentedDiagram.single S u)) (stagedPart δ k) where
  vertex :=
    { forward := fun _ => (stagedParts δ).firstLocal k
      backward := fun _ => ⟨0, Nat.zero_lt_one⟩
      leftInv := fun a => Fin.ext (Nat.lt_one_iff.mp (show a.val < 1 from a.isLt)).symm
      rightInv := fun b => (singleton_local hk b).symm }
  edge :=
    { forward := fun f => Fin.elim0 f
      backward := fun f => (Nat.not_lt_zero _
        (Nat.lt_of_lt_of_eq f.isLt (DiagramOver.not_block_edgeCount hk))).elim
      leftInv := fun f => Fin.elim0 f
      rightInv := fun f => (Nat.not_lt_zero _
        (Nat.lt_of_lt_of_eq f.isLt (DiagramOver.not_block_edgeCount hk))).elim }
  starLabel _ := hu
  rayLink f := Fin.elim0 f

/-- **The isomorphism of each part of the expansion of the contraction onto the part of `δ`**: at
a block, `blockPartIso`; at a vertex at a star of `Ψ′`, `singletonPartIso`. -/
noncomputable def expansionPartIso (k : Fin (stagedParts δ).partCount) :
    DiagramOverIsomorphism ((contractionExpansion hMGU h hobj).partOver rfl k)
      ((contractionDecomposition h).partOver rfl k) :=
  if hk : (presentedDiagramOver δ).IsBlock k then
    (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (expansionPart_block hMGU h hk))).trans
      (blockPartIso hMGU h k hk)
  else
    (DiagramOverIsomorphism.ofEq
        (congrArg presentedDiagramOver (expansionPart_singleton hMGU h hk))).trans
      (singletonPartIso hk _ (contractedStar_val_of_not_block hMGU h hk))

theorem expansionPartIso_of_block {k : Fin (stagedParts δ).partCount}
    (hk : (presentedDiagramOver δ).IsBlock k) :
    expansionPartIso hMGU h hobj k =
      (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (expansionPart_block hMGU h hk))).trans
        (blockPartIso hMGU h k hk) :=
  dite_eq_left hk

theorem expansionPartIso_of_not_block {k : Fin (stagedParts δ).partCount}
    (hk : ¬ (presentedDiagramOver δ).IsBlock k) :
    expansionPartIso hMGU h hobj k =
      (DiagramOverIsomorphism.ofEq
          (congrArg presentedDiagramOver (expansionPart_singleton hMGU h hk))).trans
        (singletonPartIso hk _ (contractedStar_val_of_not_block hMGU h hk)) :=
  dite_eq_right hk

/-- **The isomorphism of a part carries the expansion's free port at each position of the
contracted star to the part's free port there** (`contractedPort`): at a block, both go through
`execPort` and the block's chosen isomorphism (`StagedExpansion.oddBlock_port_forward_val`,
`blockContracted_port`); at a vertex at a star of `Ψ′`, both are the position at the one vertex. -/
theorem expansionPartIso_port (k : Fin (stagedParts δ).partCount)
    (z z' : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (contractedStar hMGU h k).occurrence).1) (hz : z.val = z'.val) :
    mapRayPort (expansionPartIso hMGU h hobj k).vertex
        ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val =
      ((contractedPort hMGU h k).forward z').val := by
  by_cases hk : (presentedDiagramOver δ).IsBlock k
  · have hR : ∀ z'' : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h k).occurrence).1,
        ∃ w : Fin ((rayInjectiveExecutionRaw hMGU Ψ S).starAt (blockOcc hMGU h k hk)).1,
          w.val = z''.val ∧ ((contractedPort hMGU h k).forward z'').val =
            mapRayPort (blockIso hMGU h k hk).vertex
              ((execPort hMGU (blockOcc hMGU h k hk)).forward w).val := by
      unfold contractedPort
      rw [contractedStar_of_block hMGU h hk]
      intro z''
      exact ⟨_, RawStar.VariantMap.ofEq_rays_val _ z'', blockContracted_port hMGU h k hk z''⟩
    obtain ⟨w, hw, hRw⟩ := hR z'
    have hports :
        ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val.vertex.val =
            ((execPort hMGU (blockOcc hMGU h k hk)).forward w).val.vertex.val ∧
          ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val.position =
            ((execPort hMGU (blockOcc hMGU h k hk)).forward w).val.position := by
      rw [stagedBlock_odd hMGU _ (contractedStar_odd hMGU h hk)]
      exact execPort_congr hMGU (execOcc_contractedStar hMGU h hk) (hz.trans hw.symm)
    rw [hRw, expansionPartIso_of_block hMGU h hobj hk]
    refine RayPort.ext ?_ hports.2
    exact congrArg (blockIso hMGU h k hk).vertex.forward
      (Fin.ext ((DiagramOverIsomorphism.ofEq_vertex _ _).trans hports.1))
  · have hR : ∀ z'' : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h k).occurrence).1,
        ((contractedPort hMGU h k).forward z'').val = ⟨(stagedParts δ).firstLocal k, z''.val⟩ := by
      unfold contractedPort
      rw [contractedStar_of_not_block hMGU h hk]
      intro z''
      exact (congrArg Subtype.val ((stagedPart δ k).freePortOrder.rightInv
        ((singletonPorts δ hk).forward ((RawStar.VariantMap.ofEq
          (RawConstellation.disjointUnion_starAt_inl Ψ' _ _)).rays.forward z'')))).trans
        (RayPort.ext rfl (RawStar.VariantMap.ofEq_rays_val _ z''))
    rw [hR z', expansionPartIso_of_not_block hMGU h hobj hk]
    refine RayPort.ext rfl ?_
    show ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val.position =
      z'.val
    rw [stagedBlock_even hMGU _ (contractedStar_even hMGU h hk)]
    exact hz

/-- The part at an end of an edge of the contraction is the part at that end of the link. -/
theorem endVertex_contraction (j : Fin (stagedParts δ).links.length) (b : Bool) :
    BlockExpansion.endVertex (contraction hMGU h hobj) j b = linkEndPart j b := by
  cases b <;> rfl

/-- An end of a link of the decomposition is the end's part and its port there. -/
theorem linkEnd_contractionDecomposition (j : Fin (stagedParts δ).links.length) (b : Bool) :
    (contractionDecomposition h).linkEnd j b =
      (⟨linkEndPart j b, (linkEndLocal j b).vertex⟩, (linkEndLocal j b).position) := by
  cases b <;> rfl

/-- **An end of a link of the expansion of the contraction goes, along the parts' isomorphisms,
to that end of the link in the decomposition**: the expansion puts it at the free port of the
part's block at its position, which the part's isomorphism carries to the end's port, as the
contraction numbers the ports through the same isomorphisms (`expansionPartIso_port`). -/
theorem mapEnd_contraction (j : Fin (stagedParts δ).links.length) (b : Bool) :
    Gluing.mapEnd (G := contractionExpansion hMGU h hobj) (G' := contractionDecomposition h)
        (IndexBijection.identity (Fin (stagedParts δ).partCount)) (expansionPartIso hMGU h hobj)
        ((contractionExpansion hMGU h hobj).linkEnd j b) =
      (contractionDecomposition h).linkEnd j b := by
  have key : ∀ (k k' : Fin (stagedParts δ).partCount), k = k' →
      ∀ (z : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h k).occurrence).1)
        (z' : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
          (contractedStar hMGU h k').occurrence).1),
        z.val = z'.val →
        ((expansionPartIso hMGU h hobj k).vertex.forward
            ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val.vertex).val =
          ((contractedPort hMGU h k').forward z').val.vertex.val ∧
        ((stagedBlock hMGU (contractedStar hMGU h k).occurrence).port.forward z).val.position =
          ((contractedPort hMGU h k').forward z').val.position := by
    intro k k' hk z z' hz
    subst hk
    have hp := expansionPartIso_port hMGU h hobj k z z' hz
    exact ⟨congrArg (fun q => q.vertex.val) hp, congrArg RayPort.position hp⟩
  have hend : ((contractedPort hMGU h (linkEndPart j b)).forward (linkEndPos hMGU h j b)).val =
      linkEndLocal j b :=
    congrArg Subtype.val ((contractedPort hMGU h (linkEndPart j b)).rightInv (linkEndFree h j b))
  obtain ⟨hv, hp⟩ := key _ _ (endVertex_contraction hMGU h hobj j b)
    (BlockExpansion.endRay (contraction hMGU h hobj) j b).position (linkEndPos hMGU h j b)
    ((BlockExpansion.endRay_index (contraction hMGU h hobj) j b).trans
      (congrArg RayPort.position (contraction_port hMGU h hobj j b)))
  refine (congrArg (Gluing.mapEnd (G := contractionExpansion hMGU h hobj)
      (G' := contractionDecomposition h)
      (IndexBijection.identity (Fin (stagedParts δ).partCount)) (expansionPartIso hMGU h hobj))
    (BlockExpansion.linkEnd_eq (stagedBlock hMGU) (contraction hMGU h hobj) j b)).trans
    ((Prod.ext (sigmaFin_ext (n := (contractionDecomposition h).vertexCount)
      (endVertex_contraction hMGU h hobj j b) ?_) ?_).trans
      (linkEnd_contractionDecomposition h j b).symm)
  · exact hv.trans (congrArg (fun q => q.vertex.val) hend)
  · exact hp.trans (congrArg RayPort.position hend)

/-- **The expansion of the contraction and the decomposition of `δ` are isomorphic gluings**:
the same parts, each block of the expansion carried onto the part by `expansionPartIso`, and the
same links. -/
noncomputable def contractionGluingIsomorphism :
    GluingIsomorphism (contractionExpansion hMGU h hobj) (contractionDecomposition h) where
  part := IndexBijection.identity (Fin (stagedParts δ).partCount)
  partIso := expansionPartIso hMGU h hobj
  link := IndexBijection.identity (Fin (stagedParts δ).links.length)
  linkEnd j := Or.inl ⟨mapEnd_contraction hMGU h hobj j true, mapEnd_contraction hMGU h hobj j false⟩

/-- **Expanding the contraction gives `δ` back**, up to isomorphism: the two gluings are isomorphic
(`GluingIsomorphism.glued`), and gluing the decomposition gives `δ`
(`DiagramOver.PartPredicate.decompose_isomorphism`). -/
noncomputable def expansionContractionIsomorphism :
    DiagramOverIsomorphism
      (presentedDiagramOver
        (stagedExpansion hMGU (contraction hMGU h hobj) (contraction_rayInjective hMGU h hobj)))
      (presentedDiagramOver δ) :=
  ((contractionGluingIsomorphism hMGU h hobj).glued rfl).trans
    ((stagedParts δ).decompose_isomorphism (fun _ _ hs => hs) h.rayInjective)

/-- **The round trip on classes**: the staged expansion of the contraction's class is the class
that `δ` presents (`expansionContractionIsomorphism`, `stagedExpansionClass_eq`). It uses (L1) and
(L2) only for the expansion on classes to be defined. -/
theorem stagedExpansionClass_contractionClass (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S)
    (hd : sourceDiagramOf (presentedDiagramOver δ) = d.val.val) :
    stagedExpansionClass hMGU hL1 hL2 (contractionClass hMGU h hobj) = d := by
  apply Subtype.ext
  apply Subtype.ext
  exact (stagedExpansionClass_eq hMGU hL1 hL2 _ (contraction hMGU h hobj) rfl
    (contraction_rayInjective hMGU h hobj)).trans
    ((sourceDiagram_eq_of_iso (expansionContractionIsomorphism hMGU h hobj)).trans hd)

end RoundTrip

end StagedContraction

/-- **The round trip holds** (`StagedRoundTrip`), by
`StagedContraction.stagedExpansionClass_contractionClass`. -/
theorem stagedRoundTrip_holds : StagedRoundTrip :=
  fun hMGU _ _ _ _ h hobj hL1 hL2 d hd =>
    StagedContraction.stagedExpansionClass_contractionClass hMGU h hobj hL1 hL2 d hd

/-! ## The surjection -/

section Surjection

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The expansion on classes is onto**, with `Ψ` and `Ψ′` objective and (Sep): each class over
`Ψ′ ⊎ Ψ` is the expansion of the class of the contraction of its representative on the raw
`Ψ′ ⊎ Ψ`. -/
theorem stagedExpansionClass_surjective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) :
    Function.Surjective (stagedExpansionClass hMGU hL1 hL2) := fun d =>
  ⟨StagedContraction.contractionClass hMGU
      ⟨d.onRaw_rayInjective, d.onRaw_correct, d.onRaw_saturated, hsep⟩ (hΨ'.disjointUnion hΨ),
    StagedContraction.stagedExpansionClass_contractionClass hMGU _ _ hL1 hL2 d d.onRaw_class⟩

end Surjection

/-- **The expansion on classes is an entry-preserving surjection**
(`StagedExpansionClassSurjective`): it keeps entries
(`rayInjectiveExecution_stagedExpansionClass`) and is onto
(`stagedExpansionClass_surjective`). -/
theorem stagedExpansionClassSurjective_holds : StagedExpansionClassSurjective :=
  fun hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 =>
    ⟨rayInjectiveExecution_stagedExpansionClass hMGU hL1 hL2,
      stagedExpansionClass_surjective hMGU hΨ hΨ' hsep hL1 hL2⟩

/-- **The surjection** (`StagedExpansionSurjective`, PR 590's target), with the expansion on
classes as the map (`stagedExpansionClassSurjective_holds`). `OpClosed S` is not used. -/
theorem stagedExpansionSurjective_holds : StagedExpansionSurjective := by
  intro _ hMGU _ _ _ hΨ hΨ' _ hsep hL1 hL2
  exact ⟨stagedExpansionClass hMGU hL1 hL2, stagedExpansionClassSurjective_holds hMGU hΨ hΨ' hsep hL1 hL2⟩

/-! ## Injectivity under rigidity (M7) -/

/-! ### The parts of a gluing, read back from the glued diagram -/

namespace Gluing

variable {σ : Signature} {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} (G : Gluing Φ S₀ S)

/-- **The vertex of part `i` at a vertex of the glued diagram in part `i`.** -/
def localVertexOf (x : Fin G.graph.vertexCount) {i : Fin G.parts} (h : G.vertexPart x = i) :
    Fin (G.vertexCount i) :=
  ⟨(G.vertexNumbering.forward x).2.val,
    Nat.lt_of_lt_of_eq (G.vertexNumbering.forward x).2.isLt (congrArg G.vertexCount h)⟩

theorem embed_localVertexOf (x : Fin G.graph.vertexCount) {i : Fin G.parts}
    (h : G.vertexPart x = i) : G.embed i (G.localVertexOf x h) = x := by
  have hx : (⟨i, G.localVertexOf x h⟩ : G.Vertex) = G.vertexNumbering.forward x :=
    sigmaFin_ext (n := G.vertexCount) (a' := (G.vertexNumbering.forward x).2) h.symm rfl
  show G.vertexNumbering.backward ⟨i, G.localVertexOf x h⟩ = x
  rw [hx]
  exact G.vertexNumbering.leftInv x

/-- **The edge of part `i` at an edge of the glued diagram that is one.** -/
def localEdgeOf (e : Fin G.graph.edgeCount) {i : Fin G.parts} (h : ∃ f, e = G.embedEdge i f) :
    Fin (G.edgeCount i) :=
  ⟨Sum.elim (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val) (fun _ : Fin G.links => 0)
      (G.edgeNumbering.forward e), by
    obtain ⟨f, rfl⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (Sum.elim
      (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val) (fun _ : Fin G.links => 0))
      (G.edgeNumbering.rightInv (.inl ⟨i, f⟩)))) f.isLt⟩

theorem localEdgeOf_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i))
    (h : ∃ f', G.embedEdge i f = G.embedEdge i f') : G.localEdgeOf (G.embedEdge i f) h = f :=
  Fin.ext (congrArg (Sum.elim (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val)
    (fun _ : Fin G.links => 0)) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩)))

theorem embedEdge_localEdgeOf (e : Fin G.graph.edgeCount) {i : Fin G.parts}
    (h : ∃ f, e = G.embedEdge i f) : G.embedEdge i (G.localEdgeOf e h) = e := by
  obtain ⟨f, rfl⟩ := h
  exact congrArg (G.embedEdge i) (G.localEdgeOf_embedEdge i f _)

/-- **The link at an edge of the glued diagram that is one.** -/
def linkOf (e : Fin G.graph.edgeCount) (h : ∃ j, e = G.linkEdge j) : Fin G.links :=
  ⟨Sum.elim (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0) (fun j : Fin G.links => j.val)
      (G.edgeNumbering.forward e), by
    obtain ⟨j, rfl⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (Sum.elim
      (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0) (fun j : Fin G.links => j.val))
      (G.edgeNumbering.rightInv (.inr j)))) j.isLt⟩

theorem linkOf_linkEdge (j : Fin G.links) (h : ∃ j', G.linkEdge j = G.linkEdge j') :
    G.linkOf (G.linkEdge j) h = j :=
  Fin.ext (congrArg (Sum.elim (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0)
    (fun j : Fin G.links => j.val)) (G.edgeNumbering.rightInv (.inr j)))

theorem linkEdge_linkOf (e : Fin G.graph.edgeCount) (h : ∃ j, e = G.linkEdge j) :
    G.linkEdge (G.linkOf e h) = e := by
  obtain ⟨j, rfl⟩ := h
  exact congrArg G.linkEdge (G.linkOf_linkEdge j _)

/-- The source end of an edge of a part, in the glued diagram. -/
theorem leftPort_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.presentation.leftPort (G.embedEdge i f) =
      ⟨G.embed i ((G.part i).presentation.leftPort f).vertex,
        ((G.part i).presentation.leftPort f).position⟩ := by
  apply G.portOf_injective
  refine (G.portOf_leftPort _).trans (Eq.trans ?_ (G.portOf_embed i _ _).symm)
  exact (congrArg (fun E => G.edgeEnd E true) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩))).trans
    (G.edgeEnd_inl i f true)

/-- The target end of an edge of a part, in the glued diagram. -/
theorem rightPort_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.presentation.rightPort (G.embedEdge i f) =
      ⟨G.embed i ((G.part i).presentation.rightPort f).vertex,
        ((G.part i).presentation.rightPort f).position⟩ := by
  apply G.portOf_injective
  refine (G.portOf_rightPort _).trans (Eq.trans ?_ (G.portOf_embed i _ _).symm)
  exact (congrArg (fun E => G.edgeEnd E false) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩))).trans
    (G.edgeEnd_inl i f false)

/-! ### An isomorphism of glued diagrams, part by part -/

section IsoPart

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))
  {i : Fin G₁.parts} {j : Fin G₂.parts}
  (hv : ∀ a, G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = j)
  (hv' : ∀ b, G₁.vertexPart (F.vertex.backward (G₂.embed j b)) = i)

/-- **The isomorphism on the vertices of a part that it sends onto a part.** -/
def isoPartVertices : IndexBijection (Fin (G₁.vertexCount i)) (Fin (G₂.vertexCount j)) where
  forward a := G₂.localVertexOf (F.vertex.forward (G₁.embed i a)) (hv a)
  backward b := G₁.localVertexOf (F.vertex.backward (G₂.embed j b)) (hv' b)
  leftInv a := by
    apply G₁.embed_injective i
    show G₁.embed i (G₁.localVertexOf (F.vertex.backward (G₂.embed j
      (G₂.localVertexOf (F.vertex.forward (G₁.embed i a)) (hv a)))) (hv' _)) = G₁.embed i a
    exact (G₁.embed_localVertexOf _ _).trans
      ((congrArg F.vertex.backward (G₂.embed_localVertexOf _ (hv a))).trans (F.vertex.leftInv _))
  rightInv b := by
    apply G₂.embed_injective j
    show G₂.embed j (G₂.localVertexOf (F.vertex.forward (G₁.embed i
      (G₁.localVertexOf (F.vertex.backward (G₂.embed j b)) (hv' b)))) (hv _)) = G₂.embed j b
    exact (G₂.embed_localVertexOf _ _).trans
      ((congrArg F.vertex.forward (G₁.embed_localVertexOf _ (hv' b))).trans (F.vertex.rightInv _))

variable (he : ∀ f, ∃ f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f')
  (he' : ∀ f', ∃ f, F.edge.backward (G₂.embedEdge j f') = G₁.embedEdge i f)

/-- **The isomorphism on the edges of a part whose edges it sends to those of a part.** -/
def isoPartEdges : IndexBijection (Fin (G₁.edgeCount i)) (Fin (G₂.edgeCount j)) where
  forward f := G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)
  backward f' := G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j f')) (he' f')
  leftInv f := by
    apply G₁.embedEdge_injective i
    show G₁.embedEdge i (G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j
      (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)))) (he' _)) = G₁.embedEdge i f
    exact (G₁.embedEdge_localEdgeOf _ _).trans
      ((congrArg F.edge.backward (G₂.embedEdge_localEdgeOf _ (he f))).trans (F.edge.leftInv _))
  rightInv f' := by
    apply G₂.embedEdge_injective j
    show G₂.embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i
      (G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j f')) (he' f')))) (he _)) = G₂.embedEdge j f'
    exact (G₂.embedEdge_localEdgeOf _ _).trans
      ((congrArg F.edge.forward (G₁.embedEdge_localEdgeOf _ (he' f'))).trans (F.edge.rightInv _))

/-- **An isomorphism of glued diagrams restricts to an isomorphism of the parts** that it sends
onto each other, vertices and edges: it keeps the labels, and the ends of the part's edges. -/
def isoPart :
    DiagramOverIsomorphism (presentedDiagramOver (G₁.part i)) (presentedDiagramOver (G₂.part j)) where
  vertex := isoPartVertices F hv hv'
  edge := isoPartEdges F he he'
  starLabel a := (G₁.label_embed i a).symm.trans ((F.starLabel (G₁.embed i a)).trans
    ((congrArg G₂.homomorphism.vertex (G₂.embed_localVertexOf _ (hv a))).symm.trans
      (G₂.label_embed j _)))
  rayLink f := by
    have hE := G₂.embedEdge_localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)
    have hl₂ := G₂.leftPort_embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f))
    have hr₂ := G₂.rightPort_embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f))
    rw [hE] at hl₂ hr₂
    have key : ∀ {p : RayPort (G₁.part i).presentation.graph}
        {q : RayPort (G₂.part j).presentation.graph},
        mapRayPort F.vertex (⟨G₁.embed i p.vertex, p.position⟩ : RayPort G₁.graph) =
          ⟨G₂.embed j q.vertex, q.position⟩ →
        mapRayPort (isoPartVertices F hv hv') p = q := fun {p} {q} h => by
      have hv0 := congrArg RayPort.vertex h
      have hp0 := congrArg RayPort.position h
      exact RayPort.ext (G₂.embed_injective j ((G₂.embed_localVertexOf _ (hv p.vertex)).trans hv0))
        hp0
    rcases F.rayLink (G₁.embedEdge i f) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl
        ⟨key ((congrArg (mapRayPort F.vertex) (G₁.leftPort_embedEdge i f).symm).trans (h1.trans hl₂)),
          key ((congrArg (mapRayPort F.vertex) (G₁.rightPort_embedEdge i f).symm).trans
            (h2.trans hr₂))⟩
    · exact Or.inr
        ⟨key ((congrArg (mapRayPort F.vertex) (G₁.leftPort_embedEdge i f).symm).trans (h1.trans hr₂)),
          key ((congrArg (mapRayPort F.vertex) (G₁.rightPort_embedEdge i f).symm).trans
            (h2.trans hl₂))⟩

/-- It sends each vertex of the part where the isomorphism does. -/
theorem embed_isoPart (a : Fin (G₁.vertexCount i)) :
    G₂.embed j ((isoPart F hv hv' he he').vertex.forward a) = F.vertex.forward (G₁.embed i a) :=
  G₂.embed_localVertexOf _ (hv a)

end IsoPart

/-! ### An isomorphism that maps parts to parts -/

section IsoParts

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))
  (hF : ∀ x y, G₂.vertexPart (F.vertex.forward x) = G₂.vertexPart (F.vertex.forward y) ↔
    G₁.vertexPart x = G₁.vertexPart y)

/-- **The parts correspond** along an isomorphism of glued diagrams under which two vertices
are in one part exactly when their images are. -/
def isoParts : IndexBijection (Fin G₁.parts) (Fin G₂.parts) where
  forward i := G₂.vertexPart (F.vertex.forward (G₁.firstVertex i))
  backward j := G₁.vertexPart (F.vertex.backward (G₂.firstVertex j))
  leftInv i :=
    ((hF (F.vertex.backward (G₂.firstVertex (G₂.vertexPart (F.vertex.forward (G₁.firstVertex i)))))
      (G₁.firstVertex i)).mp ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans
        (G₂.vertexPart_embed _ _))).trans (G₁.vertexPart_embed _ _)
  rightInv j :=
    ((hF (G₁.firstVertex (G₁.vertexPart (F.vertex.backward (G₂.firstVertex j))))
      (F.vertex.backward (G₂.firstVertex j))).mpr (G₁.vertexPart_embed _ _)).trans
      ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans (G₂.vertexPart_embed _ _))

/-- The isomorphism sends part `i` into its corresponding part. -/
theorem vertexPart_isoParts (i : Fin G₁.parts) (a : Fin (G₁.vertexCount i)) :
    G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = (isoParts F hF).forward i :=
  (hF (G₁.embed i a) (G₁.firstVertex i)).mpr
    ((G₁.vertexPart_embed i a).trans (G₁.vertexPart_embed i _).symm)

/-- And its inverse sends the corresponding part back into part `i`. -/
theorem vertexPart_isoParts_symm (i : Fin G₁.parts)
    (b : Fin (G₂.vertexCount ((isoParts F hF).forward i))) :
    G₁.vertexPart (F.vertex.backward (G₂.embed ((isoParts F hF).forward i) b)) = i :=
  ((hF (F.vertex.backward (G₂.embed ((isoParts F hF).forward i) b)) (G₁.firstVertex i)).mp
    ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans (G₂.vertexPart_embed _ _))).trans
    (G₁.vertexPart_embed i _)

end IsoParts

section IsoEdges

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))

/-- **An isomorphism that sends edges of parts to edges of parts sends those of part `i` to
those of the part that it sends `i`'s vertices into**: an edge and its image have
corresponding ends. -/
theorem exists_embedEdge_of_parts
    (hE : ∀ i f, ∃ j f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f')
    {i : Fin G₁.parts} {j : Fin G₂.parts}
    (hv : ∀ a, G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = j) (f : Fin (G₁.edgeCount i)) :
    ∃ f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f' := by
  obtain ⟨j', f', hf⟩ := hE i f
  have hsrc : ∃ a, F.vertex.forward (G₁.embed i a) =
      G₂.graph.source (F.edge.forward (G₁.embedEdge i f)) := by
    rcases F.rayLink (G₁.embedEdge i f) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨_, (congrArg F.vertex.forward (G₁.source_embedEdge i f).symm).trans
        (congrArg RayPort.vertex h1)⟩
    · exact ⟨_, (congrArg F.vertex.forward (G₁.target_embedEdge i f).symm).trans
        (congrArg RayPort.vertex h2)⟩
  obtain ⟨a, ha⟩ := hsrc
  have hj : j' = j :=
    ((G₂.vertexPart_embed j' _).symm.trans (congrArg G₂.vertexPart
      ((G₂.source_embedEdge j' f').symm.trans
        ((congrArg G₂.graph.source hf).symm.trans ha.symm)))).trans (hv a)
  subst hj
  exact ⟨f', hf⟩

variable (hL : ∀ g, ∃ g', F.edge.forward (G₁.linkEdge g) = G₂.linkEdge g')
  (hL' : ∀ g', ∃ g, F.edge.backward (G₂.linkEdge g') = G₁.linkEdge g)

/-- **The links correspond** along an isomorphism of glued diagrams that sends links to
links. -/
def isoLinks : IndexBijection (Fin G₁.links) (Fin G₂.links) where
  forward g := G₂.linkOf (F.edge.forward (G₁.linkEdge g)) (hL g)
  backward g' := G₁.linkOf (F.edge.backward (G₂.linkEdge g')) (hL' g')
  leftInv g := by
    apply linkEdge_injective (G := G₁)
    show G₁.linkEdge (G₁.linkOf (F.edge.backward (G₂.linkEdge
      (G₂.linkOf (F.edge.forward (G₁.linkEdge g)) (hL g)))) (hL' _)) = G₁.linkEdge g
    exact (G₁.linkEdge_linkOf _ _).trans
      ((congrArg F.edge.backward (G₂.linkEdge_linkOf _ (hL g))).trans (F.edge.leftInv _))
  rightInv g' := by
    apply linkEdge_injective (G := G₂)
    show G₂.linkEdge (G₂.linkOf (F.edge.forward (G₁.linkEdge
      (G₁.linkOf (F.edge.backward (G₂.linkEdge g')) (hL' g')))) (hL _)) = G₂.linkEdge g'
    exact (G₂.linkEdge_linkOf _ _).trans
      ((congrArg F.edge.forward (G₁.linkEdge_linkOf _ (hL' g'))).trans (F.edge.rightInv _))

theorem linkEdge_isoLinks (g : Fin G₁.links) :
    G₂.linkEdge ((isoLinks F hL hL').forward g) = F.edge.forward (G₁.linkEdge g) :=
  G₂.linkEdge_linkOf _ (hL g)

end IsoEdges

end Gluing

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

/-! ### Isomorphic blocks -/

section BlockIsomorphisms

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **An isomorphism of two representatives moved into the union is one of the
representatives**, by the same bijections: both move back (`PresentedDiagram.relabel`,
`PresentedDiagram.inr_toRight_isomorphism`). -/
noncomputable def classMapIsoBack {κ₁ κ₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S}
    (α : DiagramOverIsomorphism
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₁).diagram)
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₂).diagram)) :
    DiagramOverIsomorphism (κ₁.aligned hMGU).diagram (κ₂.aligned hMGU).diagram :=
  ((κ₁.alignedDiagram hMGU).inr_toRight_isomorphism (Ψ₁ := Ψ')).symm.trans
    ((DiagramOverIsomorphism.relabel (R' := Ψ) α (fun k => k / 2)
        (fun v => (RawConstellation.disjointUnion_of_odd Ψ' Ψ
          ((κ₁.alignedDiagram hMGU).inr_label_odd Ψ' v)).symm)
        (fun v => (RawConstellation.disjointUnion_of_odd Ψ' Ψ
          ((κ₂.alignedDiagram hMGU).inr_label_odd Ψ' v)).symm)).trans
      ((κ₂.alignedDiagram hMGU).inr_toRight_isomorphism (Ψ₁ := Ψ')))

theorem classMapIsoBack_vertex {κ₁ κ₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S}
    (α : DiagramOverIsomorphism
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₁).diagram)
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₂).diagram))
    (a : Fin (κ₁.aligned hMGU).diagram.graph.vertexCount) :
    (classMapIsoBack hMGU α).vertex.forward a = α.vertex.forward a :=
  rfl

/-- **Isomorphic moved representatives are of one class**: moved back, they present one
class. -/
theorem classMap_eq_of_iso {κ₁ κ₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S}
    (α : DiagramOverIsomorphism
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₁).diagram)
      (presentedDiagramOver (StagedExpansion.classMap hMGU Ψ' κ₂).diagram)) : κ₁ = κ₂ :=
  Subtype.ext (Subtype.ext ((κ₁.aligned hMGU).represents.symm.trans
    ((sourceDiagram_eq_of_iso (classMapIsoBack hMGU α)).trans (κ₂.aligned hMGU).represents)))

/-- **Isomorphic staged blocks are at one occurrence**: corresponding labels have one parity;
the block of a star of `Ψ′` has that star's label; the blocks of two stars of `Ex(Ψ)` are the
representatives of their classes, moved into the union, which are isomorphic only for one class
(`classMap_eq_of_iso`), and `execClass` is a bijection. -/
theorem stagedBlock_occ_eq
    {o₁ o₂ : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence}
    (α : DiagramOverIsomorphism (presentedDiagramOver (stagedBlock hMGU o₁).diagram)
      (presentedDiagramOver (stagedBlock hMGU o₂).diagram)) : o₁ = o₂ := by
  have a₀ : Fin (stagedBlock hMGU o₁).diagram.presentation.graph.vertexCount :=
    ⟨0, (stagedBlock hMGU o₁).diagram.connected.1⟩
  have hl : (stagedBlock hMGU o₁).diagram.presentation.map.vertex a₀ =
      (stagedBlock hMGU o₂).diagram.presentation.map.vertex (α.vertex.forward a₀) :=
    α.starLabel a₀
  have hpar : o₁.val % 2 = o₂.val % 2 :=
    (stagedBlock_label hMGU o₁ a₀).symm.trans ((congrArg (· % 2) hl).trans
      (stagedBlock_label hMGU o₂ _))
  rcases Nat.mod_two_eq_zero_or_one o₁.val with h₁ | h₁
  · have h₂ : o₂.val % 2 = 0 := by omega
    have e₁ : ∀ a, (stagedBlock hMGU o₁).diagram.presentation.map.vertex a = o₁.val := by
      rw [stagedBlock_even hMGU o₁ h₁]
      intro _
      rfl
    have e₂ : ∀ a, (stagedBlock hMGU o₂).diagram.presentation.map.vertex a = o₂.val := by
      rw [stagedBlock_even hMGU o₂ h₂]
      intro _
      rfl
    exact Subtype.ext ((e₁ a₀).symm.trans (hl.trans (e₂ _)))
  · have h₂ : o₂.val % 2 = 1 := by omega
    clear hl
    revert α
    rw [stagedBlock_odd hMGU o₁ h₁, stagedBlock_odd hMGU o₂ h₂]
    intro α
    have hocc := (rayInjectiveExecutionRaw_occurrences (Φ := Ψ) (A := S) hMGU).forward_injective
      (classMap_eq_of_iso hMGU (κ₁ := execClass hMGU (StagedExpansion.execOcc hMGU o₁ h₁))
        (κ₂ := execClass hMGU (StagedExpansion.execOcc hMGU o₂ h₂)) α)
    have hv : o₁.val / 2 = o₂.val / 2 := congrArg Subtype.val hocc
    exact Subtype.ext (by omega)

/-- **Under (Rig), an isomorphism of the blocks at one occurrence keeps the positions of the
star**: at a star of `Ψ′` the free port at a position is that position of the one vertex; at a
star of `Ex(Ψ)` the isomorphism, moved back, is an automorphism of the representative of the
star's class (`classMapIsoBack`), which (Rig) makes fix every free port, and the positions are
the representative's free ports (`execPort`). The occurrence must label a vertex of a diagram
that presents a class over `Ψ′ ⊎ Ex(Ψ)`, as (Rig) asks. -/
theorem stagedBlock_port_rigid (hRig : Ψ.Rigid hMGU Ψ' S)
    {o₁ o₂ : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence} (ho : o₁ = o₂)
    (hseen : ∃ (e : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
        (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S),
        sourceDiagramOf (presentedDiagramOver δ) = e.val.val ∧
          ∃ v, δ.presentation.map.vertex v = o₁.val)
    (α : DiagramOverIsomorphism (presentedDiagramOver (stagedBlock hMGU o₁).diagram)
      (presentedDiagramOver (stagedBlock hMGU o₂).diagram))
    (k₁ : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o₁).1)
    (k₂ : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o₂).1)
    (h : mapRayPort α.vertex ((stagedBlock hMGU o₁).port.forward k₁).val =
      ((stagedBlock hMGU o₂).port.forward k₂).val) :
    k₁.val = k₂.val := by
  subst ho
  rcases Nat.mod_two_eq_zero_or_one o₁.val with hpar | hpar
  · have hp0 := congrArg RayPort.position h
    have hp : ((stagedBlock hMGU o₁).port.forward k₁).val.position =
        ((stagedBlock hMGU o₁).port.forward k₂).val.position :=
      hp0
    clear hp0 h α
    revert hp
    rw [stagedBlock_even hMGU o₁ hpar]
    exact id
  · obtain ⟨e, δ, hδ, v, hv⟩ := hseen
    have hprem : ∃ (e : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
        (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S),
        sourceDiagramOf (presentedDiagramOver δ) = e.val.val ∧
          ∃ v, δ.presentation.map.vertex v =
            2 * ((rayInjectiveExecutionRaw_occurrences hMGU).backward
              (execClass hMGU (StagedExpansion.execOcc hMGU o₁ hpar))).val + 1 := by
      refine ⟨e, δ, hδ, v, hv.trans ?_⟩
      have hb : (rayInjectiveExecutionRaw_occurrences hMGU).backward
          (execClass hMGU (StagedExpansion.execOcc hMGU o₁ hpar)) =
            StagedExpansion.execOcc hMGU o₁ hpar :=
        (rayInjectiveExecutionRaw_occurrences hMGU).leftInv _
      rw [hb]
      show o₁.val = 2 * (o₁.val / 2) + 1
      omega
    revert h α
    rw [stagedBlock_odd hMGU o₁ hpar]
    intro α h
    have hfix := hRig (execClass hMGU (StagedExpansion.execOcc hMGU o₁ hpar)) hprem
      (classMapIsoBack hMGU α)
      ((execPort hMGU (StagedExpansion.execOcc hMGU o₁ hpar)).forward
        (Fin.cast (congrArg Sigma.fst (StagedExpansion.execOcc_starAt hMGU o₁ hpar)).symm k₁)).val
      ((execPort hMGU (StagedExpansion.execOcc hMGU o₁ hpar)).forward
        (Fin.cast (congrArg Sigma.fst (StagedExpansion.execOcc_starAt hMGU o₁ hpar)).symm k₁)).property
    have hfixv := congrArg RayPort.vertex hfix
    have hv0 := congrArg RayPort.vertex h
    have hp0 := congrArg RayPort.position h
    have heq :((execPort hMGU (StagedExpansion.execOcc hMGU o₁ hpar)).forward
          (Fin.cast (congrArg Sigma.fst (StagedExpansion.execOcc_starAt hMGU o₁ hpar)).symm k₁)).val =
        ((execPort hMGU (StagedExpansion.execOcc hMGU o₁ hpar)).forward
          (Fin.cast (congrArg Sigma.fst (StagedExpansion.execOcc_starAt hMGU o₁ hpar)).symm k₂)).val :=
      RayPort.ext (hfixv.symm.trans ((classMapIsoBack_vertex hMGU α _).trans hv0)) hp0
    have hk := (execPort hMGU (StagedExpansion.execOcc hMGU o₁ hpar)).forward_injective
      (Subtype.ext heq)
    have hk' := congrArg Fin.val hk
    exact hk'

end BlockIsomorphisms

/-! ### Isomorphic staged expansions come from isomorphic diagrams, under (Rig) -/

section StagedIsomorphisms

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- The staged expansion of a diagram, as a gluing. -/
noncomputable abbrev stagedGluing
    (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) : Gluing (Ψ'.disjointUnion Ψ) S S :=
  BlockExpansion.gluing (stagedBlock hMGU) δ hi

/-- **Two vertices of a staged expansion are in one part of the odd predicate exactly when they
are in one block** (`stagedExpansion_component_eq_iff`). -/
theorem stagedExpansion_partOf_iff
    (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (x y : Fin (stagedGluing hMGU δ hi).graph.vertexCount) :
    (presentedDiagramOver (stagedExpansion hMGU δ hi)).oddPredicate.partOf x =
        (presentedDiagramOver (stagedExpansion hMGU δ hi)).oddPredicate.partOf y ↔
      (stagedGluing hMGU δ hi).vertexPart x = (stagedGluing hMGU δ hi).vertexPart y := by
  obtain ⟨v, a, rfl⟩ := (stagedGluing hMGU δ hi).vertex_cases x
  obtain ⟨v', a', rfl⟩ := (stagedGluing hMGU δ hi).vertex_cases y
  rw [Gluing.vertexPart_embed, Gluing.vertexPart_embed]
  exact stagedExpansion_component_eq_iff hMGU δ hi v v' a a'

variable {δ₁ δ₂ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S}
  {hi₁ : DiagramRayInjective (presentedDiagramOver δ₁)}
  {hi₂ : DiagramRayInjective (presentedDiagramOver δ₂)}
  (F : DiagramOverIsomorphism (presentedDiagramOver (stagedExpansion hMGU δ₁ hi₁))
    (presentedDiagramOver (stagedExpansion hMGU δ₂ hi₂)))

/-- **An isomorphism of staged expansions maps blocks to blocks**: it keeps the odd predicate
(`DiagramOver.oddPredicate_iso`), whose parts are the blocks (`stagedExpansion_partOf_iff`). -/
theorem stagedVertexPart_iso_iff (x y : Fin (stagedGluing hMGU δ₁ hi₁).graph.vertexCount) :
    (stagedGluing hMGU δ₂ hi₂).vertexPart (F.vertex.forward x) =
        (stagedGluing hMGU δ₂ hi₂).vertexPart (F.vertex.forward y) ↔
      (stagedGluing hMGU δ₁ hi₁).vertexPart x = (stagedGluing hMGU δ₁ hi₁).vertexPart y :=
  (stagedExpansion_partOf_iff hMGU δ₂ hi₂ (F.vertex.forward x) (F.vertex.forward y)).symm.trans
    (((presentedDiagramOver (stagedExpansion hMGU δ₁ hi₁)).oddPredicate.partOf_iso_iff F
      (presentedDiagramOver (stagedExpansion hMGU δ₂ hi₂)).oddPredicate
      (DiagramOver.oddPredicate_iso F) x y).trans
      (stagedExpansion_partOf_iff hMGU δ₁ hi₁ x y))

/-- **It sends the edges of the blocks to edges of blocks**: these are the edges between two
stars of `Ψ` (`stagedExpansion_innerEdge_embedEdge`), which it keeps, and no link is one
(`stagedExpansion_not_innerEdge_linkEdge`). -/
theorem stagedEmbedEdge_iso (v : Fin δ₁.presentation.graph.vertexCount)
    (f : Fin ((stagedGluing hMGU δ₁ hi₁).edgeCount v)) :
    ∃ w f', F.edge.forward ((stagedGluing hMGU δ₁ hi₁).embedEdge v f) =
      (stagedGluing hMGU δ₂ hi₂).embedEdge w f' := by
  rcases (stagedGluing hMGU δ₂ hi₂).edge_cases
      (F.edge.forward ((stagedGluing hMGU δ₁ hi₁).embedEdge v f)) with ⟨w, f', h⟩ | ⟨g, h⟩
  · exact ⟨w, f', h⟩
  · exfalso
    have hin := (DiagramOver.oddPredicate_iso F ((stagedGluing hMGU δ₁ hi₁).embedEdge v f)).mp
      (stagedExpansion_innerEdge_embedEdge hMGU δ₁ hi₁ v f)
    rw [h] at hin
    exact stagedExpansion_not_innerEdge_linkEdge hMGU δ₂ hi₂ g hin

/-- **And the links to links.** -/
theorem stagedLinkEdge_iso (g : Fin δ₁.presentation.graph.edgeCount) :
    ∃ g', F.edge.forward ((stagedGluing hMGU δ₁ hi₁).linkEdge g) =
      (stagedGluing hMGU δ₂ hi₂).linkEdge g' := by
  rcases (stagedGluing hMGU δ₂ hi₂).edge_cases
      (F.edge.forward ((stagedGluing hMGU δ₁ hi₁).linkEdge g)) with ⟨w, f, h⟩ | ⟨g', h⟩
  · exfalso
    have hin : (presentedDiagramOver (stagedExpansion hMGU δ₂ hi₂)).oddPredicate.inPart
        (F.edge.forward ((stagedGluing hMGU δ₁ hi₁).linkEdge g)) := by
      rw [h]
      exact stagedExpansion_innerEdge_embedEdge hMGU δ₂ hi₂ w f
    exact stagedExpansion_not_innerEdge_linkEdge hMGU δ₁ hi₁ g
      ((DiagramOver.oddPredicate_iso F _).mpr hin)
  · exact ⟨g', h⟩

/-- **The vertices of the two diagrams correspond**: the block at a vertex of the first goes onto
the block at a vertex of the second (`Gluing.isoParts`). -/
noncomputable abbrev stagedVertexMap :
    IndexBijection (Fin δ₁.presentation.graph.vertexCount) (Fin δ₂.presentation.graph.vertexCount) :=
  Gluing.isoParts (G₁ := stagedGluing hMGU δ₁ hi₁) (G₂ := stagedGluing hMGU δ₂ hi₂) F
    (stagedVertexPart_iso_iff hMGU F)

/-- **The edges correspond**: they are the links (`Gluing.isoLinks`). -/
noncomputable abbrev stagedEdgeMap :
    IndexBijection (Fin δ₁.presentation.graph.edgeCount) (Fin δ₂.presentation.graph.edgeCount) :=
  Gluing.isoLinks (G₁ := stagedGluing hMGU δ₁ hi₁) (G₂ := stagedGluing hMGU δ₂ hi₂) F
    (stagedLinkEdge_iso hMGU F) (stagedLinkEdge_iso hMGU F.symm)

/-- **The isomorphism, on the block at a vertex**: an isomorphism of the blocks at corresponding
vertices (`Gluing.isoPart`). -/
noncomputable def stagedBlockIso (v : Fin δ₁.presentation.graph.vertexCount) :
    DiagramOverIsomorphism
      (presentedDiagramOver (stagedBlock hMGU (BlockExpansion.occ δ₁ v)).diagram)
      (presentedDiagramOver
        (stagedBlock hMGU (BlockExpansion.occ δ₂ ((stagedVertexMap hMGU F).forward v))).diagram) :=
  Gluing.isoPart (G₁ := stagedGluing hMGU δ₁ hi₁) (G₂ := stagedGluing hMGU δ₂ hi₂) F
    (Gluing.vertexPart_isoParts F (stagedVertexPart_iso_iff hMGU F) v)
    (Gluing.vertexPart_isoParts_symm F (stagedVertexPart_iso_iff hMGU F) v)
    (Gluing.exists_embedEdge_of_parts F (stagedEmbedEdge_iso hMGU F)
      (Gluing.vertexPart_isoParts F (stagedVertexPart_iso_iff hMGU F) v))
    (Gluing.exists_embedEdge_of_parts F.symm (stagedEmbedEdge_iso hMGU F.symm)
      (Gluing.vertexPart_isoParts_symm F (stagedVertexPart_iso_iff hMGU F) v))

theorem embed_stagedBlockIso (v : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((stagedGluing hMGU δ₁ hi₁).vertexCount v)) :
    (stagedGluing hMGU δ₂ hi₂).embed ((stagedVertexMap hMGU F).forward v)
        ((stagedBlockIso hMGU F v).vertex.forward a) =
      F.vertex.forward ((stagedGluing hMGU δ₁ hi₁).embed v a) :=
  (stagedGluing hMGU δ₂ hi₂).embed_localVertexOf _
    (Gluing.vertexPart_isoParts F (stagedVertexPart_iso_iff hMGU F) v a)

/-- **Corresponding vertices are at one star** (`stagedBlock_occ_eq`). -/
theorem stagedOcc_eq (v : Fin δ₁.presentation.graph.vertexCount) :
    BlockExpansion.occ δ₁ v = BlockExpansion.occ δ₂ ((stagedVertexMap hMGU F).forward v) :=
  stagedBlock_occ_eq hMGU (stagedBlockIso hMGU F v)

/-- **Under (Rig), corresponding free ports of corresponding blocks are at one position**
(`stagedBlock_port_rigid`): the first diagram must present a class. -/
theorem stagedPosition_eq (hRig : Ψ.Rigid hMGU Ψ' S)
    (e₁ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
    (hδ₁ : sourceDiagramOf (presentedDiagramOver δ₁) = e₁.val.val)
    {v : Fin δ₁.presentation.graph.vertexCount} {w : Fin δ₂.presentation.graph.vertexCount}
    (hw : (stagedVertexMap hMGU F).forward v = w)
    (k : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (BlockExpansion.occ δ₁ v)).1)
    (k' : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt
      (BlockExpansion.occ δ₂ w)).1)
    (hv : F.vertex.forward ((stagedGluing hMGU δ₁ hi₁).embed v
        ((stagedBlock hMGU (BlockExpansion.occ δ₁ v)).port.forward k).val.vertex) =
      (stagedGluing hMGU δ₂ hi₂).embed w
        ((stagedBlock hMGU (BlockExpansion.occ δ₂ w)).port.forward k').val.vertex)
    (hp : ((stagedBlock hMGU (BlockExpansion.occ δ₁ v)).port.forward k).val.position =
      ((stagedBlock hMGU (BlockExpansion.occ δ₂ w)).port.forward k').val.position) :
    k.val = k'.val := by
  subst hw
  refine stagedBlock_port_rigid hMGU hRig (stagedOcc_eq hMGU F v) ⟨e₁, δ₁, hδ₁, v, rfl⟩
    (stagedBlockIso hMGU F v) k k' (RayPort.ext ?_ hp)
  exact (stagedGluing hMGU δ₂ hi₂).embed_injective _ ((embed_stagedBlockIso hMGU F v _).trans hv)

/-- **Under (Rig), corresponding ends of links come from corresponding ends of edges**: the
blocks are at corresponding vertices, and the free ports at one position
(`stagedPosition_eq`). -/
theorem stagedPort_iso (hRig : Ψ.Rigid hMGU Ψ' S)
    (e₁ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
    (hδ₁ : sourceDiagramOf (presentedDiagramOver δ₁) = e₁.val.val)
    {g : Fin δ₁.presentation.graph.edgeCount} {b : Bool}
    {g' : Fin δ₂.presentation.graph.edgeCount} {b' : Bool}
    (h : mapRayPort F.vertex
        (cond b ((stagedGluing hMGU δ₁ hi₁).presentation.leftPort
            ((stagedGluing hMGU δ₁ hi₁).linkEdge g))
          ((stagedGluing hMGU δ₁ hi₁).presentation.rightPort
            ((stagedGluing hMGU δ₁ hi₁).linkEdge g))) =
      cond b' ((stagedGluing hMGU δ₂ hi₂).presentation.leftPort
          ((stagedGluing hMGU δ₂ hi₂).linkEdge g'))
        ((stagedGluing hMGU δ₂ hi₂).presentation.rightPort
          ((stagedGluing hMGU δ₂ hi₂).linkEdge g'))) :
    mapRayPort (stagedVertexMap hMGU F)
        (cond b (δ₁.presentation.leftPort g) (δ₁.presentation.rightPort g)) =
      cond b' (δ₂.presentation.leftPort g') (δ₂.presentation.rightPort g') := by
  have h' := (congrArg (mapRayPort F.vertex)
    (BlockExpansion.linkPort_eq (stagedBlock hMGU) δ₁ hi₁ g b).symm).trans
      (h.trans (BlockExpansion.linkPort_eq (stagedBlock hMGU) δ₂ hi₂ g' b'))
  have hv : F.vertex.forward ((stagedGluing hMGU δ₁ hi₁).embed (BlockExpansion.endVertex δ₁ g b)
        (BlockExpansion.endPort (stagedBlock hMGU) δ₁ g b).val.vertex) =
      (stagedGluing hMGU δ₂ hi₂).embed (BlockExpansion.endVertex δ₂ g' b')
        (BlockExpansion.endPort (stagedBlock hMGU) δ₂ g' b').val.vertex :=
    congrArg RayPort.vertex h'
  have hp : (BlockExpansion.endPort (stagedBlock hMGU) δ₁ g b).val.position =
      (BlockExpansion.endPort (stagedBlock hMGU) δ₂ g' b').val.position :=
    congrArg RayPort.position h'
  have hw : (stagedVertexMap hMGU F).forward (BlockExpansion.endVertex δ₁ g b) =
      BlockExpansion.endVertex δ₂ g' b' :=
    (Gluing.vertexPart_isoParts F (stagedVertexPart_iso_iff hMGU F) _ _).symm.trans
      ((congrArg (stagedGluing hMGU δ₂ hi₂).vertexPart hv).trans
        ((stagedGluing hMGU δ₂ hi₂).vertexPart_embed _ _))
  have hk := stagedPosition_eq hMGU F hRig e₁ hδ₁ hw (BlockExpansion.endRay δ₁ g b).position
    (BlockExpansion.endRay δ₂ g' b').position hv hp
  refine RayPort.ext ?_ ?_
  · exact (congrArg (stagedVertexMap hMGU F).forward (BlockExpansion.edgePort_vertex δ₁ g b)).trans
      (hw.trans (BlockExpansion.edgePort_vertex δ₂ g' b').symm)
  · exact (BlockExpansion.endRay_index δ₁ g b).symm.trans
      (hk.trans (BlockExpansion.endRay_index δ₂ g' b'))

/-- **Under (Rig), isomorphic staged expansions come from isomorphic diagrams** (the paper's proof
of `thm:surjection`, second half), when the first presents a class: the isomorphism sends
blocks onto blocks (`stagedVertexMap`), at one star (`stagedOcc_eq`), and links onto links
(`stagedEdgeMap`), at corresponding ends (`stagedPort_iso`). -/
noncomputable def stagedIsoOfExpansions (hRig : Ψ.Rigid hMGU Ψ' S)
    (e₁ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
    (hδ₁ : sourceDiagramOf (presentedDiagramOver δ₁) = e₁.val.val) :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) where
  vertex := stagedVertexMap hMGU F
  edge := stagedEdgeMap hMGU F
  starLabel v := congrArg Subtype.val (stagedOcc_eq hMGU F v)
  rayLink g := by
    have hl := Gluing.linkEdge_isoLinks (G₁ := stagedGluing hMGU δ₁ hi₁)
      (G₂ := stagedGluing hMGU δ₂ hi₂) F (stagedLinkEdge_iso hMGU F)
      (stagedLinkEdge_iso hMGU F.symm) g
    rcases F.rayLink ((stagedGluing hMGU δ₁ hi₁).linkEdge g) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl
        ⟨stagedPort_iso hMGU F hRig e₁ hδ₁ (b := true) (b' := true)
            (h1.trans (congrArg (stagedGluing hMGU δ₂ hi₂).presentation.leftPort hl.symm)),
          stagedPort_iso hMGU F hRig e₁ hδ₁ (b := false) (b' := false)
            (h2.trans (congrArg (stagedGluing hMGU δ₂ hi₂).presentation.rightPort hl.symm))⟩
    · exact Or.inr
        ⟨stagedPort_iso hMGU F hRig e₁ hδ₁ (b := true) (b' := false)
            (h1.trans (congrArg (stagedGluing hMGU δ₂ hi₂).presentation.rightPort hl.symm)),
          stagedPort_iso hMGU F hRig e₁ hδ₁ (b := false) (b' := true)
            (h2.trans (congrArg (stagedGluing hMGU δ₂ hi₂).presentation.leftPort hl.symm))⟩

end StagedIsomorphisms

/-! ### The expansion on classes is injective under (Rig), so a bijection -/

section Injective

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Under (Rig), the expansion on classes is injective** (M7): two classes with one expansion
have isomorphic presentations on the raw `Ψ′ ⊎ Ex(Ψ)` (`stagedIsoOfExpansions`). (L1) and (L2)
are used only for the expansion on classes to be defined; (Sep), objectivity and `OpClosed S`
are not used. -/
theorem stagedExpansionClass_injective (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (hRig : Ψ.Rigid hMGU Ψ' S) :
    Function.Injective (stagedExpansionClass hMGU hL1 hL2) := by
  intro e₁ e₂ h
  have h' : sourceDiagramOf (presentedDiagramOver
        (stagedExpansion hMGU e₁.onRaw e₁.onRaw_rayInjective)) =
      sourceDiagramOf (presentedDiagramOver
        (stagedExpansion hMGU e₂.onRaw e₂.onRaw_rayInjective)) :=
    (stagedExpansionClass_eq hMGU hL1 hL2 e₁ e₁.onRaw e₁.onRaw_class e₁.onRaw_rayInjective).symm.trans
      ((congrArg (fun c => c.val.val) h).trans
        (stagedExpansionClass_eq hMGU hL1 hL2 e₂ e₂.onRaw e₂.onRaw_class e₂.onRaw_rayInjective))
  obtain ⟨F⟩ := Quotient.exact h'
  exact Subtype.ext (Subtype.ext (e₁.onRaw_class.symm.trans
    ((sourceDiagram_eq_of_iso (stagedIsoOfExpansions hMGU F hRig e₁ e₁.onRaw_class)).trans
      e₂.onRaw_class)))

/-- **Under (Sep), (L1), (L2) and (Rig), with `Ψ` and `Ψ′` objective, the expansion on classes
is an entry-preserving bijection** (`thm:surjection` in full). -/
theorem stagedExpansionClass_bijective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (hRig : Ψ.Rigid hMGU Ψ' S) :
    Function.Injective (stagedExpansionClass hMGU hL1 hL2) ∧
      Function.Surjective (stagedExpansionClass hMGU hL1 hL2) :=
  ⟨stagedExpansionClass_injective hMGU hL1 hL2 hRig,
    stagedExpansionClass_surjective hMGU hΨ hΨ' hsep hL1 hL2⟩

end Injective

/-- **Injectivity under rigidity holds** (`StagedExpansionInjective`), by
`stagedExpansionClass_injective`. -/
theorem stagedExpansionInjective_holds : StagedExpansionInjective := by
  intro _ hMGU _ _ _ hL1 hL2 hRig
  exact stagedExpansionClass_injective hMGU hL1 hL2 hRig

/-- **The bijection holds** (`StagedExpansionBijective`): entries
(`rayInjectiveExecution_stagedExpansionClass`), injectivity
(`stagedExpansionClass_injective`) and surjectivity (`stagedExpansionClass_surjective`). -/
theorem stagedExpansionBijective_holds : StagedExpansionBijective := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 hRig
  exact ⟨rayInjectiveExecution_stagedExpansionClass hMGU hL1 hL2,
    stagedExpansionClass_injective hMGU hL1 hL2 hRig,
    stagedExpansionClass_surjective hMGU hΨ hΨ' hsep hL1 hL2⟩

end TranscendentalSyntax.SourceStellar
