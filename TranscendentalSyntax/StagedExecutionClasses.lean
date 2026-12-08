import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.StagedExecutionContraction
import TranscendentalSyntax.StagedExecutionExpansion

/-!
# Staged execution on classes: the round trip, the surjection and rigidity

`StagedExecutionContraction` and `StagedExecutionExpansion` prove the two lifts of agent CMP's
Theorem A1 (#58 record 7523996610, as #58 records 7524947836 and 7525354140 correct and set it).
This module states, as targets, what the expansion on classes (`stagedExpansionClass`) is to be:
the paper's Theorem `thm:surjection`.
- **Rigidity** (`RawConstellation.Rigid`), the paper's condition (Rig): every automorphism of the
  aligned diagram of a class of `Ψ` whose star labels a vertex of some correct saturated diagram
  over `Ψ′ ⊎ Ex(Ψ)` fixes each of its free ports.
- **The round trip** (`StagedRoundTrip`): expanding the class of the contraction of a presentation
  of a class over `Ψ′ ⊎ Ψ` gives the class back.
- **The surjection** (`StagedExpansionClassSurjective`): the expansion on classes keeps entries
  and is onto, under objectivity, (Sep), (L1) and (L2).
- **Injectivity under rigidity** (`StagedExpansionInjective`), under (L1), (L2) and (Rig), and so
  **the bijection** (`StagedExpansionBijective`), under all of them.

The proofs follow.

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

end TranscendentalSyntax.SourceStellar
