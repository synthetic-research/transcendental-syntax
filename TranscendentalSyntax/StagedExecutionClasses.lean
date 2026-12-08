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

end TranscendentalSyntax.SourceStellar
