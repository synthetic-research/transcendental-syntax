import TranscendentalSyntax.BlockExpansion
import TranscendentalSyntax.EnrichedExecutionHiding

/-!
# Enriched execution: the expansion (M4 of hiding adequacy)

The expansion of the paper's proof of hiding adequacy (Theorem `thm:HA`, Lemma 2.4), on HAP's
representation R2 of `EnrichedExecution`. A diagram `δ′` over `Hide_A(X) ⊎ W` for `B` is expanded
along blocks for its stars (`BlockExpansion`) into a diagram over `X ⊎ W` for `B`: at the residual
of a class `κ` of `X` for `A`, at index `2·natCode κ`, a copy of `κ`'s chosen presentation; at a
star of `W`, at an odd index, the one-vertex diagram on it.

- **The blocks.** A copy (`HidingExpansion.copyBlock`) is the chosen presentation, re-presented on
  the values of `X` (`DiagramOver.onRaw`, with its principal solution transported), relabelled from
  `i` to `2i` and moved from `A` to `B` (`HidingExpansion.copyMap`, by
  `PresentedDiagram.PortMap.mono`). Its output at the free port of each position is the residual's
  value there, so it renames nothing. A star of `W` has the one-vertex block (`StarBlock.single`).
  Each star of `Hide_A(X) ⊎ W` gets its block (`HidingExpansion.block`, through
  `HidingExpansion.hiddenClass`, `HidingExpansion.contextOcc`, `HidingExpansion.starAt_even`,
  `HidingExpansion.starAt_odd` and `StarBlock.cast`). Every block has the identity permutation
  (`HidingExpansion.block_permutation`), the star's rays as its outputs
  (`HidingExpansion.block_output`) and the star's labels at its free ports
  (`HidingExpansion.block_label`, by `HidingExpansion.copyBlock_label`). A copy's free port for a
  ray is where M2's `EnrichedObject.unionHideRay` reads that ray
  (`HidingExpansion.copyBlock_port_unionHideRay`), and the edges of every block are dual for `A`
  (`HidingExpansion.block_edge_dual`).
- **The expansion** (`HidingExpansion.expansion`) is `BlockExpansion.expanded` along the blocks. It
  is ray-injective, and correct when `δ′` is (`BlockExpansion.expanded_rayInjective`,
  `BlockExpansion.expanded_correct`). Its free ports are those of `δ′` (`BlockExpansion.freePorts`),
  with the same labels (`HidingExpansion.expansion_portLabel`). So it is saturated, labels against
  obligations, when `δ′` is (`HidingExpansion.expansion_saturatedAt`, by
  `EnrichedObject.obligation_hide_union_iff`), and its labelled residual is isomorphic to that of
  `δ′` (`HidingExpansion.expansion_residual`, by `DiagramOver.labelledResidual_iso_along` and
  `BlockExpansion.expansion_outputEquivalent`).
- **The map on classes** (`HidingExpansion.expansionClass`) takes a class to the class of the
  expansion of its chosen representative, presented on the values
  (`HidingExpansion.classDiagram`). Every diagram of the class, presented on the values, expands
  into a diagram of the image (`HidingExpansion.expansionClass_spec`, by
  `BlockExpansion.expandedIsomorphism`), and the map
  keeps entries and labelled entries in both directions (`HidingExpansion.expansionClass_entries`).
- **The `A`-components.** For `X` with objective values meeting (W1), and `W` avoiding `A`, no link
  of the expansion is dual for `A` (`HidingExpansion.link_not_dual`, from M2's
  `EnrichedObject.hideUnionEdgesNotDual` by `Dual.not_dual_of_subst`). So the `A`-edges of the
  expansion are the blocks' edges (`HidingExpansion.expansion_partEdge_embedEdge`,
  `HidingExpansion.expansion_not_partEdge_linkEdge`), and its `A`-components are the blocks
  (`Gluing.component_eq_iff_vertexPart`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `HidingExpansion.BlocksAttach`, `HidingExpansion.CopiesAtResiduals`,
  `HidingExpansion.SinglesAtContext`, `HidingExpansion.ExpansionCorrect`,
  `HidingExpansion.ExpansionFreePortLabels`, `HidingExpansion.ExpansionSaturated`,
  `HidingExpansion.ExpansionResidual`, `HidingExpansion.ExpansionClassMap`,
  `HidingExpansion.ExpansionAEdges` and `HidingExpansion.ExpansionAComponents`.
- **Lemmas about the library's notions**, for their owners: `StarBlock.cast`, `StarBlock.single`,
  `PresentedDiagram.PortMap.mono`, `RawConstellation.PresentationEquiv.port_of_fixes` (the library's
  private `port_fixes`, restated), `ScopedTerm.toSource_substAcross_forFin`,
  `DiagramOver.labelledResidual_iso_along`, `EnrichedClass.rayInjective_of_class`,
  `EnrichedClass.saturatedAt_of_class`, `EnrichedClass.correct_of_class`, and the components of a
  gluing along any property of the edges (`Gluing.vertexPart_eq_of_pWalk`, `Gluing.pWalk_of_part`
  and `Gluing.component_eq_iff_vertexPart`, the forms of `Gluing.vertexPart_eq_of_walk`,
  `Gluing.walk_of_part` and `Gluing.partOf_eq_iff`, which read duality for the parts' selection).

**Source contract.** The "Expansion" paragraph of the proof, up to "This proves part 1". The blocks
are "the inserted copies" of `δ_κ` and "the single vertices at stars of `W`" (`BlocksAttach`,
`CopiesAtResiduals`, `SinglesAtContext`). `ExpansionCorrect` and `ExpansionResidual` are "Its
expansion is correct, with the same residual, by Fact F2". `ExpansionFreePortLabels` is "has the
same free ports with the same labels, since every internal port of a copy of `δ_κ` is used", and
`ExpansionSaturated` is "The obligations are equal, so `exp(δ′)` is saturated". `ExpansionClassMap`
is "An isomorphism of diagrams over `Hide_A(X) ⊎ W` preserves the indices of stars, so it extends by
the identity on the copies, and `exp` is well defined on classes", with part 1's "preserves entries
and labelled entries". `ExpansionAEdges` and `ExpansionAComponents` are "Moreover `δ′` has no
`A`-edge … So the `A`-components of `exp(δ′)` are the inserted copies and the single vertices at
stars of `W`".

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- the blocks, the expansion, its correctness, free ports, saturation and residual, and the map on
  classes: `A ⊆ B` alone, which moves the copies to `B`;
- the `A`-edges and the `A`-components: also objective values and (W1) for `X`, and `W` avoiding
  `A`, through `EnrichedObject.hideUnionEdgesNotDual`.

None uses `OpClosed A`, `OpClosed B`, objective templates, or the context's objective values or
(W1). The lemmas about the library's notions use none of HA's hypotheses.

**Not claimed.** That the map on classes is onto, which is M5's; the contraction (M3). That the
blocks are the parts of the library's decomposition for `A` (`DiagramOver.decompose`): the
expansion's gluing has its parts for `B`, as `BlockExpansion` glues `Gluing Φ S S`.

**Choices.** As for HAP's and M2's targets, each target quantifies over the unification hypothesis
`hMGU`, the objects, the selections and `A ⊆ B`; the blocks, the expansion and the map on classes
are definitions, which the targets name. Blocks are indexed by occurrences, so
`CopiesAtResiduals` takes a class `κ` with `o.val = 2·natCode κ`, and its proof finds that the class
at `o` is `κ`. The map on classes expands a chosen representative (`SourceDiagram.rep`), presented
on the values (`DiagramOver.onRaw`). Two helpers that the relocation left in
`StagedExecutionExpansion`, `IndexBijection.finCast` and `RawStar.ray_cast`, are copied as the
private `finCastLocal` and `rayCastLocal`, since this module imports no staged-execution module;
their owners would be `Indexing` and `Syntax`.

**`Classical.choice`.** Every declaration about `hide`, a class, a residual or a block depends on
it: the blocks read hiding's chosen presentations, `StarBlock` reads the library's chosen free rays
(`DiagramOver.freeRayTerm`), classes read `SourceDiagram.correct2022`, residuals read
`DiagramOver.freePortList`, and components read `FiniteMultigraph.component`. So do
`StarBlock.cast`, `StarBlock.single`, `DiagramOver.labelledResidual_iso_along`, the three
`EnrichedClass` lemmas and `Gluing.component_eq_iff_vertexPart`. The others do not:
`PresentedDiagram.PortMap.mono`, `RawConstellation.PresentationEquiv.port_of_fixes`,
`ScopedTerm.toSource_substAcross_forFin`, `Gluing.vertexPart_eq_of_pWalk` and
`Gluing.pWalk_of_part`.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M4 of hiding
adequacy, #58 records 7540076431 and 7542623622).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Blocks of stars -/

-- A local copy of `IndexBijection.finCast` (`StagedExecutionExpansion`).
/-- The positions of two stars with as many rays, matched by `Fin.cast`. -/
private def finCastLocal {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

-- A local copy of `RawStar.ray_cast` (`StagedExecutionExpansion`).
/-- Equal stars have equal rays at matched positions. -/
private theorem rayCastLocal {s t : RawStar σ} (h : s = t) (k : Fin s.1) :
    t.2 (Fin.cast (congrArg Sigma.fst h) k) = s.2 k := by
  subst h
  rfl

namespace StarBlock

variable {Φ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A block for a star is a block for an equal star**: the same diagram, solution and
permutation, with the positions matched by `Fin.cast`. -/
def cast {s t : RawStar σ} (h : t = s) (b : StarBlock Φ S s) : StarBlock Φ S t where
  diagram := b.diagram
  rayInjective := b.rayInjective
  solution := b.solution
  port := (finCastLocal (congrArg Sigma.fst h)).trans b.port
  permutation := b.permutation
  value k := (congrArg (Term.rename b.permutation.forward) (rayCastLocal h k)).symm.trans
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

/-! ## Port maps for a larger selection -/

namespace PresentedDiagram.PortMap

variable {R R' : RawConstellation σ} {S S' S'' : Bool → Nat → Prop} {δ : PresentedDiagram R S}

/-- **A port map for a larger selection**: the same labels, and each edge for the larger
selection (`DependencyEdge.mono`), with the same rays. -/
def mono (m : δ.PortMap R' S') (h : ∀ p f, S' p f → S'' p f) : δ.PortMap R' S'' where
  map :=
    { vertex := m.map.vertex
      vertexDefined := m.map.vertexDefined
      edge := fun e => (m.map.edge e).mono h
      preservesSource := m.map.preservesSource
      preservesTarget := m.map.preservesTarget }
  shape := m.shape
  left_index := m.left_index
  right_index := m.right_index

end PresentedDiagram.PortMap

/-! ## Presentations of classes -/

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop} (κ : EnrichedClass X B)

/-- **A diagram in a class is ray-injective**, as the class is. -/
theorem rayInjective_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : DiagramRayInjective δ := by
  have hr := κ.val.property
  rw [← h] at hr
  exact hr

/-- **And saturated relative to the obligations.** -/
theorem saturatedAt_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : X.SaturatedAt B δ := by
  have hs := κ.property.1
  rw [← h] at hs
  exact (X.saturated_sourceDiagramOf B δ).mp hs

/-- **And correct.** -/
theorem correct_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : δ.correct2022 := by
  have hc := κ.property.2
  rw [← h] at hc
  exact hc

end EnrichedClass

/-! ## Ports of a transported presentation -/

namespace RawConstellation.PresentationEquiv

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **An equivalence that fixes the rays leaves a port at a ray position where it is.** A public
restatement of `PresentationSaturation`'s private `port_fixes`, with its proof. -/
theorem port_of_fixes {E : R.PresentationEquiv R'} (hE : E.Fixes) {δ : DiagramPresentation R S}
    {p : RayPort δ.graph} (hp : p.position < (R.starAt (vertexOccurrence δ.map p.vertex)).1) :
    E.port δ p = p := by
  obtain ⟨v, k⟩ := p
  unfold port
  rw [dite_eq_left hp]
  exact congrArg (RayPort.mk v) (hE.rays _ _)

end RawConstellation.PresentationEquiv

/-! ## Labelled residuals along a bijection of free ports -/

/-- **Reifying a substitution across scopes, from a finite scope**, is substituting into the
reified term the reified images of the decoded variables (`ScopeCode.forFinDecode_encode`). -/
theorem ScopedTerm.toSource_substAcross_forFin {W : Type} {n : Nat} (hn : 0 < n)
    (μ : Fin n → Nat → ScopedTerm σ W) (code : ScopeCode W) (t : ScopedTerm σ (Fin n)) :
    (ScopedTerm.substAcross μ t).toSource code =
      Term.subst (fun c => (μ (ScopeCode.forFinDecode n hn c).1
        (ScopeCode.forFinDecode n hn c).2).toSource code) (t.toSource (ScopeCode.forFin n)) := by
  induction t with
  | var v x =>
      show (μ v x).toSource code =
        (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).2).toSource code
      rw [ScopeCode.forFinDecode_encode]
  | app head args ih =>
      show Term.app head (fun i => (ScopedTerm.substAcross μ (args i)).toSource code) =
        Term.app head (fun i => Term.subst _ ((args i).toSource (ScopeCode.forFin n)))
      exact congrArg (Term.app head) (funext ih)

/-- **Labelled residuals are isomorphic along a bijection of the free ports** along which the
outputs are equivalent (`OutputEquivalentAlong`) and the labels are the same: the positions
correspond through the two `freePortOrder`s; the values are mutual instances, reified
(`ScopedTerm.toSource_substAcross_forFin`), so one permutation renames the ones into the others
(`Term.exists_rename_of_mutual_instances`); and each label stays. The form of
`DiagramOverIsomorphism.labelledResidual_iso` for a given bijection of free ports, as
`OutputVariant` gives none. -/
theorem DiagramOver.labelledResidual_iso_along {Ψ Ψ' : Constellation σ}
    {B B' : Bool → Nat → Prop} (label label' : Nat → Nat → Term σ) (δ : DiagramOver Ψ B)
    (ε : DiagramOver Ψ' B') (e : IndexBijection {p // FreePort δ p} {q // FreePort ε q})
    (u : δ.PrincipalProblemSolution) (v : ε.PrincipalProblemSolution)
    (hout : OutputEquivalentAlong e u.actualisation v.actualisation)
    (hlabel : ∀ p, label' (ε.diagram.presentation.map.vertex (e.forward p).val.vertex)
      (e.forward p).val.position =
        label (δ.diagram.presentation.map.vertex p.val.vertex) p.val.position) :
    (δ.labelledResidual label u).Iso (ε.labelledResidual label' v) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hout
  let π : IndexBijection (Fin δ.freePortList.length) (Fin ε.freePortList.length) :=
    δ.freePortOrder.trans (e.trans ε.freePortOrder.symm)
  have hπ : ∀ k, ε.freePortOrder.forward (π.forward k) = e.forward (δ.freePortOrder.forward k) :=
    fun k => ε.freePortOrder.rightInv _
  obtain ⟨ρ, hρ⟩ := Term.exists_rename_of_mutual_instances
    (a := (δ.labelledResidual label u).value)
    (b := fun k => (ε.labelledResidual label' v).value (π.forward k))
    (fun k => (ScopedTerm.toSource_substAcross_forFin δ.diagram.connected.1 μ _ _).symm.trans
      (congrArg (ScopedTerm.toSource _) ((hμ _).trans (congrArg v.actualisation (hπ k).symm))))
    (fun k => (ScopedTerm.toSource_substAcross_forFin ε.diagram.connected.1 ν _ _).symm.trans
      (congrArg (ScopedTerm.toSource _) ((hν _).trans (congrArg u.actualisation
        ((congrArg e.backward (hπ k)).trans (e.leftInv _))))))
  refine ⟨π, ρ, hρ, fun k => ⟨VariablePermutation.identity, ?_⟩⟩
  refine (Term.rename_id _).trans ?_
  show label (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward k).val.vertex)
      (δ.freePortOrder.forward k).val.position =
    label' (ε.diagram.presentation.map.vertex (ε.freePortOrder.forward (π.forward k)).val.vertex)
      (ε.freePortOrder.forward (π.forward k)).val.position
  rw [hπ k]
  exact (hlabel _).symm

/-! ## Components of a gluing, along any edges -/

namespace Gluing

variable {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} {G : Gluing Φ S₀ S}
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

/-! ## The blocks of the expansion -/

namespace HidingExpansion

section Copies

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop} (hAB : ∀ p f, A p f → B p f)
  {κ : EnrichedClass X A}

/-- **A presentation of a class of `X` for `A`, moved** onto the even indices of `X ⊎ W` and to
`B`: presented on the values of `X` (`DiagramOver.onRaw`), relabelled from `i` to `2i`
(`PresentedDiagram.relabelMap`), each edge for `B` (`PresentedDiagram.PortMap.mono`). The same
graph, rays and positions. -/
noncomputable def copyMap (P : κ.Presentation) : P.diagram.onRaw.PortMap (X.union W).values B :=
  (P.diagram.onRaw.relabelMap (fun i => 2 * i)
    fun _ => X.values.disjointUnion_even W.values _).mono hAB

/-- **The copy of a presentation, a block for its residual**: the moved presentation
(`copyMap`), with the presentation's principal solution transported onto the values of `X`
(`DiagramOver.PrincipalProblemSolution.transport`), and the residual's positions at the free
ports in `freePortOrder`. Its output there is the residual's value itself
(`DiagramOver.PrincipalProblemSolution.transport_actualisation`), so the permutation is the
identity. -/
noncomputable def copyBlock (P : κ.Presentation) :
    StarBlock (X.union W).values B P.residual.values where
  diagram := (copyMap X W hAB P).diagram
  rayInjective := (copyMap X W hAB P).rayInjective_iff.mpr
    (P.diagram.transport_rayInjective (P.diagram.represent rfl)
      (κ.rayInjective_of_class P.represents))
  solution := (copyMap X W hAB P).principalProblemSolution (fun _ _ => Iff.rfl)
    (P.solution.transport (P.diagram.represent rfl))
  port := P.diagram.freePortOrder.trans ((P.diagram.transportFreePortBijection
    (P.diagram.represent rfl)).trans (copyMap X W hAB P).freePortBijection.symm)
  permutation := VariablePermutation.identity
  value k := by
    let m := copyMap X W hAB P
    let q := (P.diagram.transportFreePortBijection (P.diagram.represent rfl)).forward
      (P.diagram.freePortOrder.forward k)
    have hq : (presentedDiagramOver m.diagram).freeRayTerm (m.freePortBijection.backward q) =
        (presentedDiagramOver P.diagram.onRaw).freeRayTerm q :=
      m.freeRayTerm q.val q.property (m.freePortBijection.backward q).property
        fun r hr => ⟨r.relabel (X.values.disjointUnion_even W.values _), hr, rfl⟩
    refine (Term.rename_id _).trans ?_
    show (P.solution.actualisation (P.diagram.freePortOrder.forward k)).toSource _ =
      (ScopedTerm.subst (P.solution.transport (P.diagram.represent rfl)).substitution
        ((presentedDiagramOver m.diagram).freeRayTerm (m.freePortBijection.backward q))).toSource _
    rw [hq]
    exact congrArg (ScopedTerm.toSource _)
      (DiagramOver.PrincipalProblemSolution.transport_actualisation (P.diagram.represent rfl)
        P.solution (P.diagram.freePortOrder.forward k)).symm

/-- **The copy's free port for a position of the residual is the presentation's free port
there**: the transport onto the values of `X` fixes the ports at ray positions
(`RawConstellation.PresentationEquiv.port_of_fixes`), and the move to `X ⊎ W` keeps them. -/
theorem copyBlock_port (P : κ.Presentation) (k : Fin P.residual.values.1) :
    ((copyBlock X W hAB P).port.forward k).val = (P.diagram.freePortOrder.forward k).val :=
  RawConstellation.PresentationEquiv.port_of_fixes (P.diagram.represent_fixes rfl)
    ((P.diagram.portAvailable_iff _).mp (P.diagram.freePortOrder.forward k).property.1)

/-- **The copy's labels are the residual's**: at the free port for a position, the label of
`X ⊎ W` at twice the presentation's star index is the label of `X` there
(`EnrichedObject.union_label_even`), as the transport onto the values of `X` fixes the
occurrences. -/
theorem copyBlock_label (P : κ.Presentation) (k : Fin P.residual.values.1) :
    (X.union W).label ((copyBlock X W hAB P).diagram.presentation.map.vertex
        ((copyBlock X W hAB P).port.forward k).val.vertex)
      ((copyBlock X W hAB P).port.forward k).val.position = P.residual.label k := by
  have hv : ∀ v, (copyBlock X W hAB P).diagram.presentation.map.vertex v =
      2 * P.diagram.diagram.presentation.map.vertex v := fun v => by
    show 2 * ((P.diagram.represent rfl).occurrence.forward
      (RawConstellation.PresentationEquiv.vertexOccurrence P.diagram.diagram.presentation.map v)).val
        = _
    rw [(P.diagram.represent_fixes rfl).occurrence]
    rfl
  refine (congrArg (fun q : RayPort (copyBlock X W hAB P).diagram.presentation.graph =>
      (X.union W).label ((copyBlock X W hAB P).diagram.presentation.map.vertex q.vertex) q.position)
    (copyBlock_port X W hAB P k)).trans ?_
  refine (congrArg (fun i => (X.union W).label i (P.diagram.freePortOrder.forward k).val.position)
    (hv _)).trans ?_
  exact X.union_label_even W _ _

/-- **The copy's edges are dual for `A`**: they are the presentation's edges, moved. -/
theorem copyBlock_edge_dual (P : κ.Presentation)
    (f : Fin (copyBlock X W hAB P).diagram.presentation.graph.edgeCount) :
    Dual A ((copyBlock X W hAB P).diagram.presentation.map.edge f).left.value
      ((copyBlock X W hAB P).diagram.presentation.map.edge f).right.value :=
  (P.diagram.onRaw.presentation.map.edge f).dual

end Copies

section Blocks

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}

/-- **The class at an even index of `Hide_A(X) ⊎ W`**: the class whose code is half the index
(`EnrichedObject.hideOccurrences`). -/
noncomputable def hiddenClass (o : ((X.hide hMGU A).union W).values.Occurrence)
    (h : o.val % 2 = 0) : EnrichedClass X A :=
  (X.hideOccurrences hMGU A).forward ⟨o.val / 2, by
    have ho := o.property
    rwa [show ((X.hide hMGU A).union W).values o.val = (X.hide hMGU A).values (o.val / 2) from
      RawConstellation.disjointUnion_of_even _ _ h] at ho⟩

/-- Its code is half the index (`EnrichedObject.hideOccurrences_natCode`). -/
theorem two_mul_hiddenClass_natCode (o : ((X.hide hMGU A).union W).values.Occurrence)
    (h : o.val % 2 = 0) : 2 * (hiddenClass X W hMGU o h).val.val.natCode = o.val := by
  rw [show (hiddenClass X W hMGU o h).val.val.natCode = o.val / 2 from
    X.hideOccurrences_natCode hMGU A _]
  omega

/-- **The star there is the class's residual** (`EnrichedObject.union_hide_values_natCode`). -/
theorem starAt_even (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 0) :
    ((X.hide hMGU A).union W).values.starAt o =
      ((hiddenClass X W hMGU o h).chosenPresentation hMGU).residual.values := by
  have hv : ((X.hide hMGU A).union W).values o.val =
      some ((hiddenClass X W hMGU o h).chosenPresentation hMGU).residual.values := by
    rw [← two_mul_hiddenClass_natCode X W hMGU o h]
    exact X.union_hide_values_natCode hMGU W _
  exact Option.get_of_eq_some _ hv

/-- **The occurrence of `X ⊎ W` at an odd index of `Hide_A(X) ⊎ W`**: the same index, at the same
star of `W`. -/
def contextOcc (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1) :
    (X.union W).values.Occurrence :=
  ⟨o.val, by
    have ho := o.property
    rwa [show ((X.hide hMGU A).union W).values o.val = (X.union W).values o.val from
      ((X.hide hMGU A).values.disjointUnion_of_odd W.values h).trans
        (X.values.disjointUnion_of_odd W.values h).symm] at ho⟩

/-- **The star there is `W`'s**, in both unions. -/
theorem starAt_odd (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1) :
    ((X.hide hMGU A).union W).values.starAt o = (X.union W).values.starAt (contextOcc X W hMGU o h) :=
  Option.some.inj ((Option.some_get o.property).trans
    ((((X.hide hMGU A).values.disjointUnion_of_odd W.values h).trans
      (X.values.disjointUnion_of_odd W.values h).symm).trans (Option.some_get _).symm))

variable (hAB : ∀ p f, A p f → B p f)

/-- **The blocks of the expansion** (Lemma 2.4): at the residual of a class `κ`, at index
`2·natCode κ`, the copy of `κ`'s chosen presentation (`copyBlock`); at a star of `W`, at an odd
index, the one-vertex block of that star (`StarBlock.single`). -/
noncomputable def block (o : ((X.hide hMGU A).union W).values.Occurrence) :
    StarBlock (X.union W).values B (((X.hide hMGU A).union W).values.starAt o) :=
  if h : o.val % 2 = 0 then
    (copyBlock X W hAB ((hiddenClass X W hMGU o h).chosenPresentation hMGU)).cast
      (starAt_even X W hMGU o h)
  else
    (StarBlock.single B (contextOcc X W hMGU o (by omega))).cast
      (starAt_odd X W hMGU o (by omega))

/-- **The expansion** `exp(δ′)` of a ray-injective diagram `δ′` over `Hide_A(X) ⊎ W` for `B`
(Lemma 2.4): `δ′` expanded along the blocks (`BlockExpansion.expanded`), a diagram over `X ⊎ W`
for `B`. -/
noncomputable def expansion (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) : PresentedDiagram (X.union W).values B :=
  BlockExpansion.expanded (block X W hMGU hAB) δ hi

end Blocks

/-! ## The targets -/

/-- **Target, the blocks attach at the residual's positions** (Lemma 2.4: a copy of `δ_κ` replaces
the vertex at the residual of `κ`, attached at its free ports in the residual's order). Every block
has the identity permutation, and its output at the free port of each position is the star's ray
there: at a residual, the residual's value, the chosen presentation's own output (M2's
`unionHideRay_value`). The label of `X ⊎ W` at that free port is the label of `Hide_A(X) ⊎ W` at
the position: at a residual, the label of `X` at the representative's free port (M2's
`unionHideRay_label`); at a star of `W`, the label of `W`. -/
def BlocksAttach : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence),
    (block X W hMGU hAB o).permutation = VariablePermutation.identity ∧
      (∀ k, ((block X W hMGU hAB o).solution.actualisation
          ((block X W hMGU hAB o).port.forward k)).toSource (ScopeCode.forFin _) =
        (((X.hide hMGU A).union W).values.starAt o).2 k) ∧
      ∀ k, (X.union W).label ((block X W hMGU hAB o).diagram.presentation.map.vertex
          ((block X W hMGU hAB o).port.forward k).val.vertex)
          ((block X W hMGU hAB o).port.forward k).val.position =
        ((X.hide hMGU A).union W).label o.val k.val

/-- **Target, the copies at the residuals** (Lemma 2.4's "inserted copies" of `δ_κ`). At index
`2·natCode κ`, the block is `κ`'s chosen presentation, moved onto the even indices of `X ⊎ W` and
from `A` to `B` (`copyMap`), and its free port for the position of a ray is where M2's
`unionHideRay` reads that ray from the presentation: the same vertex and position. -/
def CopiesAtResiduals : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence) (κ : EnrichedClass X A),
    o.val = 2 * κ.val.val.natCode →
      (block X W hMGU hAB o).diagram = (copyMap X W hAB (κ.chosenPresentation hMGU)).diagram ∧
        ∀ (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode))
          (k : Fin (((X.hide hMGU A).union W).values.starAt o).1), k.val = r.index.val →
          ((block X W hMGU hAB o).port.forward k).val.vertex.val =
              ((X.unionHideRay hMGU W κ).forward r).val.vertex.val ∧
            ((block X W hMGU hAB o).port.forward k).val.position =
              ((X.unionHideRay hMGU W κ).forward r).val.position

/-- **Target, the single vertices at the context** (Lemma 2.4: "the single vertices at stars of
`W`"). At an odd index, the block is the one-vertex diagram on the star of `W` there, at the same
index of `X ⊎ W`. -/
def SinglesAtContext : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1),
    (block X W hMGU hAB o).diagram = PresentedDiagram.single B (contextOcc X W hMGU o h)

/-- **Target, the expansion is a correct diagram** (Lemma 2.4: "Its expansion is correct, with the
same residual, by Fact F2"): `exp(δ′)` is a ray-injective diagram over `X ⊎ W` for `B`, correct
when `δ′` is. -/
def ExpansionCorrect : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    DiagramRayInjective (presentedDiagramOver (expansion X W hMGU hAB δ hi)) ∧
      ((presentedDiagramOver δ).correct2022 →
        (presentedDiagramOver (expansion X W hMGU hAB δ hi)).correct2022)

/-- **Target, the free ports and their labels** (Lemma 2.4: `exp(δ′)` "has the same free ports
with the same labels, since every internal port of a copy of `δ_κ` is used"). Along the bijection
of the free ports (`BlockExpansion.freePorts`), the label of `X ⊎ W` at a free port of `exp(δ′)` is
the label of `Hide_A(X) ⊎ W` at the free port of `δ′`. -/
def ExpansionFreePortLabels : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}),
    (X.union W).portLabel (presentedDiagramOver (expansion X W hMGU hAB δ hi))
        ((BlockExpansion.freePorts (block X W hMGU hAB) δ hi).forward p).val =
      ((X.hide hMGU A).union W).portLabel (presentedDiagramOver δ) p.val

/-- **Target, saturation** (Lemma 2.4: "The obligations are equal, so `exp(δ′)` is saturated").
When `δ′` is saturated for `B` relative to `O(Hide_A(X) ⊎ W)`, `exp(δ′)` is saturated for `B`
relative to `O(X ⊎ W)`, in the enriched sense: labels at free ports against obligations. -/
def ExpansionSaturated : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver δ) →
      (X.union W).SaturatedAt B (presentedDiagramOver (expansion X W hMGU hAB δ hi))

/-- **Target, the residual** (Lemma 2.4: "with the same residual"). For any principal solutions,
the labelled residual of `exp(δ′)` is isomorphic to that of `δ′`, labels read in `X ⊎ W` and in
`Hide_A(X) ⊎ W`; so their values, the entries, are one star up to α and reindexing. -/
def ExpansionResidual : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (u : (presentedDiagramOver δ).PrincipalProblemSolution)
    (v : (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PrincipalProblemSolution),
    ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).Iso
      ((presentedDiagramOver δ).labelledResidual ((X.hide hMGU A).union W).label u) ∧
    (Quotient.mk _ ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).values : UnorderedAlphaStar σ) =
      Quotient.mk _ ((presentedDiagramOver δ).labelledResidual
        ((X.hide hMGU A).union W).label u).values

/-- **Target, the map on classes** (Lemma 2.4: "An isomorphism of diagrams over `Hide_A(X) ⊎ W`
preserves the indices of stars, so it extends by the identity on the copies, and `exp` is well
defined on classes"; and part 1's "preserves entries and labelled entries"). A map
`Cl_B(Hide_A(X) ⊎ W) → Cl_B(X ⊎ W)` that sends a class to the class of the expansion of any of its
diagrams presented on the values, and keeps entries and labelled entries in both directions, as
`HidingExpansionSurjective` asks of its map. That it is onto is M5's. -/
def ExpansionClassMap : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f),
    ∃ f : EnrichedClass ((X.hide hMGU A).union W) B → EnrichedClass (X.union W) B,
      (∀ κ (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
          (hi : DiagramRayInjective (presentedDiagramOver δ)),
          sourceDiagramOf (presentedDiagramOver δ) = κ.val.val →
            sourceDiagramOf (presentedDiagramOver (expansion X W hMGU hAB δ hi)) = (f κ).val.val) ∧
        (∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) ∧
        ∀ κ s, (f κ).HasLabelledEntry s ↔ κ.HasLabelledEntry s

/-- **Target, the `A`-edges of the expansion** (Lemma 2.4: "Moreover `δ′` has no `A`-edge"). An
edge of `exp(δ′)` is dual for `A`, on the values, exactly when it is an edge of a block, that is,
of an inserted copy of a chosen presentation: the links, the edges of `δ′` moved to the copies'
free ports, are not. For `X` with objective values meeting (W1), and `W` avoiding `A`. -/
def ExpansionAEdges : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    X.values.Objective → X.WellLabelled → W.Avoids A →
      ∀ e, (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PartEdge A e ↔
        ∃ v f, e = (BlockExpansion.gluing (block X W hMGU hAB) δ hi).embedEdge v f

/-- **Target, the `A`-components of the expansion** (Lemma 2.4: "So the `A`-components of
`exp(δ′)` are the inserted copies and the single vertices at stars of `W`"). Two vertices of
`exp(δ′)` are in one `A`-component (`DiagramOver.partOf`) exactly when they lie in one block
(`Gluing.vertexPart`). For `X` with objective values meeting (W1), and `W` avoiding `A`. -/
def ExpansionAComponents : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    X.values.Objective → X.WellLabelled → W.Avoids A →
      ∀ u w, (presentedDiagramOver (expansion X W hMGU hAB δ hi)).partOf A u =
          (presentedDiagramOver (expansion X W hMGU hAB δ hi)).partOf A w ↔
        (BlockExpansion.gluing (block X W hMGU hAB) δ hi).vertexPart u =
          (BlockExpansion.gluing (block X W hMGU hAB) δ hi).vertexPart w

/-! ## The blocks attach at the residuals' positions -/

section BlockProofs

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- At an even index, the block is the copy of the class's chosen presentation. -/
theorem block_even (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 0) :
    block X W hMGU hAB o =
      (copyBlock X W hAB ((hiddenClass X W hMGU o h).chosenPresentation hMGU)).cast
        (starAt_even X W hMGU o h) :=
  dite_eq_left h

/-- At an odd index, the one-vertex block of the star of `W`. -/
theorem block_odd (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1) :
    block X W hMGU hAB o =
      (StarBlock.single B (contextOcc X W hMGU o h)).cast (starAt_odd X W hMGU o h) :=
  dite_eq_right (by omega)

/-- **Every block renames nothing**: the copies' outputs are the residuals' values themselves,
and a one-vertex block's output is its star. -/
theorem block_permutation (o : ((X.hide hMGU A).union W).values.Occurrence) :
    (block X W hMGU hAB o).permutation = VariablePermutation.identity := by
  unfold block
  split <;> rfl

/-- **So a block's output at the free port of a position is the star's ray there.** -/
theorem block_output (o : ((X.hide hMGU A).union W).values.Occurrence)
    (k : Fin (((X.hide hMGU A).union W).values.starAt o).1) :
    ((block X W hMGU hAB o).solution.actualisation ((block X W hMGU hAB o).port.forward k)).toSource
        (ScopeCode.forFin _) = (((X.hide hMGU A).union W).values.starAt o).2 k := by
  have h := (block X W hMGU hAB o).value k
  rw [block_permutation] at h
  exact h.symm.trans (Term.rename_id _)

/-- **A block's label at the free port of a position is the star's label there**: at a
residual, the copy's label is the residual's (`copyBlock_label`), which `Hide_A(X) ⊎ W` has at
twice the class's code (`EnrichedObject.union_hide_label_natCode`); at a star of `W`, both unions
read `W`'s label (`EnrichedObject.union_label_of_odd`). -/
theorem block_label (o : ((X.hide hMGU A).union W).values.Occurrence)
    (k : Fin (((X.hide hMGU A).union W).values.starAt o).1) :
    (X.union W).label ((block X W hMGU hAB o).diagram.presentation.map.vertex
        ((block X W hMGU hAB o).port.forward k).val.vertex)
      ((block X W hMGU hAB o).port.forward k).val.position =
    ((X.hide hMGU A).union W).label o.val k.val := by
  by_cases h : o.val % 2 = 0
  · rw [block_even X W hMGU hAB o h]
    have hk : k.val < ((hiddenClass X W hMGU o h).chosenPresentation hMGU).residual.size :=
      Nat.lt_of_lt_of_eq k.isLt (congrArg Sigma.fst (starAt_even X W hMGU o h))
    refine (copyBlock_label X W hAB ((hiddenClass X W hMGU o h).chosenPresentation hMGU)
      (Fin.cast (congrArg Sigma.fst (starAt_even X W hMGU o h)) k)).trans ?_
    refine Eq.trans ?_ (congrArg (fun i => ((X.hide hMGU A).union W).label i k.val)
      (two_mul_hiddenClass_natCode X W hMGU o h))
    refine Eq.trans ?_ (X.union_hide_label_natCode hMGU W _ k.val).symm
    rw [LabelledStar.labelAt, dite_eq_left hk]
    rfl
  · have h1 : o.val % 2 = 1 := by omega
    rw [block_odd X W hMGU hAB o h1]
    exact (X.union_label_of_odd W h1 k.val).trans
      ((X.hide hMGU A).union_label_of_odd W h1 k.val).symm

/-- **Every edge of a block is dual for `A`**: a copy's edges are its presentation's
(`copyBlock_edge_dual`), and a one-vertex block has none. -/
theorem block_edge_dual (o : ((X.hide hMGU A).union W).values.Occurrence) :
    ∀ f, Dual A ((block X W hMGU hAB o).diagram.presentation.map.edge f).left.value
      ((block X W hMGU hAB o).diagram.presentation.map.edge f).right.value := by
  by_cases h : o.val % 2 = 0
  · rw [block_even X W hMGU hAB o h]
    exact copyBlock_edge_dual X W hAB _
  · rw [block_odd X W hMGU hAB o (by omega)]
    intro f
    exact Fin.elim0 f

/-- **The copy's free port for a ray of `Hide_A(X) ⊎ W` at twice a class's code is where M2's
`unionHideRay` reads that ray**: the presentation's free port at the ray's place in
`freePortOrder` (`copyBlock_port`, `EnrichedObject.unionHideRay_position`). -/
theorem copyBlock_port_unionHideRay (κ : EnrichedClass X A)
    (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode))
    (k : Fin (κ.chosenPresentation hMGU).residual.values.1) (hk : k.val = r.index.val) :
    ((copyBlock X W hAB (κ.chosenPresentation hMGU)).port.forward k).val =
      ((X.unionHideRay hMGU W κ).forward r).val := by
  refine (copyBlock_port X W hAB _ k).trans ?_
  have hb := EnrichedObject.unionHideRay_position (κ := κ) r
  rw [show k = (κ.chosenPresentation hMGU).diagram.freePortOrder.backward
      ((X.unionHideRay hMGU W κ).forward r) from Fin.ext (hk.trans hb.symm),
    (κ.chosenPresentation hMGU).diagram.freePortOrder.rightInv]

end BlockProofs

theorem blocksAttach : BlocksAttach (σ := σ) := fun hMGU X W _ _ hAB o =>
  ⟨block_permutation X W hMGU hAB o, block_output X W hMGU hAB o, block_label X W hMGU hAB o⟩

theorem copiesAtResiduals : CopiesAtResiduals (σ := σ) := by
  intro hMGU X W A B hAB o κ ho
  have h : o.val % 2 = 0 := by omega
  have hκ : hiddenClass X W hMGU o h = κ := EnrichedClass.natCode_injective (X := X) (B := A) (by
    have := two_mul_hiddenClass_natCode X W hMGU o h
    show (hiddenClass X W hMGU o h).val.val.natCode = κ.val.val.natCode
    omega)
  subst hκ
  rw [block_even X W hMGU hAB o h]
  refine ⟨rfl, fun r k hk => ?_⟩
  have hport := copyBlock_port_unionHideRay X W hMGU hAB (hiddenClass X W hMGU o h) r
    (Fin.cast (congrArg Sigma.fst (starAt_even X W hMGU o h)) k) hk
  exact ⟨congrArg (fun p => p.vertex.val) hport, congrArg RayPort.position hport⟩

theorem singlesAtContext : SinglesAtContext (σ := σ) := by
  intro hMGU X W A B hAB o h
  rw [block_odd X W hMGU hAB o h]
  rfl

/-! ## Correctness, free ports and saturation -/

theorem expansionCorrect : ExpansionCorrect (σ := σ) := fun hMGU X W _ _ hAB δ hi =>
  ⟨BlockExpansion.expanded_rayInjective (block X W hMGU hAB) δ hi,
    BlockExpansion.expanded_correct (block X W hMGU hAB) δ hi⟩

section FreePortProofs

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- **The label at a free port of the expansion is the label at the free port of `δ′` it comes
from**: the free port of the block at the star's position (`BlockExpansion.blockPort`), whose
label is the star's (`block_label`), read at the block's vertex (`GluingData.label_embed`). -/
theorem expansion_portLabel (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (X.union W).portLabel (presentedDiagramOver (expansion X W hMGU hAB δ hi))
        ((BlockExpansion.freePorts (block X W hMGU hAB) δ hi).forward p).val =
      ((X.hide hMGU A).union W).portLabel (presentedDiagramOver δ) p.val := by
  refine (congrArg (fun i => (X.union W).label i
      (BlockExpansion.blockPort (block X W hMGU hAB) δ p).val.position)
    ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).label_embed p.val.vertex
      (BlockExpansion.blockPort (block X W hMGU hAB) δ p).val.vertex)).trans ?_
  exact block_label X W hMGU hAB (BlockExpansion.occ δ p.val.vertex)
    (BlockExpansion.freePosition δ p)

/-- **Saturation moves to the expansion**: a free port of the expansion comes from a free port of
`δ′` (`BlockExpansion.freePorts`), with the same label (`expansion_portLabel`), and the
obligations are the same (`EnrichedObject.obligation_hide_union_iff`). -/
theorem expansion_saturatedAt (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver δ)) :
    (X.union W).SaturatedAt B (presentedDiagramOver (expansion X W hMGU hAB δ hi)) := by
  intro q hq t ht
  obtain ⟨p, hp⟩ : ∃ p, (BlockExpansion.freePorts (block X W hMGU hAB) δ hi).forward p = ⟨q, hq⟩ :=
    ⟨_, (BlockExpansion.freePorts (block X W hMGU hAB) δ hi).rightInv _⟩
  have hlabel := expansion_portLabel X W hMGU hAB δ hi p
  rw [show ((BlockExpansion.freePorts (block X W hMGU hAB) δ hi).forward p).val = q from
    congrArg Subtype.val hp] at hlabel
  rw [hlabel]
  exact hsat p.val p.property t ((X.obligation_hide_union_iff hMGU W A).mpr ht)

/-- **The expansion has the residual of `δ′`**: along the bijection of free ports, the outputs
are equivalent (`BlockExpansion.expansion_outputEquivalent`) and the labels the same
(`expansion_portLabel`), so the labelled residuals are isomorphic
(`DiagramOver.labelledResidual_iso_along`), and their values variants. -/
theorem expansion_residual (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (u : (presentedDiagramOver δ).PrincipalProblemSolution)
    (v : (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PrincipalProblemSolution) :
    ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).Iso
      ((presentedDiagramOver δ).labelledResidual ((X.hide hMGU A).union W).label u) ∧
    (Quotient.mk _ ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).values : UnorderedAlphaStar σ) =
      Quotient.mk _ ((presentedDiagramOver δ).labelledResidual
        ((X.hide hMGU A).union W).label u).values := by
  have h := (DiagramOver.labelledResidual_iso_along ((X.hide hMGU A).union W).label
    (X.union W).label (presentedDiagramOver δ) (presentedDiagramOver (expansion X W hMGU hAB δ hi))
    (BlockExpansion.freePorts (block X W hMGU hAB) δ hi) u v
    (BlockExpansion.expansion_outputEquivalent (block X W hMGU hAB) δ hi u v)
    (expansion_portLabel X W hMGU hAB δ hi)).symm
  exact ⟨h, Quotient.sound h.values_variant⟩

end FreePortProofs

theorem expansionFreePortLabels : ExpansionFreePortLabels (σ := σ) :=
  fun hMGU X W _ _ hAB δ hi p => expansion_portLabel X W hMGU hAB δ hi p

theorem expansionSaturated : ExpansionSaturated (σ := σ) :=
  fun hMGU X W _ _ hAB δ hi hsat => expansion_saturatedAt X W hMGU hAB δ hi hsat

theorem expansionResidual : ExpansionResidual (σ := σ) :=
  fun hMGU X W _ _ hAB δ hi u v => expansion_residual X W hMGU hAB δ hi u v

/-! ## The map on classes -/

section ClassProofs

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- A class's chosen representative (`SourceDiagram.rep`), presented on the values
(`DiagramOver.onRaw`). -/
noncomputable def classDiagram (κ : EnrichedClass ((X.hide hMGU A).union W) B) :
    PresentedDiagram ((X.hide hMGU A).union W).values B :=
  κ.val.val.rep.onRaw

/-- It presents the class (`DiagramOver.onRaw_class`, `SourceDiagram.rep_class`). -/
theorem classDiagram_class (κ : EnrichedClass ((X.hide hMGU A).union W) B) :
    sourceDiagramOf (presentedDiagramOver (classDiagram X W hMGU κ)) = κ.val.val :=
  (DiagramOver.onRaw_class _).trans (SourceDiagram.rep_class _)

/-- **The expansion of a class**: the class of the expansion of its chosen representative, a
ray-injective (`BlockExpansion.expanded_rayInjective`), saturated (`expansion_saturatedAt`) and
correct (`BlockExpansion.expanded_correct`) diagram over `X ⊎ W` for `B`. -/
noncomputable def expansionClass (κ : EnrichedClass ((X.hide hMGU A).union W) B) :
    EnrichedClass (X.union W) B :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (expansion X W hMGU hAB (classDiagram X W hMGU κ)
      (κ.rayInjective_of_class (classDiagram_class X W hMGU κ)))),
    BlockExpansion.expanded_rayInjective _ _ _⟩,
    expansion_saturatedAt X W hMGU hAB _ _ (κ.saturatedAt_of_class (classDiagram_class X W hMGU κ)),
    BlockExpansion.expanded_correct _ _ _ (κ.correct_of_class (classDiagram_class X W hMGU κ))⟩

/-- **Any diagram of the class expands into the expansion of the class**: an isomorphism of
diagrams over `Hide_A(X) ⊎ W` extends to their expansions (`BlockExpansion.expandedIsomorphism`),
as it keeps the indices of stars, hence the blocks. -/
theorem expansionClass_spec (κ : EnrichedClass ((X.hide hMGU A).union W) B)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = κ.val.val) :
    sourceDiagramOf (presentedDiagramOver (expansion X W hMGU hAB δ hi)) =
      (expansionClass X W hMGU hAB κ).val.val := by
  obtain ⟨iso⟩ := Quotient.exact (hδ.trans (classDiagram_class X W hMGU κ).symm)
  exact sourceDiagram_eq_of_iso (BlockExpansion.expandedIsomorphism (block X W hMGU hAB) iso hi _)

/-- **The expansion of a class has its entries and labelled entries**: a presentation of the
class and one of its expansion have isomorphic residuals (`expansion_residual`), and any one
presentation determines both (`EnrichedClass.hasEntry_iff`, `EnrichedClass.hasLabelledEntry_iff`). -/
theorem expansionClass_entries (κ : EnrichedClass ((X.hide hMGU A).union W) B) :
    (∀ s, (expansionClass X W hMGU hAB κ).HasEntry s ↔ κ.HasEntry s) ∧
      ∀ s, (expansionClass X W hMGU hAB κ).HasLabelledEntry s ↔ κ.HasLabelledEntry s := by
  have hclass := classDiagram_class X W hMGU κ
  have hi := κ.rayInjective_of_class hclass
  obtain ⟨u⟩ := (presentedDiagramOver (classDiagram X W hMGU κ)).principalProblemSolution_exists_of_singleMGU
    (κ.correct_of_class hclass) (hMGU _)
  obtain ⟨v⟩ := (presentedDiagramOver (expansion X W hMGU hAB (classDiagram X W hMGU κ)
    hi)).principalProblemSolution_exists_of_singleMGU
      (BlockExpansion.expanded_correct _ _ hi (κ.correct_of_class hclass)) (hMGU _)
  let P : κ.Presentation := ⟨presentedDiagramOver (classDiagram X W hMGU κ), hclass, u⟩
  let Q : (expansionClass X W hMGU hAB κ).Presentation :=
    ⟨presentedDiagramOver (expansion X W hMGU hAB (classDiagram X W hMGU κ) hi), rfl, v⟩
  obtain ⟨hiso, hval⟩ := expansion_residual X W hMGU hAB (classDiagram X W hMGU κ) hi u v
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [EnrichedClass.hasEntry_iff Q, EnrichedClass.hasEntry_iff P]
    exact Iff.of_eq (congrArg (· = s) hval)
  · rw [EnrichedClass.hasLabelledEntry_iff Q, EnrichedClass.hasLabelledEntry_iff P]
    exact ⟨fun h => hiso.symm.trans h, fun h => hiso.trans h⟩

end ClassProofs

theorem expansionClassMap : ExpansionClassMap (σ := σ) := fun hMGU X W _ _ hAB =>
  ⟨expansionClass X W hMGU hAB, fun κ δ hi hδ => expansionClass_spec X W hMGU hAB κ δ hi hδ,
    fun κ => (expansionClass_entries X W hMGU hAB κ).1,
    fun κ => (expansionClass_entries X W hMGU hAB κ).2⟩

/-! ## The `A`-components of the expansion -/

section ComponentProofs

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- **A link of the expansion is not dual for `A`**: its rays are those of the blocks' free ports,
which the edge of `δ′` instantiates (`BlockExpansion.endRay_value`, with no renaming by
`block_permutation`), and that edge, for `B`, is not dual for `A`
(`EnrichedObject.hideUnionEdgesNotDual`), so neither are they (`Dual.not_dual_of_subst`). -/
theorem link_not_dual (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (g : Fin δ.presentation.graph.edgeCount) :
    ¬ Dual A (BlockExpansion.link (block X W hMGU hAB) δ g).left.value
      (BlockExpansion.link (block X W hMGU hAB) δ g).right.value := by
  have key : ∀ b, ∃ μ : Nat → Term σ, (BlockExpansion.endRay δ g b).value =
      Term.subst μ (BlockExpansion.endSource (block X W hMGU hAB) δ g b).value := by
    intro b
    refine ⟨_, Eq.trans ?_ (BlockExpansion.endRay_value (block X W hMGU hAB) δ g b)⟩
    rw [block_permutation]
    exact (Term.rename_id _).symm
  obtain ⟨μ, hμ⟩ := key true
  obtain ⟨ν, hν⟩ := key false
  have hB : Dual B (BlockExpansion.endRay δ g true).value (BlockExpansion.endRay δ g false).value :=
    (δ.presentation.map.edge g).dual
  have hA : ¬ Dual A (BlockExpansion.endRay δ g true).value
      (BlockExpansion.endRay δ g false).value :=
    EnrichedObject.hideUnionEdgesNotDual hMGU X W A B (presentedDiagramOver δ) g hobj hwl hW
  rw [hμ, hν] at hB hA
  exact Dual.not_dual_of_subst hB hA

/-- **The edges of the blocks are `A`-edges of the expansion** (`block_edge_dual`). -/
theorem expansion_partEdge_embedEdge (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) (v : Fin δ.presentation.graph.vertexCount)
    (f : Fin ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).edgeCount v)) :
    (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PartEdge A
      ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).embedEdge v f) := by
  exact (congrArg (fun d : DependencyEdge (X.union W).values B => Dual A d.left.value d.right.value)
    ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).edge_embedEdge v f)).mpr
    (block_edge_dual X W hMGU hAB (BlockExpansion.occ δ v) f)

/-- **The links are not** (`link_not_dual`). -/
theorem expansion_not_partEdge_linkEdge (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (j : Fin δ.presentation.graph.edgeCount) :
    ¬ (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PartEdge A
      ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).linkEdge j) := by
  exact fun hd => link_not_dual X W hMGU hAB δ hobj hwl hW j
    ((congrArg (fun d : DependencyEdge (X.union W).values B => Dual A d.left.value d.right.value)
      ((BlockExpansion.gluing (block X W hMGU hAB) δ hi).edge_linkEdge j)).mp hd)

end ComponentProofs

theorem expansionAEdges : ExpansionAEdges (σ := σ) := by
  intro hMGU X W A B hAB δ hi hobj hwl hW e
  constructor
  · intro he
    rcases (BlockExpansion.gluing (block X W hMGU hAB) δ hi).edge_cases e with h | ⟨j, rfl⟩
    · exact h
    · exact absurd he (expansion_not_partEdge_linkEdge X W hMGU hAB δ hi hobj hwl hW j)
  · rintro ⟨v, f, rfl⟩
    exact expansion_partEdge_embedEdge X W hMGU hAB δ hi v f

theorem expansionAComponents : ExpansionAComponents (σ := σ) :=
  fun hMGU X W _ _ hAB δ hi hobj hwl hW u w =>
    Gluing.component_eq_iff_vertexPart
      (P := (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PartEdge _)
      (expansion_not_partEdge_linkEdge X W hMGU hAB δ hi hobj hwl hW)
      (expansion_partEdge_embedEdge X W hMGU hAB δ hi) u w

end HidingExpansion

end TranscendentalSyntax.SourceStellar
