import TranscendentalSyntax.DiagramAutomorphisms -- import-check: keep
import TranscendentalSyntax.EnrichedExecution

/-!
# Enriched execution: trees and finitely many classes (M6 of hiding adequacy, in part)

The last sentence of HA(3) in the paper's Theorem `thm:HA`, "This is the case when every class in
`Cl_A(X)` is a tree, in particular when `Cl_A(X)` is finite", on HAP's representation R2 of
`EnrichedExecution`: trees give `Rig_pub(A, B)`, and finitely many classes are trees.

- **Trees are rigid.** Every automorphism of a presentation of a tree class is the identity
  (`EnrichedClass.eq_refl_of_tree`): the presentation is ray-injective, as the class is
  (`EnrichedClass.rayInjective_of_class`), and has no edge on a cycle, so
  `DiagramOverIsomorphism.eq_refl_of_not_onCycle` (`DiagramAutomorphisms`) applies. So when every
  class in `Cl_A(X)` is a tree, `Rig_pub(A, B)` holds for every `B`
  (`EnrichedObject.rigPub_of_trees`): the identity fixes every free port, whatever its label.
- **Covers.** The cover with `k + 1` levels of a presentation of a class along an edge on a cycle
  (`DiagramOver.cyclicCover`) is again a class (`EnrichedClass.cyclicCover`). It is ray-injective
  and correct (`DiagramOver.cyclicCover_rayInjective`, `DiagramOver.cyclicCover_correct`), and
  saturated, labels against obligations (`EnrichedObject.saturatedAt_cyclicCover`): a free port of
  the cover copies a free port of the presentation (`DiagramOver.cyclicCover_freePort_iff`), at
  the same star and position, so with the same label (`EnrichedObject.portLabel_cyclicCover`).
  Covers with different numbers of levels have different numbers of vertices, so they are
  different diagrams up to isomorphism (`DiagramOver.sourceDiagramOf_cyclicCover_injective`) and
  different classes (`EnrichedClass.cyclicCover_injective`).
- **Finitely many classes.** A class with an edge on a cycle gives infinitely many classes, which
  lie in no list (`EnrichedObject.not_finiteClasses_of_onCycle`, by
  `List.not_forall_mem_of_injective`). So when `Cl_A(X)` is finite every class in it is a tree
  (`EnrichedObject.tree_of_finiteClasses`), and `Rig_pub(A, B)` holds for every `B`
  (`EnrichedObject.rigPub_of_finiteClasses`).
- **The targets** `HidingRigidOfTrees` and `HidingTreesOfFinite`, proved by `hidingRigidOfTrees`
  and `hidingTreesOfFinite`.
- **Lemmas about the library's notions**, for their owners: the injectivity of covers on diagrams
  up to isomorphism (`DiagramOver.sourceDiagramOf_cyclicCover_injective`, the step of
  `RayInjectiveCorrectSaturatedDiagram.cyclicCover_injective` that needs no saturation, for
  `CyclicCovers`) and the labels of a cover (`EnrichedObject.portLabel_cyclicCover`).

**Source contract.** The end of the proof of Theorem `thm:HA`. "Finally, a tree has only the
identity automorphism, by the proof of Lemma `lem:rigidity` read on labels" is
`EnrichedClass.eq_refl_of_tree`, with `EnrichedObject.rigPub_of_trees` and `hidingRigidOfTrees`
the first half of the sentence of HA(3). "And finitely many classes are trees, by the covering
argument of Fact `fact:F3` read on labelled diagrams: a cover is solved by copying the principal
solution to each sheet" is `EnrichedObject.tree_of_finiteClasses` and `hidingTreesOfFinite`, with
`EnrichedClass.cyclicCover` the labelled cover; `DiagramOver.cyclicCover_correct` copies a solution
to each level. `EnrichedObject.rigPub_of_finiteClasses` is "in particular when `Cl_A(X)` is
finite". On R2 no reading on labels is needed for rigidity: the automorphisms in `Rig_pub` are
isomorphisms of diagrams over the values, which keep stars and positions, and so labels.

**Hypotheses.** None of HA's hypotheses (`HidingHypotheses`): not `A ⊆ B`, objectivity, (W1),
`OpClosed` or any condition on contexts. The rigidity results use that the classes are
ray-injective and, as hypotheses, that they are trees. The covers use that the class is
ray-injective, correct and saturated against the obligations, and an edge on a cycle. The
finiteness results use `X.FiniteClasses A` alone.

**Not claimed.** The rest of M6: injectivity under `Rig_pub` and the sufficiency of HA(3)
(`HidingCountsOfRigid`), which need M5. That `Rig_pub` needs trees, or fails across a cycle. The
converse of the finiteness clause, that trees are finitely many.

**Choices.** As for `HidingRigidOfTrees`, the trees clause takes every class of `Cl_A(X)` to be a
tree and gives `Rig_pub(A, B)` for every `B`. A class is a tree on every presentation
(`EnrichedClass.Tree`), and its covers are taken of a presentation, as in `CyclicCovers`, with the
class's properties read off the presentation by `EnrichedClass.rayInjective_of_class`,
`EnrichedClass.saturatedAt_of_class` and `EnrichedClass.correct_of_class` (in `EnrichedExecution`,
moved there from M4's `EnrichedExecutionExpansion` by #58 record 7552934197). The cover's class is
built from the cover itself, so no representative is chosen. The import of `DiagramAutomorphisms`
is marked `import-check: keep`: `CheckImports` counts a use of a declaration whose last component
starts with `eq_` as a use of its namespace's declaration, taking it for an equation lemma, so it
counts the use of `DiagramOverIsomorphism.eq_refl_of_not_onCycle` for `DiagramQuotient`.

**`Classical.choice`.** Every declaration that mentions a class depends on it, since classes read
`SourceDiagram.correct2022`: `EnrichedClass.eq_refl_of_tree`, `EnrichedObject.rigPub_of_trees`,
`hidingRigidOfTrees`, `EnrichedClass.cyclicCover`, `EnrichedClass.cyclicCover_injective`,
`EnrichedObject.not_finiteClasses_of_onCycle`, `EnrichedObject.tree_of_finiteClasses`,
`EnrichedObject.rigPub_of_finiteClasses` and `hidingTreesOfFinite`. The others do not:
`DiagramOver.sourceDiagramOf_cyclicCover_injective`, `EnrichedObject.portLabel_cyclicCover` and
`EnrichedObject.saturatedAt_cyclicCover`.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M6 of hiding
adequacy, #58 records 7540076431 and 7545856257).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Trees are rigid -/

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **Every automorphism of a presentation of a tree is the identity**: the presentation is
ray-injective, as the class is, and has no edge on a cycle. -/
theorem eq_refl_of_tree {κ : EnrichedClass X B} (hκ : κ.Tree)
    {δ : DiagramOver (quotientOfRaw X.values) B} (hδ : sourceDiagramOf δ = κ.val.val)
    (α : DiagramOverIsomorphism δ δ) : α = DiagramOverIsomorphism.refl δ :=
  α.eq_refl_of_not_onCycle (κ.rayInjective_of_class hδ) (hκ δ hδ)

end EnrichedClass

namespace EnrichedObject

/-- **Trees give `Rig_pub(A, B)`**: when every class in `Cl_A(X)` is a tree, every
automorphism of every presentation of every class is the identity, so it fixes every free
port, whatever its label. -/
theorem rigPub_of_trees {X : EnrichedObject σ} {A : Bool → Nat → Prop}
    (h : ∀ κ : EnrichedClass X A, κ.Tree) (B : Bool → Nat → Prop) : X.RigPub A B := by
  intro κ δ hδ α p _ _ _
  rw [EnrichedClass.eq_refl_of_tree (h κ) hδ α]
  exact mapRayPort_identity p

end EnrichedObject

/-- **HA(3), trees** (`HidingRigidOfTrees`). -/
theorem hidingRigidOfTrees : HidingRigidOfTrees :=
  fun h => EnrichedObject.rigPub_of_trees h _

/-! ## Covers -/

/-- **Covers with different numbers of levels are different diagrams**: an isomorphism keeps
the number of vertices, `k + 1` times `δ`'s. -/
theorem DiagramOver.sourceDiagramOf_cyclicCover_injective {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) :
    Function.Injective fun k => sourceDiagramOf (δ.cyclicCover e₀ hcyc k) := by
  intro k k' h
  obtain ⟨iso⟩ := Quotient.exact h
  have hV : (k + 1) * δ.graph.vertexCount = (k' + 1) * δ.graph.vertexCount :=
    iso.vertex.eq_of_fin
  have := Nat.eq_of_mul_eq_mul_right δ.diagram.connected.1 hV
  omega

namespace EnrichedObject

variable (X : EnrichedObject σ) {B : Bool → Nat → Prop}

/-- **A port of a cover has the label of the port it copies**: the same star index and
position. -/
theorem portLabel_cyclicCover (δ : DiagramOver (quotientOfRaw X.values) B)
    (e₀ : Fin δ.graph.edgeCount) (hcyc : δ.graph.OnCycle e₀) (k : Nat)
    (p : RayPort (δ.cyclicCover e₀ hcyc k).graph) :
    X.portLabel (δ.cyclicCover e₀ hcyc k) p =
      X.portLabel δ (δ.diagram.presentation.coverBase e₀ (k + 1) p) :=
  rfl

/-- **The cover of a saturated diagram is saturated, labels against obligations**: a free port
of the cover copies a free port of `δ` (`DiagramOver.cyclicCover_freePort_iff`), with the same
label (`EnrichedObject.portLabel_cyclicCover`), and the obligations are the same. -/
theorem saturatedAt_cyclicCover (δ : DiagramOver (quotientOfRaw X.values) B)
    (e₀ : Fin δ.graph.edgeCount) (hcyc : δ.graph.OnCycle e₀) (k : Nat)
    (h : X.SaturatedAt B δ) : X.SaturatedAt B (δ.cyclicCover e₀ hcyc k) := fun p hp t ht => by
  rw [X.portLabel_cyclicCover δ e₀ hcyc k p]
  exact h _ ((δ.cyclicCover_freePort_iff e₀ hcyc k p).mp hp) t ht

end EnrichedObject

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **The class of the cover with `k + 1` levels** of a presentation of a class along an edge
on a cycle: the cover is ray-injective (`DiagramOver.cyclicCover_rayInjective`), correct
(`DiagramOver.cyclicCover_correct`) and saturated relative to the obligations
(`EnrichedObject.saturatedAt_cyclicCover`). -/
def cyclicCover (κ : EnrichedClass X B) {δ : DiagramOver (quotientOfRaw X.values) B}
    (hδ : sourceDiagramOf δ = κ.val.val) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) : EnrichedClass X B :=
  ⟨⟨sourceDiagramOf (δ.cyclicCover e₀ hcyc k),
      δ.cyclicCover_rayInjective e₀ hcyc k (κ.rayInjective_of_class hδ)⟩,
    X.saturatedAt_cyclicCover δ e₀ hcyc k (κ.saturatedAt_of_class hδ),
    δ.cyclicCover_correct e₀ hcyc k (κ.correct_of_class hδ)⟩

/-- **Covers with different numbers of levels are different classes.** -/
theorem cyclicCover_injective (κ : EnrichedClass X B) {δ : DiagramOver (quotientOfRaw X.values) B}
    (hδ : sourceDiagramOf δ = κ.val.val) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) : Function.Injective (κ.cyclicCover hδ e₀ hcyc) :=
  fun _ _ h => δ.sourceDiagramOf_cyclicCover_injective e₀ hcyc
    (congrArg (fun κ' : EnrichedClass X B => κ'.val.val) h)

end EnrichedClass

namespace EnrichedObject

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **A class with an edge on a cycle gives infinitely many classes** (Fact `fact:F3`, read on
labelled diagrams): the covers of a presentation along the edge are classes, pairwise
different, so they lie in no list. -/
theorem not_finiteClasses_of_onCycle (κ : EnrichedClass X B)
    {δ : DiagramOver (quotientOfRaw X.values) B} (hδ : sourceDiagramOf δ = κ.val.val)
    {e₀ : Fin δ.graph.edgeCount} (hcyc : δ.graph.OnCycle e₀) : ¬ X.FiniteClasses B :=
  fun ⟨L, hL⟩ => List.not_forall_mem_of_injective (κ.cyclicCover_injective hδ e₀ hcyc) L
    fun _ => hL _

/-- **Finitely many classes give trees.** -/
theorem tree_of_finiteClasses (hfin : X.FiniteClasses B) (κ : EnrichedClass X B) : κ.Tree :=
  fun _ hδ _ hcyc => not_finiteClasses_of_onCycle κ hδ hcyc hfin

/-- **Finitely many classes give `Rig_pub(A, B)`.** -/
theorem rigPub_of_finiteClasses {A : Bool → Nat → Prop} (hfin : X.FiniteClasses A)
    (B : Bool → Nat → Prop) : X.RigPub A B :=
  rigPub_of_trees (tree_of_finiteClasses hfin) B

end EnrichedObject

/-- **HA(3), finitely many classes** (`HidingTreesOfFinite`). -/
theorem hidingTreesOfFinite : HidingTreesOfFinite :=
  fun hfin => EnrichedObject.tree_of_finiteClasses hfin

end TranscendentalSyntax.SourceStellar
