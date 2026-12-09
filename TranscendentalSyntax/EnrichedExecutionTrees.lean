import TranscendentalSyntax.DiagramAutomorphisms
import TranscendentalSyntax.EnrichedExecutionExpansion

/-!
# Enriched execution: trees and finitely many classes (draft)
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
