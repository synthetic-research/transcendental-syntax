import TranscendentalSyntax.CycleEmbeddings
import TranscendentalSyntax.DiagramAutomorphisms -- import-check: keep
import TranscendentalSyntax.StagedExecutionCounts

/-!
# Staged execution: rigidity in the tree case and the finite cases

The paper's Section 4 (T1) asks for (Rig) to make the expansion on classes injective
(`StagedExecutionClasses`), and gives cases where it holds: trees (Lemma `lem:rigidity`), and
finitely many classes of `Ψ`, or of `Ψ′ ⊎ Ψ` under (L1) and (L2) (Proposition `prop:rig-finite`),
which give the counts per entry (Corollary `cor:finite`). This module states these as targets,
in advance, as propositions: `StagedRigidOfTrees`, `StagedRigidOfFinite`,
`StagedRigidOfUnionFinite` and `StagedExpansionBijectiveOfFinite`. All four are proved
(`stagedRigidOfTrees`, by `RawConstellation.rigid_of_trees`, `stagedRigidOfFinite`,
`stagedRigidOfUnionFinite`, by `stagedExpansion_onCycle_of_aligned` and `CycleEmbeddings`, and
`stagedExpansionBijectiveOfFinite`).

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The results are original, not a source's
claim (#58 records 7523996610 and 7525354140).
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## The targets -/

/-- **(Rig) for trees** (target, T1F-1: Lemma `lem:rigidity` applied to (Rig)): when no edge of
the aligned diagram of any class of `Ψ` lies on a cycle, (Rig) holds, for any `Ψ′`. -/
def StagedRigidOfTrees : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    (∀ κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S,
      ∀ e, ¬ (κ.aligned hMGU).diagram.graph.OnCycle e) →
    Ψ.Rigid hMGU Ψ' S

/-- **(Rig) when `Ex(Ψ)` is finite** (target, T1F-2: Proposition `prop:rig-finite`(1)): when `Ψ`
has finitely many correct saturated classes, (Rig) holds, for any `Ψ′`. -/
def StagedRigidOfFinite : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.FiniteClasses S → Ψ.Rigid hMGU Ψ' S

/-- **(Rig) when `Ex(Ψ′ ⊎ Ψ)` is finite** (target, T1F-3: Proposition `prop:rig-finite`(2)): with
(L1) and (L2), when `Ψ′ ⊎ Ψ` has finitely many correct saturated classes, (Rig) holds. -/
def StagedRigidOfUnionFinite : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.ExposedLinkable Ψ' S → Ψ.PartnersSurvive hMGU Ψ' S →
    (Ψ'.disjointUnion Ψ).FiniteClasses S → Ψ.Rigid hMGU Ψ' S

/-- **The finite case** (target, T1F-4: Corollary `cor:finite`, as the bijection per entry): with
`Ψ` and `Ψ′` objective, (Sep), (L1) and (L2), when `Ψ` or `Ψ′ ⊎ Ψ` has finitely many correct
saturated classes, the expansion restricts to a bijection `S_e → U_e` for every entry `e`. -/
def StagedExpansionBijectiveOfFinite : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    (Ψ.FiniteClasses S ∨ (Ψ'.disjointUnion Ψ).FiniteClasses S) →
    ∀ e : UnorderedAlphaStar σ,
      Function.Injective (stagedExpansionWithEntry hMGU hL1 hL2 e) ∧
        Function.Surjective (stagedExpansionWithEntry hMGU hL1 hL2 e)

/-! ## (Rig) for trees -/

section Trees

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **(Rig) from trees at the classes it quantifies over**: if no edge of the aligned diagram of a
class of `Ψ` whose star labels a vertex of some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)` lies
on a cycle, (Rig) holds. Such a diagram is ray-injective, as its class is
(`RayInjectiveCorrectSaturatedDiagram.aligned_rayInjective`), so its only automorphism is the
identity (Lemma `lem:rigidity`, `DiagramOverIsomorphism.eq_refl_of_not_onCycle`), which fixes
every free port (`mapRayPort_identity`). -/
theorem RawConstellation.rigid_of_trees
    (h : ∀ κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S,
      (∃ (e : RayInjectiveCorrectSaturatedDiagram
            (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
          (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S),
          sourceDiagramOf (presentedDiagramOver δ) = e.val.val ∧
            ∃ v, δ.presentation.map.vertex v =
              2 * ((rayInjectiveExecutionRaw_occurrences hMGU).backward κ).val + 1) →
        ∀ e, ¬ (κ.aligned hMGU).diagram.graph.OnCycle e) :
    Ψ.Rigid hMGU Ψ' S := by
  intro κ hκ α p _
  rw [α.eq_refl_of_not_onCycle (κ.aligned_rayInjective hMGU) (h κ hκ)]
  exact mapRayPort_identity p

end Trees

/-- **(Rig) for trees** (`StagedRigidOfTrees`): `RawConstellation.rigid_of_trees`, with no edge on
a cycle at every class of `Ψ`. -/
theorem stagedRigidOfTrees : StagedRigidOfTrees := by
  intro _ hMGU _ _ _ h
  exact RawConstellation.rigid_of_trees hMGU fun κ _ => h κ

/-! ## (Rig) when `Ex(Ψ)` is finite -/

/-- **(Rig) when `Ex(Ψ)` is finite** (`StagedRigidOfFinite`), the paper's proof of
`prop:rig-finite`(1): an edge on a cycle of the aligned diagram of a class would give `Ψ`
infinitely many classes (Fact `fact:F3`, `RawConstellation.not_finiteClasses_of_onCycle`), as that
diagram is ray-injective, saturated and correct, as its class is. So every class is a tree, and
`stagedRigidOfTrees` applies. -/
theorem stagedRigidOfFinite : StagedRigidOfFinite := by
  intro _ hMGU _ _ _ hfin
  exact stagedRigidOfTrees hMGU fun κ e hcyc =>
    RawConstellation.not_finiteClasses_of_onCycle (κ.aligned hMGU).diagram
      (κ.aligned_rayInjective hMGU) (κ.aligned_saturated hMGU)
      (κ.correct_of_class (κ.aligned hMGU).represents) e hcyc hfin

/-! ## (Rig) when `Ex(Ψ′ ⊎ Ψ)` is finite -/

section UnionFinite

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The staged expansion keeps the cycles of the classes at its vertices**: if a vertex `v` of a
ray-injective diagram over `Ψ′ ⊎ Ex(Ψ)` is at the star of a class `κ` of `Ψ`, the index
`2o + 1` of `κ`'s occurrence `o`, and an edge of `κ`'s aligned diagram lies on a cycle, then an
edge of the staged expansion lies on a cycle. The block at `v` is `κ`'s aligned diagram, moved
into the union (`stagedBlock_odd`, `StagedExpansion.oddBlock`), on the same graph, as the class
at the occurrence `o` is `κ` (`execClass`); it is a part of the expansion
(`BlockExpansion.gluing_part`), whose edges on a cycle stay on a cycle
(`GluingData.onCycle_embedEdge`). -/
theorem stagedExpansion_onCycle_of_aligned
    {δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S}
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    {κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S}
    {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v =
      2 * ((rayInjectiveExecutionRaw_occurrences hMGU).backward κ).val + 1)
    {e₀ : Fin (κ.aligned hMGU).diagram.graph.edgeCount}
    (hcyc : (κ.aligned hMGU).diagram.graph.OnCycle e₀) :
    ∃ e, (presentedDiagramOver (stagedExpansion hMGU δ hi)).graph.OnCycle e := by
  have hodd : (BlockExpansion.occ δ v).val % 2 = 1 := by
    show δ.presentation.map.vertex v % 2 = 1
    omega
  have hocc : StagedExpansion.execOcc hMGU (BlockExpansion.occ δ v) hodd =
      (rayInjectiveExecutionRaw_occurrences hMGU).backward κ :=
    Subtype.ext (show δ.presentation.map.vertex v / 2 = _ by omega)
  have hclass : execClass hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).backward κ) = κ :=
    (rayInjectiveExecutionRaw_occurrences hMGU).rightInv κ
  have hblock : ∃ f,
      (stagedBlock hMGU (BlockExpansion.occ δ v)).diagram.presentation.graph.OnCycle f := by
    rw [stagedBlock_odd hMGU _ hodd]
    show ∃ f, ((execClass hMGU (StagedExpansion.execOcc hMGU (BlockExpansion.occ δ v) hodd)).aligned
      hMGU).diagram.graph.OnCycle f
    rw [hocc, hclass]
    exact ⟨e₀, hcyc⟩
  obtain ⟨f, hf⟩ := hblock
  exact ⟨_, (BlockExpansion.gluing (stagedBlock hMGU) δ hi).onCycle_embedEdge v hf⟩

end UnionFinite

/-- **(Rig) when `Ex(Ψ′ ⊎ Ψ)` is finite** (`StagedRigidOfUnionFinite`), the paper's proof of
`prop:rig-finite`(2), with (L1) and (L2). Let `κ` be a class of `Ψ` whose star labels a vertex of
a presentation `δ`, on the raw `Ψ′ ⊎ Ex(Ψ)`, of a correct saturated class. If an edge of `κ`'s
aligned diagram lay on a cycle, so would an edge of the staged expansion of `δ`
(`stagedExpansion_onCycle_of_aligned`), which is ray-injective, correct, and saturated under (L1)
and (L2) (`stagedExpansion_rayInjective`, `stagedExpansion_correct`, `stagedExpansion_saturated`),
so `Ψ′ ⊎ Ψ` would have infinitely many classes (`RawConstellation.not_finiteClasses_of_onCycle`).
So `RawConstellation.rigid_of_trees` applies. -/
theorem stagedRigidOfUnionFinite : StagedRigidOfUnionFinite := by
  intro _ hMGU _ _ _ hL1 hL2 hfin
  refine RawConstellation.rigid_of_trees hMGU ?_
  rintro κ ⟨c, δ, hδ, v, hv⟩ e₀ hcyc
  have hi := c.rayInjective_of_class hδ
  obtain ⟨e, he⟩ := stagedExpansion_onCycle_of_aligned hMGU hi hv hcyc
  exact RawConstellation.not_finiteClasses_of_onCycle _ (stagedExpansion_rayInjective hMGU δ hi)
    (stagedExpansion_saturated hMGU δ hi hL1 hL2 (c.saturated_of_class hδ))
    (stagedExpansion_correct hMGU δ hi (c.correct_of_class hδ)) e he hfin

/-! ## The finite case -/

/-- **The finite case** (`StagedExpansionBijectiveOfFinite`), the paper's Corollary `cor:finite` as
the bijection per entry: (Rig) holds when `Ψ` has finitely many classes (`stagedRigidOfFinite`),
or when `Ψ′ ⊎ Ψ` has, under (L1) and (L2) (`stagedRigidOfUnionFinite`), and with objectivity,
(Sep), (L1) and (L2) it gives the bijection `S_e → U_e` for every entry `e`
(`stagedExpansionBijectivePerEntry_holds`). -/
theorem stagedExpansionBijectiveOfFinite : StagedExpansionBijectiveOfFinite := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 hfin e
  exact stagedExpansionBijectivePerEntry_holds hMGU hΨ hΨ' hsep hL1 hL2
    (hfin.elim (stagedRigidOfFinite hMGU) (stagedRigidOfUnionFinite hMGU hL1 hL2)) e

end TranscendentalSyntax.SourceStellar
