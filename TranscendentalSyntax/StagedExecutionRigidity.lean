import TranscendentalSyntax.CycleEmbeddings
import TranscendentalSyntax.DiagramAutomorphisms -- import-check: keep
import TranscendentalSyntax.StagedExecutionCounts

/-!
# Staged execution: rigidity for trees and in the finite cases

`StagedExecutionClasses` and `StagedExecutionCounts` prove that the expansion on classes is
injective under (L1), (L2) and (Rig), and, with objectivity and (Sep) as well, a bijection
`S_e → U_e` for every entry `e`. This module proves (Rig) where the paper's Section 4 (T1) finds
it, for trees and in the finite cases, and so the bijection per entry in the finite case. Each
target is stated in advance, as a proposition, and proved below.
- **(Rig) for trees** (`StagedRigidOfTrees`, `stagedRigidOfTrees`). When no edge of a class's
  aligned diagram lies on a cycle, its only automorphism is the identity
  (`DiagramOverIsomorphism.eq_refl_of_not_onCycle`, `DiagramAutomorphisms`), which fixes every free
  port. It is enough to ask this of the classes that (Rig) quantifies over, those whose star labels
  a vertex of some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)` (`RawConstellation.rigid_of_trees`).
- **(Rig) when `Ex(Ψ)` is finite** (`StagedRigidOfFinite`, `stagedRigidOfFinite`). A class whose
  aligned diagram has an edge on a cycle gives `Ψ` infinitely many classes
  (`RawConstellation.not_finiteClasses_of_onCycle`, `CyclicCovers`), so with finitely many every
  class is a tree.
- **(Rig) when `Ex(Ψ′ ⊎ Ψ)` is finite** (`StagedRigidOfUnionFinite`, `stagedRigidOfUnionFinite`),
  under (L1) and (L2). Let `κ` be a class of `Ψ` whose star labels a vertex `v` of a presentation
  `δ`, on the raw `Ψ′ ⊎ Ex(Ψ)`, of a correct saturated class. The block of the staged expansion of
  `δ` at `v` is `κ`'s aligned diagram, moved into the union on the same graph, so an edge on a
  cycle of that diagram gives one of the expansion (`stagedExpansion_onCycle_of_aligned`, by
  `GluingData.onCycle_embedEdge`, `CycleEmbeddings`). The expansion is ray-injective, correct, and
  saturated under (L1) and (L2), so `Ψ′ ⊎ Ψ` would have infinitely many classes. So the classes
  that (Rig) quantifies over are trees.
- **The finite case** (`StagedExpansionBijectiveOfFinite`, `stagedExpansionBijectiveOfFinite`).
  With `Ψ` and `Ψ′` objective, (Sep), (L1) and (L2), when `Ψ` or `Ψ′ ⊎ Ψ` has finitely many
  classes, (Rig) holds, so the expansion restricts to a bijection `S_e → U_e` for every entry `e`
  (`stagedExpansionBijectivePerEntry_holds`, `StagedExecutionCounts`).

**Source contract.** The paper's Section 4. Its hand proofs are checked in #58 record
7523996610, and that case 2 of Proposition `prop:rig-finite` needs only (L1) and (L2) rests on
record 7525354140.
- (Rig), Definition `def:conditions`: "For every `κ ∈ Cl(Ψ)` whose star `x_κ` labels a vertex of
  some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)`, every automorphism of `δ_κ` fixes each free
  port of `δ_κ`", as `RawConstellation.Rigid` reads it.
- Lemma `lem:rigidity`: "A ray-injective diagram over an objective constellation whose multigraph
  is a finite tree has no automorphism other than the identity", proved in `DiagramAutomorphisms`
  for every ray-injective diagram with no edge on a cycle, objective or not
  (`DiagramOverIsomorphism.eq_refl_of_not_onCycle`). `RawConstellation.rigid_of_trees` and
  `stagedRigidOfTrees` are the step "and Lemma `lem:rigidity` applies" that ends both cases of the
  proof of Proposition `prop:rig-finite`.
- Proposition `prop:rig-finite`: "(Rig) holds in each of the following cases: 1. `Ex(Ψ)` is
  finite; 2. `Ex(Ψ′ ⊎ Ψ)` is finite, and (L1) and (L2) hold", finite meaning finitely many classes
  (Remark `rem:finite`). `stagedRigidOfFinite` is case 1, by its proof: "By Fact `fact:F3`, every
  class of `Ψ` is a tree, and Lemma `lem:rigidity` applies". `stagedRigidOfUnionFinite` is case 2,
  by its proof: "If `x_κ` labels a vertex of a correct saturated `ε`, then `exp(ε)` is a union class
  by Lemma `lem:expansion`, hence a tree by Fact `fact:F3`; the copy of `δ_κ` in it is a connected
  subgraph of a tree, hence a tree, and Lemma `lem:rigidity` applies". There `exp(ε)` is the staged
  expansion (`stagedExpansion`), and `stagedExpansion_onCycle_of_aligned` is "the copy of `δ_κ` in
  it is a connected subgraph of a tree, hence a tree", read contrapositively.
- Corollary `cor:finite`: "Assume (Sep), (L1) and (L2). If `Ex(Ψ)` or `Ex(Ψ′ ⊎ Ψ)` has finitely
  many classes, then" `U` and `S` have as many classes with each entry (`U ≃_# S`, the source's
  `\eqN`), read, as `StagedExecutionCounts` reads the counts of Corollary `cor:surjection`(3), as
  a bijection `S_e → U_e` for every entry `e`: `stagedExpansionBijectiveOfFinite`.

**Hypotheses used.** Each lemma takes only the hypotheses it uses.
- `RawConstellation.rigid_of_trees` uses that the classes (Rig) quantifies over are trees, and
  `stagedRigidOfTrees` that every class is; neither uses a condition on the bracketing.
- `stagedRigidOfFinite` uses `Ψ.FiniteClasses S` alone.
- `stagedExpansion_onCycle_of_aligned` uses the ray-injectivity of the diagram, for its expansion
  to be defined, and no condition. `stagedRigidOfUnionFinite` uses (L1) and (L2), for the
  expansion to be saturated, and `(Ψ′ ⊎ Ψ).FiniteClasses S`; not (Sep) or objectivity.
- `stagedExpansionBijectiveOfFinite` uses objectivity of `Ψ` and `Ψ′`, (Sep), (L1) and (L2), as
  `stagedExpansionBijectivePerEntry_holds` takes them, and the finiteness for (Rig). Corollary
  `cor:finite` does not name objectivity because the paper's Section 4 assumes it throughout:
  "Throughout this section, `Ψ` and `Ψ′` are constellations in the objective fragment". It is
  used for the contraction on classes, the section of the surjection.
- None takes `OpClosed S`, and none uses objectivity for rigidity: Lemma `lem:rigidity`'s objective
  constellation is not needed, as `DiagramOverIsomorphism.eq_refl_of_not_onCycle` does not take it.

**Not claimed.**
- The exact fibres of Proposition `prop:split`(2): the fibre of the expansion over the class of
  `exp(ε)` as the classes of the reattachments of `ε`, its finiteness, and injectivity at `ε`
  exactly under (Rig′) at `ε`.
- The counts of row 7, "(Rig), counts", of the paper's Table `tab:irredundance`.
- The finite case without objectivity of `Ψ` and `Ψ′`, where `StagedExpansionBijectiveOfFinite`
  takes it: the surjection per entry uses it. Without objectivity or (Sep), the injection
  `S_e → U_e` in the finite cases follows from `stagedExpansionInjectivePerEntry_holds` and the
  rigidity results here; it is not stated here.
- Inequalities of cardinals: the counts are bijections between the classes with one entry.
- Converses: that (Rig) fails when some class has an edge on a cycle, or needs finitely many
  classes. Anything about the finiteness of the staged side `Ex(Ψ′ ⊎ Ex(Ψ))`.
- Fact `fact:F3`'s "Hence, when `Ex(Φ)` is finite, every class of `Φ` is a tree" as a lemma of its
  own: `stagedRigidOfFinite` and `stagedRigidOfUnionFinite` apply
  `RawConstellation.not_finiteClasses_of_onCycle` directly.

**Choices.**
- A class is a tree when no edge of its aligned diagram lies on a cycle (`FiniteMultigraph.OnCycle`,
  `DiagramAutomorphisms`' reading of "finite tree"): the aligned diagram is the `δ_κ` of
  `RawConstellation.Rigid`. `StagedRigidOfTrees` asks this of every class of `Ψ`;
  `RawConstellation.rigid_of_trees`, only of the classes (Rig) quantifies over, which is what case 2
  of `prop:rig-finite` gives.
- In case 2 the cycle is carried to the staged expansion of the presentation `δ` that has a vertex
  at `κ`'s star, not to the class's expansion on classes (`stagedExpansionClass`), whose
  presentation is chosen (`onRaw`): `RawConstellation.not_finiteClasses_of_onCycle` takes any
  ray-injective, correct, saturated diagram, so no isomorphism of presentations is needed.
- The generic step, that an edge on a cycle of a part lies on a cycle of a gluing, is in
  `CycleEmbeddings`, not here.
- The import of `DiagramAutomorphisms` is marked `import-check: keep`, as in
  `EnrichedExecutionTrees`: `CheckImports` counts a use of a declaration whose last component
  starts with `eq_` as a use of its namespace's declaration, taking it for an equation lemma, so it
  counts the use of `DiagramOverIsomorphism.eq_refl_of_not_onCycle` for `DiagramQuotient`.

**`Classical.choice`.** Every declaration depends on it, through the library's notions it
mentions: the classes and their aligned presentations
(`RayInjectiveCorrectSaturatedDiagram.aligned`, from `chosenPresentation`), the execution `Ex(Ψ)`
and its occurrences (`rayInjectiveExecutionRaw`), (Rig), the staged blocks and expansion, and the
expansion on classes. The module makes no choice of its own; the lemmas it uses from
`CycleEmbeddings` do not depend on it.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd ones, and
finitely many classes is `RawConstellation.FiniteClasses`, the correct saturated classes lying in
one list. The results are original, not a source's claim: the paper's Section 4, Lemma
`lem:rigidity`, Proposition `prop:rig-finite` and Corollary `cor:finite` (T1's tree and finite
cases), #58 records 7523996610 and 7525354140.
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
