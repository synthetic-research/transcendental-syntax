import Probe.BlockTrees
import Probe.ConnectivityLift

/-!
# Probe (research only, #58 C3): the block decomposition of a placement

Stage A3 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`). For
nonempty placements `Θ₁`, `Θ₂` with `Θ₁ ++ Θ₂` apart, under `hMGU` and the block facts of `Θ₁` and
of `Θ₂` (`BlockFacts`, hypotheses here):

`placed (Θ₁ ++ Θ₂) = par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂)`
(`block_decomposition`), an equality of pre-behaviours.

**The block facts** of a block `Θ` (`BlockFacts`):
- (i) `tree` (`BlockTree`): for every `Ψ` of `placed Θ` and every `u` of the closure
  `neg (placedSites Θ) (placed Θ)`, the union `Ψ ⊎ u` is acyclic and every star reaches every star;
- (ii) `tests` (`BlockTests`): every such `u` has the test facts of the block (`BlockTestFacts`,
  stage A1: a test side for the block's test signs, no negative ray where the member sign is `−`,
  and a star partition that is a test partition of the block).

For one formula they are #379's results (`Probe.BlockFactsSingle`); for larger blocks they are
hypotheses here (track B's task, by relocation, given the block decomposition of smaller blocks).
`TestFamily` in (ii) is the bracketing-independent form of "orthogonal to the block's witness
family": it implies the orthogonality to the fusions of every bracketing (track B's
`union_orth_fuseFamily`). The converse, from a bracketing's fusions, is lemma 2 (`par_orth_split`)
along that bracketing, by hand; it is not used here.

**The inclusions.**
- `⊇` (`par_subset_placed_append`), with no block facts and no `hMGU`: a test of `Θ₁ ++ Θ₂` is, up
  to presentation, a union of a test of `Θ₁` and one of `Θ₂` (`placedTests_append_split`), which are
  in the closures of those blocks (`mem_neg_neg`). It generalises `right_subset_sequent`.
- `⊆` in two steps, each the core of the F stages (`frozen_mem`, `orthogonal_of_frozen`). For `Φ` in
  `placed (Θ₁ ++ Θ₂)`:
  - **step 1** (`frozen_mem_left`, `orthogonal_left`): for a test `t₁` of `Θ₁`, contract `L₁` in
    `Φ ⊎ t₁`; the frozen contraction is in `placed Θ₂` (preservation against every test of `Θ₂`,
    with the placement trees of A1), and reflection against a closure member `u₂` of `Θ₂`
    (block fact (i) of `Θ₂`, acyclicity by `dependencyAcyclic_test_closure` with block fact (ii))
    makes `Φ ⊎ t₁` and `u₂` orthogonal;
  - **step 2** (`oneClassTree_closure`, `frozen_mem_right`, `orthogonal_right`): fix `u₂`; for every
    test `t₁` of `Θ₁`, the union `(Φ ⊎ u₂) ⊎ t₁` is a one-class tree, since its one class and one
    partner come from step 1, its acyclicity from `dependencyAcyclic_test_closure`, and its
    connectivity **lifts** along the `L₁`-contraction of step 1 (A2's `connected_of_frozen`), whose
    frozen contraction with `u₂` is connected by block fact (i) of `Θ₂`. So contracting `L₂` in
    `Φ ⊎ u₂`, the frozen contraction is in `placed Θ₁`, and reflection against a closure member
    `u₁` of `Θ₁` (block facts (i) of `Θ₁` and (ii) of both blocks) makes `Φ` and `u₁ ⊎ u₂`
    orthogonal. The step treats any `Θ₁`, one formula included.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL formulas
without units. `hMGU` and the block facts are the only hypotheses beyond the placements; the block
facts are not discharged here for blocks of two formulas or more.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze)
open ProbeFormulaAssociativity (OneClassTree frozen_mem orthogonal_of_frozen
  solvableForest_of_oneClassTree located_disjointUnion)

/-! ## Tests of two blocks -/

section Tests

/-- **A test of `Θ₁` and one of `Θ₂` make one of `Θ₁ ++ Θ₂`, up to presentation.** -/
theorem exists_placedTests_append : ∀ (Θ₁ Θ₂ : Placement) {T₁ T₂ : RawConstellation signature},
    placedTests Θ₁ T₁ → placedTests Θ₂ T₂ →
      ∃ T, placedTests (Θ₁ ++ Θ₂) T ∧ Nonempty ((T₁.disjointUnion T₂).PresentationEquiv T)
  | [], _, _, T₂, rfl, h₂ => ⟨T₂, h₂, ⟨RawConstellation.disjointUnion_empty_left T₂⟩⟩
  | (C, w) :: Θ₁, Θ₂, _, T₂, ⟨t, T', ht, hT', rfl⟩, h₂ => by
      obtain ⟨T, hT, ⟨e⟩⟩ := exists_placedTests_append Θ₁ Θ₂ hT' h₂
      exact ⟨t.disjointUnion T, ⟨t, T, ht, hT, rfl⟩,
        ⟨(RawConstellation.disjointUnion_assoc t T' T₂).trans
          ((RawConstellation.PresentationEquiv.refl t).disjointUnion e)⟩⟩

/-- **A test of `Θ₁ ++ Θ₂` is, up to presentation, a union of a test of `Θ₁` and one of `Θ₂`.** -/
theorem placedTests_append_split : ∀ (Θ₁ Θ₂ : Placement) {T : RawConstellation signature},
    placedTests (Θ₁ ++ Θ₂) T → ∃ T₁ T₂, placedTests Θ₁ T₁ ∧ placedTests Θ₂ T₂ ∧
      Nonempty ((T₁.disjointUnion T₂).PresentationEquiv T)
  | [], _, T, h => ⟨emptyConstellation signature, T, rfl, h,
      ⟨RawConstellation.disjointUnion_empty_left T⟩⟩
  | (C, w) :: Θ₁, Θ₂, _, ⟨t, T', ht, hT', rfl⟩ => by
      obtain ⟨T₁, T₂, h₁, h₂, ⟨e⟩⟩ := placedTests_append_split Θ₁ Θ₂ hT'
      exact ⟨t.disjointUnion T₁, T₂, ⟨t, T₁, ht, h₁, rfl⟩, h₂,
        ⟨(RawConstellation.disjointUnion_assoc t T₁ T₂).trans
          ((RawConstellation.PresentationEquiv.refl t).disjointUnion e)⟩⟩

/-- **A test of an apart placement lies in the universe of its sites.** -/
theorem placedTests_universe {Θ : Placement} (hΘ : PlacedApart Θ) {T : RawConstellation signature}
    (hT : placedTests Θ T) : Universe (placedSites Θ) T :=
  let ⟨_, hN⟩ := SitePartition.placed_keys_bounded Θ
  (placedTests_facts Θ hΘ hN hT).2.1

/-- **Every placement has a test**: its generic adapted one. -/
theorem placedTests_inhabited (Θ : Placement) : ∃ T, placedTests Θ T :=
  ⟨_, placedAdaptedTest_mem_placedTests (fun _ => false) Θ⟩

end Tests

/-! ## The block facts -/

section Facts

/-- **Block fact (i)**: every member of `placed Θ` and every member of the closure
`neg (placedSites Θ) (placed Θ)` make an acyclic union in which every star reaches every star. -/
def BlockTree (Θ : Placement) : Prop :=
  ∀ ⦃Ψ u : RawConstellation signature⦄, placed Θ Ψ → neg (placedSites Θ) (placed Θ) u →
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val

/-- **Block fact (ii)**: every member of the closure has the test facts of the block. -/
def BlockTests (Θ : Placement) : Prop :=
  ∀ ⦃u : RawConstellation signature⦄, neg (placedSites Θ) (placed Θ) u → BlockTestFacts Θ u

/-- **The block facts of a placement**, the hypotheses of the block decomposition. -/
structure BlockFacts (Θ : Placement) : Prop where
  tree : BlockTree Θ
  tests : BlockTests Θ

end Facts

/-! ## The par of two blocks as an orthogonal, and the inclusion `⊇` -/

section Superset

variable {Θ₁ Θ₂ : Placement}

/-- **The par of two blocks is the orthogonal of the pre-tensor of their closures**, at the union of
their sites. -/
theorem par_placed_eq_neg (hap : Apart (placedSites Θ₁) (placedSites Θ₂)) :
    par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) =
      neg (sitesUnion (placedSites Θ₁) (placedSites Θ₂))
        ((neg (placedSites Θ₁) (placed Θ₁)).pretensor (neg (placedSites Θ₂) (placed Θ₂))) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, h₁, h₂, e⟩ =>
    e ▸ Universe.union hap h₁.1 h₂.1

/-- **`⊇`: the par of the blocks lies in the block.** No block facts and no `hMGU`. -/
theorem par_subset_placed_append (hΘ : PlacedApart (Θ₁ ++ Θ₂)) {Φ : RawConstellation signature}
    (h : par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) Φ) :
    placed (Θ₁ ++ Θ₂) Φ := by
  rw [par_placed_eq_neg (placedSites_append_apart hΘ)] at h
  obtain ⟨hU, hO⟩ := h
  refine ⟨by rw [placedSites_append]; exact hU, fun T hT => ?_⟩
  obtain ⟨T₁, T₂, h₁, h₂, ⟨e⟩⟩ := placedTests_append_split Θ₁ Θ₂ hT
  have u₁ := placedTests_universe (placedApart_append_left hΘ) h₁
  have u₂ := placedTests_universe (placedApart_append_right hΘ) h₂
  exact (hO _ ⟨T₁, T₂, mem_neg_neg u₁ h₁, mem_neg_neg u₂ h₂, rfl⟩).of_equiv
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Φ))
    fun ℓ hl => by rw [placedSites_append]; exact hl

end Superset

/-! ## The inclusion `⊆`, step 1 -/

section Steps

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Θ₁ Θ₂ : Placement}

/-- **A member of the block is located at the union of the two sites.** -/
theorem located_placed_append {Φ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ) :
    Located (sitesUnion (placedSites Θ₁) (placedSites Θ₂)) Φ := by
  have := h.1.2
  rwa [placedSites_append] at this

/-- **`Φ ⊎ t₁` is located at `L₁ ∪ L₂`**, for a test `t₁` of `Θ₁`. -/
theorem located_left {Φ t₁ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (ht₁ : placedTests Θ₁ t₁) :
    Located (sitesUnion (placedSites Θ₁) (placedSites Θ₂)) (Φ.disjointUnion t₁) :=
  located_disjointUnion (located_placed_append h) ((placedTests_located Θ₁ ht₁).mono
    fun _ => .inl)

/-- **`Φ ⊎ u₂` is located at `L₂ ∪ L₁`**, for a constellation `u₂` located at `L₂`. -/
theorem located_right {Φ u₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (hu₂ : Located (placedSites Θ₂) u₂) :
    Located (sitesUnion (placedSites Θ₂) (placedSites Θ₁)) (Φ.disjointUnion u₂) :=
  located_disjointUnion ((located_placed_append h).mono fun _ => Or.symm) (hu₂.mono fun _ => .inl)

/-- **`(Φ ⊎ t₁) ⊎ t₂` is a one-class tree**, for tests `t₁` of `Θ₁` and `t₂` of `Θ₂` (A1's
`oneClassTree_placed`, regrouped): preservation in step 1. -/
theorem oneClassTree_blocks (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (hne : Θ₁ ++ Θ₂ ≠ [])
    {Φ t₁ t₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ) (ht₁ : placedTests Θ₁ t₁)
    (ht₂ : placedTests Θ₂ t₂) :
    OneClassTree ((Φ.disjointUnion t₁).disjointUnion t₂) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_placedTests_append Θ₁ Θ₂ ht₁ ht₂
  exact (oneClassTree_placed hΘ hne h hT).of_presentationEquiv
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion e.symm).trans
      (RawConstellation.disjointUnion_assoc Φ t₁ t₂).symm)

/-- **Step 1, preservation: the frozen contraction of `Φ ⊎ t₁` at the sites of `Θ₁` is in
`placed Θ₂`**, for every test `t₁` of `Θ₁`. -/
theorem frozen_mem_left (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (hne : Θ₁ ++ Θ₂ ≠ [])
    {Φ t₁ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ) (ht₁ : placedTests Θ₁ t₁) :
    placed Θ₂ (freeze (placedSites Θ₁)
      (contracted hMGU (Φ.disjointUnion t₁) (siteColours (placedSites Θ₁)))) :=
  frozen_mem hMGU (placedSites_append_apart hΘ) (located_left h ht₁)
    (Tens := placedTests Θ₂) (P := placed Θ₂) (fun _ hT => placedTests_located Θ₂ hT)
    (fun _ hU hO => ⟨hU, hO⟩) (fun _ hT => oneClassTree_blocks hΘ hne h ht₁ hT)
    (placedTests_inhabited Θ₂)

include hMGU in
/-- **Step 1, reflection: `Φ ⊎ t₁` and every closure member `u₂` of `Θ₂` are orthogonal**, for
every test `t₁` of `Θ₁`. -/
theorem orthogonal_left (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₂ : BlockFacts Θ₂) {Φ t₁ u₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (ht₁ : placedTests Θ₁ t₁) (hu₂ : neg (placedSites Θ₂) (placed Θ₂) u₂) :
    Orthogonal (sitesUnion (placedSites Θ₁) (placedSites Θ₂)) (Φ.disjointUnion t₁) u₂ := by
  have hne : Θ₁ ++ Θ₂ ≠ [] := fun e => h₁ (List.append_eq_nil_iff.mp e).1
  obtain ⟨t₂, ht₂⟩ := placedTests_inhabited Θ₂
  obtain ⟨N, H⟩ : ∃ N, SolvableForest (Φ.disjointUnion t₁) (siteColours (placedSites Θ₁)) N :=
    solvableForest_of_oneClassTree (oneClassTree_blocks hΘ hne h ht₁ ht₂)
  have hacyc : DependencyAcyclic ((Φ.disjointUnion t₁).disjointUnion u₂) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₁ u₂).symm).mp
      (dependencyAcyclic_test_closure h₁ h₂ hΘ h ht₁ (F₂.tests hu₂))
  exact orthogonal_of_frozen hMGU (placedSites_append_apart hΘ) (located_left h ht₁) H
    (frozen_mem_left hMGU hΘ hne h ht₁) (fun _ hΨ' _ hu => F₂.tree hΨ' hu) hu₂ hacyc

/-! ## The inclusion `⊆`, step 2 -/

include hMGU in
/-- **Step 2, connectivity: `(Φ ⊎ t₁) ⊎ u₂` is a one-class tree**, for every test `t₁` of `Θ₁`
and closure member `u₂` of `Θ₂`: one class and one partner from step 1, acyclicity from the block
facts (A1), connectivity lifted along the `L₁`-contraction of `Φ ⊎ t₁` (A2), whose frozen
contraction with `u₂` is connected by block fact (i) of `Θ₂`. Moved to `(Φ ⊎ u₂) ⊎ t₁`. -/
theorem oneClassTree_closure (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₂ : BlockFacts Θ₂) {Φ t₁ u₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (ht₁ : placedTests Θ₁ t₁) (hu₂ : neg (placedSites Θ₂) (placed Θ₂) u₂) :
    OneClassTree ((Φ.disjointUnion u₂).disjointUnion t₁) := by
  have hne : Θ₁ ++ Θ₂ ≠ [] := fun e => h₁ (List.append_eq_nil_iff.mp e).1
  have hO := orthogonal_left hMGU hΘ h₁ h₂ F₂ h ht₁ hu₂
  have hp : ((Φ.disjointUnion t₁).disjointUnion u₂).AtMostOnePartner selectStable := hO.1.1.2.1
  have hac : DependencyAcyclic ((Φ.disjointUnion t₁).disjointUnion u₂) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₁ u₂).symm).mp
      (dependencyAcyclic_test_closure h₁ h₂ hΘ h ht₁ (F₂.tests hu₂))
  obtain ⟨t₂, ht₂⟩ := placedTests_inhabited Θ₂
  obtain ⟨N, H⟩ : ∃ N, SolvableForest (Φ.disjointUnion t₁) (siteColours (placedSites Θ₁)) N :=
    solvableForest_of_oneClassTree (oneClassTree_blocks hΘ hne h ht₁ ht₂)
  have hconn := connected_of_frozen hMGU (placedSites_append_apart hΘ) (located_left h ht₁)
    hu₂.1.2 H (F₂.tree (frozen_mem_left hMGU hΘ hne h ht₁) hu₂).2
  have T : OneClassTree ((Φ.disjointUnion t₁).disjointUnion u₂) := ⟨hp, hac, hconn, hO.2⟩
  exact T.of_presentationEquiv ((RawConstellation.disjointUnion_assoc Φ t₁ u₂).trans
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      (RawConstellation.disjointUnion_comm t₁ u₂)).trans
      (RawConstellation.disjointUnion_assoc Φ u₂ t₁).symm))

/-- **Step 2, preservation: the frozen contraction of `Φ ⊎ u₂` at the sites of `Θ₂` is in
`placed Θ₁`**, for every closure member `u₂` of `Θ₂`. -/
theorem frozen_mem_right (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₂ : BlockFacts Θ₂) {Φ u₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (hu₂ : neg (placedSites Θ₂) (placed Θ₂) u₂) :
    placed Θ₁ (freeze (placedSites Θ₂)
      (contracted hMGU (Φ.disjointUnion u₂) (siteColours (placedSites Θ₂)))) :=
  frozen_mem hMGU (fun ℓ h₂' h₁' => placedSites_append_apart hΘ ℓ h₁' h₂')
    (located_right h hu₂.1.2) (Tens := placedTests Θ₁) (P := placed Θ₁)
    (fun _ hT => placedTests_located Θ₁ hT) (fun _ hU hO => ⟨hU, hO⟩)
    (fun _ hT => oneClassTree_closure hMGU hΘ h₁ h₂ F₂ h hT hu₂) (placedTests_inhabited Θ₁)

include hMGU in
/-- **Step 2, reflection: `Φ` and `u₁ ⊎ u₂` are orthogonal at `L₁ ∪ L₂`**, for all closure members
`u₁` of `Θ₁` and `u₂` of `Θ₂`. -/
theorem orthogonal_right (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₁ : BlockFacts Θ₁) (F₂ : BlockFacts Θ₂) {Φ u₁ u₂ : RawConstellation signature}
    (h : placed (Θ₁ ++ Θ₂) Φ) (hu₁ : neg (placedSites Θ₁) (placed Θ₁) u₁)
    (hu₂ : neg (placedSites Θ₂) (placed Θ₂) u₂) :
    Orthogonal (sitesUnion (placedSites Θ₁) (placedSites Θ₂)) (u₁.disjointUnion u₂) Φ := by
  obtain ⟨t₁, ht₁⟩ := placedTests_inhabited Θ₁
  obtain ⟨N, H⟩ : ∃ N, SolvableForest (Φ.disjointUnion u₂) (siteColours (placedSites Θ₂)) N :=
    solvableForest_of_oneClassTree (oneClassTree_closure hMGU hΘ h₁ h₂ F₂ h ht₁ hu₂)
  have hacyc : DependencyAcyclic ((Φ.disjointUnion u₂).disjointUnion u₁) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
        (RawConstellation.disjointUnion_comm u₁ u₂)).trans
        (RawConstellation.disjointUnion_assoc Φ u₂ u₁).symm)).mp
      (dependencyAcyclic_closure_closure h₁ h₂ hΘ h (F₁.tests hu₁) (F₂.tests hu₂))
  have hO := orthogonal_of_frozen hMGU (fun ℓ h₂' h₁' => placedSites_append_apart hΘ ℓ h₁' h₂')
    (located_right h hu₂.1.2) H (frozen_mem_right hMGU hΘ h₁ h₂ F₂ h hu₂)
    (fun _ hΨ' _ hu => F₁.tree hΨ' hu) hu₁ hacyc
  exact hO.of_equiv ((RawConstellation.disjointUnion_assoc Φ u₂ u₁).trans
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      (RawConstellation.disjointUnion_comm u₂ u₁)).trans
      (RawConstellation.disjointUnion_comm Φ (u₁.disjointUnion u₂)))) fun _ => Or.symm

end Steps

/-! ## The block decomposition -/

section Decomposition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Θ₁ Θ₂ : Placement}

include hMGU in
/-- **`⊆`: every member of the block is a member of the par of the blocks**, under `hMGU` and the
block facts. -/
theorem placed_subset_par (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₁ : BlockFacts Θ₁) (F₂ : BlockFacts Θ₂) {Φ : RawConstellation signature}
    (h : placed (Θ₁ ++ Θ₂) Φ) :
    par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) Φ := by
  rw [par_placed_eq_neg (placedSites_append_apart hΘ)]
  refine ⟨?_, ?_⟩
  · have hU := h.1
    rwa [placedSites_append] at hU
  · rintro _ ⟨u₁, u₂, hu₁, hu₂, rfl⟩
    exact orthogonal_right hMGU hΘ h₁ h₂ F₁ F₂ h hu₁ hu₂

include hMGU in
/-- **The block decomposition**: for nonempty placements `Θ₁`, `Θ₂` with `Θ₁ ++ Θ₂` apart, under
`hMGU` and the block facts of `Θ₁` and `Θ₂`, the interpretation of the placement is the local par of
those of its blocks. -/
theorem block_decomposition (hΘ : PlacedApart (Θ₁ ++ Θ₂)) (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (F₁ : BlockFacts Θ₁) (F₂ : BlockFacts Θ₂) :
    placed (Θ₁ ++ Θ₂) = par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) :=
  funext fun _ => propext ⟨placed_subset_par hMGU hΘ h₁ h₂ F₁ F₂, par_subset_placed_append hΘ⟩

end Decomposition

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
