import Experiments.LocalisedStellar.ConnectivityLifting
import Experiments.LocalisedStellar.FrozenContraction
import Experiments.LocalisedStellar.PlacementTrees
import Experiments.LocalisedStellar.SignedSides

/-!
# The localised stellar model: the block decomposition of a placement

The n-ary interpretation of a placement is the iterated local par along every bracketing of it, in
the localised stellar model ((V0) in #58, C3), under the library's assumption on unification
(`hMGU`). Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** For placements apart together:
- *The iterated par* (`placed_eq_iterPar`): the interpretation of an apart placement is the iterated
  par of any bracketing of it.
  ```lean
  theorem placed_eq_iterPar
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (b : Bracketing) (hap : PlacedApart b.placement) : placed b.placement = b.iterPar
  ```
- *The block decomposition* (`block_decomposition`): the interpretation of two nonempty placements,
  one after the other, is the local par of theirs.
  ```lean
  theorem block_decomposition
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {Θ₁ Θ₂ : Placement} (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ []) (hap : PlacedApart (Θ₁ ++ Θ₂)) :
      placed (Θ₁ ++ Θ₂) = par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂)
  ```
Both are equalities of pre-behaviours, with `hMGU` (the library's
`ScopedEquation.SingleEquationMGUExists`) as the only other hypothesis. The inclusion `⊇` of the
second needs no `hMGU`, nor nonempty placements (`par_subset_placed_append`).

**The proof** (#58 issuecomment-7127004433, for three formulas, and issuecomment-7129265830). By
induction on the bracketing. At a leaf it is `placed_singleton`. At a node, let `Φ` be a member of
the placement, and assume the theorem for the two sides. The local par is the orthogonal of the
pre-tensor of the tests of the iterated pars of the two sides (`par_eq_neg_pretensor`), so `Φ` is to
be orthogonal to `u₁ ⊎ u₂` for every test `u₁` of the left side's iterated par and `u₂` of the right
side's.
- *First step.* For a test `t₁` of the left side's placement, contract `Φ ⊎ t₁` for the colours of
  the left side's sites and freeze what is left there. The result is a member of the right side's
  placement (`placed_node_frozen_left`), by preservation against its tests (`frozen_mem`, with the
  one-class trees of `placed_test_oneClassTree`). By reflection (`orthogonal_of_frozen`, with
  `Bracketing.member_test_tree` for the right side and the acyclicity below), `Φ ⊎ t₁` is orthogonal
  to `u₂` (`placed_node_orthogonal_left`).
- *Second step.* `(Φ ⊎ u₂) ⊎ t₁` is then a one-class tree (`placed_node_oneClassTree_tests`): its
  connectivity lifts along the contraction of the first step (`connected_of_frozen`). So the
  contraction of `Φ ⊎ u₂` for the colours of the right side's sites, frozen, is a member of the left
  side's placement (`placed_node_frozen_right`), and reflection gives that `Φ` and `u₁ ⊎ u₂` are
  orthogonal (`placed_node_orthogonal`).
- *Acyclicity* (`placed_node_dependencyAcyclic`): `Φ ⊎ (u₁ ⊎ u₂)` is acyclic, for tests of the two
  iterated pars. `u₁ ⊎ u₂` is a test side in sign normal form, its star partition is orthogonal to
  the node's witness partitions by gluing (`union_orth_fuseFamily`), and the member's is orthogonal
  to the dual ones; they make a forest, with no duality asked (`placed_dependencyAcyclic_of_tree`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, and the
  contraction of solvable forests, under `hMGU`.
- Item 2 [H4]: located rays and their links.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: relative negation, the local par and the interpretation of formulas.
- Item 9: the n-ary interpretation of placements.
Item 3 (the selection) enters only through the colours of some sites, and item 10 (the vehicles) is
not used.

**Changes from the research proofs.** The probe's `block_decomposition` has the facts on the tests
of the two sides as hypotheses (its `PlacedBlockFacts`), filled by the induction; here it is
unconditional, from `placed_eq_iterPar`. The step of the induction is `placed_node_eq_iterPar`,
whose hypotheses are that the placements of the two sides have their iterated pars as
interpretations, and the steps are stated for a node, with the probe's `dependencyAcyclic_blocks`,
`oneClassTree_blocks`, `frozen_mem_left`, `orthogonal_left`, `oneClassTree_closure`,
`frozen_mem_right` and `orthogonal_right` as `placed_node_dependencyAcyclic`,
`placed_node_oneClassTree`, `placed_node_frozen_left`, `placed_node_orthogonal_left`,
`placed_node_oneClassTree_tests`, `placed_node_frozen_right` and `placed_node_orthogonal`.
`par_eq_neg_pretensor` is its `par_placed_eq_neg`, for any operands.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. `Θ₁` and `Θ₂` are asked
nonempty, since a bracketing has a leaf; the decomposition at an empty placement is neither proved
nor refuted here. Not ES2022's Prop 5.17(2) or Def 6.2 as printed.

**Not here.** What follows for sequents and for three formulas, in
`LocalisedStellar.FormulaAssociativity`; that associativity fails on arbitrary behaviours, in
`LocalisedStellar.Associativity`. Statements of the research probes `Probe/BlockTrees.lean` (its
acyclicity), `Probe/BlockDecomposition.lean`, `Probe/BlockFactsBridge.lean` and
`Probe/BlockAssociativity.lean` (its `placed_eq_iterPar`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Orth)

/-! ## The local par as an orthogonal, and the inclusion `⊇` -/

section Superset

/-- **The local par is the orthogonal of the pre-tensor of its operands' tests**, at apart sites:
`A^⊥⊥⊥ = A^⊥`. -/
theorem par_eq_neg_pretensor {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    (A B : PreBehaviour signature) :
    par L₁ L₂ A B = neg (sitesUnion L₁ L₂) ((neg L₁ A).pretensor (neg L₂ B)) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, h₁, h₂, e⟩ =>
    e ▸ Universe.union hap h₁.1 h₂.1

/-- **The local par of the interpretations of two placements lies in that of the two together**,
with no `hMGU`: a test of `Θ₁ ++ Θ₂` is, up to presentation, a union of a test of each, and these
are tests of the interpretations. -/
theorem par_subset_placed_append {Θ₁ Θ₂ : Placement} (hΘ : PlacedApart (Θ₁ ++ Θ₂))
    {Φ : RawConstellation signature}
    (h : par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) Φ) :
    placed (Θ₁ ++ Θ₂) Φ := by
  rw [par_eq_neg_pretensor (placedSites_append_apart hΘ)] at h
  obtain ⟨hU, hO⟩ := h
  refine ⟨by rw [placedSites_append]; exact hU, fun T hT => ?_⟩
  obtain ⟨T₁, T₂, h₁, h₂, ⟨e⟩⟩ := placedTests_append_split Θ₁ Θ₂ hT
  have u₁ := placedTests_universe (placedApart_append_left hΘ) h₁
  have u₂ := placedTests_universe (placedApart_append_right hΘ) h₂
  exact (hO _ ⟨T₁, T₂, mem_neg_neg u₁ h₁, mem_neg_neg u₂ h₂, rfl⟩).of_equiv
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Φ))
    fun ℓ hl => by rw [placedSites_append]; exact hl

end Superset

/-! ## Acyclicity: a member, and a test of each side -/

section Acyclic

variable {l r : Bracketing}

/-- **A member of a node's placement and a test of the iterated par of each side make an acyclic
union.** -/
theorem placed_node_dependencyAcyclic (hap : PlacedApart (Bracketing.node l r).placement)
    {Φ X Y : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (hX : neg l.sites l.iterPar X) (hY : neg r.sites r.iterPar Y) :
    DependencyAcyclic (Φ.disjointUnion (X.disjointUnion Y)) selectStable := by
  have hapl := placedApart_append_left hap
  have hapr := placedApart_append_right hap
  have hs := (Bracketing.node l r).sites_eq_placedSites
  have sl : ∀ ℓ, l.sites ℓ → placedSign (Bracketing.node l r).placement ℓ =
      placedSign l.placement ℓ := fun ℓ hℓ => by
    rw [l.sites_eq_placedSites] at hℓ
    exact placedSign_append_left hap hℓ
  have sr : ∀ ℓ, r.sites ℓ → placedSign (Bracketing.node l r).placement ℓ =
      placedSign r.placement ℓ := fun ℓ hℓ => by
    rw [r.sites_eq_placedSites] at hℓ
    exact placedSign_append_right hap hℓ
  -- the two tests make a test side
  have pX := l.testSide hapl (l.leafSigns_placedSign hapl) hX
  have pY := r.testSide hapr (r.leafSigns_placedSign hapr) hY
  have pB : TestSide (X.disjointUnion Y) (Bracketing.node l r).sites
      (placedSign (Bracketing.node l r).placement) :=
    TestSide.union (pX.congr sl) (pY.congr sr) (Bracketing.sites_apart hap) fun _ hℓ => hℓ
  -- with no negative ray where the member sign is `−`
  have hneg : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature},
      placedSign (Bracketing.node l r).placement ℓ = false →
        (X.disjointUnion Y).rayRef k p = some (siteRay false ℓ q) → False :=
    fun {ℓ k p q} hσ hq => no_negativeRay_disjointUnion
      (fun hx => (l.signNormalForm hapl).2 ℓ (pX.loc.rayRef_siteRay hx).2
        ((sl ℓ (pX.loc.rayRef_siteRay hx).2).symm.trans hσ) X hX _ _ _ hx)
      (fun hy => (r.signNormalForm hapr).2 ℓ (pY.loc.rayRef_siteRay hy).2
        ((sr ℓ (pY.loc.rayRef_siteRay hy).2).symm.trans hσ) Y hY _ _ _ hy) hq
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (Bracketing.node l r).placement
  have hN' : ∀ ℓ, (Bracketing.node l r).sites ℓ → ℓ.key < N := by rw [hs]; exact hN
  -- whose star partition is orthogonal to the node's witness partitions
  have hPo : Orth N (Bracketing.node l r).wit (starPartition (X.disjointUnion Y)
      fun ℓ => !placedSign (Bracketing.node l r).placement ℓ) := by
    rw [starPartition_disjointUnion,
      starPartition_congr pX.loc (s := fun ℓ => !placedSign (Bracketing.node l r).placement ℓ)
        (s' := fun ℓ => !placedSign l.placement ℓ) (fun ℓ hℓ => by rw [sl ℓ hℓ]),
      starPartition_congr pY.loc (s := fun ℓ => !placedSign (Bracketing.node l r).placement ℓ)
        (s' := fun ℓ => !placedSign r.placement ℓ) (fun ℓ hℓ => by rw [sr ℓ hℓ])]
    exact union_orth_fuseFamily (Bracketing.sites_apart hap) (l.onSites_wit hapl)
      (r.onSites_wit hapr) hN' (isPart_starPartition ⟨pX.uniq⟩) (isPart_starPartition ⟨pY.uniq⟩)
      (fun _ hℓ => pX.loc.mem_of_starPartition hℓ) (fun _ hℓ => pY.loc.mem_of_starPartition hℓ)
      (l.tests_starPartition_orth hapl (l.leafSigns_placedSign hapl)
        (fun ℓ hℓ => hN' ℓ (.inl hℓ)) hX)
      (r.tests_starPartition_orth hapr (r.leafSigns_placedSign hapr)
        (fun ℓ hℓ => hN' ℓ (.inr hℓ)) hY)
  -- and the member's is orthogonal to its dual witness partitions
  have hQo : Orth N (Bracketing.node l r).witDual
      (starPartition Φ (placedSign (Bracketing.node l r).placement)) := fun W hW =>
    placed_starPartition_orth hap (Bracketing.node l r).placement_ne_nil hN h W
      (dualWitFamily_of_witDual _ hW)
  have t := Bracketing.partition_tree_node hap hN' (isPart_starPartition ⟨pB.uniq⟩)
    (isPart_starPartition ⟨fun e₁ e₂ => placed_memberSign_unique hap h e₁ e₂⟩)
    (fun _ hℓ => pB.loc.mem_of_starPartition hℓ)
    (fun _ hℓ => by rw [hs]; exact h.1.2.mem_of_starPartition hℓ) hPo hQo
  rw [hs] at pB
  exact placed_dependencyAcyclic_of_tree hap h pB hneg hN t

end Acyclic

/-! ## The inclusion `⊆`, first step: the left side's sites are contracted -/

section Steps

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {l r : Bracketing}

/-- **A member of a node's placement is located at the two sides' sites.** -/
theorem located_of_placed_node {Φ : RawConstellation signature}
    (h : placed (Bracketing.node l r).placement Φ) : Located (sitesUnion l.sites r.sites) Φ := by
  have := h.1.2
  rwa [← (Bracketing.node l r).sites_eq_placedSites] at this

/-- **A test of a bracketing's placement is located at its sites.** -/
theorem Bracketing.located_placedTests (b : Bracketing) {T : RawConstellation signature}
    (hT : placedTests b.placement T) : Located b.sites T := by
  rw [b.sites_eq_placedSites]
  exact placedTests_located _ hT

/-- **A test of a bracketing's placement is a test of its iterated par**, if that is the
interpretation of the placement. -/
theorem Bracketing.mem_tests {b : Bracketing} (hap : PlacedApart b.placement)
    (hb : placed b.placement = b.iterPar) {T : RawConstellation signature}
    (hT : placedTests b.placement T) : neg b.sites b.iterPar T := by
  rw [← hb, b.placed_eq_neg]
  refine mem_neg_neg ?_ hT
  rw [b.sites_eq_placedSites]
  exact placedTests_universe hap hT

/-- **`(Φ ⊎ t₁) ⊎ t₂` is a one-class tree**, for a member `Φ` of a node's placement and a test of
each side's placement. -/
theorem placed_node_oneClassTree (hap : PlacedApart (Bracketing.node l r).placement)
    {Φ t₁ t₂ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (ht₁ : placedTests l.placement t₁) (ht₂ : placedTests r.placement t₂) :
    OneClassTree ((Φ.disjointUnion t₁).disjointUnion t₂) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_placedTests_append l.placement r.placement ht₁ ht₂
  exact (placed_test_oneClassTree hap (Bracketing.node l r).placement_ne_nil h
    hT).of_presentationEquiv
      (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion e.symm).trans
        (RawConstellation.disjointUnion_assoc Φ t₁ t₂).symm)

/-- **Preservation, first step: the frozen contraction of `Φ ⊎ t₁` at the left side's sites is a
member of the right side's placement**, for a test `t₁` of the left side's placement. -/
theorem placed_node_frozen_left (hap : PlacedApart (Bracketing.node l r).placement)
    {Φ t₁ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (ht₁ : placedTests l.placement t₁) :
    placed r.placement
      (freeze l.sites (contracted hMGU (Φ.disjointUnion t₁) (siteColours l.sites))) := by
  rw [r.placed_eq_neg]
  exact frozen_mem hMGU (Bracketing.sites_apart hap)
    (Located.disjointUnion_same (located_of_placed_node h)
      ((l.located_placedTests ht₁).mono fun _ => Or.inl))
    (T := placedTests r.placement) (P := neg r.sites (placedTests r.placement))
    (fun _ hT => r.located_placedTests hT) (fun _ hU hO => ⟨hU, hO⟩)
    (fun _ hT => placed_node_oneClassTree hap h ht₁ hT) (exists_placedTests r.placement)

include hMGU in
/-- **Reflection, first step: `Φ ⊎ t₁` and every test `u₂` of the right side's iterated par are
orthogonal**, for a test `t₁` of the left side's placement. -/
theorem placed_node_orthogonal_left (hap : PlacedApart (Bracketing.node l r).placement)
    (hl : placed l.placement = l.iterPar) (hr : placed r.placement = r.iterPar)
    {Φ t₁ u₂ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (ht₁ : placedTests l.placement t₁) (hu₂ : neg r.sites r.iterPar u₂) :
    Orthogonal (sitesUnion l.sites r.sites) (Φ.disjointUnion t₁) u₂ := by
  obtain ⟨t₂, ht₂⟩ := exists_placedTests r.placement
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := l.sites)
    (placed_node_oneClassTree hap h ht₁ ht₂)
  have hacyc : DependencyAcyclic ((Φ.disjointUnion t₁).disjointUnion u₂) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₁ u₂).symm).mp
      (placed_node_dependencyAcyclic hap h
        (Bracketing.mem_tests (placedApart_append_left hap) hl ht₁) hu₂)
  exact orthogonal_of_frozen hMGU (Bracketing.sites_apart hap)
    (Located.disjointUnion_same (located_of_placed_node h)
      ((l.located_placedTests ht₁).mono fun _ => Or.inl)) H
    (P := r.iterPar) (hr ▸ placed_node_frozen_left hMGU hap h ht₁)
    (fun _ hΨ' _ hu => r.member_test_tree (placedApart_append_right hap) hΨ' hu) hu₂ hacyc

/-! ## The inclusion `⊆`, second step: the right side's sites are contracted -/

include hMGU in
/-- **`(Φ ⊎ u₂) ⊎ t₁` is a one-class tree**, for a test `t₁` of the left side's placement and a test
`u₂` of the right side's iterated par: one class and one partner by `placed_node_orthogonal_left`,
acyclic by `placed_node_dependencyAcyclic`, and connected since the frozen contraction of the first
step and `u₂` are (`connected_of_frozen`). -/
theorem placed_node_oneClassTree_tests (hap : PlacedApart (Bracketing.node l r).placement)
    (hl : placed l.placement = l.iterPar) (hr : placed r.placement = r.iterPar)
    {Φ t₁ u₂ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (ht₁ : placedTests l.placement t₁) (hu₂ : neg r.sites r.iterPar u₂) :
    OneClassTree ((Φ.disjointUnion u₂).disjointUnion t₁) := by
  have hO := placed_node_orthogonal_left hMGU hap hl hr h ht₁ hu₂
  have hac : DependencyAcyclic ((Φ.disjointUnion t₁).disjointUnion u₂) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₁ u₂).symm).mp
      (placed_node_dependencyAcyclic hap h
        (Bracketing.mem_tests (placedApart_append_left hap) hl ht₁) hu₂)
  obtain ⟨t₂, ht₂⟩ := exists_placedTests r.placement
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := l.sites)
    (placed_node_oneClassTree hap h ht₁ ht₂)
  have hconn := connected_of_frozen hMGU (Bracketing.sites_apart hap)
    (Located.disjointUnion_same (located_of_placed_node h)
      ((l.located_placedTests ht₁).mono fun _ => Or.inl)) hu₂.1.2 H
    (r.member_test_tree (placedApart_append_right hap)
      (hr ▸ placed_node_frozen_left hMGU hap h ht₁) hu₂).2
  have T : OneClassTree ((Φ.disjointUnion t₁).disjointUnion u₂) :=
    ⟨hO.1.1.2.1, hac, hconn, hO.2⟩
  exact T.of_presentationEquiv ((RawConstellation.disjointUnion_assoc Φ t₁ u₂).trans
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      (RawConstellation.disjointUnion_comm t₁ u₂)).trans
      (RawConstellation.disjointUnion_assoc Φ u₂ t₁).symm))

/-- **Preservation, second step: the frozen contraction of `Φ ⊎ u₂` at the right side's sites is a
member of the left side's placement**, for a test `u₂` of the right side's iterated par. -/
theorem placed_node_frozen_right (hap : PlacedApart (Bracketing.node l r).placement)
    (hl : placed l.placement = l.iterPar) (hr : placed r.placement = r.iterPar)
    {Φ u₂ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (hu₂ : neg r.sites r.iterPar u₂) :
    placed l.placement
      (freeze r.sites (contracted hMGU (Φ.disjointUnion u₂) (siteColours r.sites))) := by
  rw [l.placed_eq_neg]
  exact frozen_mem hMGU (fun ℓ h₂ h₁ => Bracketing.sites_apart hap ℓ h₁ h₂)
    (Located.disjointUnion_same ((located_of_placed_node h).mono fun _ => Or.symm)
      (hu₂.1.2.mono fun _ => Or.inl))
    (T := placedTests l.placement) (P := neg l.sites (placedTests l.placement))
    (fun _ hT => l.located_placedTests hT) (fun _ hU hO => ⟨hU, hO⟩)
    (fun _ hT => placed_node_oneClassTree_tests hMGU hap hl hr h hT hu₂)
    (exists_placedTests l.placement)

include hMGU in
/-- **Reflection, second step: `Φ` and `u₁ ⊎ u₂` are orthogonal**, for a test of the iterated par of
each side. -/
theorem placed_node_orthogonal (hap : PlacedApart (Bracketing.node l r).placement)
    (hl : placed l.placement = l.iterPar) (hr : placed r.placement = r.iterPar)
    {Φ u₁ u₂ : RawConstellation signature} (h : placed (Bracketing.node l r).placement Φ)
    (hu₁ : neg l.sites l.iterPar u₁) (hu₂ : neg r.sites r.iterPar u₂) :
    Orthogonal (sitesUnion l.sites r.sites) (u₁.disjointUnion u₂) Φ := by
  obtain ⟨t₁, ht₁⟩ := exists_placedTests l.placement
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := r.sites)
    (placed_node_oneClassTree_tests hMGU hap hl hr h ht₁ hu₂)
  have hacyc : DependencyAcyclic ((Φ.disjointUnion u₂).disjointUnion u₁) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
        (RawConstellation.disjointUnion_comm u₁ u₂)).trans
        (RawConstellation.disjointUnion_assoc Φ u₂ u₁).symm)).mp
      (placed_node_dependencyAcyclic hap h hu₁ hu₂)
  have hO := orthogonal_of_frozen hMGU (fun ℓ h₂ h₁ => Bracketing.sites_apart hap ℓ h₁ h₂)
    (Located.disjointUnion_same ((located_of_placed_node h).mono fun _ => Or.symm)
      (hu₂.1.2.mono fun _ => Or.inl)) H
    (P := l.iterPar) (hl ▸ placed_node_frozen_right hMGU hap hl hr h hu₂)
    (fun _ hΨ' _ hu => l.member_test_tree (placedApart_append_left hap) hΨ' hu) hu₁ hacyc
  exact hO.of_equiv ((RawConstellation.disjointUnion_assoc Φ u₂ u₁).trans
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      (RawConstellation.disjointUnion_comm u₂ u₁)).trans
      (RawConstellation.disjointUnion_comm Φ (u₁.disjointUnion u₂)))) fun _ => Or.symm

end Steps

/-! ## The block decomposition -/

section Decomposition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The step at a node**: if the interpretation of the placement of each side is its iterated par,
so is that of the node. -/
theorem placed_node_eq_iterPar {l r : Bracketing}
    (hap : PlacedApart (Bracketing.node l r).placement) (hl : placed l.placement = l.iterPar)
    (hr : placed r.placement = r.iterPar) :
    placed (Bracketing.node l r).placement = (Bracketing.node l r).iterPar := by
  funext Φ
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · show par l.sites r.sites l.iterPar r.iterPar Φ
    rw [par_eq_neg_pretensor (Bracketing.sites_apart hap)]
    refine ⟨?_, ?_⟩
    · have hU := h.1
      rwa [← (Bracketing.node l r).sites_eq_placedSites] at hU
    · rintro _ ⟨u₁, u₂, hu₁, hu₂, rfl⟩
      exact placed_node_orthogonal hMGU hap hl hr h hu₁ hu₂
  · refine par_subset_placed_append (Θ₁ := l.placement) (Θ₂ := r.placement) hap ?_
    rw [hl, hr, ← l.sites_eq_placedSites, ← r.sites_eq_placedSites]
    exact h

include hMGU in
/-- **The interpretation of an apart placement is the iterated par of any bracketing of it**, under
`hMGU`: the n-ary par is the iterated local par, for every bracketing. By induction on the
bracketing. -/
theorem placed_eq_iterPar : ∀ b : Bracketing, PlacedApart b.placement →
    placed b.placement = b.iterPar
  | .leaf C w, _ => Bracketing.placed_leaf C w
  | .node l r, hap => placed_node_eq_iterPar hMGU hap
      (placed_eq_iterPar l (placedApart_append_left hap))
      (placed_eq_iterPar r (placedApart_append_right hap))

include hMGU in
/-- **The block decomposition**: for nonempty placements `Θ₁` and `Θ₂`, apart together, the
interpretation of `Θ₁ ++ Θ₂` is the local par of those of `Θ₁` and `Θ₂`, under `hMGU`. -/
theorem block_decomposition {Θ₁ Θ₂ : Placement} (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (hap : PlacedApart (Θ₁ ++ Θ₂)) :
    placed (Θ₁ ++ Θ₂) = par (placedSites Θ₁) (placedSites Θ₂) (placed Θ₁) (placed Θ₂) := by
  obtain ⟨b₁, rfl⟩ := exists_bracketing h₁
  obtain ⟨b₂, rfl⟩ := exists_bracketing h₂
  rw [placed_eq_iterPar hMGU b₁ (placedApart_append_left hap),
    placed_eq_iterPar hMGU b₂ (placedApart_append_right hap), ← b₁.sites_eq_placedSites,
    ← b₂.sites_eq_placedSites]
  exact placed_eq_iterPar hMGU (.node b₁ b₂) hap

end Decomposition

end TranscendentalSyntax.MLL.LocalisedStellar
