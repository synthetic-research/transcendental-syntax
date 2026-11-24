import Probe.BlockPartitions
import Probe.ReflectionAcyclicLeft
import Probe.AssocCore

/-!
# Probe (research only, #58 C3): the trees of a placement's members and tests

Stage A1 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`), its
constellation half, for apart placements of any number of formulas.

- **G4 at placement generality** (`placed_test_tree`). For a member `Φ` of `placed Θ`, `Θ` nonempty,
  and a test `T` of `Θ`, the union `Φ ⊎ T` is acyclic and every star reaches every star. As in
  stage G4: `Φ ⊎ T` is site-matched (stage 5's `placed_siteMatched`), the star partition of `T` is
  a test partition of `Θ` (`placedTests_facts`), that of `Φ` is orthogonal to the dual family
  (stage 7), and the placement partition theorem (`placed_partition_tree`) makes them a tree, which
  comes down. Not both partitions are empty, since the union has a class, whose star holds a site.
  So `Φ ⊎ T` is a one-class tree (`oneClassTree_placed`).
- **The test facts of a block** (`BlockTestFacts Θ u`): `u` is a test side for the block's test
  signs, carries no negative ray where the member sign is `−`, and its star partition for the test
  signs is a test partition of `Θ` (`TestFamily`), for every key bound. A test of `Θ` has them
  (`placedTests_blockTestFacts`: `placedTests_facts` and stage 2). As **block fact (ii)**, every
  member of the closure `neg (placedSites Θ) (placed Θ)` has them.
- **G3 at placement generality** (`dependencyAcyclic_blocks`). For a member `Φ` of
  `placed (Θ₁ ++ Θ₂)` and constellations `X` and `Y` with the test facts of `Θ₁` and of `Θ₂`, the
  union `Φ ⊎ (X ⊎ Y)` is acyclic: stage G3-left's `dependencyAcyclic_of_tree`, with `X ⊎ Y` a test
  side for the signs of `Θ₁ ++ Θ₂`, with no negative ray where the member sign is `−`, and the tree
  of `placed_partition_tree_append` (the star partition of `X ⊎ Y` is a test partition of
  `Θ₁ ++ Θ₂`, by `testFamily_union`). So `Φ ⊎ (t₁ ⊎ u₂)` and `Φ ⊎ (u₁ ⊎ u₂)` are acyclic, for tests
  `t₁` of `Θ₁` and members `u₁`, `u₂` of the closures under block fact (ii)
  (`dependencyAcyclic_test_closure`, `dependencyAcyclic_closure_closure`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; no `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open SitePartition (Part Tree Dom TestFamily)
open ProbeFormulaAssociativity (placed_siteMatched placed_starPartition_orth placed_holdsSite
  placed_memberSign_unique dependencyAcyclic_of_tree no_negativeRay_disjointUnion
  placedTests_no_negativeRay OneClassTree)

/-! ## Two blocks of a placement -/

section Append

variable {Θ₁ Θ₂ : Placement}

/-- **The first block of an apart placement is apart.** -/
theorem placedApart_append_left (h : PlacedApart (Θ₁ ++ Θ₂)) : PlacedApart Θ₁ :=
  (List.pairwise_append.mp h).1

/-- **The second block of an apart placement is apart.** -/
theorem placedApart_append_right (h : PlacedApart (Θ₁ ++ Θ₂)) : PlacedApart Θ₂ :=
  (List.pairwise_append.mp h).2.1

/-- **The two blocks of an apart placement have apart sites.** -/
theorem placedSites_append_apart (h : PlacedApart (Θ₁ ++ Θ₂)) :
    Apart (placedSites Θ₁) (placedSites Θ₂) :=
  placedSites_apart (List.pairwise_append.mp h).2.2

/-- **On the sites of the first block, the sign is the first block's.** -/
theorem placedSign_append_left (h : PlacedApart (Θ₁ ++ Θ₂)) {ℓ : StableSite}
    (hl : placedSites Θ₁ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₁ ℓ := by
  obtain ⟨c, hc, hl⟩ := hl
  rw [placedSign_eq_leafSign h (List.mem_append_left _ hc) hl,
    placedSign_eq_leafSign (placedApart_append_left h) hc hl]

/-- **On the sites of the second block, the sign is the second block's.** -/
theorem placedSign_append_right (h : PlacedApart (Θ₁ ++ Θ₂)) {ℓ : StableSite}
    (hl : placedSites Θ₂ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₂ ℓ := by
  obtain ⟨c, hc, hl⟩ := hl
  rw [placedSign_eq_leafSign h (List.mem_append_right _ hc) hl,
    placedSign_eq_leafSign (placedApart_append_right h) hc hl]

end Append

/-! ## G4 at placement generality -/

section Tests

variable {Θ : Placement}

/-- **G4, for a member of an apart nonempty placement and a test of it**: their union is acyclic
and every star reaches every star. -/
theorem placed_test_tree (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have H := placed_siteMatched hΘ h hT hN
  obtain ⟨-, -, fT, sT⟩ := placedTests_facts Θ hΘ hN hT
  have sΦ : ∀ k, (Φ k).isSome → ∃ ℓ, HoldsSite Φ (placedSign Θ) k ℓ := fun k hk =>
    placed_holdsSite hΘ hne h hk
  have hdom : ∃ ℓ, Dom (starPartition T fun ℓ => !placedSign Θ ℓ)
      (starPartition Φ (placedSign Θ)) ℓ := by
    obtain ⟨⟨o, ho⟩⟩ := (h.2 T hT).2.nonempty
    simp only [RawConstellation.disjointUnion] at ho
    split at ho
    · obtain ⟨ℓ, hℓ⟩ := sT _ ho
      exact ⟨ℓ, .inl (starPartition_self hℓ)⟩
    · obtain ⟨ℓ, hℓ⟩ := sΦ _ ho
      exact ⟨ℓ, .inr (starPartition_self hℓ)⟩
  have t := placed_partition_tree hΘ hN fT (isPart_starPartition H.uniqueA)
    (fun ℓ h' => h.1.2.mem_of_starPartition h') (placed_starPartition_orth hΘ hne hN h) hdom
  exact ⟨H.dependencyAcyclic t.symm.forest, H.linkReach t.symm.connected sΦ sT⟩

/-- **A member of an apart nonempty placement and a test of it make a one-class tree.** -/
theorem oneClassTree_placed (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) : OneClassTree (Φ.disjointUnion T) := by
  have hO := h.2 T hT
  obtain ⟨hac, hconn⟩ := placed_test_tree hΘ hne h hT
  have hp : (T.disjointUnion Φ).AtMostOnePartner selectStable := hO.1.1.2.1
  exact ⟨RawConstellation.AtMostOnePartner.of_presentationEquiv
      (RawConstellation.disjointUnion_comm T Φ) hp, hac, hconn,
    hO.2.of_presentationEquiv (RawConstellation.disjointUnion_comm T Φ)⟩

end Tests

/-! ## The test facts of a block -/

section BlockFacts

/-- **The test facts of a block**: `u` is a test side for the block's test signs, carries no
negative ray where the member sign is `−`, and its star partition for the test signs is a test
partition of the block, for every bound of the keys. Tests of the block have them
(`placedTests_blockTestFacts`); block fact (ii) asks them of every member of the closure. -/
structure BlockTestFacts (Θ : Placement) (u : RawConstellation signature) : Prop where
  side : TestSide u (placedSites Θ) (placedSign Θ)
  noNegative : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature}, placedSign Θ ℓ = false →
    u.rayRef k p = some (siteRay false ℓ q) → False
  family : ∀ {N : Nat}, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    TestFamily N Θ (starPartition u fun ℓ => !placedSign Θ ℓ)

/-- **A test of an apart placement has its test facts** (`placedTests_facts`, and stage 2's
`placedTests_no_negativeRay`). -/
theorem placedTests_blockTestFacts {Θ : Placement} (hΘ : PlacedApart Θ)
    {T : RawConstellation signature} (hT : placedTests Θ T) : BlockTestFacts Θ T :=
  let ⟨_, hN⟩ := SitePartition.placed_keys_bounded Θ
  ⟨(placedTests_facts Θ hΘ hN hT).1, fun hσ hq => placedTests_no_negativeRay Θ hΘ hT hσ hq,
    fun hN' => (placedTests_facts Θ hΘ hN' hT).2.2.1⟩

end BlockFacts

/-! ## G3 at placement generality -/

section Acyclic

variable {Θ₁ Θ₂ : Placement}

/-- **A member of `placed (Θ₁ ++ Θ₂)` and two constellations with the test facts of `Θ₁` and of
`Θ₂` make an acyclic union.** -/
theorem dependencyAcyclic_blocks (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ []) (hΘ : PlacedApart (Θ₁ ++ Θ₂))
    {Φ X Y : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ) (hX : BlockTestFacts Θ₁ X)
    (hY : BlockTestFacts Θ₂ Y) :
    DependencyAcyclic (Φ.disjointUnion (X.disjointUnion Y)) selectStable := by
  have hap := placedSites_append_apart hΘ
  have s₁ : ∀ ℓ, placedSites Θ₁ ℓ → placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₁ ℓ := fun ℓ hl =>
    placedSign_append_left hΘ hl
  have s₂ : ∀ ℓ, placedSites Θ₂ ℓ → placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₂ ℓ := fun ℓ hl =>
    placedSign_append_right hΘ hl
  have pB : TestSide (X.disjointUnion Y) (placedSites (Θ₁ ++ Θ₂)) (placedSign (Θ₁ ++ Θ₂)) :=
    TestSide.union (hX.side.congr s₁) (hY.side.congr s₂) hap fun ℓ hl => by
      rw [placedSites_append]; exact hl
  have hneg : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature},
      placedSign (Θ₁ ++ Θ₂) ℓ = false →
        (X.disjointUnion Y).rayRef k p = some (siteRay false ℓ q) → False :=
    fun {ℓ k p q} hσ hq => no_negativeRay_disjointUnion
      (fun hx => hX.noNegative ((s₁ ℓ (hX.side.loc.rayRef_siteRay hx).2).symm.trans hσ) hx)
      (fun hy => hY.noNegative ((s₂ ℓ (hY.side.loc.rayRef_siteRay hy).2).symm.trans hσ) hy) hq
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (Θ₁ ++ Θ₂)
  have hN₁ : ∀ ℓ, placedSites Θ₁ ℓ → ℓ.key < N := fun ℓ hl => hN ℓ (by
    rw [placedSites_append]; exact .inl hl)
  have hN₂ : ∀ ℓ, placedSites Θ₂ ℓ → ℓ.key < N := fun ℓ hl => hN ℓ (by
    rw [placedSites_append]; exact .inr hl)
  have hP : TestFamily N (Θ₁ ++ Θ₂)
      (starPartition (X.disjointUnion Y) fun ℓ => !placedSign (Θ₁ ++ Θ₂) ℓ) := by
    rw [starPartition_disjointUnion,
      starPartition_congr hX.side.loc (s := fun ℓ => !placedSign (Θ₁ ++ Θ₂) ℓ)
        (s' := fun ℓ => !placedSign Θ₁ ℓ) (fun ℓ hl => by rw [s₁ ℓ hl]),
      starPartition_congr hY.side.loc (s := fun ℓ => !placedSign (Θ₁ ++ Θ₂) ℓ)
        (s' := fun ℓ => !placedSign Θ₂ ℓ) (fun ℓ hl => by rw [s₂ ℓ hl])]
    exact testFamily_union Θ₁ Θ₂ (hX.family hN₁) (hY.family hN₂)
  have hne : Θ₁ ++ Θ₂ ≠ [] := fun e => h₁ (List.append_eq_nil_iff.mp e).1
  have t := placed_partition_tree_append h₁ h₂ hΘ hN hP
    (isPart_starPartition ⟨fun e₁ e₂ => placed_memberSign_unique hΘ h e₁ e₂⟩)
    (fun ℓ h' => h.1.2.mem_of_starPartition h') (placed_starPartition_orth hΘ hne hN h)
  exact dependencyAcyclic_of_tree hΘ h pB hneg hN t

/-- **G3 for the step of the block decomposition with a test of `Θ₁`**: for a test `t₁` of `Θ₁` and
a closure member `u₂` of `Θ₂` with its test facts, `Φ ⊎ (t₁ ⊎ u₂)` is acyclic. -/
theorem dependencyAcyclic_test_closure (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (hΘ : PlacedApart (Θ₁ ++ Θ₂)) {Φ t₁ u₂ : RawConstellation signature}
    (h : placed (Θ₁ ++ Θ₂) Φ) (ht₁ : placedTests Θ₁ t₁) (hu₂ : BlockTestFacts Θ₂ u₂) :
    DependencyAcyclic (Φ.disjointUnion (t₁.disjointUnion u₂)) selectStable :=
  dependencyAcyclic_blocks h₁ h₂ hΘ h
    (placedTests_blockTestFacts (placedApart_append_left hΘ) ht₁) hu₂

/-- **G3 for the step with closure members of both blocks**, with their test facts:
`Φ ⊎ (u₁ ⊎ u₂)` is acyclic. -/
theorem dependencyAcyclic_closure_closure (h₁ : Θ₁ ≠ []) (h₂ : Θ₂ ≠ [])
    (hΘ : PlacedApart (Θ₁ ++ Θ₂)) {Φ u₁ u₂ : RawConstellation signature}
    (h : placed (Θ₁ ++ Θ₂) Φ) (hu₁ : BlockTestFacts Θ₁ u₁) (hu₂ : BlockTestFacts Θ₂ u₂) :
    DependencyAcyclic (Φ.disjointUnion (u₁.disjointUnion u₂)) selectStable :=
  dependencyAcyclic_blocks h₁ h₂ hΘ h hu₁ hu₂

end Acyclic

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
