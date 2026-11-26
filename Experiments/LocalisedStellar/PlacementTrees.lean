import Experiments.LocalisedStellar.IteratedPars
import Experiments.LocalisedStellar.OneClassTrees
import Experiments.LocalisedStellar.SequentStarPartitions

/-!
# The localised stellar model: the trees of a placement's members and tests

The partition theorem for placements, and the tree of a member and a test of a sequent, in the
localised stellar model ((V0) in #58, C3): for every member of the interpretation of an apart
nonempty placement, so for every member of `⟦⊢ Γ⟧ᵒ`, and every test of it. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**What it proves.**
- *The partition theorem for bracketings* (`Bracketing.partition_tree`): for an apart bracketing and
  `N` bounding the keys of its sites, a partition on them orthogonal to its witness partitions and
  one orthogonal to its dual witness partitions, not both empty, are orthogonal.
- *The partition theorem for placements* (`placed_partition_tree`): for an apart placement `Θ`, a
  test partition of `Θ` (`SitePartition.TestFamily`, a union of one partition in `W(Cᵢ)^⊥` for each
  formula) and a partition orthogonal to the unions of witness partitions of the duals
  (`DualWitFamily`), not both empty, are orthogonal.
  ```lean
  theorem placed_partition_tree {Θ : Placement} (hΘ : PlacedApart Θ)
      (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {P Q : Part} (hP : TestFamily N Θ P) (hQ : IsPart Q)
      (hQd : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ) (hQo : Orth N (DualWitFamily Θ) Q)
      (hne : ∃ ℓ, Dom P Q ℓ) : Tree N P Q
  ```
- *The tree of a member and a test* (`placed_test_tree`): for a member `Φ` of an apart nonempty
  placement and a test `T` of it, `Φ ⊎ T` is acyclic and every star reaches every star. So it is a
  one-class tree (`placed_test_oneClassTree`). The placement form of `member_test_tree`.
- *Tests*: a test of an apart placement lies in the universe of its sites (`placedTests_universe`),
  and every placement has a test (`exists_placedTests`).

**The proof** (#58 issuecomment-7127004433 and issuecomment-7129265830). A test partition of the
placement of a bracketing is orthogonal to the bracketing's witness partitions, by gluing at each
node (`Bracketing.orth_wit_of_testFamily`, `union_orth_fuseFamily`), and the dual witness partitions
of a bracketing are in the family of its placement, so the theorem for placements is the theorem for
any bracketing of it. At a leaf that is the main library's `SitePartition.partition_tree`, at a node
`Bracketing.partition_tree_node`. For the trees, `Φ ⊎ T` is site-matched
(`placed_test_siteMatched`), the star partition of `T` is a test partition (`placedTests_facts`),
that of `Φ` is orthogonal to the dual family (`placed_starPartition_orth`), and the tree of the
partitions comes down.

**The key bound.** As in `LocalisedStellar.StarPartitions`, the statements on partitions ask `N` to
bound the keys of the sites; `placed_test_tree` takes one from `SitePartition.placed_keys_bounded`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the dependency graph of the library's ray-injective execution, its acyclicity, its
  reach and its classes.
- Item 2 [H4]: site rays and their links, through the site-matched unions.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: through the interpretation of formulas and iterated pars.
- Item 9: the n-ary interpretation of placements, and their tests.
Items 3 and 10 (the selection and the vehicles) are not used here. Nor are most general unifiers
(`hMGU`).

**Changes from the research proofs.** The statements are those of the probes, with
`placed_test_oneClassTree` their `oneClassTree_placed` and `exists_placedTests` their
`placedTests_inhabited`. The probe proves the partition theorem for placements by its own induction,
with the main library's Lemma 3; here it is derived from the bracketings'.
`Bracketing.partition_tree` and `Bracketing.orth_wit_of_testFamily` are new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. `placed_test_tree` asks `Θ ≠ []`, so that the
stars of the member hold sites (`LocalisedStellar.SequentStarPartitions`).

Statements of the research probes `Probe/BlockPartitions.lean`, `Probe/BlockTrees.lean` and
`Probe/BlockDecomposition.lean` (its facts on tests), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Orth Dom TestFamily partition_tree testFamily_basic
  testFamily_append DualWitFamily)

/-! ## The partition theorem for placements -/

section Partitions

variable {N : Nat}

/-- **A test partition of a bracketing's placement is orthogonal to the bracketing's witness
partitions**: at a node by gluing (`union_orth_fuseFamily`). -/
theorem Bracketing.orth_wit_of_testFamily : ∀ b : Bracketing, PlacedApart b.placement →
    (∀ ℓ, b.sites ℓ → ℓ.key < N) → ∀ {P : Part}, TestFamily N b.placement P → Orth N b.wit P
  | .leaf _ _, _, _, _, ⟨_, P₂, _, _, o₁, hP₂, e⟩ => by
      change P₂ = SitePartition.empty at hP₂
      subst hP₂ e
      rw [SitePartition.union_empty]
      exact o₁
  | .node l r, hap, hN, _, hP => by
      obtain ⟨P₁, P₂, h₁, h₂, rfl⟩ := testFamily_append l.placement r.placement _ hP
      have hl := placedApart_append_left hap
      have hr := placedApart_append_right hap
      obtain ⟨p₁, d₁⟩ := testFamily_basic h₁ hl
      obtain ⟨p₂, d₂⟩ := testFamily_basic h₂ hr
      rw [← l.sites_eq_placedSites] at d₁
      rw [← r.sites_eq_placedSites] at d₂
      exact union_orth_fuseFamily (Bracketing.sites_apart hap) (l.onSites_wit hl)
        (r.onSites_wit hr) hN p₁ p₂ d₁ d₂
        (l.orth_wit_of_testFamily hl (fun ℓ h => hN ℓ (.inl h)) h₁)
        (r.orth_wit_of_testFamily hr (fun ℓ h => hN ℓ (.inr h)) h₂)

/-- **The partition theorem for bracketings**: for an apart bracketing and `N` bounding the keys of
its sites, a partition on its sites orthogonal to its witness partitions and one orthogonal to its
dual witness partitions, not both empty, are orthogonal. At a leaf it is the partition theorem for
the formula, at a node `Bracketing.partition_tree_node`, where none needs to be nonempty. -/
theorem Bracketing.partition_tree : ∀ b : Bracketing, PlacedApart b.placement →
    (∀ ℓ, b.sites ℓ → ℓ.key < N) → ∀ {P Q : Part}, IsPart P → IsPart Q →
      (∀ ℓ, P ℓ ℓ → b.sites ℓ) → (∀ ℓ, Q ℓ ℓ → b.sites ℓ) → Orth N b.wit P →
        Orth N b.witDual Q → (∃ ℓ, Dom P Q ℓ) → Tree N P Q
  | .leaf _ _, _, hN, _, _, hP, hQ, hPd, hQd, hPo, hQo, hne =>
      SitePartition.partition_tree hN hP hQ hPd hQd hPo hQo hne
  | .node _ _, hap, hN, _, _, hP, hQ, hPd, hQd, hPo, hQo, _ =>
      Bracketing.partition_tree_node hap hN hP hQ hPd hQd hPo hQo

/-- **The partition theorem for placements.** For an apart placement `Θ`, with `N` bounding the keys
of its sites, a test partition `P` of `Θ` and a partition `Q` of its sites orthogonal to the unions
of witness partitions of the duals of its formulas, not both empty, are orthogonal: their bipartite
incidence multigraph is a tree. Through any bracketing of `Θ`. -/
theorem placed_partition_tree {Θ : Placement} (hΘ : PlacedApart Θ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {P Q : Part} (hP : TestFamily N Θ P) (hQ : IsPart Q)
    (hQd : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ) (hQo : Orth N (DualWitFamily Θ) Q)
    (hne : ∃ ℓ, Dom P Q ℓ) : Tree N P Q := by
  by_cases hnil : Θ = []
  · subst hnil
    change P = SitePartition.empty at hP
    subst hP
    exact hQo _ rfl
  · obtain ⟨b, rfl⟩ := exists_bracketing hnil
    obtain ⟨pP, dP⟩ := testFamily_basic hP hΘ
    rw [← b.sites_eq_placedSites] at hN hQd dP
    exact b.partition_tree hΘ hN pP hQ dP hQd (b.orth_wit_of_testFamily hΘ hN hP)
      (fun W hW => hQo W (dualWitFamily_of_witDual b hW)) hne

end Partitions

/-! ## The tests of a placement -/

section Tests

/-- **A test of an apart placement lies in the universe of its sites.** -/
theorem placedTests_universe {Θ : Placement} (hΘ : PlacedApart Θ) {T : RawConstellation signature}
    (hT : placedTests Θ T) : Universe (placedSites Θ) T :=
  let ⟨_, hN⟩ := SitePartition.placed_keys_bounded Θ
  (placedTests_facts Θ hΘ hN hT).2.1

/-- **Every placement has a test**: its generic adapted one. -/
theorem exists_placedTests (Θ : Placement) : ∃ T, placedTests Θ T :=
  ⟨_, placedAdaptedTest_mem_placedTests (fun _ => false) Θ⟩

end Tests

/-! ## The tree of a member and a test -/

section Trees

variable {Θ : Placement}

/-- **The tree of a member and a test of an apart nonempty placement**: their union is acyclic, and
every star reaches every star. The star partition of the test is a test partition of the placement
(`placedTests_facts`), that of the member is orthogonal to the dual family
(`placed_starPartition_orth`), so they make a tree (`placed_partition_tree`), which comes down to
the site-matched union (`placed_test_siteMatched`). -/
theorem placed_test_tree (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have H := placed_test_siteMatched hΘ h hT hN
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
theorem placed_test_oneClassTree (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) : OneClassTree (Φ.disjointUnion T) := by
  have hO := h.2 T hT
  obtain ⟨hac, hconn⟩ := placed_test_tree hΘ hne h hT
  have hp : (T.disjointUnion Φ).AtMostOnePartner selectStable := hO.1.1.2.1
  exact ⟨RawConstellation.AtMostOnePartner.of_presentationEquiv
      (RawConstellation.disjointUnion_comm T Φ) hp, hac, hconn,
    hO.2.of_presentationEquiv (RawConstellation.disjointUnion_comm T Φ)⟩

end Trees

end TranscendentalSyntax.MLL.LocalisedStellar
