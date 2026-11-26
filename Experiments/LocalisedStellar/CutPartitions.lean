import Experiments.LocalisedStellar.PlacementTrees
import Experiments.LocalisedStellar.SignedSides

/-!
# The localised stellar model: the partitions of a cut

The star partitions of two members cut against each other, with those of tests of their contexts,
make a forest, in the localised stellar model ((V0) in #58, C3). This is the partition step of the
acyclicity of a cut (`LocalisedStellar.CutTrees`). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.**
- *Member partitions* (`MemberPartition`): the partitions of the sites of a placement that are
  orthogonal to the unions of witness partitions of the duals of its formulas (`DualWitFamily`). The
  star partition of a member of an apart nonempty placement is one (`placed_memberPartition`), as
  that of a test is a test partition (`placedTests_testFamily`, for the main library's
  `SitePartition.TestFamily`). A test partition and a member partition of an apart placement make a
  forest (`MemberPartition.forest`), and a tree when they have a site (`placed_partition_tree`).
- *Witness partitions.* The unions of witness partitions of the duals are test partitions
  (`testFamily_of_dualWitFamily`), so the witness partitions of a formula are orthogonal to those of
  its dual (`orth_wit_dual`).
- *Composition* (`MemberPartition.comp_orth`): a member partition `Q` of `⊢ A^⊥, Δ` and a test
  partition `P` of `Δ` compose, at the sites of `A`, to a partition orthogonal to the witness
  partitions of `A`, and `Q` against `P` is a forest. As partitions, a member of `⊢ A^⊥, Δ` with a
  test of `Δ` is a test of `A`.
- *The forest of a cut* (`MemberPartition.forest_cut`).
  ```lean
  theorem MemberPartition.forest_cut (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
      (hN : ∀ ℓ, placedSites ((A, w) :: (Γ ++ Δ)) ℓ → ℓ.key < N) {Q₁ Q₂ P₁ P₂ : Part}
      (h₁ : MemberPartition N ((A, w) :: Γ) Q₁) (h₂ : MemberPartition N ((A.dual, w) :: Δ) Q₂)
      (p₁ : TestFamily N Γ P₁) (p₂ : TestFamily N Δ P₂) :
      Forest N (SitePartition.union Q₁ P₂) (SitePartition.union Q₂ P₁)
  ```

**The proof** (#58 issuecomment-7127816790, step 4, and issuecomment-7129265830). For a witness
partition `W` of `A`, `W ∪ P` is a test partition of `⊢ A^⊥, Δ`, so a tree with `Q` by the partition
theorem for placements, and the main library's Lemma 3 (`SitePartition.tree_compose`) contracts `P`
away. So `Q₂` composed with `P₂` makes, with `P₁`, a test partition of `⊢ A, Γ`, a forest with `Q₁`;
and a forest comes back from a contracted one (`forest_of_comp`, by `SitePartition.forest_compose`).

**The key bound.** As in `LocalisedStellar.StarPartitions`, the statements on forests and trees ask
`N` to bound the keys of the sites.

**Its contract here** (stated in full in `LocalisedStellar.Core`). Items 1, 2 and 4–9 [H1–H4] enter
only through the star partitions of members and tests (`placed_memberPartition`,
`placedTests_testFamily` and `testFamily_of_dualWitFamily`). The rest is about the main library's
partitions. Items 3 and 10 (the selection and the vehicles) are not used, nor most general unifiers
(`hMGU`).

**Changes from the research proofs.** The probes state the composition for the star partitions of a
member and of a test; here it is for any member partition and any test partition, so that a second
cut is composed in the same way (`LocalisedStellar.TwoCutTrees`). `forest_of_comp` is their
`forest_cut_gen`, of which their `forest_cut` is an instance, `MemberPartition.forest` their
`placed_partition_forest`, and `MemberPartition.comp_orth` their `cut_comp_orth`. `orth_wit_dual` is
their `wit_orth_dual`, from their realisation of a witness partition of `A` by a test of `A^⊥`
(`exists_dual_test_realising`); here it comes from the generic tests of
`LocalisedStellar.SequentStarPartitions`. Their `cut_tree_left` and `cut_forest_right` are steps of
the proofs. `MemberPartition` and `placedApart_cut` are new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. Member partitions are
necessary conditions on members, not a characterisation of them.

Statements of the research probes `Probe/CutAcyclic.lean`, `Probe/ThreeMemberPartitions.lean` and
`Probe/ThreeMembersAcyclic.lean` (its `wit_orth_dual`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Orth Wit Dom DomApart Setting TestFamily comp
  forest_compose forest_symm forest_union_apart forest_of_subsingleton comp_union_apart comp_congr
  tree_compose isPart_comp isPart_union wit_basic wit_nonempty formulaSites_nonempty
  testFamily_basic DualWitFamily)

/-! ## The member partitions of a placement -/

section Members

variable {N : Nat} {Θ : Placement}

/-- **The member partitions of a placement**: the partitions of its sites that are orthogonal to the
unions of witness partitions of the duals of its formulas. -/
structure MemberPartition (N : Nat) (Θ : Placement) (Q : Part) : Prop where
  part : IsPart Q
  sites : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ
  orth : Orth N (DualWitFamily Θ) Q

/-- **The star partition of a member of an apart nonempty placement is a member partition**, for the
member signs and `N` bounding the keys of the sites. -/
theorem placed_memberPartition (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {Φ : RawConstellation signature} (h : placed Θ Φ) :
    MemberPartition N Θ (starPartition Φ (placedSign Θ)) :=
  ⟨isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩,
    fun _ hℓ => h.1.2.mem_of_starPartition hℓ, placed_starPartition_orth hΘ hne hN h⟩

/-- **The star partition of a test of an apart placement is a test partition**, for the signs of the
dual placement and `N` bounding the keys of the sites. -/
theorem placedTests_testFamily (hΘ : PlacedApart Θ) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    {T : RawConstellation signature} (hT : placedTests Θ T) :
    TestFamily N Θ (starPartition T (placedSign (dualPlacement Θ))) := by
  rw [starPartition_dualPlacement hΘ hT]
  exact (placedTests_facts Θ hΘ hN hT).2.2.1

/-- **A test partition and a member partition of an apart placement make a forest.** When they have
a site they make a tree (`placed_partition_tree`). -/
theorem MemberPartition.forest (hΘ : PlacedApart Θ) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    {P Q : Part} (hQ : MemberPartition N Θ Q) (hP : TestFamily N Θ P) : Forest N P Q := by
  by_cases h : ∃ ℓ, Dom P Q ℓ
  · exact (placed_partition_tree hΘ hN hP hQ.part hQ.sites hQ.orth h).forest
  · exact forest_of_subsingleton fun ℓ _ hp _ _ _ => (h ⟨ℓ, .inl hp⟩).elim

/-- **A union of witness partitions of the duals is a test partition**: it is the star partition of
a generic test. -/
theorem testFamily_of_dualWitFamily (hΘ : PlacedApart Θ) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    {W : Part} (hW : DualWitFamily Θ W) : TestFamily N Θ W := by
  obtain ⟨G, hG, -, rfl⟩ := exists_placedTests_genericSide_of_dualWitFamily Θ hΘ hW
  exact (placedTests_facts Θ hΘ hN hG).2.2.1

/-- **The witness partitions of a formula are orthogonal to those of its dual.** -/
theorem orth_wit_dual {A : Formula} {w : SequentVertex} (hN : ∀ ℓ, formulaSites A w ℓ → ℓ.key < N)
    {W : Part} (hW : Wit A w W) : Orth N (Wit A.dual w) W := by
  obtain ⟨W', _, -, -, o, rfl, e⟩ := testFamily_of_dualWitFamily (N := N) (Θ := [(A.dual, w)])
    (List.pairwise_singleton _ _) (fun ℓ h => hN ℓ (by
      rwa [placedSites_singleton, formulaSites_dual] at h))
    (W := W) ⟨W, _, by rwa [Formula.dual_dual], rfl, (SitePartition.union_empty W).symm⟩
  rw [SitePartition.union_empty] at e
  rwa [e]

end Members

/-! ## Composing a member partition with a test partition -/

section Compose

variable {N : Nat} {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **A forest, from a contracted one.** If `Q` against `Y` is a forest, and `comp Q Y K` with `Z`
against `X` is one, then `Q` with `Z` against `X` with `Y` is one: `Y` lies on sites `M` that `X`
and `Z` do not meet, `K` is the rest of the domain of `Q`, and `Z` is apart from `Q`. -/
theorem forest_of_comp {K M : StableSite → Prop} {Q X Y Z : Part} (hQ : IsPart Q) (hX : IsPart X)
    (hY : IsPart Y) (hZ : IsPart Z) (hQZ : DomApart Q Z) (hK : ∀ ℓ, Q ℓ ℓ → (K ℓ ↔ ¬ M ℓ))
    (hXM : ∀ ℓ, X ℓ ℓ → ¬ M ℓ) (hYM : ∀ ℓ, Y ℓ ℓ → M ℓ) (hZM : ∀ ℓ, Z ℓ ℓ → ¬ M ℓ)
    (hN : ∀ ℓ, Dom (SitePartition.union Q Z) Y ℓ → ℓ.key < N) (hf : Forest N Q Y)
    (hc : Forest N (SitePartition.union (comp Q Y K) Z) X) :
    Forest N (SitePartition.union Q Z) (SitePartition.union X Y) := by
  have hZY : DomApart Z Y := fun ℓ h h' => hZM ℓ h (hYM ℓ h')
  refine (forest_compose (L₁ := fun ℓ => ¬ M ℓ) ⟨isPart_union hQ hZ hQZ, hX, hY, hXM,
    fun ℓ h h' => h' (hYM ℓ h)⟩ hN).mpr ⟨forest_union_apart hZ hQZ hZY hf, ?_⟩
  rw [comp_union_apart hQ hZ hY hQZ hZY hZM, ← comp_congr hK]
  exact hc

/-- **A member of `⊢ A^⊥, Δ` with a test of `Δ` is, as partitions, a test of `A`.** For a member
partition `Q` of `⊢ A^⊥, Δ` and a test partition `P` of `Δ`, `Q` against `P` is a forest, and their
composition at the sites of `A` is orthogonal to the witness partitions of `A`. -/
theorem MemberPartition.comp_orth (hap : PlacedApart ((A.dual, w) :: Δ))
    (hN : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → ℓ.key < N) {P Q : Part}
    (hQ : MemberPartition N ((A.dual, w) :: Δ) Q) (hP : TestFamily N Δ P) :
    Forest N Q P ∧ Orth N (Wit A w) (comp Q P (formulaSites A w)) := by
  obtain ⟨pP, dP⟩ := testFamily_basic hP hap.tail
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) hap.head
    rwa [formulaSites_dual] at this
  have hA : ∀ ℓ, formulaSites A w ℓ → ℓ.key < N := fun ℓ h => hN ℓ (by
    rw [placedSites_cons, formulaSites_dual]; exact .inl h)
  have key : ∀ {W : Part}, Wit A w W → Forest N Q P ∧ Tree N (comp Q P (formulaSites A w)) W :=
    fun {W} hW => by
    obtain ⟨qW, dW, cW⟩ := wit_basic hW
    obtain ⟨x, hx⟩ := formulaSites_nonempty A w
    have t : Tree N (SitePartition.union W P) Q := placed_partition_tree hap hN
      ⟨W, P, qW, fun ℓ h => by rw [formulaSites_dual]; exact dW ℓ h, orth_wit_dual hA hW, hP, rfl⟩
      hQ.part hQ.sites hQ.orth ⟨x, .inl (.inl (cW x hx))⟩
    obtain ⟨hf, -, ht⟩ := tree_compose ⟨hQ.part, qW, pP, dW, fun ℓ h h' => hAΔ ℓ h' (dP ℓ h)⟩
      (fun ℓ h => hN ℓ (h.elim (hQ.sites ℓ) fun h => by
        rw [placedSites_cons]; exact .inr (dP ℓ h))) t.symm ⟨x, .inl (cW x hx)⟩
    exact ⟨hf, ht⟩
  obtain ⟨W₀, h₀⟩ := wit_nonempty A w
  exact ⟨(key h₀).1, fun W hW => (key hW).2.symm⟩

/-- **The parts of an apart configuration of a cut**: `A` at `w`, `Γ` and `Δ`. -/
theorem placedApart_cut (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) :
    PlacedApart ((A, w) :: Γ) ∧ PlacedApart ((A.dual, w) :: Δ) ∧
      Apart (formulaSites A w) (placedSites Γ) ∧ Apart (formulaSites A w) (placedSites Δ) ∧
        Apart (placedSites Γ) (placedSites Δ) :=
  ⟨placedApart_of_addresses hap, placedApart_of_addresses hap,
    formulaSites_apart_placed fun d hd => hap.head d (List.mem_append_left _ hd),
    formulaSites_apart_placed fun d hd => hap.head d (List.mem_append_right _ hd),
    placedSites_append_apart hap.tail⟩

/-- **The forest of a cut**: for member partitions `Q₁` of `⊢ A, Γ` and `Q₂` of `⊢ A^⊥, Δ`, and test
partitions `P₁` of `Γ` and `P₂` of `Δ`, with `A`, `Γ` and `Δ` apart, `Q₁ ∪ P₂` against `Q₂ ∪ P₁` is
a forest: `Q₂` composed with `P₂` is a test partition of `A`, so with `P₁` one of `⊢ A, Γ`. -/
theorem MemberPartition.forest_cut (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hN : ∀ ℓ, placedSites ((A, w) :: (Γ ++ Δ)) ℓ → ℓ.key < N) {Q₁ Q₂ P₁ P₂ : Part}
    (h₁ : MemberPartition N ((A, w) :: Γ) Q₁) (h₂ : MemberPartition N ((A.dual, w) :: Δ) Q₂)
    (p₁ : TestFamily N Γ P₁) (p₂ : TestFamily N Δ P₂) :
    Forest N (SitePartition.union Q₁ P₂) (SitePartition.union Q₂ P₁) := by
  obtain ⟨hapΓ, hapΔ, hAΓ, hAΔ, hΓΔ⟩ := placedApart_cut hap
  simp only [placedSites_cons, placedSites_append, sitesUnion] at hN
  obtain ⟨q₁, d₁⟩ := testFamily_basic p₁ hapΓ.tail
  obtain ⟨q₂, d₂⟩ := testFamily_basic p₂ hapΔ.tail
  have e₁ : ∀ ℓ, Q₁ ℓ ℓ → formulaSites A w ℓ ∨ placedSites Γ ℓ := fun ℓ h => by
    have := h₁.sites ℓ h
    rwa [placedSites_cons] at this
  have e₂ : ∀ ℓ, Q₂ ℓ ℓ → formulaSites A w ℓ ∨ placedSites Δ ℓ := fun ℓ h => by
    have := h₂.sites ℓ h
    rwa [placedSites_cons, formulaSites_dual] at this
  obtain ⟨hf, ho⟩ := h₂.comp_orth hapΔ (fun ℓ h => hN ℓ (by
    rw [placedSites_cons, formulaSites_dual] at h; exact h.elim .inl fun h => .inr (.inr h))) p₂
  have hc := h₁.forest hapΓ (fun ℓ h => hN ℓ (by
    rw [placedSites_cons] at h; exact h.elim .inl fun h => .inr (.inl h)))
    ⟨_, P₁, isPart_comp h₂.part q₂, fun _ h => h.1, ho, p₁, rfl⟩
  exact forest_symm (forest_of_comp (K := formulaSites A w) (M := placedSites Δ) h₂.part h₁.part q₂
    q₁ (fun ℓ h h' => (e₂ ℓ h).elim (fun h => hAΓ ℓ h (d₁ ℓ h')) fun h => hΓΔ ℓ (d₁ ℓ h') h)
    (fun ℓ h => ⟨hAΔ ℓ, fun h' => (e₂ ℓ h).resolve_right h'⟩)
    (fun ℓ h h' => (e₁ ℓ h).elim (fun h => hAΔ ℓ h h') fun h => hΓΔ ℓ h h') d₂
    (fun ℓ h h' => hΓΔ ℓ (d₁ ℓ h) h')
    (fun ℓ h => hN ℓ (by
      rcases h with (h | h) | h
      · exact (e₂ ℓ h).elim .inl fun h => .inr (.inr h)
      · exact .inr (.inl (d₁ ℓ h))
      · exact .inr (.inr (d₂ ℓ h)))) hf hc)

end Compose

end TranscendentalSyntax.MLL.LocalisedStellar
