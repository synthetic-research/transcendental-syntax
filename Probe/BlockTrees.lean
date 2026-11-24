import Probe.BlockPartitions
import Probe.ReflectionAcyclicLeft
import Probe.AssocCore
import Probe.BlockFacts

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
- **The block facts of a placement** (`PlacedBlockFacts Θ b`), for a bracketing `b` with
  `b.placement = Θ`: the statements of track B's `block_member_test_tree`, `block_testSide`,
  `block_signNormalForm` and `block_tests_starPartition_orth` (`Probe.BlockFacts`), exactly, so that
  track B's results fill them (`Probe.BlockDecomposition`'s bridge). They are hypotheses here.
- **G3 at placement generality** (`dependencyAcyclic_blocks`). For a member `Φ` of
  `placed (Θ₁ ++ Θ₂)` and closure members `X` and `Y` of the two blocks (`neg (placedSites Θᵢ)
  (placed Θᵢ)`), under their block facts: `Φ ⊎ (X ⊎ Y)` is acyclic. `X ⊎ Y` is a test side for the
  signs of `Θ₁ ++ Θ₂` with no negative ray where the member sign is `−` (fields `side` and
  `signNormalForm`); its star partition is orthogonal to the witness family of `node b₁ b₂` (track
  B's `union_orth_fuseFamily`, with `starPartition_orth`), and the member's is orthogonal to the
  dual one (stage 7, with `dualWitFamily_of_witDual`: the dual family of a bracketing lies in that
  of its placement), so track B's `Bracketing.partition_tree_node` makes them a tree and stage
  G3-left's `dependencyAcyclic_of_tree` concludes. A test of `Θ₁` is a closure member
  (`mem_neg_neg`), so the same covers `Φ ⊎ (t₁ ⊎ u₂)` (`dependencyAcyclic_test_closure`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; no `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open SitePartition (Part Tree Dom TestFamily Orth IsPart)
open SitePartition.RelocPar (FuseFamily UnionFamily union_orth_fuseFamily)
open LocalisedStellar.BlockFacts (Bracketing placedApart_append_left placedApart_append_right
  placedSign_append_left placedSign_append_right)
open ProbeFormulaAssociativity (DualWitFamily placed_siteMatched placed_starPartition_orth
  placed_holdsSite placed_memberSign_unique dependencyAcyclic_of_tree no_negativeRay_disjointUnion
  OneClassTree)

/-! ## Two blocks of a placement -/

section Append

variable {Θ₁ Θ₂ : Placement}

/-- **The two blocks of an apart placement have apart sites.** -/
theorem placedSites_append_apart (h : PlacedApart (Θ₁ ++ Θ₂)) :
    Apart (placedSites Θ₁) (placedSites Θ₂) :=
  placedSites_apart (List.pairwise_append.mp h).2.2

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

/-! ## The block facts of a placement -/

section Facts

/-- **The block facts of a placement `Θ` for a bracketing `b` of it** (`b.placement = Θ`), in track
B's shapes, the conclusions of `block_member_test_tree`, `block_testSide`, `block_signNormalForm`
and `block_tests_starPartition_orth`. -/
structure PlacedBlockFacts (Θ : Placement) (b : Bracketing) : Prop where
  placement : b.placement = Θ
  tree : ∀ {Ψ u : RawConstellation signature}, placed Θ Ψ → neg (placedSites Θ) (placed Θ) u →
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val
  side : ∀ {u : RawConstellation signature}, neg (placedSites Θ) (placed Θ) u →
    TestSide u (placedSites Θ) (placedSign Θ)
  signNormalForm :
    (∀ ℓ, placedSites Θ ℓ → placedSign Θ ℓ = true → NoNegativeRayAt (placed Θ) ℓ) ∧
      ∀ ℓ, placedSites Θ ℓ → placedSign Θ ℓ = false →
        NoNegativeRayAt (neg (placedSites Θ) (placed Θ)) ℓ
  starPartition_orth : ∀ {N : Nat}, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    ∀ {u : RawConstellation signature}, neg (placedSites Θ) (placed Θ) u →
      Orth N b.wit (starPartition u (fun ℓ => !placedSign Θ ℓ))

/-- **A placement with block facts is nonempty**, since a bracketing has a leaf. -/
theorem PlacedBlockFacts.ne_nil {Θ : Placement} {b : Bracketing} (F : PlacedBlockFacts Θ b) :
    Θ ≠ [] :=
  F.placement ▸ b.placement_ne_nil

end Facts

/-! ## The dual witness families of a bracketing lie in its placement's family -/

section Families

/-- **Members of the families of two placements make one of their append.** -/
theorem dualWitFamily_union : ∀ (Θ₁ Θ₂ : Placement) {W₁ W₂ : Part}, DualWitFamily Θ₁ W₁ →
    DualWitFamily Θ₂ W₂ → DualWitFamily (Θ₁ ++ Θ₂) (SitePartition.union W₁ W₂)
  | [], _, _, _, h₁, h₂ => by
      change _ = SitePartition.empty at h₁
      subst h₁
      rwa [SitePartition.empty_union]
  | (C, w) :: Θ₁, Θ₂, _, _, ⟨W, R, hW, hR, e⟩, h₂ => by
      subst e
      exact ⟨W, SitePartition.union R _, hW, dualWitFamily_union Θ₁ Θ₂ hR h₂,
        SitePartition.union_assoc W R _⟩

/-- **A dual witness partition of a bracketing is in its placement's family of dual witness
partitions.** -/
theorem dualWitFamily_of_witDual : ∀ (b : Bracketing) {W : Part}, b.witDual W →
    DualWitFamily b.placement W
  | .leaf _ _, W, h => ⟨W, SitePartition.empty, h, rfl, (SitePartition.union_empty W).symm⟩
  | .node l r, _, ⟨_, _, h₁, h₂, e⟩ => by
      subst e
      exact dualWitFamily_union l.placement r.placement (dualWitFamily_of_witDual l h₁)
        (dualWitFamily_of_witDual r h₂)

end Families

/-! ## G3 at placement generality -/

section Acyclic

variable {Θ₁ Θ₂ : Placement}

/-- **G3 at placement generality, under block facts.** A member of `placed (Θ₁ ++ Θ₂)` and closure
members `X` of `Θ₁`'s block and `Y` of `Θ₂`'s block make an acyclic union. -/
theorem dependencyAcyclic_blocks {b₁ b₂ : Bracketing} (hΘ : PlacedApart (Θ₁ ++ Θ₂))
    (F₁ : PlacedBlockFacts Θ₁ b₁) (F₂ : PlacedBlockFacts Θ₂ b₂)
    {Φ X Y : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ)
    (hX : neg (placedSites Θ₁) (placed Θ₁) X) (hY : neg (placedSites Θ₂) (placed Θ₂) Y) :
    DependencyAcyclic (Φ.disjointUnion (X.disjointUnion Y)) selectStable := by
  obtain rfl := F₁.placement
  obtain rfl := F₂.placement
  have hap := placedSites_append_apart hΘ
  have sites₁ := b₁.sites_eq_placedSites
  have sites₂ := b₂.sites_eq_placedSites
  have hneΘ : b₁.placement ++ b₂.placement ≠ [] := fun e =>
    b₁.placement_ne_nil (List.append_eq_nil_iff.mp e).1
  have s₁ : ∀ ℓ, placedSites b₁.placement ℓ →
      placedSign (b₁.placement ++ b₂.placement) ℓ = placedSign b₁.placement ℓ := fun ℓ hl =>
    placedSign_append_left hΘ hl
  have s₂ : ∀ ℓ, placedSites b₂.placement ℓ →
      placedSign (b₁.placement ++ b₂.placement) ℓ = placedSign b₂.placement ℓ := fun ℓ hl =>
    placedSign_append_right hΘ hl
  -- the test side
  have pX := F₁.side hX
  have pY := F₂.side hY
  have pB : TestSide (X.disjointUnion Y) (placedSites (b₁.placement ++ b₂.placement))
      (placedSign (b₁.placement ++ b₂.placement)) :=
    TestSide.union (pX.congr s₁) (pY.congr s₂) hap fun ℓ hl => by
      rw [placedSites_append]; exact hl
  -- no negative ray where the member sign is `−`
  have hneg : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature},
      placedSign (b₁.placement ++ b₂.placement) ℓ = false →
        (X.disjointUnion Y).rayRef k p = some (siteRay false ℓ q) → False :=
    fun {ℓ k p q} hσ hq => no_negativeRay_disjointUnion
      (fun hx => F₁.signNormalForm.2 ℓ (pX.loc.rayRef_siteRay hx).2
        ((s₁ ℓ (pX.loc.rayRef_siteRay hx).2).symm.trans hσ) X hX _ _ _ hx)
      (fun hy => F₂.signNormalForm.2 ℓ (pY.loc.rayRef_siteRay hy).2
        ((s₂ ℓ (pY.loc.rayRef_siteRay hy).2).symm.trans hσ) Y hY _ _ _ hy) hq
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (b₁.placement ++ b₂.placement)
  have hN₁ : ∀ ℓ, placedSites b₁.placement ℓ → ℓ.key < N := fun ℓ hl => hN ℓ (by
    rw [placedSites_append]; exact .inl hl)
  have hN₂ : ∀ ℓ, placedSites b₂.placement ℓ → ℓ.key < N := fun ℓ hl => hN ℓ (by
    rw [placedSites_append]; exact .inr hl)
  have hNn : ∀ ℓ, (Bracketing.node b₁ b₂).sites ℓ → ℓ.key < N := fun ℓ hl => by
    rw [Bracketing.sites_eq_placedSites] at hl
    exact hN ℓ hl
  have hΘ' : PlacedApart (Bracketing.node b₁ b₂).placement := hΘ
  -- the star partition of `X ⊎ Y` is orthogonal to the witness family of `node b₁ b₂`
  have hPo : Orth N (Bracketing.node b₁ b₂).wit (starPartition (X.disjointUnion Y)
      fun ℓ => !placedSign (b₁.placement ++ b₂.placement) ℓ) := by
    rw [starPartition_disjointUnion,
      starPartition_congr pX.loc (s := fun ℓ => !placedSign (b₁.placement ++ b₂.placement) ℓ)
        (s' := fun ℓ => !placedSign b₁.placement ℓ) (fun ℓ hl => by rw [s₁ ℓ hl]),
      starPartition_congr pY.loc (s := fun ℓ => !placedSign (b₁.placement ++ b₂.placement) ℓ)
        (s' := fun ℓ => !placedSign b₂.placement ℓ) (fun ℓ hl => by rw [s₂ ℓ hl])]
    refine union_orth_fuseFamily (Bracketing.sites_apart hΘ')
      (b₁.onSites_wit (placedApart_append_left hΘ))
      (b₂.onSites_wit (placedApart_append_right hΘ)) (fun ℓ hl => hNn ℓ hl)
      (isPart_starPartition ⟨pX.uniq⟩) (isPart_starPartition ⟨pY.uniq⟩) (fun ℓ hl => ?_)
      (fun ℓ hl => ?_) (F₁.starPartition_orth hN₁ hX) (F₂.starPartition_orth hN₂ hY)
    · rw [sites₁]; exact pX.loc.mem_of_starPartition hl
    · rw [sites₂]; exact pY.loc.mem_of_starPartition hl
  -- the member's star partition is orthogonal to the dual witness family of `node b₁ b₂`
  have hQo : Orth N (Bracketing.node b₁ b₂).witDual
      (starPartition Φ (placedSign (b₁.placement ++ b₂.placement))) := fun W hW =>
    placed_starPartition_orth hΘ hneΘ hN h W (dualWitFamily_of_witDual (Bracketing.node b₁ b₂) hW)
  have hmem : ∀ ℓ, starPartition Φ (placedSign (b₁.placement ++ b₂.placement)) ℓ ℓ →
      (Bracketing.node b₁ b₂).sites ℓ := fun ℓ hl => by
    rw [Bracketing.sites_eq_placedSites]
    exact h.1.2.mem_of_starPartition hl
  have hPmem : ∀ ℓ, starPartition (X.disjointUnion Y)
      (fun ℓ => !placedSign (b₁.placement ++ b₂.placement) ℓ) ℓ ℓ →
      (Bracketing.node b₁ b₂).sites ℓ := fun ℓ hl => by
    rw [Bracketing.sites_eq_placedSites]
    exact pB.loc.mem_of_starPartition hl
  have t := Bracketing.partition_tree_node hΘ' hNn (isPart_starPartition ⟨pB.uniq⟩)
    (isPart_starPartition ⟨fun e₁ e₂ => placed_memberSign_unique hΘ h e₁ e₂⟩) hPmem hmem hPo hQo
  exact dependencyAcyclic_of_tree hΘ h pB hneg hN t

/-- **G3 with a test of the first block**: for a test `t₁` of `Θ₁` and a closure member `u₂` of
`Θ₂`, `Φ ⊎ (t₁ ⊎ u₂)` is acyclic. The test is a closure member of its own block
(`mem_neg_neg`). -/
theorem dependencyAcyclic_test_closure {b₁ b₂ : Bracketing} (hΘ : PlacedApart (Θ₁ ++ Θ₂))
    (F₁ : PlacedBlockFacts Θ₁ b₁) (F₂ : PlacedBlockFacts Θ₂ b₂)
    {Φ t₁ u₂ : RawConstellation signature} (h : placed (Θ₁ ++ Θ₂) Φ) (ht₁ : placedTests Θ₁ t₁)
    (hu₂ : neg (placedSites Θ₂) (placed Θ₂) u₂) :
    DependencyAcyclic (Φ.disjointUnion (t₁.disjointUnion u₂)) selectStable :=
  let ⟨_, hN⟩ := SitePartition.placed_keys_bounded Θ₁
  dependencyAcyclic_blocks hΘ F₁ F₂ h
    (mem_neg_neg (placedTests_facts Θ₁ (placedApart_append_left hΘ) hN ht₁).2.1 ht₁) hu₂

end Acyclic

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
