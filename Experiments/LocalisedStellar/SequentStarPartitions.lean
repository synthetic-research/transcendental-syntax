import Experiments.LocalisedStellar.Placements
import Experiments.LocalisedStellar.SequentMembers

/-!
# The localised stellar model: the star partitions of the members of sequents

The star partition of a member of a sequent, for the member signs, in the localised stellar model
((V0) in #58, C3): every star of the member holds a site, and the partition is orthogonal to the
unions of witness partitions of the duals of the sequent's formulas. The statements are for the
members of every apart nonempty placement (`placed Θ`, `PlacedApart Θ`, `Θ ≠ []`), so for every
member of `⟦⊢ Γ⟧ᵒ`, `Γ ≠ []`, at the root placement. They are the members' side of
`LocalisedStellar.StarPartitions`, at placements: for one formula, `member_facts`. Like the rest of
the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `Φ` be a member of `placed Θ`, `Θ` apart and nonempty.
- *Every star holds a site* (`placed_holdsSite`): every star of `Φ` has a ray of the member sign
  `placedSign Θ ℓ` at some site `ℓ`.
- *The family* (`DualWitFamily Θ`): the unions `⋃ᵢ Wᵢ` of one witness partition `Wᵢ ∈ W(Cᵢ^⊥)` at
  `wᵢ` for each formula `(Cᵢ, wᵢ)` of `Θ`, ending with the empty partition, as the library's
  `SitePartition.TestFamily`, of unions of test partitions, ends. Its members are partitions of
  exactly the placement's sites (`dualWitFamily_basic`, `Θ` apart), and it is inhabited for every
  placement (`exists_dualWitFamily`), so the orthogonality below is not vacuous.
- *Its members are realised* (`exists_placedTests_genericSide_of_dualWitFamily`): each is the star
  partition, for the test signs, of a generic test of the placement.
- *The orthogonality* (`placed_starPartition_orth`): for every `N` bounding the keys of the sites of
  `Θ`, the star partition of `Φ` for the member signs is orthogonal to every member of the family,
  `Orth N (DualWitFamily Θ) (starPartition Φ (placedSign Θ))`.

**The proof** (#58 issuecomment-7124715434, §4, and issuecomment-7127004433).
- *Held sites.* The generic adapted test `G` of the placement has a ray of the test sign at every
  site, and `Φ`, a test side for the test signs (`placed_testSide`), is orthogonal to it, so `G ⊎ Φ`
  is connected (`GenericSide.frame_tree`). As `Θ` has a site, `G` has a star; every star of `Φ` is
  reached from it and so has a link, and a link of the frame joins a ray of `G`, of the test sign,
  to a ray of `Φ` of the member sign: `Φ` has no link inside it.
- *Realisation.* Each `Wᵢ` is the star partition of a generic member of `Cᵢ^⊥`
  (`exists_formulaWitness_starPartition`), which is a test of `Cᵢ` (`interp_dual`); their union,
  with `∅`, is a generic test of the placement.
- *Orthogonality.* `G ⊎ Φ` is a tree and is site-matched (`GenericSide.siteMatched`), so the tree
  goes up to the partitions (`SiteMatched.forest`, `SiteMatched.connected`), and `G`'s ray at a site
  of the placement gives the vertex that `Tree` asks.

**The key bound.** As in `LocalisedStellar.StarPartitions`, `placed_starPartition_orth` keeps
`ℓ.key < N` explicit for the placement's sites (`SitePartition.placed_keys_bounded` gives such an
`N` for every placement): below the keys the incidence constellation loses links
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`, which the model's
modules do not import).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the dependency graph of the library's ray-injective execution, its acyclicity and its
  reach, through `GenericSide.frame_tree` and the site-matched unions.
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula, in the
  generic members that realise the witness partitions (`interp_dual`).
- Item 9: the n-ary interpretation of placements, and their tests.
Items 3 and 10 (the selection and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probes, under their names.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. Orthogonality of partitions is
`PartitionOrthogonality`'s, on partial partitions. The star partitions of the members lie in the
orthogonal of the family; the converse, that every partition there is a member's, is not claimed. No
most general unifiers (`hMGU`) are used.

`Θ ≠ []` cannot be dropped. The interpretation of the empty sequent holds the constellation with one
star and no ray: its star holds no site, and its star partition, the empty one, is not orthogonal to
the empty partition, the one member of the empty placement's family. The probes'
`sequent_nil_star_holds_no_site` and `not_orth_dualWitFamily_nil` show it; they are not promoted.

**Not here.** The partition theorem for placements, that a union of test partitions of the formulas
of `Θ` and a partition orthogonal to the family make a tree, and what it gives for the union of a
member and a test, which are in `LocalisedStellar.PlacementTrees` (for one formula,
`SitePartition.partition_tree` and `member_test_tree`). Statements of the research probes
`Probe/SequentHoldsSite.lean`, `Probe/SequentStarPartition.lean` and `Probe/BlockPartitions.lean`
(its `dualWitFamily_basic`), but for their sequent forms, which are those here at
`rootPlacement Γ 0` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Orth Wit wit_basic isPart_union)

/-! ## Every star of a member holds a site -/

section HoldsSite

/-- **Every star of a member of an apart nonempty placement holds a ray of the member sign.** It
reaches a star of the generic adapted test (`GenericSide.frame_tree`), so it has a link, and a
member's links are at its member-sign rays. The placement form of `tests_holdsSite`, on the members'
side. -/
theorem placed_holdsSite {Θ : Placement} (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    {Φ : RawConstellation signature} (h : placed Θ Φ) {k : Nat} (hk : (Φ k).isSome) :
    ∃ ℓ, HoldsSite Φ (placedSign Θ) k ℓ := by
  obtain ⟨gG, -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ hΘ
  have hpre := placed_testSide hΘ h
  obtain ⟨-, hreach⟩ :=
    gG.frame_tree hpre (h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) Θ))
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_placedSites_of_ne_nil hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  obtain ⟨i, r, s', hd⟩ := exists_linked_of_linkReach
    (hreach ⟨2 * g, by simpa only [RawConstellation.disjointUnion_even] using
      RawConstellation.isSome_of_rayRef hgq⟩
      ⟨2 * k + 1, by simpa only [RawConstellation.disjointUnion_odd] using hk⟩)
    (by simp only; omega)
  rcases frameLink_of_linkedRefs gG.vehicleSide hpre (a := (i, r.index.val))
      (b := (2 * k + 1, s'.index.val)) ⟨_, _, r.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, -⟩ := e
    obtain rfl : k₂ = k := by omega
    exact ⟨ℓ, p₂, t₁, by simpa only [Bool.not_not] using h2⟩
  · simp only [Prod.mk.injEq] at e
    omega

end HoldsSite

/-! ## The witness partitions of the duals of a placement's formulas -/

section Family

/-- **The unions of witness partitions of the duals of a placement's formulas**: one partition
`Wᵢ ∈ W(Cᵢ^⊥)` at `wᵢ` for each formula `(Cᵢ, wᵢ)`, ending with the empty partition. -/
def DualWitFamily : Placement → Part → Prop
  | [] => fun W => W = SitePartition.empty
  | (C, w) :: Θ => fun W =>
      ∃ W₁ W₂, Wit C.dual w W₁ ∧ DualWitFamily Θ W₂ ∧ W = SitePartition.union W₁ W₂

/-- **The family is inhabited**, for every placement: every formula has a witness partition
(`SitePartition.wit_nonempty`). -/
theorem exists_dualWitFamily : ∀ Θ : Placement, ∃ W, DualWitFamily Θ W
  | [] => ⟨SitePartition.empty, rfl⟩
  | (C, w) :: Θ => by
      obtain ⟨W₁, h₁⟩ := SitePartition.wit_nonempty C.dual w
      obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
      exact ⟨_, W₁, W₂, h₁, h₂, rfl⟩

/-- **A member of the family is a partition of exactly the placement's sites.** -/
theorem dualWitFamily_basic : ∀ {Θ : Placement}, PlacedApart Θ → ∀ {W : Part},
    DualWitFamily Θ W → IsPart W ∧ (∀ ℓ, W ℓ ℓ → placedSites Θ ℓ) ∧
      ∀ ℓ, placedSites Θ ℓ → W ℓ ℓ
  | [], _, _, h => by
      change _ = SitePartition.empty at h
      subst h
      exact ⟨SitePartition.isPart_empty, fun _ h => h.elim, fun _ ⟨_, hc, _⟩ => by cases hc⟩
  | (C, w) :: Θ, hΘ, _, ⟨W₁, W₂, h₁, h₂, e⟩ => by
      subst e
      obtain ⟨p₁, d₁, c₁⟩ := wit_basic h₁
      rw [SitePartition.sites_dual] at d₁ c₁
      obtain ⟨p₂, d₂, c₂⟩ := dualWitFamily_basic hΘ.tail h₂
      refine ⟨isPart_union p₁ p₂ fun ℓ h h' =>
          formulaSites_apart_placed hΘ.head ℓ (d₁ ℓ h) (d₂ ℓ h'), fun ℓ h => ?_, fun ℓ h => ?_⟩
      · rw [placedSites_cons]
        exact h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr (d₂ ℓ h))
      · rw [placedSites_cons] at h
        exact h.elim (fun h => .inl (c₁ ℓ h)) (fun h => .inr (c₂ ℓ h))

/-- **Every member of the family is the star partition of a generic test of the placement**, for the
test signs. -/
theorem exists_placedTests_genericSide_of_dualWitFamily : ∀ (Θ : Placement), PlacedApart Θ →
    ∀ {W : Part}, DualWitFamily Θ W →
      ∃ G : RawConstellation signature, placedTests Θ G ∧
        GenericSide G (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
        starPartition G (fun ℓ => !placedSign Θ ℓ) = W
  | [], h, _, hW => by
      change _ = SitePartition.empty at hW
      subst hW
      exact ⟨emptyConstellation signature, rfl,
        (placedAdaptedTest_sides (fun _ => false) [] h).1, starPartition_empty _⟩
  | (C, w) :: Θ, h, _, ⟨W₁, W₂, h₁, h₂, e⟩ => by
      subst e
      obtain ⟨G₂, m₂, g₂, e₂⟩ := exists_placedTests_genericSide_of_dualWitFamily Θ h.tail h₂
      obtain ⟨G₁, hw₁, e₁⟩ :=
        exists_formulaWitness_starPartition C.dual w (hasLeafSigns_dual C w) h₁
      obtain ⟨m₁, g₁⟩ :=
        (interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).generic hw₁
      rw [interp_dual] at m₁
      rw [formulaSites_dual] at g₁
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → (!leafSign C w ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      refine ⟨G₁.disjointUnion G₂, ⟨G₁, G₂, m₁, m₂, rfl⟩, ?_, ?_⟩
      · rw [placedSites_cons]
        exact (g₁.congr s₁).union (g₂.congr s') apart
      · rw [starPartition_disjointUnion,
          starPartition_congr m₁.1.2 (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ)
            (s' := fun ℓ => !leafSign C w ℓ) (fun ℓ hℓ => (s₁ ℓ hℓ).symm),
          starPartition_congr (placedTests_located Θ m₂)
            (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ) (s' := fun ℓ => !placedSign Θ ℓ)
            (fun ℓ hℓ => (s' ℓ hℓ).symm), e₁, e₂]

end Family

/-! ## The member's star partition is orthogonal to the family -/

section Orthogonal

/-- **The star partition of a member is orthogonal to the family.** For an apart nonempty placement
`Θ` and every `N` bounding the keys of its sites, the star partition of a member of `placed Θ`, for
the member signs, is orthogonal to every union of witness partitions of the duals of the formulas of
`Θ`. Below the keys the incidence constellation loses links
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`). -/
theorem placed_starPartition_orth {Θ : Placement} (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : Orth N (DualWitFamily Θ) (starPartition Φ (placedSign Θ)) := by
  intro W hW
  obtain ⟨G, mG, gG, e⟩ := exists_placedTests_genericSide_of_dualWitFamily Θ hΘ hW
  have hpre := placed_testSide hΘ h
  obtain ⟨hac, hreach⟩ := gG.frame_tree hpre (h.2 G mG)
  have H := gG.siteMatched hpre hN
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_placedSites_of_ne_nil hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  have hP : starPartition Φ (fun ℓ => !(fun ℓ => !placedSign Θ ℓ) ℓ) =
      starPartition Φ (placedSign Θ) := by
    simp only [Bool.not_not]
  rw [← e, ← hP]
  exact ⟨H.forest hac, H.connected hreach, ⟨ℓ₀, .inl (starPartition_self ⟨q, .var v, hgq⟩)⟩⟩

end Orthogonal

end TranscendentalSyntax.MLL.LocalisedStellar
