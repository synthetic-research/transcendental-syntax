import Probe.SequentStarPartition
import Probe.RelocParGluing

/-!
# Probe (research only, #58 C3): the partition theorem for placements

Stage A1 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`), its
partition half. The library's partition theorem (`SitePartition.partition_tree`) is indexed by a
formula at an address. Here it is extended to an apart placement `Θ` of any number of formulas,
with no relocation: a test partition of `Θ` (`TestFamily`, a union of partitions in `W(Cᵢ)^⊥`) and
a partition orthogonal to the unions of witness partitions of the duals (`DualWitFamily`, stage 7)
are orthogonal, if not both empty (`placed_partition_tree`).

- The induction on the placement. For `(C, w) :: Θ'` with `Θ'` nonempty, `P = P₁ ∪ P'`:
  - (a) for each `W₁ ∈ W(C^⊥)`, lemma 3 (`tree_compose`) contracts `W₁` out of `G(Q, W' ∪ W₁)` for
    every `W'` of `Θ'`'s family, so `Q ∘ W₁` is orthogonal to that family;
  - (b) the statement for `Θ'` makes `P'` and `Q ∘ W₁` orthogonal;
  - (c) lemma 3 (`tree_of_compose`) restores `G(Q, P' ∪ W₁)`;
  - (d) lemma 3 contracts `P'` instead, so `Q ∘ P'` is in `W(C^⊥)^⊥`;
  - (e) the partition theorem for `C` makes `P₁` and `Q ∘ P'` orthogonal;
  - (f) lemma 3 restores `G(Q, P₁ ∪ P')`.
  One formula is the partition theorem.
- Nonemptiness is asked only for one formula: from two on, the contractions have sites (`NoEmpty`),
  and a partition orthogonal to the family has one (`exists_site_of_orth_dualWitFamily`, from track
  B's `exists_site_of_orth_unionFamily`); so the two-block form needs none
  (`placed_partition_tree_append`).
- Test partitions of `Θ₁` and `Θ₂` make one of `Θ₁ ++ Θ₂` (`testFamily_union`, the converse of the
  library's `testFamily_append`).

Scope: partitions only (the library's `SitePartition`, with track B's gluing), for placements at
pairwise apart addresses (`PlacedApart`), `N` bounding the keys of their sites.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar
open SitePartition (Part IsPart Tree Orth Wit Dom TestFamily Forest NoEmpty Setting comp
  partition_tree tree_compose tree_of_compose isPart_comp wit_basic wit_nonempty isPart_union
  testFamily_basic)
open SitePartition.RelocPar (OnSites onSites_wit exists_site_of_orth_unionFamily)
open ProbeFormulaAssociativity (DualWitFamily exists_dualWitFamily exists_placedSites_of_ne_nil)

/-! ## The family of witness partitions of the duals -/

section Family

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

/-- **A member of the family of a nonempty placement has a site.** -/
theorem exists_site_of_dualWitFamily {Θ : Placement} (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {W : Part}
    (hW : DualWitFamily Θ W) : ∃ ℓ, W ℓ ℓ :=
  let ⟨ℓ, hℓ⟩ := exists_placedSites_of_ne_nil hne
  ⟨ℓ, (dualWitFamily_basic hΘ hW).2.2 ℓ hℓ⟩

/-- **A partition orthogonal to the family of two formulas or more has a site** (track B's
`exists_site_of_orth_unionFamily`): no block of a member of the family joins two formulas. -/
theorem exists_site_of_orth_dualWitFamily {N : Nat} {C : Formula} {w : SequentVertex}
    {Θ : Placement} (hΘ : PlacedApart ((C, w) :: Θ)) (hne : Θ ≠ []) {Q : Part} (hQ : IsPart Q)
    (ho : Orth N (DualWitFamily ((C, w) :: Θ)) Q) : ∃ ℓ, Q ℓ ℓ := by
  obtain ⟨W₁, h₁⟩ := wit_nonempty C.dual w
  obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
  obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty C.dual w
  obtain ⟨y, hy⟩ := exists_site_of_dualWitFamily hΘ.tail hne h₂
  have hap : Apart (formulaSites C.dual w) (placedSites Θ) := by
    rw [SitePartition.sites_dual]
    exact formulaSites_apart_placed hΘ.head
  exact exists_site_of_orth_unionFamily hap (onSites_wit C.dual w)
    (fun W h => ⟨(dualWitFamily_basic hΘ.tail h).1, (dualWitFamily_basic hΘ.tail h).2.1⟩) h₁ h₂
    ((wit_basic h₁).2.2 x hx) hy hQ fun W hW => ho W hW

end Family

/-! ## The partition theorem for a placement -/

section PlacementTree

/-- **The partition theorem for placements.** For an apart placement `Θ`, with `N` bounding the keys
of its sites, a test partition `P` of `Θ` and a partition `Q` of its sites orthogonal to the unions
of witness partitions of the duals of its formulas, not both empty, are orthogonal: their bipartite
incidence multigraph is a tree. -/
theorem placed_partition_tree {N : Nat} : ∀ {Θ : Placement}, PlacedApart Θ →
    (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → ∀ {P Q : Part}, TestFamily N Θ P → IsPart Q →
      (∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ) → Orth N (DualWitFamily Θ) Q → (∃ ℓ, Dom P Q ℓ) →
        Tree N P Q
  | [], _, _, P, _, hP, _, _, hQo, _ => by
      change P = SitePartition.empty at hP
      subst hP
      exact hQo _ rfl
  | [(C, w)], hΘ, hN, P, Q, ⟨P₁, P₂, p₁, d₁, o₁, hP₂, e⟩, hQ, hQd, hQo, hne => by
      change P₂ = SitePartition.empty at hP₂
      subst hP₂ e
      rw [SitePartition.union_empty] at hne ⊢
      refine partition_tree (fun ℓ h => hN ℓ ⟨_, List.mem_singleton_self _, h⟩) p₁ hQ d₁
        (fun ℓ h => ?_) o₁ (fun W hW => ?_) hne
      · obtain ⟨c, hc, h'⟩ := hQd ℓ h
        rw [List.mem_singleton] at hc
        subst hc
        exact h'
      · have t := hQo _ ⟨W, SitePartition.empty, hW, rfl, rfl⟩
        rwa [SitePartition.union_empty] at t
  | (C, w) :: c' :: Θ', hΘ, hN, P, Q, ⟨P₁, P', p₁, d₁, o₁, hP', e⟩, hQ, hQd, hQo, _ => by
      subst e
      have hap : Apart (formulaSites C w) (placedSites (c' :: Θ')) :=
        formulaSites_apart_placed hΘ.head
      have hsites : ∀ ℓ, Q ℓ ℓ → formulaSites C w ℓ ∨ placedSites (c' :: Θ') ℓ := fun ℓ h => by
        have := hQd ℓ h
        rwa [placedSites_cons] at this
      have hN₁ : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N := fun ℓ h =>
        hN ℓ ⟨_, List.mem_cons_self, h⟩
      have hN' : ∀ ℓ, placedSites (c' :: Θ') ℓ → ℓ.key < N := fun ℓ h =>
        hN ℓ (placedSites_mono (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)
      have hQN : ∀ ℓ, Q ℓ ℓ → ℓ.key < N := fun ℓ h => (hsites ℓ h).elim (hN₁ ℓ) (hN' ℓ)
      obtain ⟨p', d'⟩ := testFamily_basic hP' hΘ.tail
      have hW : ∀ {W₁ : Part}, Wit C.dual w W₁ →
          IsPart W₁ ∧ (∀ ℓ, W₁ ℓ ℓ → formulaSites C w ℓ) ∧ ∃ x, W₁ x x := fun {W₁} h₁ => by
        obtain ⟨q₁, d₁', c₁⟩ := wit_basic h₁
        rw [SitePartition.sites_dual] at d₁' c₁
        obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty C w
        exact ⟨q₁, d₁', x, c₁ x hx⟩
      have hNP : ∀ ℓ, Dom Q P' ℓ → ℓ.key < N := fun ℓ h => h.elim (hQN ℓ) (fun h => hN' ℓ (d' ℓ h))
      -- (a)–(c): `Q` is orthogonal to `P' ∪ W₁`, and has a site of `Θ'`
      have hc : ∀ W₁, Wit C.dual w W₁ → Tree N Q (SitePartition.union P' W₁) ∧
          ∃ x, placedSites (c' :: Θ') x ∧ Q x x := fun W₁ h₁ => by
        obtain ⟨q₁, d₁', z, hz⟩ := hW h₁
        have hNW : ∀ ℓ, Dom Q W₁ ℓ → ℓ.key < N := fun ℓ h =>
          h.elim (hQN ℓ) (fun h => hN₁ ℓ (d₁' ℓ h))
        have ha : ∀ W', DualWitFamily (c' :: Θ') W' → Forest N Q W₁ ∧
            NoEmpty Q W₁ (placedSites (c' :: Θ')) ∧
              Tree N (comp Q W₁ (placedSites (c' :: Θ'))) W' := fun W' hW' => by
          obtain ⟨pW', dW', cW'⟩ := dualWitFamily_basic hΘ.tail hW'
          have S : Setting (placedSites (c' :: Θ')) Q W' W₁ :=
            ⟨hQ, pW', q₁, dW', fun ℓ h h' => hap ℓ (d₁' ℓ h) h'⟩
          have ht : Tree N Q (SitePartition.union W' W₁) := by
            rw [SitePartition.union_comm]
            exact (hQo _ ⟨W₁, W', h₁, hW', rfl⟩).symm
          obtain ⟨y, hy⟩ := exists_placedSites_of_ne_nil (List.cons_ne_nil c' Θ')
          exact tree_compose S hNW ht ⟨y, .inl (cW' y hy)⟩
        obtain ⟨W₀, hW₀⟩ := exists_dualWitFamily (c' :: Θ')
        obtain ⟨hf, hne, -⟩ := ha W₀ hW₀
        obtain ⟨x, hxL, hxQ, -⟩ := hne z (.inr hz)
        have hb := placed_partition_tree hΘ.tail hN' hP' (isPart_comp hQ q₁) (fun ℓ h => h.1)
          (fun W' hW' => (ha W' hW').2.2.symm) ⟨x, .inr ⟨hxL, hxQ, hxL, hxQ, .left hxQ⟩⟩
        have S : Setting (placedSites (c' :: Θ')) Q P' W₁ :=
          ⟨hQ, p', q₁, d', fun ℓ h h' => hap ℓ (d₁' ℓ h) h'⟩
        exact ⟨tree_of_compose S hNW hf hne hb.symm, x, hxL, hxQ⟩
      -- (d): `Q ∘ P'` is orthogonal to the witness partitions of `C^⊥`
      have hd : ∀ W₁, Wit C.dual w W₁ → Forest N Q P' ∧ NoEmpty Q P' (formulaSites C w) ∧
          Tree N (comp Q P' (formulaSites C w)) W₁ := fun W₁ h₁ => by
        obtain ⟨q₁, d₁', z, hz⟩ := hW h₁
        have S : Setting (formulaSites C w) Q W₁ P' :=
          ⟨hQ, q₁, p', d₁', fun ℓ h h' => hap ℓ h' (d' ℓ h)⟩
        have ht : Tree N Q (SitePartition.union W₁ P') := by
          rw [SitePartition.union_comm]
          exact (hc W₁ h₁).1
        exact tree_compose S hNP ht ⟨z, .inl hz⟩
      obtain ⟨W₀, h₀⟩ := wit_nonempty C.dual w
      obtain ⟨hf, hne, -⟩ := hd W₀ h₀
      obtain ⟨-, x, -, hxQ⟩ := hc W₀ h₀
      obtain ⟨y, hyL, hyQ, -⟩ := hne x (.inl hxQ)
      -- (e), (f)
      have he := partition_tree hN₁ p₁ (isPart_comp hQ p') d₁ (fun ℓ h => h.1) o₁
        (fun W₁ h₁ => (hd W₁ h₁).2.2.symm) ⟨y, .inr ⟨hyL, hyQ, hyL, hyQ, .left hyQ⟩⟩
      have S : Setting (formulaSites C w) Q P₁ P' :=
        ⟨hQ, p₁, p', d₁, fun ℓ h h' => hap ℓ h' (d' ℓ h)⟩
      exact (tree_of_compose S hNP hf hne he.symm).symm

/-- **The partition theorem for two blocks of a placement**, with no nonemptiness: a partition
orthogonal to the family of `Θ₁ ++ Θ₂` has a site. -/
theorem placed_partition_tree_append {N : Nat} {Θ₁ Θ₂ : Placement} (h₁ : Θ₁ ≠ [])
    (h₂ : Θ₂ ≠ []) (hΘ : PlacedApart (Θ₁ ++ Θ₂))
    (hN : ∀ ℓ, placedSites (Θ₁ ++ Θ₂) ℓ → ℓ.key < N) {P Q : Part}
    (hP : TestFamily N (Θ₁ ++ Θ₂) P) (hQ : IsPart Q)
    (hQd : ∀ ℓ, Q ℓ ℓ → placedSites (Θ₁ ++ Θ₂) ℓ) (hQo : Orth N (DualWitFamily (Θ₁ ++ Θ₂)) Q) :
    Tree N P Q := by
  obtain ⟨⟨C, w⟩, Θ, rfl⟩ := List.exists_cons_of_ne_nil h₁
  have hne : Θ ++ Θ₂ ≠ [] := fun e => h₂ (List.append_eq_nil_iff.mp e).2
  obtain ⟨ℓ, hℓ⟩ := exists_site_of_orth_dualWitFamily hΘ hne hQ hQo
  exact placed_partition_tree hΘ hN hP hQ hQd hQo ⟨ℓ, .inr hℓ⟩

end PlacementTree

/-! ## Test partitions of two blocks -/

section Union

/-- **Test partitions of `Θ₁` and `Θ₂` make one of `Θ₁ ++ Θ₂`** (the converse of the library's
`testFamily_append`). -/
theorem testFamily_union {N : Nat} : ∀ (Θ₁ Θ₂ : Placement) {P₁ P₂ : Part}, TestFamily N Θ₁ P₁ →
    TestFamily N Θ₂ P₂ → TestFamily N (Θ₁ ++ Θ₂) (SitePartition.union P₁ P₂)
  | [], _, _, _, h₁, h₂ => by
      change _ = SitePartition.empty at h₁
      subst h₁
      rwa [SitePartition.empty_union]
  | (C, w) :: Θ₁, Θ₂, _, _, ⟨Q, R, pQ, dQ, oQ, hR, e⟩, h₂ => by
      subst e
      exact ⟨Q, SitePartition.union R _, pQ, dQ, oQ, testFamily_union Θ₁ Θ₂ hR h₂,
        SitePartition.union_assoc Q R _⟩

end Union

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
