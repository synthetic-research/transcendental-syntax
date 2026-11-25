import TranscendentalSyntax.PartitionOrthogonality

/-!
# The count of a tree of two partitions

`PartitionOrthogonality` reads the bipartite incidence multigraph `G(P, Q)` of two partial
partitions of sites through an incidence constellation (`incidence`): `Tree N P Q` is the
acyclicity of its dependency graph (`Forest`), connectivity through blocks, and a vertex. Here is
the count of a tree, for partitions of sites whose keys are below `N` (`tree_count`):

  `#(dom P ∩ dom Q) + 1 = #blocks(P) + #blocks(Q)`.

- *Counting* (`keyCount`, `siteCount`): sites by their keys below `N`. *Blocks* (`blockCount`), by
  their representatives (`Rep`), the sites of least key, which exist (`exists_rep`) and are unique
  (`rep_unique`); the counts of a partition without one site (`blockCount_without_alone`,
  `blockCount_without_other`). The count of a tree does not use the following, which the member
  count and variable pairing of the localised stellar model use (`LocalisedStellar.MemberCount`,
  `LocalisedStellar.VariablePairing`, layer 15a of #58's promotion): the counts of a union, a single
  block and a fusion (`blockCount_union`, `blockCount_single`, `blockCount_fuse`, through
  `rep_union_iff` and `rep_fuse_iff`); the counts along a map, monotone (`keyCount_mono`,
  `siteCount_mono`) and along an injective map (`keyCount_image`, `siteCount_image`), and the keys
  below a bound (`keyCount_lt`); and the blocks of two sites or more (`blockCount_two`).
- *Removal*: a forest stays one when sites leave their blocks (`forest_mono`, through
  `acyclic_map`); connectivity passes along a map that reroutes the removed site
  (`connected_reroute`).
- *No leaf, a cycle* (`not_forest_of_leafless`): when every site is in both domains and every block
  has at least two sites, the walk that leaves each block by another site than it came in by does
  not go back, and its sites repeat (`exists_repeat`, the pigeonhole principle): a closed walk.
- *The induction* (`tree_count`, on the number of sites): a site in one domain only is removed with
  no change to the counts, or is the whole tree (`pendant_step`); with every site in both domains, a
  site alone in its block is removed with its block and one link, or is the whole tree
  (`leaf_step`); otherwise there is a cycle.

Only `Tree`'s own acyclicity is used; that it agrees with "no cycle" in the usual sense of graphs is
still not formalised, as the header of `PartitionOrthogonality` says.

**Its place.** Public theory (role P) in the main library: syntax and combinatorics with no
semantics, about the partitions of `PartitionOrthogonality` (#58, C3), which the localised stellar
model's member count uses (layer 15a of #58's promotion, in `Experiments`). The identity is the
classical count of a tree, one more vertex than edges; what is new is its form for partial
partitions and the Lean proof. No `hMGU`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryTreeCount.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same file at
`research/c3-v0-multiplicative` 97f7640), unchanged but for the namespace: the partitions' own,
`TranscendentalSyntax.MLL.SitePartition`, for the probe's
`TranscendentalSyntax.MLL.ProbeMultiplicative`. The counts of a union, a single block and a fusion
came with layer 15a, and so did the counts along maps and the blocks of two sites, from
`Probe/PolycategoryPairing.lean` and, for `keyCount_image`, `Probe/PolycategoryMemberCount.lean`, of
the same branch, unchanged but for the namespace. `blockCount_empty`, which needs the empty
partition of `DerivationPartitions`, is in `LocalisedStellar.MemberCount`, its one user, so that
this module keeps its one import. Not ported, as no promoted result uses them: `keyCount_zero`,
`siteCount_false`, `blockCount_congr` and `rep_of_mem`.
-/

namespace TranscendentalSyntax.MLL.SitePartition

open SourceStellar

open Classical

/-! ## Counting keys and sites -/

section Counting

/-- **The number of keys below `N` with a property.** -/
noncomputable def keyCount : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | n + 1, S => keyCount n S + if S n then 1 else 0

theorem ite_one_pos {p : Prop} (h : p) : (if p then 1 else 0 : Nat) = 1 := by simp [h]

theorem ite_one_neg {p : Prop} (h : ¬ p) : (if p then 1 else 0 : Nat) = 0 := by simp [h]

theorem keyCount_succ (n : Nat) (S : Nat → Prop) :
    keyCount (n + 1) S = keyCount n S + if S n then 1 else 0 := rfl

theorem keyCount_congr : ∀ {N : Nat} {S S' : Nat → Prop}, (∀ k, k < N → (S k ↔ S' k)) →
    keyCount N S = keyCount N S'
  | 0, _, _, _ => rfl
  | n + 1, S, S', h => by
      rw [keyCount_succ, keyCount_succ, keyCount_congr fun k hk => h k (by omega)]
      by_cases hs : S n
      · rw [ite_one_pos hs, ite_one_pos ((h n (by omega)).mp hs)]
      · rw [ite_one_neg hs, ite_one_neg fun h' => hs ((h n (by omega)).mpr h')]

theorem keyCount_or : ∀ {N : Nat} {S T : Nat → Prop}, (∀ k, k < N → S k → T k → False) →
    keyCount N (fun k => S k ∨ T k) = keyCount N S + keyCount N T
  | 0, _, _, _ => rfl
  | n + 1, S, T, h => by
      rw [keyCount_succ, keyCount_succ, keyCount_succ, keyCount_or fun k hk => h k (by omega)]
      by_cases hs : S n <;> by_cases ht : T n
      · exact (h n (by omega) hs ht).elim
      · rw [ite_one_pos (Or.inl hs), ite_one_pos hs, ite_one_neg ht]; omega
      · rw [ite_one_pos (Or.inr ht), ite_one_neg hs, ite_one_pos ht]; omega
      · rw [ite_one_neg (by rintro (h | h) <;> contradiction), ite_one_neg hs, ite_one_neg ht]
        omega

theorem keyCount_false : ∀ (N : Nat), keyCount N (fun _ => False) = 0
  | 0 => rfl
  | n + 1 => by rw [keyCount_succ, keyCount_false n, ite_one_neg not_false]

theorem keyCount_eq_zero {N : Nat} {S : Nat → Prop} (h : ∀ k, k < N → ¬ S k) :
    keyCount N S = 0 :=
  (keyCount_congr fun k hk => ⟨fun hs => h k hk hs, False.elim⟩).trans (keyCount_false N)

theorem keyCount_eq_one : ∀ {N c : Nat}, c < N → keyCount N (· = c) = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, h => by
      rw [keyCount_succ]
      by_cases e : n = c
      · subst e
        rw [keyCount_eq_zero fun k hk e => by omega, ite_one_pos rfl]
      · rw [keyCount_eq_one (by omega), ite_one_neg e]

theorem keyCount_mono : ∀ {N : Nat} {S T : Nat → Prop}, (∀ k, k < N → S k → T k) →
    keyCount N S ≤ keyCount N T
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, S, T, h => by
      rw [keyCount_succ, keyCount_succ]
      have := keyCount_mono (N := n) fun k hk => h k (by omega)
      by_cases hs : S n
      · rw [ite_one_pos hs, ite_one_pos (h n (by omega) hs)]
        omega
      · rw [ite_one_neg hs]
        split <;> omega

/-- **Keys below `n`.** -/
theorem keyCount_lt : ∀ {n m : Nat}, n ≤ m → keyCount n (· < m) = n
  | 0, _, _ => rfl
  | n + 1, m, h => by
      rw [keyCount_succ, keyCount_lt (by omega), ite_one_pos (show n < m by omega)]

/-- **Counting along an injective map**: the keys below `M` with `S`, sent injectively to keys below
`N`, are as many as their images. -/
theorem keyCount_image {M N : Nat} {S : Nat → Prop} {f : Nat → Nat}
    (hf : ∀ k, k < M → S k → f k < N)
    (hinj : ∀ k k', k < M → k' < M → S k → S k' → f k = f k' → k = k') :
    keyCount M S = keyCount N fun j => ∃ k, k < M ∧ S k ∧ f k = j := by
  induction M with
  | zero => exact (keyCount_eq_zero fun _ _ ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)).symm
  | succ M ih =>
      rw [keyCount_succ, ih (fun k hk => hf k (by omega))
        (fun k k' hk hk' => hinj k k' (by omega) (by omega))]
      by_cases hs : S M
      · have hfM : f M < N := hf M (by omega) hs
        have key : (keyCount N fun j => ∃ k, k < M + 1 ∧ S k ∧ f k = j) =
            keyCount N fun j => (∃ k, k < M ∧ S k ∧ f k = j) ∨ j = f M := by
          refine keyCount_congr fun j _ => ⟨fun ⟨k, hk, h, e⟩ => ?_, fun h => ?_⟩
          · by_cases hkM : k = M
            · subst hkM
              exact .inr e.symm
            · exact .inl ⟨k, by omega, h, e⟩
          · rcases h with ⟨k, hk, h, e⟩ | e
            · exact ⟨k, by omega, h, e⟩
            · exact ⟨M, by omega, hs, e.symm⟩
        rw [key, keyCount_or fun j _ ⟨k, hk, h, e⟩ e' =>
          absurd (hinj k M (by omega) (by omega) h hs (e.trans e')) (by omega),
          keyCount_eq_one hfM, ite_eq_left hs]
      · rw [ite_eq_right hs, Nat.add_zero]
        refine keyCount_congr fun j _ => ⟨fun ⟨k, hk, h, e⟩ => ⟨k, by omega, h, e⟩,
          fun ⟨k, hk, h, e⟩ => ⟨k, ?_, h, e⟩⟩
        by_cases hkM : k = M
        · exact absurd (hkM ▸ h) hs
        · omega

/-- **The number of sites with a property**, among the sites whose keys are below `N`. -/
noncomputable def siteCount (N : Nat) (A : StableSite → Prop) : Nat :=
  keyCount N fun k => ∃ x, A x ∧ x.key = k

theorem siteCount_congr {N : Nat} {A B : StableSite → Prop}
    (h : ∀ x, x.key < N → (A x ↔ B x)) : siteCount N A = siteCount N B :=
  keyCount_congr fun _ hk => ⟨fun ⟨x, hx, e⟩ => ⟨x, (h x (e ▸ hk)).mp hx, e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, (h x (e ▸ hk)).mpr hx, e⟩⟩

theorem siteCount_or {N : Nat} {A B : StableSite → Prop} (h : ∀ x, A x → B x → False) :
    siteCount N (fun x => A x ∨ B x) = siteCount N A + siteCount N B := by
  unfold siteCount
  rw [← keyCount_or fun k _ ⟨x, hx, e⟩ ⟨y, hy, e'⟩ => h x hx (by
    rw [StableSite.key_injective (e.trans e'.symm)]; exact hy)]
  exact keyCount_congr fun k _ => ⟨fun ⟨x, hx, e⟩ => hx.elim (fun h => .inl ⟨x, h, e⟩)
    (fun h => .inr ⟨x, h, e⟩), fun h => h.elim (fun ⟨x, h, e⟩ => ⟨x, .inl h, e⟩)
    (fun ⟨x, h, e⟩ => ⟨x, .inr h, e⟩)⟩

theorem siteCount_eq_zero {N : Nat} {A : StableSite → Prop} (h : ∀ x, x.key < N → ¬ A x) :
    siteCount N A = 0 :=
  keyCount_eq_zero fun _ hk ⟨x, hx, e⟩ => h x (e ▸ hk) hx

theorem siteCount_single {N : Nat} {ℓ : StableSite} (hℓ : ℓ.key < N) :
    siteCount N (· = ℓ) = 1 := by
  unfold siteCount
  rw [← keyCount_eq_one hℓ]
  exact keyCount_congr fun k _ => ⟨fun ⟨x, hx, e⟩ => by rw [← e, hx], fun e => ⟨ℓ, rfl, e.symm⟩⟩

/-- **One site less.** -/
theorem siteCount_erase {N : Nat} {A : StableSite → Prop} {ℓ : StableSite} (hA : A ℓ)
    (hℓ : ℓ.key < N) : siteCount N A = siteCount N (fun x => A x ∧ x ≠ ℓ) + 1 := by
  rw [← siteCount_single hℓ, ← siteCount_or fun x h h' => h.2 h']
  exact siteCount_congr fun x _ => ⟨fun h => by
    by_cases e : x = ℓ
    · exact .inr e
    · exact .inl ⟨h, e⟩, fun h => h.elim (fun h => h.1) (fun e => e ▸ hA)⟩

/-- **One site exchanged for another.** -/
theorem siteCount_swap {N : Nat} {A B : StableSite → Prop} {ℓ ℓ' : StableSite} (hA : A ℓ)
    (hB : B ℓ') (hℓ : ℓ.key < N) (hℓ' : ℓ'.key < N)
    (h : ∀ x, x ≠ ℓ → x ≠ ℓ' → (A x ↔ B x)) (hAℓ' : A ℓ' → ℓ' = ℓ) (hBℓ : B ℓ → ℓ = ℓ') :
    siteCount N A = siteCount N B := by
  rw [siteCount_erase hA hℓ, siteCount_erase hB hℓ']
  congr 1
  refine siteCount_congr fun x _ => ⟨fun ⟨hx, e⟩ => ⟨?_, ?_⟩, fun ⟨hx, e⟩ => ⟨?_, ?_⟩⟩
  · by_cases e' : x = ℓ'
    · exact absurd (hAℓ' (e' ▸ hx) ▸ e') e
    · exact (h x e e').mp hx
  · intro e'
    exact e (hAℓ' (e' ▸ hx) ▸ e')
  · by_cases e' : x = ℓ
    · exact absurd ((hBℓ (e' ▸ hx)).symm ▸ e') e
    · exact (h x e' e).mpr hx
  · intro e'
    exact e ((hBℓ (e' ▸ hx)).symm ▸ e')

theorem siteCount_mono {N : Nat} {A B : StableSite → Prop} (h : ∀ x, x.key < N → A x → B x) :
    siteCount N A ≤ siteCount N B :=
  keyCount_mono fun _ hk ⟨x, hx, e⟩ => ⟨x, h x (e ▸ hk) hx, e⟩

/-- **The image of an injective map has as many sites.** -/
theorem siteCount_image {N : Nat} {A : StableSite → Prop} {g : StableSite → StableSite}
    (hA : ∀ x, A x → x.key < N) (hg : ∀ x, A x → (g x).key < N)
    (hinj : ∀ x y, A x → A y → g x = g y → x = y) :
    siteCount N (fun y => ∃ x, A x ∧ g x = y) = siteCount N A := by
  unfold siteCount
  refine (keyCount_congr fun j _ => ⟨fun ⟨y, ⟨x, hx, e⟩, e'⟩ => ⟨x.key, hA x hx, ⟨x, hx, rfl⟩,
    by rw [siteOf_key, e, e']⟩, fun ⟨k, _, ⟨x, hx, e⟩, e'⟩ => ⟨g x, ⟨x, hx, rfl⟩,
    by rw [← e', ← e, siteOf_key]⟩⟩).trans
    (keyCount_image (S := fun k => ∃ x, A x ∧ x.key = k) (f := fun k => (g (siteOf k)).key)
      (fun k _ ⟨x, hx, e⟩ => by rw [← e, siteOf_key]; exact hg x hx)
      (fun k k' _ _ ⟨x, hx, e⟩ ⟨x', hx', e'⟩ hf => by
        rw [← e, ← e', siteOf_key, siteOf_key] at hf
        rw [← e, ← e', hinj x x' hx hx' (StableSite.key_injective hf)])).symm

end Counting

/-! ## The blocks of a partition, by their representatives -/

section Blocks

/-- **The representative of a block**: its site of least key. -/
def Rep (P : Part) (x : StableSite) : Prop := P x x ∧ ∀ y, P x y → x.key ≤ y.key

/-- **The number of blocks of `P`**, among the sites whose keys are below `N`. -/
noncomputable def blockCount (N : Nat) (P : Part) : Nat := siteCount N (Rep P)

variable {P Q : Part} {N : Nat}

/-- **Every block has a representative.** -/
theorem exists_rep (hP : IsPart P) {x : StableSite} (hx : P x x) : ∃ r, P x r ∧ Rep P r := by
  have key : ∀ n, ∀ y, P x y → y.key = n → ∃ r, P x r ∧ Rep P r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
        intro y hy e
        by_cases hr : ∀ z, P y z → y.key ≤ z.key
        · exact ⟨y, hy, hP.right hy, hr⟩
        · obtain ⟨z, hz, hlt⟩ : ∃ z, P y z ∧ z.key < y.key := by
            refine Classical.byContradiction fun hn => hr fun z hz => ?_
            exact Nat.le_of_not_lt fun hlt => hn ⟨z, hz, hlt⟩
          exact ih z.key (e ▸ hlt) z (hP.trans hy hz) rfl
  exact key x.key x hx rfl

/-- **A block has one representative.** -/
theorem rep_unique (hP : IsPart P) {r r' : StableSite} (hr : Rep P r) (hr' : Rep P r')
    (h : P r r') : r = r' :=
  StableSite.key_injective (Nat.le_antisymm (hr.2 r' h) (hr'.2 r (hP.symm h)))

/-- **The blocks of a union of partitions on apart domains.** -/
theorem blockCount_union (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q) :
    blockCount N (union P Q) = blockCount N P + blockCount N Q := by
  unfold blockCount
  rw [← siteCount_or fun x h h' => hPQ x h.1 h'.1]
  refine siteCount_congr fun x _ => ⟨fun ⟨hx, hm⟩ => ?_, fun h => ?_⟩
  · rcases hx with hx | hx
    · exact .inl ⟨hx, fun y hy => hm y (.inl hy)⟩
    · exact .inr ⟨hx, fun y hy => hm y (.inr hy)⟩
  · rcases h with ⟨hx, hm⟩ | ⟨hx, hm⟩
    · exact ⟨.inl hx, fun y hy => hy.elim (hm y) fun hy => (hPQ x hx (hQ.left hy)).elim⟩
    · exact ⟨.inr hx, fun y hy => hy.elim (fun hy => (hPQ x (hP.left hy) hx).elim) (hm y)⟩

/-- **One block.** -/
theorem blockCount_single {ℓ : StableSite} (hℓ : ℓ.key < N) : blockCount N (single ℓ) = 1 := by
  unfold blockCount
  rw [← siteCount_single hℓ]
  exact siteCount_congr fun x _ => ⟨fun ⟨h, _⟩ => h.1, fun e => ⟨⟨e, e⟩, fun y hy => by
    rw [hy.2, e]; exact Nat.le_refl _⟩⟩

/-- **The representatives of a union on apart domains** are those of the two partitions. -/
theorem rep_union_iff (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q) {x : StableSite} :
    Rep (union P Q) x ↔ Rep P x ∨ Rep Q x := by
  constructor
  · rintro ⟨hx, hm⟩
    rcases hx with hx | hx
    · exact .inl ⟨hx, fun y hy => hm y (.inl hy)⟩
    · exact .inr ⟨hx, fun y hy => hm y (.inr hy)⟩
  · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
    · exact ⟨.inl hx, fun y hy => hy.elim (hm y) fun hy => (hPQ x hx (hQ.left hy)).elim⟩
    · exact ⟨.inr hx, fun y hy => hy.elim (fun hy => (hPQ x (hP.left hy) hx).elim) (hm y)⟩

/-- **The representatives of a fusion**: those of the union, but for the one of the two fused
blocks with the greater key. -/
theorem rep_fuse_iff (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q) {a b r₁ r₂ : StableSite}
    (ar₁ : P a r₁) (hr₁ : Rep P r₁) (br₂ : Q b r₂) (hr₂ : Rep Q r₂) (hlt : r₁.key < r₂.key)
    {x : StableSite} : Rep (fuse P Q a b) x ↔ Rep (union P Q) x ∧ x ≠ r₂ := by
  rw [rep_union_iff hP hQ hPQ]
  constructor
  · rintro ⟨hx, hm⟩
    have hxx : P x x ∨ Q x x := by
      rcases hx with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl h
      · exact .inr h
      · exact (hPQ x (hP.left h) (hQ.left h')).elim
      · exact (hPQ x (hP.left h') (hQ.left h)).elim
    refine ⟨hxx.imp (fun hxP => ⟨hxP, fun y hy => hm y (.inl hy)⟩)
      (fun hxQ => ⟨hxQ, fun y hy => hm y (.inr (.inl hy))⟩), fun e => ?_⟩
    subst e
    have := hm r₁ (.inr (.inr (.inr ⟨hQ.symm br₂, hP.symm ar₁⟩)))
    omega
  · rintro ⟨h, hne⟩
    refine ⟨h.elim (fun h => .inl h.1) (fun h => .inr (.inl h.1)), fun y hy => ?_⟩
    rcases h with ⟨hxP, hm⟩ | ⟨hxQ, hm⟩
    · rcases hy with hy | hy | ⟨hxa, hyb⟩ | ⟨hxb, -⟩
      · exact hm y hy
      · exact (hPQ x hxP (hQ.left hy)).elim
      · -- `x` represents `a`'s block, so it is `r₁`, whose key is below `b`'s block's
        obtain rfl : x = r₁ := rep_unique hP ⟨hxP, hm⟩ hr₁ (hP.trans hxa ar₁)
        have := hr₂.2 y (hQ.trans (hQ.symm br₂) (hQ.symm hyb))
        omega
      · exact (hPQ x hxP (hQ.left hxb)).elim
    · rcases hy with hy | hy | ⟨hxa, -⟩ | ⟨hxb, hya⟩
      · exact (hPQ x (hP.left hy) hxQ).elim
      · exact hm y hy
      · exact (hPQ x (hP.left hxa) hxQ).elim
      · exact absurd (rep_unique hQ ⟨hxQ, hm⟩ hr₂ (hQ.trans hxb br₂)) hne

/-- **Fusing a block of `P` with a block of `Q`**, on apart domains: one block fewer than the
union. -/
theorem blockCount_fuse (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q) {a b : StableSite}
    (ha : P a a) (hb : Q b b) (hN : ∀ x, (P x x ∨ Q x x) → x.key < N) :
    blockCount N (fuse P Q a b) + 1 = blockCount N P + blockCount N Q := by
  obtain ⟨r₁, ar₁, hr₁⟩ := exists_rep hP ha
  obtain ⟨r₂, br₂, hr₂⟩ := exists_rep hQ hb
  have nek : r₁.key ≠ r₂.key := fun e => hPQ r₁ hr₁.1 (StableSite.key_injective e ▸ hr₂.1)
  rw [← blockCount_union hP hQ hPQ]
  rcases Nat.lt_or_gt_of_ne nek with hlt | hlt
  · have hu : Rep (union P Q) r₂ := (rep_union_iff hP hQ hPQ).mpr (.inr hr₂)
    unfold blockCount
    rw [siteCount_erase hu (hN r₂ (.inr hr₂.1))]
    exact congrArg (· + 1) (siteCount_congr fun x _ => rep_fuse_iff hP hQ hPQ ar₁ hr₁ br₂ hr₂ hlt)
  · have hQP : DomApart Q P := fun x h h' => hPQ x h' h
    have hu : Rep (union Q P) r₁ := (rep_union_iff hQ hP hQP).mpr (.inr hr₁)
    rw [SitePartition.fuse_comm, SitePartition.union_comm]
    unfold blockCount
    rw [siteCount_erase hu (hN r₁ (.inl hr₁.1))]
    exact congrArg (· + 1) (siteCount_congr fun x _ => rep_fuse_iff hQ hP hQP br₂ hr₂ ar₁ hr₁ hlt)

/-- **A partition without the site `e`.** -/
def without (P : Part) (e : StableSite) : Part := fun x y => P x y ∧ x ≠ e ∧ y ≠ e

theorem isPart_without (hP : IsPart P) (e : StableSite) : IsPart (without P e) :=
  ⟨fun ⟨h, hx, hy⟩ => ⟨hP.symm h, hy, hx⟩, fun ⟨h, hx, _⟩ ⟨h', _, hz⟩ => ⟨hP.trans h h', hx, hz⟩⟩

/-- **Removing a site alone in its block removes the block.** -/
theorem blockCount_without_alone (hP : IsPart P) {e : StableSite} (he : P e e)
    (hs : ∀ y, P e y → y = e) (hN : e.key < N) :
    blockCount N (without P e) + 1 = blockCount N P := by
  have hrep : Rep P e := ⟨he, fun y hy => by rw [hs y hy]; exact Nat.le_refl _⟩
  unfold blockCount
  rw [siteCount_erase hrep hN]
  congr 1
  refine siteCount_congr fun x _ => ?_
  constructor
  · rintro ⟨⟨hx, hxe, -⟩, hm⟩
    refine ⟨⟨hx, fun y hy => ?_⟩, hxe⟩
    have hye : y ≠ e := fun e' => hxe (hs x (hP.symm (e' ▸ hy)))
    exact hm y ⟨hy, hxe, hye⟩
  · rintro ⟨⟨hx, hm⟩, hxe⟩
    exact ⟨⟨hx, hxe, hxe⟩, fun y hy => hm y hy.1⟩

/-- **Removing a site from a block with another site keeps the number of blocks.** -/
theorem blockCount_without_other (hP : IsPart P) {e z : StableSite} (hz : P e z) (hze : z ≠ e)
    (hN : ∀ x, P x x → x.key < N) : blockCount N (without P e) = blockCount N P := by
  have hW := isPart_without hP e
  obtain ⟨r, er, hr⟩ := exists_rep hP (hP.left hz)
  obtain ⟨r', zr', hr'⟩ := exists_rep hW (show without P e z z from ⟨hP.right hz, hze, hze⟩)
  have er' : P e r' := hP.trans hz zr'.1
  have hr'e : r' ≠ e := zr'.2.2
  symm
  unfold blockCount
  refine siteCount_swap hr hr' (hN r (hP.right er)) (hN r' (hP.right er')) ?_ ?_ ?_
  · intro x hxr hxr'
    by_cases hxe : P x e
    · constructor
      · intro h
        exact absurd (rep_unique hP h hr (hP.trans hxe er)) hxr
      · intro h
        exact absurd (rep_unique hW h hr' ⟨hP.trans hxe er', h.1.2.1, hr'e⟩) hxr'
    · have hne : x ≠ e := fun h => hxe (by rw [h]; exact hP.left hz)
      constructor
      · rintro ⟨hx, hm⟩
        exact ⟨⟨hx, hne, hne⟩, fun y hy => hm y hy.1⟩
      · rintro ⟨⟨hx, -, -⟩, hm⟩
        exact ⟨hx, fun y hy => hm y ⟨hy, hne, fun h => hxe (h ▸ hy)⟩⟩
  · intro h
    exact rep_unique hP h hr (hP.trans (hP.symm er') er)
  · intro h
    exact rep_unique hW h hr' ⟨hP.trans (hP.symm er) er', h.1.2.1, hr'e⟩

end Blocks

/-! ## Trees of two partitions: forests and connectivity under removal -/

section Removal

variable {N : Nat} {P Q P' Q' : Part}

/-- **A forest stays one when sites leave their blocks**: the incidence multigraph of smaller
partitions maps into the larger one's, link to link. -/
theorem forest_mono (hP : IsPart P) (hQ : IsPart Q) (sP : ∀ x y, P' x y → P x y)
    (sQ : ∀ x y, Q' x y → Q x y) (hf : Forest N P Q) : Forest N P' Q' := by
  let f : Nat × Nat → Nat × Nat := fun a =>
    (if a.1 % 2 = 0 then 2 * blockIndex P (siteOf (a.1 / 2))
      else 2 * blockIndex Q (siteOf (a.1 / 2)) + 1, a.2)
  have fP : ∀ ℓ, P' ℓ ℓ → f (2 * blockIndex P' ℓ, ℓ.key) = (2 * blockIndex P ℓ, ℓ.key) :=
    fun ℓ hl => by
      simp only [f, show 2 * blockIndex P' ℓ % 2 = 0 by omega, ↓reduceIte,
        show 2 * blockIndex P' ℓ / 2 = blockIndex P' ℓ by omega]
      have e : siteOf (blockIndex P' ℓ) = canon P' ℓ := siteOf_key _
      rw [e, blockIndex_eq hP (sP _ _ (canon_spec hl))]
  have fQ : ∀ ℓ, Q' ℓ ℓ → f (2 * blockIndex Q' ℓ + 1, ℓ.key) = (2 * blockIndex Q ℓ + 1, ℓ.key) :=
    fun ℓ hl => by
      simp only [f, show (2 * blockIndex Q' ℓ + 1) % 2 = 1 by omega,
        show (2 * blockIndex Q' ℓ + 1) / 2 = blockIndex Q' ℓ by omega, Nat.one_ne_zero,
        ↓reduceIte]
      have e : siteOf (blockIndex Q' ℓ) = canon Q' ℓ := siteOf_key _
      rw [e, blockIndex_eq hQ (sQ _ _ (canon_spec hl))]
  refine acyclic_map (R := incidence N P' Q') (R' := incidence N P Q) f ?_ ?_ ?_ hf
  · intro a b v w ha hb hd
    obtain ⟨ℓ, hl, hl', hN, H⟩ := incidence_dual_lt ha hb hd
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · exact ⟨_, _, by rw [fP ℓ hl]; exact incidence_left (Q := Q) (sP ℓ ℓ hl) hN,
        by rw [fQ ℓ hl']; exact incidence_right (P := P) (sQ ℓ ℓ hl') hN, dual_site_stable ℓ⟩
    · exact ⟨_, _, by rw [fQ ℓ hl']; exact incidence_right (P := P) (sQ ℓ ℓ hl') hN,
        by rw [fP ℓ hl]; exact incidence_left (Q := Q) (sP ℓ ℓ hl) hN, (dual_site_stable ℓ).symm⟩
  · intro a b h
    simp only [f, h]
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, hl, hl', -, H⟩ := incidence_dual_lt ha ha₀ hd
    obtain ⟨ℓ', hm, hm', -, H'⟩ := incidence_dual_lt hb hb₀ hd'
    have key : ∀ {c : Nat × Nat} {s : StableSite}, P' s s → Q' s s →
        (c = (2 * blockIndex P' s, s.key) ∨ c = (2 * blockIndex Q' s + 1, s.key)) →
          (f c).2 = s.key ∧ ((f c).1 % 2 = 0 ↔ c = (2 * blockIndex P' s, s.key)) :=
      fun {c s} hp hq hc => by
        rcases hc with rfl | rfl
        · rw [fP s hp]
          exact ⟨rfl, ⟨fun _ => rfl, fun _ => by simp only; omega⟩⟩
        · rw [fQ s hq]
          refine ⟨rfl, ⟨fun h => by simp only at h; omega, fun h => ?_⟩⟩
          simp only [Prod.mk.injEq] at h
          omega
    have ca : a = (2 * blockIndex P' ℓ, ℓ.key) ∨ a = (2 * blockIndex Q' ℓ + 1, ℓ.key) :=
      H.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have cb : b = (2 * blockIndex P' ℓ', ℓ'.key) ∨ b = (2 * blockIndex Q' ℓ' + 1, ℓ'.key) :=
      H'.elim (fun h => .inl h.1) (fun h => .inr h.1)
    obtain ⟨ka, pa⟩ := key hl hl' ca
    obtain ⟨kb, pb⟩ := key hm hm' cb
    have hℓ : ℓ = ℓ' := StableSite.key_injective (ka.symm.trans ((congrArg Prod.snd e).trans kb))
    subst hℓ
    have hp : ((f a).1 % 2 = 0) ↔ ((f b).1 % 2 = 0) := by rw [e]
    rcases ca with rfl | rfl <;> rcases cb with h | h
    · exact h.symm
    · exact absurd (pb.mp (hp.mp (pa.mpr rfl))) (by rw [h]; simp only [Prod.mk.injEq]; omega)
    · exact absurd (pa.mp (hp.mpr (pb.mpr h))) (by simp only [Prod.mk.injEq]; omega)
    · exact h.symm

/-- **Connectivity, rerouted**: if every block step of `P` and `Q` maps, along `φ`, to a path of
`P'` and `Q'` or to one site, and `φ` fixes the sites of `P'` and `Q'`, connectivity passes. -/
theorem connected_reroute (hc : Connected P Q) {φ : StableSite → StableSite}
    (hsub : ∀ x, Dom P' Q' x → Dom P Q x ∧ φ x = x)
    (stepP : ∀ x y, P x y → BlockPath P' Q' (φ x) (φ y) ∨ φ x = φ y)
    (stepQ : ∀ x y, Q x y → BlockPath P' Q' (φ x) (φ y) ∨ φ x = φ y) : Connected P' Q' := by
  have main : ∀ x y, BlockPath P Q x y → BlockPath P' Q' (φ x) (φ y) ∨ φ x = φ y := by
    intro x y h
    induction h with
    | left h => exact stepP _ _ h
    | right h => exact stepQ _ _ h
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with h₁ | e₁ <;> rcases ih₂ with h₂ | e₂
        · exact .inl (.trans h₁ h₂)
        · exact .inl (e₂ ▸ h₁)
        · exact .inl (e₁ ▸ h₂)
        · exact .inr (e₁.trans e₂)
  intro x y hx hy
  obtain ⟨hx', ex⟩ := hsub x hx
  obtain ⟨hy', ey⟩ := hsub y hy
  rcases main x y (hc x y hx' hy') with h | h
  · rw [ex, ey] at h
    exact h
  · rw [ex, ey] at h
    subst h
    exact hx.elim .left .right

end Removal

/-! ## A finite incidence multigraph without leaves has a cycle -/

section Cycle

/-- **The pigeonhole principle**: `N + 1` values below `N` repeat. -/
theorem exists_repeat : ∀ (N : Nat) (f : Nat → Nat), (∀ i, i ≤ N → f i < N) →
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, f, h => by
      by_cases hd : ∃ i, i ≤ N ∧ f i = f (N + 1)
      · obtain ⟨i, hi, e⟩ := hd
        exact ⟨i, N + 1, by omega, Nat.le_refl _, e⟩
      · have hlast : f (N + 1) < N + 1 := h (N + 1) (Nat.le_refl _)
        obtain ⟨i, j, hij, hj, e⟩ := exists_repeat N
          (fun i => if f i = N then f (N + 1) else f i) (fun i hi => by
            have hfi := h i (by omega)
            by_cases e : f i = N
            · simp only [e, ↓reduceIte]
              have : f (N + 1) ≠ N := fun e' => hd ⟨i, hi, e.trans e'.symm⟩
              omega
            · simp only [e, ↓reduceIte]
              omega)
        by_cases ei : f i = N <;> by_cases ej : f j = N <;> simp only [ei, ej, ↓reduceIte] at e
        · exact ⟨i, j, hij, by omega, ei.trans ej.symm⟩
        · exact absurd ⟨j, hj, e.symm⟩ hd
        · exact absurd ⟨i, by omega, e⟩ hd
        · exact ⟨i, j, hij, by omega, e⟩

variable {N : Nat} {P Q : Part}

/-- **The link of a site in both domains**, from its block of `P` to its block of `Q`. -/
noncomputable def siteEdge {ℓ : StableSite} (hp : P ℓ ℓ) (hq : Q ℓ ℓ) (hN : ℓ.key < N) :
    DependencyEdge (incidence N P Q) selectStable where
  source := 2 * blockIndex P ℓ
  target := 2 * blockIndex Q ℓ + 1
  left := (RawConstellation.exists_ray_of_rayRef (incidence_left (Q := Q) hp hN)).choose
  right := (RawConstellation.exists_ray_of_rayRef (incidence_right (P := P) hq hN)).choose
  dual := by
    rw [(RawConstellation.exists_ray_of_rayRef (incidence_left (Q := Q) hp hN)).choose_spec.2,
      (RawConstellation.exists_ray_of_rayRef (incidence_right (P := P) hq hN)).choose_spec.2]
    exact dual_site_stable ℓ

theorem siteEdge_left {ℓ : StableSite} (hp : P ℓ ℓ) (hq : Q ℓ ℓ) (hN : ℓ.key < N) :
    (siteEdge hp hq hN).left.index.val = ℓ.key :=
  (RawConstellation.exists_ray_of_rayRef (incidence_left (Q := Q) hp hN)).choose_spec.1

theorem siteEdge_right {ℓ : StableSite} (hp : P ℓ ℓ) (hq : Q ℓ ℓ) (hN : ℓ.key < N) :
    (siteEdge hp hq hN).right.index.val = ℓ.key :=
  (RawConstellation.exists_ray_of_rayRef (incidence_right (P := P) hq hN)).choose_spec.1

/-- **Another site of a block**, if there is one. -/
noncomputable def otherIn (R : Part) (x : StableSite) : StableSite :=
  Classical.epsilon fun y => R x y ∧ y ≠ x

theorem otherIn_spec {R : Part} {x : StableSite} (h : ∃ y, R x y ∧ y ≠ x) :
    R x (otherIn R x) ∧ otherIn R x ≠ x :=
  Classical.epsilon_spec h

/-- **The sites of a walk**: alternately to another site of the block of `P`, then of `Q`. -/
noncomputable def walkSite (P Q : Part) (x₀ : StableSite) : Nat → StableSite
  | 0 => x₀
  | k + 1 => if k % 2 = 0 then otherIn P (walkSite P Q x₀ k) else otherIn Q (walkSite P Q x₀ k)

/-- **A finite incidence multigraph with every site in both domains and no block of one site has a
cycle**: a walk that leaves each block by another site than it came in by never goes back, and
its sites repeat. -/
theorem not_forest_of_leafless (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) (hboth : ∀ x, Dom P Q x → P x x ∧ Q x x)
    (hPl : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x) (hQl : ∀ x, Q x x → ∃ y, Q x y ∧ y ≠ x)
    {x₀ : StableSite} (h₀ : Dom P Q x₀) : ¬ Forest N P Q := by
  -- the walk's sites stay in the domains, and change at each step
  have step : ∀ k, Dom P Q (walkSite P Q x₀ k) →
      (k % 2 = 0 → P (walkSite P Q x₀ k) (walkSite P Q x₀ (k + 1))) ∧
      (k % 2 = 1 → Q (walkSite P Q x₀ k) (walkSite P Q x₀ (k + 1))) ∧
      walkSite P Q x₀ (k + 1) ≠ walkSite P Q x₀ k := fun k hk => by
    obtain ⟨hp, hq⟩ := hboth _ hk
    by_cases e : k % 2 = 0
    · have hs := otherIn_spec (hPl _ hp)
      have ev : walkSite P Q x₀ (k + 1) = otherIn P (walkSite P Q x₀ k) := by
        simp only [walkSite, e, ↓reduceIte]
      rw [ev]
      exact ⟨fun _ => hs.1, fun h => by omega, hs.2⟩
    · have hs := otherIn_spec (hQl _ hq)
      have ev : walkSite P Q x₀ (k + 1) = otherIn Q (walkSite P Q x₀ k) := by
        simp only [walkSite, e, ↓reduceIte]
      rw [ev]
      exact ⟨fun h => by omega, fun _ => hs.1, hs.2⟩
  have hdom : ∀ k, Dom P Q (walkSite P Q x₀ k) := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih =>
        obtain ⟨sP, sQ, -⟩ := step k ih
        by_cases e : k % 2 = 0
        · exact .inl (hP.right (sP e))
        · exact .inr (hQ.right (sQ (by omega)))
  let ws : Nat → StableSite := walkSite P Q x₀
  let d : Nat → DependencyDart (incidence N P Q) selectStable := fun k =>
    ⟨siteEdge (hboth _ (hdom k)).1 (hboth _ (hdom k)).2 (hN _ (hdom k)), decide (k % 2 = 0)⟩
  have dtail : ∀ k, (d k).tail = if k % 2 = 0 then 2 * blockIndex Q (ws k) + 1
      else 2 * blockIndex P (ws k) := fun k => by
    by_cases e : k % 2 = 0 <;> simp [d, DependencyDart.tail, e, siteEdge, ws]
  have dhead : ∀ k, (d k).head = if k % 2 = 0 then 2 * blockIndex P (ws k)
      else 2 * blockIndex Q (ws k) + 1 := fun k => by
    by_cases e : k % 2 = 0 <;> simp [d, DependencyDart.head, e, siteEdge, ws]
  have dtailPos : ∀ k, (d k).tailPosition = (ws k).key := fun k => by
    by_cases e : k % 2 = 0 <;>
      simp [d, DependencyDart.tailPosition, e, siteEdge_left, siteEdge_right, ws]
  have dheadPos : ∀ k, (d k).headPosition = (ws k).key := fun k => by
    by_cases e : k % 2 = 0 <;>
      simp [d, DependencyDart.headPosition, e, siteEdge_left, siteEdge_right, ws]
  -- consecutive traversals chain, and do not go back
  have chain : ∀ k, (d (k + 1)).tail = (d k).head := fun k => by
    rw [dtail, dhead]
    obtain ⟨sP, sQ, -⟩ := step k (hdom k)
    by_cases e : k % 2 = 0
    · rw [ite_eq_right (by omega), ite_eq_left e]
      exact congrArg (2 * ·) (blockIndex_eq hP (hP.symm (sP e)))
    · rw [ite_eq_left (by omega), ite_eq_right e]
      exact congrArg (2 * · + 1) (blockIndex_eq hQ (hQ.symm (sQ (by omega))))
  have forward : ∀ k, ¬ (d k).Reverses (d (k + 1)) := fun k hrev => by
    have e := hrev.2.1
    rw [dtailPos, dheadPos] at e
    exact (step k (hdom k)).2.2 (StableSite.key_injective e)
  -- the sites at even steps repeat
  obtain ⟨i, j, hij, -, e⟩ := exists_repeat N (fun i => (ws (2 * i)).key)
    (fun i _ => hN _ (hdom (2 * i)))
  have walk : ∀ m, m ≤ 2 * j - 1 - 2 * i → DependencyWalk (d (2 * j - 1 - m)) (d (2 * j - 1)) := by
    intro m
    induction m with
    | zero => intro _; exact .single _
    | succ m ih =>
        intro hm
        have e' : 2 * j - 1 - m = (2 * j - 1 - (m + 1)) + 1 := by omega
        have w := ih (by omega)
        rw [e'] at w
        exact .cons (chain _) (forward _) w
  intro hf
  have w := walk (2 * j - 1 - 2 * i) (Nat.le_refl _)
  rw [show 2 * j - 1 - (2 * j - 1 - 2 * i) = 2 * i by omega] at w
  apply hf _ _ w
  rw [show (d (2 * j - 1)).head = (d (2 * j - 1 + 1)).tail from (chain _).symm,
    show 2 * j - 1 + 1 = 2 * j by omega, dtail, dtail, ite_eq_left (by omega),
    ite_eq_left (by omega)]
  have e₂ : ws (2 * i) = ws (2 * j) := StableSite.key_injective e
  rw [e₂]

end Cycle

/-! ## Blocks of two sites -/

section TwoSites

variable {N : Nat} {P : Part}

/-- **Blocks of two sites or more, of exactly two, and one of three.** With every block of two
sites or more, there are at least twice as many sites as blocks; one more if a block has three;
exactly twice as many if every block has two. A representative is sent to another site of its
block, injectively. -/
theorem blockCount_two (hP : IsPart P) (hN : ∀ x, P x x → x.key < N)
    (h2 : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x) :
    2 * blockCount N P ≤ siteCount N (fun x => P x x) ∧
      ((∃ x y z, P x y ∧ P x z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z) →
        2 * blockCount N P + 1 ≤ siteCount N (fun x => P x x)) ∧
      ((∀ x y z, P x y → P x z → y ≠ x → z ≠ x → y = z) →
        2 * blockCount N P = siteCount N (fun x => P x x)) := by
  have split : siteCount N (fun x => P x x) =
      blockCount N P + siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
    unfold blockCount
    rw [← siteCount_or fun x h h' => h'.2 h]
    refine siteCount_congr fun x _ => ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
    by_cases hr : Rep P x
    · exact .inl hr
    · exact .inr ⟨h, hr⟩
  -- another site of each block
  have og : ∀ r, Rep P r → P r (otherIn P r) ∧ otherIn P r ≠ r := fun r hr =>
    otherIn_spec (h2 r hr.1)
  have hinj : ∀ r r', Rep P r → Rep P r' → otherIn P r = otherIn P r' → r = r' :=
    fun r r' hr hr' e => rep_unique hP hr hr'
      (hP.trans (og r hr).1 (hP.symm (e ▸ (og r' hr').1)))
  have himg : siteCount N (fun y => ∃ r, Rep P r ∧ otherIn P r = y) = blockCount N P :=
    siteCount_image (fun r hr => hN r hr.1) (fun r hr => hN _ (hP.right (og r hr).1)) hinj
  have hsub : ∀ y, (∃ r, Rep P r ∧ otherIn P r = y) → P y y ∧ ¬ Rep P y := by
    rintro y ⟨r, hr, rfl⟩
    exact ⟨hP.right (og r hr).1, fun h => (og r hr).2 (rep_unique hP h hr (hP.symm (og r hr).1))⟩
  have hle : blockCount N P ≤ siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
    rw [← himg]
    exact siteCount_mono fun y _ h => hsub y h
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨x, y, z, hy, hz, hyx, hzx, hyz⟩
    obtain ⟨r, xr, hr⟩ := exists_rep hP (hP.left hy)
    -- a third site of the block, neither its representative nor the other one
    have hw : ∃ w, P r w ∧ w ≠ r ∧ w ≠ otherIn P r := by
      have hxr : P r x := hP.symm xr
      have hyr : P r y := hP.trans hxr hy
      have hzr : P r z := hP.trans hxr hz
      by_cases ex : x ≠ r ∧ x ≠ otherIn P r
      · exact ⟨x, hxr, ex⟩
      by_cases ey : y ≠ r ∧ y ≠ otherIn P r
      · exact ⟨y, hyr, ey⟩
      refine ⟨z, hzr, fun e => ?_, fun e => ?_⟩
      · subst e
        by_cases e1 : x = z
        · exact hzx e1.symm
        · exact ey ⟨hyz, fun e2 => ex ⟨e1, fun e3 => hyx (e2.trans e3.symm)⟩⟩
      · subst e
        by_cases e1 : x = r
        · exact ey ⟨fun e2 => hyx (e2.trans e1.symm), hyz⟩
        · exact ex ⟨e1, fun e3 => hzx e3.symm⟩
    obtain ⟨w, hrw, hwr, hwo⟩ := hw
    have hwB : P w w ∧ ¬ Rep P w :=
      ⟨hP.right hrw, fun h => hwr (rep_unique hP h hr (hP.symm hrw))⟩
    have hwi : ¬ ∃ r', Rep P r' ∧ otherIn P r' = w := by
      rintro ⟨r', hr', e⟩
      obtain rfl : r' = r := rep_unique hP hr' hr
        (hP.trans (e ▸ (og r' hr').1) (hP.symm hrw))
      exact hwo e.symm
    have h1 : blockCount N P + 1 ≤ siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
      rw [← himg, ← siteCount_single (hN w hwB.1),
        ← siteCount_or fun y (h : ∃ r, Rep P r ∧ otherIn P r = y) (e : y = w) => hwi (e ▸ h)]
      exact siteCount_mono fun y _ h => h.elim (hsub y) (fun e => e ▸ hwB)
    omega
  · intro h3
    have hge : siteCount N (fun x => P x x ∧ ¬ Rep P x) ≤ blockCount N P := by
      rw [← himg]
      refine siteCount_mono fun y _ ⟨hy, hny⟩ => ?_
      obtain ⟨r, yr, hr⟩ := exists_rep hP hy
      have hyr : y ≠ r := fun e => hny (e ▸ hr)
      exact ⟨r, hr, h3 r _ _ (og r hr).1 (hP.symm yr) (og r hr).2 hyr⟩
    omega

end TwoSites

/-! ## The count of a tree -/

section TreeCount

variable {N m : Nat} {P Q : Part}

/-- **The links of `G(P, Q)`**: the sites in both domains. -/
noncomputable abbrev edgeCount (N : Nat) (P Q : Part) : Nat :=
  siteCount N (fun x => P x x ∧ Q x x)

/-- **A path of blocks from a site alone in its blocks stays there.** -/
theorem blockPath_alone {x : StableSite} (hs : ∀ y, P x y → y = x) (hq : ∀ y, Q x y → y = x) :
    ∀ {a b : StableSite}, BlockPath P Q a b → a = x → b = x := by
  intro a b h
  induction h with
  | left h => exact fun e => hs _ (e ▸ h)
  | right h => exact fun e => hq _ (e ▸ h)
  | trans _ _ ih₁ ih₂ => exact fun e => ih₂ (ih₁ e)

/-- **The statement, for fewer than `m` sites.** -/
noncomputable def CountHyp (N m : Nat) : Prop :=
  ∀ {P Q : Part}, IsPart P → IsPart Q → (∀ x, Dom P Q x → x.key < N) →
    siteCount N (Dom P Q) < m → Tree N P Q → edgeCount N P Q + 1 = blockCount N P + blockCount N Q

/-- **A site in the domain of `P` only.** Alone in its block, it is the whole tree: one vertex.
Otherwise it is removed, and the counts do not change. -/
theorem pendant_step (ih : CountHyp N m) (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) (hm : siteCount N (Dom P Q) = m) (ht : Tree N P Q)
    {x : StableSite} (hx : P x x) (hxq : ¬ Q x x) :
    edgeCount N P Q + 1 = blockCount N P + blockCount N Q := by
  by_cases hs : ∀ y, P x y → y = x
  · have hq : ∀ y, Q x y → y = x := fun y h => absurd (hQ.left h) hxq
    have hone : ∀ y, Dom P Q y → y = x := fun y hy =>
      blockPath_alone hs hq (ht.connected x y (.inl hx) hy) rfl
    have e₁ : edgeCount N P Q = 0 := siteCount_eq_zero fun y _ h =>
      hxq (hone y (.inr h.2) ▸ h.2)
    have e₂ : blockCount N P = 1 := by
      unfold blockCount
      rw [← siteCount_single (hN x (.inl hx))]
      exact siteCount_congr fun y _ => ⟨fun h => hone y (.inl h.1), fun e => e ▸
        ⟨hx, fun z hz => by rw [hs z hz]; exact Nat.le_refl _⟩⟩
    have e₃ : blockCount N Q = 0 := siteCount_eq_zero fun y _ h =>
      hxq (hone y (.inr h.1) ▸ h.1)
    omega
  · obtain ⟨z, hz, hzx⟩ : ∃ z, P x z ∧ z ≠ x := by
      refine Classical.byContradiction fun hn => hs fun y hy => ?_
      exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
    have hP' : IsPart (without P x) := isPart_without hP x
    have hdom : ∀ y, Dom (without P x) Q y ↔ Dom P Q y ∧ y ≠ x := fun y => by
      constructor
      · rintro (⟨h, hy, -⟩ | h)
        · exact ⟨.inl h, hy⟩
        · exact ⟨.inr h, fun e => hxq (e ▸ h)⟩
      · rintro ⟨h | h, hy⟩
        · exact .inl ⟨h, hy, hy⟩
        · exact .inr h
    have hcount : siteCount N (Dom (without P x) Q) < m := by
      rw [← hm, siteCount_erase (A := Dom P Q) (.inl hx) (hN x (.inl hx)),
        siteCount_congr (A := Dom (without P x) Q) fun y _ => hdom y]
      omega
    let φ : StableSite → StableSite := fun y => if y = x then z else y
    have hφP : ∀ a, P a a → P a (φ a) ∧ φ a ≠ x := fun a ha => by
      by_cases e : a = x
      · subst e
        simp only [φ, ↓reduceIte]
        exact ⟨hz, hzx⟩
      · simp only [φ, e, ↓reduceIte]
        exact ⟨ha, e⟩
    have ht' : Tree N (without P x) Q := by
      refine ⟨forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h) ht.forest,
        connected_reroute ht.connected (φ := φ) (fun y hy => ?_) (fun a b h => ?_)
          (fun a b h => ?_), ⟨z, .inl ⟨hP.right hz, hzx, hzx⟩⟩⟩
      · obtain ⟨h, hy⟩ := (hdom y).mp hy
        exact ⟨h, by simp only [φ, hy, ↓reduceIte]⟩
      · obtain ⟨ha, hax⟩ := hφP a (hP.left h)
        obtain ⟨hb, hbx⟩ := hφP b (hP.right h)
        exact .inl (.left ⟨hP.trans (hP.symm ha) (hP.trans h hb), hax, hbx⟩)
      · have ha : a ≠ x := fun e => hxq (e ▸ hQ.left h)
        have hb : b ≠ x := fun e => hxq (e ▸ hQ.right h)
        exact .inl (.right (by simp only [φ, ha, hb, ↓reduceIte]; exact h))
    have hc := ih hP' hQ (fun y hy => hN y ((hdom y).mp hy).1) hcount ht'
    have e₁ : edgeCount N (without P x) Q = edgeCount N P Q := siteCount_congr fun y _ =>
      ⟨fun ⟨h, h'⟩ => ⟨h.1, h'⟩, fun ⟨h, h'⟩ =>
        ⟨⟨h, fun e => hxq (e ▸ h'), fun e => hxq (e ▸ h')⟩, h'⟩⟩
    have e₂ : blockCount N (without P x) = blockCount N P :=
      blockCount_without_other hP hz hzx (fun y hy => hN y (.inl hy))
    omega

/-- **A site alone in its block of `P`, when every site is in both domains.** If it is alone in its
block of `Q` too, it is the whole tree: one link. Otherwise it is removed with its block of `P`,
one vertex and one link fewer. -/
theorem leaf_step (ih : CountHyp N m) (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) (hm : siteCount N (Dom P Q) = m) (ht : Tree N P Q)
    (hboth : ∀ y, Dom P Q y → P y y ∧ Q y y) {x : StableSite} (hx : P x x)
    (hs : ∀ y, P x y → y = x) :
    edgeCount N P Q + 1 = blockCount N P + blockCount N Q := by
  have hxq : Q x x := (hboth x (.inl hx)).2
  by_cases hq : ∀ y, Q x y → y = x
  · have hone : ∀ y, Dom P Q y → y = x := fun y hy =>
      blockPath_alone hs hq (ht.connected x y (.inl hx) hy) rfl
    have hNx := hN x (.inl hx)
    have e₁ : edgeCount N P Q = 1 := by
      unfold edgeCount
      rw [← siteCount_single hNx]
      exact siteCount_congr fun y _ => ⟨fun h => hone y (.inl h.1), fun e => e ▸ ⟨hx, hxq⟩⟩
    have e₂ : blockCount N P = 1 := by
      unfold blockCount
      rw [← siteCount_single hNx]
      exact siteCount_congr fun y _ => ⟨fun h => hone y (.inl h.1), fun e => e ▸
        ⟨hx, fun z hz => by rw [hs z hz]; exact Nat.le_refl _⟩⟩
    have e₃ : blockCount N Q = 1 := by
      unfold blockCount
      rw [← siteCount_single hNx]
      exact siteCount_congr fun y _ => ⟨fun h => hone y (.inr h.1), fun e => e ▸
        ⟨hxq, fun z hz => by rw [hq z hz]; exact Nat.le_refl _⟩⟩
    omega
  · obtain ⟨z, hz, hzx⟩ : ∃ z, Q x z ∧ z ≠ x := by
      refine Classical.byContradiction fun hn => hq fun y hy => ?_
      exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
    have hP' : IsPart (without P x) := isPart_without hP x
    have hQ' : IsPart (without Q x) := isPart_without hQ x
    have hdom : ∀ y, Dom (without P x) (without Q x) y ↔ Dom P Q y ∧ y ≠ x := fun y => by
      constructor
      · rintro (⟨h, hy, -⟩ | ⟨h, hy, -⟩)
        · exact ⟨.inl h, hy⟩
        · exact ⟨.inr h, hy⟩
      · rintro ⟨h | h, hy⟩
        · exact .inl ⟨h, hy, hy⟩
        · exact .inr ⟨h, hy, hy⟩
    have hcount : siteCount N (Dom (without P x) (without Q x)) < m := by
      rw [← hm, siteCount_erase (A := Dom P Q) (.inl hx) (hN x (.inl hx)),
        siteCount_congr (A := Dom (without P x) (without Q x)) fun y _ => hdom y]
      omega
    let φ : StableSite → StableSite := fun y => if y = x then z else y
    have hφQ : ∀ a, Q a a → Q a (φ a) ∧ φ a ≠ x := fun a ha => by
      by_cases e : a = x
      · subst e
        simp only [φ, ↓reduceIte]
        exact ⟨hz, hzx⟩
      · simp only [φ, e, ↓reduceIte]
        exact ⟨ha, e⟩
    have ht' : Tree N (without P x) (without Q x) := by
      refine ⟨forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h.1) ht.forest,
        connected_reroute ht.connected (φ := φ) (fun y hy => ?_) (fun a b h => ?_)
          (fun a b h => ?_), ⟨z, .inr ⟨hQ.right hz, hzx, hzx⟩⟩⟩
      · obtain ⟨h, hy⟩ := (hdom y).mp hy
        exact ⟨h, by simp only [φ, hy, ↓reduceIte]⟩
      · by_cases ha : a = x
        · subst ha
          obtain rfl := hs b h
          exact .inr rfl
        · have hb : b ≠ x := fun e => ha (hs a (hP.symm (e ▸ h)))
          exact .inl (.left (by simp only [φ, ha, hb, ↓reduceIte]; exact ⟨h, ha, hb⟩))
      · obtain ⟨ha, hax⟩ := hφQ a (hQ.left h)
        obtain ⟨hb, hbx⟩ := hφQ b (hQ.right h)
        exact .inl (.right ⟨hQ.trans (hQ.symm ha) (hQ.trans h hb), hax, hbx⟩)
    have hc := ih hP' hQ' (fun y hy => hN y ((hdom y).mp hy).1) hcount ht'
    have e₁ : edgeCount N (without P x) (without Q x) + 1 = edgeCount N P Q := by
      unfold edgeCount
      rw [siteCount_erase (A := fun y => P y y ∧ Q y y) ⟨hx, hxq⟩ (hN x (.inl hx))]
      congr 1
      exact siteCount_congr fun y _ => ⟨fun ⟨h, h'⟩ => ⟨⟨h.1, h'.1⟩, h.2.1⟩,
        fun ⟨⟨h, h'⟩, hy⟩ => ⟨⟨h, hy, hy⟩, ⟨h', hy, hy⟩⟩⟩
    have e₂ : blockCount N (without P x) + 1 = blockCount N P :=
      blockCount_without_alone hP hx hs (hN x (.inl hx))
    have e₃ : blockCount N (without Q x) = blockCount N Q :=
      blockCount_without_other hQ hz hzx (fun y hy => hN y (.inr hy))
    omega

theorem edgeCount_comm : edgeCount N Q P = edgeCount N P Q :=
  siteCount_congr fun _ _ => And.comm

theorem siteCount_dom_comm : siteCount N (Dom Q P) = siteCount N (Dom P Q) :=
  siteCount_congr fun _ _ => Or.comm

/-- **The count of a tree**: the incidence multigraph of two partitions on finitely many sites, if
it is a tree, has one link fewer than vertices. `#(dom P ∩ dom Q) + 1 = #blocks(P) + #blocks(Q)`.
By induction on the sites: a site in one domain only is removed with no change, or is the whole
tree; a site alone in its block is removed with its block and one link, or is the whole tree; and
when neither exists, every block has at least two sites and the walk that leaves each block by
another site closes a cycle (`not_forest_of_leafless`). -/
theorem tree_count (hP : IsPart P) (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N)
    (ht : Tree N P Q) : edgeCount N P Q + 1 = blockCount N P + blockCount N Q := by
  suffices h : ∀ m, CountHyp N m from h _ hP hQ hN (Nat.lt_succ_self _) ht
  intro m
  induction m with
  | zero => intro P Q _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
      intro P Q hP hQ hN hlt ht
      by_cases hlt' : siteCount N (Dom P Q) < m
      · exact ih hP hQ hN hlt' ht
      have hm : siteCount N (Dom P Q) = m := by omega
      have hN' : ∀ x, Dom Q P x → x.key < N := fun x h => hN x h.symm
      have hm' : siteCount N (Dom Q P) = m := siteCount_dom_comm.trans hm
      by_cases hA : ∃ x, P x x ∧ ¬ Q x x
      · obtain ⟨x, hx, hxq⟩ := hA
        exact pendant_step ih hP hQ hN hm ht hx hxq
      by_cases hA' : ∃ x, Q x x ∧ ¬ P x x
      · obtain ⟨x, hx, hxp⟩ := hA'
        have h := pendant_step ih hQ hP hN' hm' ht.symm hx hxp
        rw [edgeCount_comm] at h
        omega
      have hboth : ∀ y, Dom P Q y → P y y ∧ Q y y := fun y hy => by
        rcases hy with h | h
        · exact ⟨h, Classical.byContradiction fun h' => hA ⟨y, h, h'⟩⟩
        · exact ⟨Classical.byContradiction fun h' => hA' ⟨y, h, h'⟩, h⟩
      by_cases hB : ∃ x, P x x ∧ ∀ y, P x y → y = x
      · obtain ⟨x, hx, hs⟩ := hB
        exact leaf_step ih hP hQ hN hm ht hboth hx hs
      by_cases hB' : ∃ x, Q x x ∧ ∀ y, Q x y → y = x
      · obtain ⟨x, hx, hs⟩ := hB'
        have h := leaf_step ih hQ hP hN' hm' ht.symm (fun y hy => (hboth y hy.symm).symm) hx hs
        rw [edgeCount_comm] at h
        omega
      exfalso
      obtain ⟨x₀, h₀⟩ := ht.nonempty
      refine not_forest_of_leafless hP hQ hN hboth (fun x hx => ?_) (fun x hx => ?_) h₀ ht.forest
      · refine Classical.byContradiction fun hn => hB ⟨x, hx, fun y hy => ?_⟩
        exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
      · refine Classical.byContradiction fun hn => hB' ⟨x, hx, fun y hy => ?_⟩
        exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩

end TreeCount

end TranscendentalSyntax.MLL.SitePartition
