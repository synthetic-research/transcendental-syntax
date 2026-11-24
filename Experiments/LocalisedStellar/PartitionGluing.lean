import TranscendentalSyntax.DerivationPartitions

/-!
# The localised stellar model: gluing partitions at a par

Two facts about the main library's partitions of sites (`SitePartition`, #364), with no
constellation in them, for the bracketings of the localised stellar model ((V0) in #58, C3): two
orthogonal pairs glue at a par, and at a par the partition theorem needs no partition to be
nonempty. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Families* (`FuseFamily`, `UnionFamily`, `OnSites`). The fusions of two families of partitions are
  the witness family of a par, their unions that of a tensor: `Wit (A ⅋ B)` and `Wit (A ⊗ B)` are
  these, by definition. A family on `L` is one of partitions with their domains in `L`
  (`onSites_wit`, `onSites_wit_dual`, `OnSites.fuseFamily`).
- *Gluing* (`union_orth_fuseFamily`). If `P₁` on `L₁` is orthogonal to every member of `S₁`, `P₂` on
  `L₂` to every member of `S₂`, and `L₁` and `L₂` are apart, then `P₁ ∪ P₂` is orthogonal to every
  fusion of a member of `S₁` with one of `S₂`. No partition needs to be nonempty.
- *At a par, no partition needs to be nonempty* (`partition_tree_par`): the hypothesis "not both
  empty" of the main library's `SitePartition.partition_tree` holds by itself, since a partition
  orthogonal to the unions of two nonempty families on apart sites has a site
  (`exists_site_of_orth_unionFamily`).

**The proof** (#58 issuecomment-7124715434, §4, and issuecomment-7127004433, track B). Two trees
glued at one vertex make a tree (`tree_fuse_union`): the main library's Lemma 3 backwards
(`SitePartition.tree_of_compose`). The contraction of the fusion against `P₂` is `W₁` (`comp_fuse`);
`G(fuse, P₂)` is a forest, since it is `G(W₂, P₂)` with isolated vertices added and the fused block
in place of a block of `W₂` (`forest_fuse_right`); and every component of `H(fuse, P₂)` meets `L₁`
through the fused block, since `G(W₂, P₂)` is connected (`noEmpty_fuse`).

**The key bound.** As in the main library's `PartitionOrthogonality`, the statements on trees ask
`N` to bound the keys of the sites: below the keys the incidence constellation loses links
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`).

**Its contract here.** None of the items of `LocalisedStellar.Core`: only the main library's
partitions, their incidence multigraph, the sites of a formula and its witness partitions.

**Changes from the research proofs.** The statements are those of the probe, under the same names,
with the probe's `emptyPart` the main library's `SitePartition.empty`, and `rel_of_blockPath_empty`
its `blockPath_of_emptyPart`.

**Scope.** Orthogonality of partitions is `PartitionOrthogonality`'s, on partial partitions. The
facts are the main library's kind, and are here because the model's bracketings are what uses them.

**Not here.** The probe's converse and characterisation at a formula's own par, its facts on
literals, and its instances at the root placement. Statements of the research probe
`Probe/RelocParGluing.lean` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit Setting NoEmpty union
  fuse blockIndex blockIndex_eq rel_of_blockIndex incidence incidence_left incidence_right
  incidence_dual_lt dual_site_stable acyclic_map isPart_union isPart_fuse comp_fuse tree_of_compose
  wit_basic wit_dual_basic wit_nonempty wit_site partition_tree)

/-! ## Families of partitions -/

section Families

/-- **The fusions of two families**: one block of a member of `S₁` fused with one block of a
member of `S₂`. The witness family of a par. -/
def FuseFamily (S₁ S₂ : Part → Prop) : Part → Prop :=
  fun W => ∃ W₁ W₂ x y, S₁ W₁ ∧ S₂ W₂ ∧ W₁ x x ∧ W₂ y y ∧ W = fuse W₁ W₂ x y

/-- **The unions of two families.** The witness family of a tensor. -/
def UnionFamily (S₁ S₂ : Part → Prop) : Part → Prop :=
  fun W => ∃ W₁ W₂, S₁ W₁ ∧ S₂ W₂ ∧ W = union W₁ W₂

/-- **A family of partitions of `L`**: each member a partition with its domain in `L`. -/
def OnSites (S : Part → Prop) (L : StableSite → Prop) : Prop :=
  ∀ W, S W → IsPart W ∧ ∀ ℓ, W ℓ ℓ → L ℓ

/-- **The witness partitions of a formula are partitions of its sites.** -/
theorem onSites_wit (C : Formula) (w : SequentVertex) : OnSites (Wit C w) (formulaSites C w) :=
  fun _ h => ⟨(wit_basic h).1, (wit_basic h).2.1⟩

/-- **So are those of its dual.** -/
theorem onSites_wit_dual (C : Formula) (w : SequentVertex) :
    OnSites (Wit C.dual w) (formulaSites C w) :=
  fun _ h => wit_dual_basic h

/-- **The fusions of two families on apart sites are partitions of the union of the sites.** -/
theorem OnSites.fuseFamily {S₁ S₂ : Part → Prop} {L₁ L₂ : StableSite → Prop}
    (h₁ : OnSites S₁ L₁) (h₂ : OnSites S₂ L₂) (hap : Apart L₁ L₂) :
    OnSites (FuseFamily S₁ S₂) (sitesUnion L₁ L₂) := by
  rintro _ ⟨W₁, W₂, x, y, s₁, s₂, -, -, rfl⟩
  obtain ⟨p₁, d₁⟩ := h₁ W₁ s₁
  obtain ⟨p₂, d₂⟩ := h₂ W₂ s₂
  refine ⟨isPart_fuse p₁ p₂ (fun ℓ h h' => hap ℓ (d₁ ℓ h) (d₂ ℓ h')) x y, fun ℓ h => ?_⟩
  rcases h with h | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl (d₁ ℓ h)
  · exact .inr (d₂ ℓ h)
  · exact .inl (d₁ ℓ (p₁.left h))
  · exact .inr (d₂ ℓ (p₂.left h))

end Families

/-! ## The fusion against a partition of the second side -/

section Fuse

variable {N : Nat} {L₁ : StableSite → Prop} {W₁ W₂ P₁ P₂ : Part} {x₀ y₀ : StableSite}

/-- **A site of the fusion off `L₁` is a site of `W₂`, and two such sites in one block of the
fusion are in one block of `W₂`.** -/
theorem fuse_off (h₁ : IsPart W₁) (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ) {x y : StableSite}
    (h : fuse W₁ W₂ x₀ y₀ x y) (hx : ¬ L₁ x) (hy : ¬ L₁ y) : W₂ x y := by
  rcases h with h | h | ⟨h, -⟩ | ⟨-, h⟩
  · exact (hx (hW₁ x (h₁.left h))).elim
  · exact h
  · exact (hx (hW₁ x (h₁.left h))).elim
  · exact (hy (hW₁ y (h₁.left h))).elim

/-- **`G(fuse W₁ W₂ x₀ y₀, P₂)` is a forest when `G(W₂, P₂)` is**, for `P₂` off the sites `L₁` of
`W₁`: its links are those of `G(W₂, P₂)`, the fused block standing for `y₀`'s block of `W₂`, and
the other blocks of `W₁` have none. Along the library's `acyclic_map`. -/
theorem forest_fuse_right (h₁ : IsPart W₁) (h₂ : IsPart W₂) (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ)
    (hP₂ : ∀ ℓ, P₂ ℓ ℓ → ¬ L₁ ℓ) (hW₂ : ∀ ℓ, W₂ ℓ ℓ → ¬ L₁ ℓ) (hf : Forest N W₂ P₂) :
    Forest N (fuse W₁ W₂ x₀ y₀) P₂ := by
  have pF : IsPart (fuse W₁ W₂ x₀ y₀) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hW₂ ℓ h' (hW₁ ℓ h)) x₀ y₀
  -- a site of `W₂` in the block of the fusion with index `m`, if there is one
  let rep : Nat → StableSite := fun m =>
    Classical.epsilon fun z => W₂ z z ∧ blockIndex (fuse W₁ W₂ x₀ y₀) z = m
  let f : Nat × Nat → Nat × Nat := fun a =>
    if a.1 % 2 = 0 then (2 * blockIndex W₂ (rep (a.1 / 2)), a.2) else a
  -- the fused-side ray of a link goes to the ray of its site in `G(W₂, P₂)`
  have fL : ∀ {ℓ : StableSite}, fuse W₁ W₂ x₀ y₀ ℓ ℓ → P₂ ℓ ℓ →
      f (2 * blockIndex (fuse W₁ W₂ x₀ y₀) ℓ, ℓ.key) = (2 * blockIndex W₂ ℓ, ℓ.key) := by
    intro ℓ hF hp
    have hl := hP₂ ℓ hp
    have hw : W₂ ℓ ℓ := fuse_off h₁ hW₁ hF hl hl
    have hspec := Classical.epsilon_spec
      (p := fun z => W₂ z z ∧ blockIndex (fuse W₁ W₂ x₀ y₀) z = blockIndex (fuse W₁ W₂ x₀ y₀) ℓ)
      ⟨ℓ, hw, rfl⟩
    have e₁ : 2 * blockIndex (fuse W₁ W₂ x₀ y₀) ℓ % 2 = 0 := by omega
    have e₂ : 2 * blockIndex (fuse W₁ W₂ x₀ y₀) ℓ / 2 = blockIndex (fuse W₁ W₂ x₀ y₀) ℓ := by
      omega
    simp only [f, e₁, ↓reduceIte, e₂]
    obtain ⟨hz, hzi⟩ := hspec
    have hzℓ := rel_of_blockIndex pF (.inr (.inl hz)) hF hzi
    have hz' : ¬ L₁ (rep (blockIndex (fuse W₁ W₂ x₀ y₀) ℓ)) := hW₂ _ hz
    rw [blockIndex_eq h₂ (fuse_off h₁ hW₁ hzℓ hz' hl)]
  have fR : ∀ {ℓ : StableSite}, f (2 * blockIndex P₂ ℓ + 1, ℓ.key) =
      (2 * blockIndex P₂ ℓ + 1, ℓ.key) := fun {ℓ} => by
    simp only [f, show (2 * blockIndex P₂ ℓ + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  refine acyclic_map (R' := incidence N W₂ P₂) f ?_ ?_ ?_ hf
  · intro a b v w ha hb hd
    obtain ⟨ℓ, hF, hp, hN, H⟩ := incidence_dual_lt ha hb hd
    have hw : W₂ ℓ ℓ := fuse_off h₁ hW₁ hF (hP₂ ℓ hp) (hP₂ ℓ hp)
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · rw [fL hF hp, fR]
      exact ⟨_, _, incidence_left hw hN, incidence_right hp hN, dual_site_stable ℓ⟩
    · rw [fR, fL hF hp]
      exact ⟨_, _, incidence_right hp hN, incidence_left hw hN, (dual_site_stable ℓ).symm⟩
  · intro a b h
    simp only [f, h]
    split
    · rfl
    · exact h
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, hF, hp, -, H⟩ := incidence_dual_lt ha ha₀ hd
    obtain ⟨ℓ', hF', hp', -, H'⟩ := incidence_dual_lt hb hb₀ hd'
    rcases H with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;>
      rcases H' with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
    · rw [fL hF hp, fL hF' hp'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      rfl
    · rw [fL hF hp, fR] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fR, fL hF' hp'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fR, fR] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      rfl

/-- **Every component of `H(fuse W₁ W₂ x₀ y₀, P₂)` meets `L₁` in the fusion's domain**, when
`G(W₂, P₂)` is connected: a site of `L₁` is its own witness, and every other site is joined to
`y₀` through `W₂` and `P₂`, and so to `x₀` through the fused block. -/
theorem noEmpty_fuse (h₁ : IsPart W₁) (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ) (hP₂ : ∀ ℓ, P₂ ℓ ℓ → ¬ L₁ ℓ)
    (hx₀ : W₁ x₀ x₀) (hy₀ : W₂ y₀ y₀) (hc : Connected W₂ P₂) :
    NoEmpty (fuse W₁ W₂ x₀ y₀) P₂ L₁ := by
  intro z hz
  by_cases hl : L₁ z
  · have hF : fuse W₁ W₂ x₀ y₀ z z := hz.elim id fun h => (hP₂ z h hl).elim
    exact ⟨z, hl, hF, .left hF⟩
  · have hd : Dom W₂ P₂ z :=
      hz.elim (fun h => .inl (fuse_off h₁ hW₁ h hl hl)) .inr
    have hp : BlockPath W₂ P₂ y₀ z := hc y₀ z (.inl hy₀) hd
    have hp' : BlockPath (fuse W₁ W₂ x₀ y₀) P₂ y₀ z :=
      hp.lift (fun _ _ h => .left (.inr (.inl h))) (fun _ _ h => .right h)
    exact ⟨x₀, hW₁ x₀ hx₀, .inl hx₀, .trans (.left (.inr (.inr (.inl ⟨hx₀, hy₀⟩)))) hp'⟩

/-- **Two trees glued at one vertex make a tree**: if `G(W₁, P₁)` and `G(W₂, P₂)` are trees, with
`W₁` and `P₁` on `L₁`, `W₂` and `P₂` off it, then `G(fuse W₁ W₂ x₀ y₀, P₁ ∪ P₂)` is a tree, for any
sites `x₀` of `W₁` and `y₀` of `W₂`. Lemma 3 backwards (`tree_of_compose`), with `Q` the fusion
and `fuse ∘ P₂ = W₁` (`comp_fuse`). No domain needs to be nonempty. -/
theorem tree_fuse_union (h₁ : IsPart W₁) (h₂ : IsPart W₂) (hP₁ : IsPart P₁) (hP₂ : IsPart P₂)
    (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ) (hW₂ : ∀ ℓ, W₂ ℓ ℓ → ¬ L₁ ℓ) (hd₁ : ∀ ℓ, P₁ ℓ ℓ → L₁ ℓ)
    (hd₂ : ∀ ℓ, P₂ ℓ ℓ → ¬ L₁ ℓ) (hx₀ : W₁ x₀ x₀) (hy₀ : W₂ y₀ y₀)
    (hN : ∀ ℓ, Dom (fuse W₁ W₂ x₀ y₀) P₂ ℓ → ℓ.key < N) (t₁ : Tree N W₁ P₁)
    (t₂ : Tree N W₂ P₂) : Tree N (fuse W₁ W₂ x₀ y₀) (union P₁ P₂) := by
  have pF : IsPart (fuse W₁ W₂ x₀ y₀) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hW₂ ℓ h' (hW₁ ℓ h)) x₀ y₀
  have S : Setting L₁ (fuse W₁ W₂ x₀ y₀) P₁ P₂ := ⟨pF, hP₁, hP₂, hd₁, hd₂⟩
  refine tree_of_compose S hN (forest_fuse_right h₁ h₂ hW₁ hd₂ hW₂ t₂.forest)
    (noEmpty_fuse h₁ hW₁ hd₂ hx₀ hy₀ t₂.connected) ?_
  rw [comp_fuse h₁ h₂ hW₁ hW₂ hd₂ hP₂]
  exact t₁

end Fuse

/-! ## The union of orthogonals is orthogonal to the fusions -/

section Gluing

variable {N : Nat}

/-- **Gluing.** For families `S₁` on `L₁` and `S₂` on `L₂`, apart, with `N` bounding the
keys of `L₁ ∪ L₂`: if `P₁` on `L₁` is orthogonal to every member of `S₁` and `P₂` on `L₂` to every
member of `S₂`, then `P₁ ∪ P₂` is orthogonal to every fusion of a member of `S₁` with a member of
`S₂`. No domain needs to be nonempty. -/
theorem union_orth_fuseFamily {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {S₁ S₂ : Part → Prop} (hS₁ : OnSites S₁ L₁) (hS₂ : OnSites S₂ L₂)
    (hN : ∀ ℓ, sitesUnion L₁ L₂ ℓ → ℓ.key < N) {P₁ P₂ : Part} (hP₁ : IsPart P₁)
    (hP₂ : IsPart P₂) (hd₁ : ∀ ℓ, P₁ ℓ ℓ → L₁ ℓ) (hd₂ : ∀ ℓ, P₂ ℓ ℓ → L₂ ℓ)
    (ho₁ : Orth N S₁ P₁) (ho₂ : Orth N S₂ P₂) : Orth N (FuseFamily S₁ S₂) (union P₁ P₂) := by
  rintro _ ⟨W₁, W₂, x, y, s₁, s₂, hx, hy, rfl⟩
  obtain ⟨p₁, d₁⟩ := hS₁ W₁ s₁
  obtain ⟨p₂, d₂⟩ := hS₂ W₂ s₂
  refine tree_fuse_union (L₁ := L₁) p₁ p₂ hP₁ hP₂ d₁ (fun ℓ h h' => hap ℓ h' (d₂ ℓ h)) hd₁
    (fun ℓ h h' => hap ℓ h' (hd₂ ℓ h)) hx hy (fun ℓ h => hN ℓ ?_) (ho₁ W₁ s₁) (ho₂ W₂ s₂)
  rcases h with (h | h | ⟨h, -⟩ | ⟨h, -⟩) | h
  · exact .inl (d₁ ℓ h)
  · exact .inr (d₂ ℓ h)
  · exact .inl (d₁ ℓ (p₁.left h))
  · exact .inr (d₂ ℓ (p₂.left h))
  · exact .inr (hd₂ ℓ h)

end Gluing

/-! ## The partition theorem at a par, with no nonemptiness -/

section Nonempty

variable {N : Nat}

/-- **A path through blocks of a partition and the empty one stays in one block.** -/
theorem rel_of_blockPath_empty {W : Part} (hW : IsPart W) {x y : StableSite}
    (h : BlockPath W SitePartition.empty x y) : W x y := by
  induction h with
  | left h => exact h
  | right h => exact h.elim
  | trans _ _ ih₁ ih₂ => exact hW.trans ih₁ ih₂

/-- **A partition orthogonal to the unions of two nonempty families, on apart sites, has a
site**: a site of a member of the first and one of a member of the second lie in different blocks
of their union, so only a block of the partition can join them. -/
theorem exists_site_of_orth_unionFamily {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {S₁ S₂ : Part → Prop} (hS₁ : OnSites S₁ L₁) (hS₂ : OnSites S₂ L₂) {W₁ W₂ : Part}
    (s₁ : S₁ W₁) (s₂ : S₂ W₂) {x y : StableSite} (hx : W₁ x x) (hy : W₂ y y) {Q : Part}
    (hQ : IsPart Q) (ho : Orth N (UnionFamily S₁ S₂) Q) : ∃ ℓ, Q ℓ ℓ := by
  refine Classical.byContradiction fun hne => ?_
  have hQe : Q = SitePartition.empty := funext fun a => funext fun b => propext
    ⟨fun h => hne ⟨a, hQ.left h⟩, False.elim⟩
  obtain ⟨p₁, d₁⟩ := hS₁ W₁ s₁
  obtain ⟨p₂, d₂⟩ := hS₂ W₂ s₂
  have t := ho _ ⟨W₁, W₂, s₁, s₂, rfl⟩
  rw [hQe] at t
  have hxy := rel_of_blockPath_empty
    (isPart_union p₁ p₂ fun ℓ h h' => hap ℓ (d₁ ℓ h) (d₂ ℓ h'))
    (t.connected x y (.inl (.inl hx)) (.inl (.inr hy)))
  rcases hxy with h | h
  · exact hap y (d₁ y (p₁.right h)) (d₂ y hy)
  · exact hap x (d₁ x hx) (d₂ x (p₂.left h))

/-- **The partition theorem at a par needs no nonemptiness hypothesis**: a partition orthogonal
to the witnesses of `(A ⅋ B)^⊥ = A^⊥ ⊗ B^⊥` has a site. -/
theorem partition_tree_par {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → formulaSites (.par A B) w ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → formulaSites (.par A B) w ℓ) (hPo : Orth N (Wit (.par A B) w) P)
    (hQo : Orth N (Wit (Formula.par A B).dual w) Q) : Tree N P Q := by
  obtain ⟨WA, hWA⟩ := wit_nonempty A.dual (child w .left)
  obtain ⟨WB, hWB⟩ := wit_nonempty B.dual (child w .right)
  obtain ⟨x, hx⟩ := wit_site hWA
  obtain ⟨y, hy⟩ := wit_site hWB
  obtain ⟨ℓ, hℓ⟩ := exists_site_of_orth_unionFamily (formulaSites_apart A B w)
    (onSites_wit_dual A _) (onSites_wit_dual B _) hWA hWB hx hy hQ hQo
  exact partition_tree hN hP hQ hPd hQd hPo hQo ⟨ℓ, .inr hℓ⟩

end Nonempty

end TranscendentalSyntax.MLL.LocalisedStellar
