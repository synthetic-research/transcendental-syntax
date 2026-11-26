import TranscendentalSyntax.DerivationPartitions
import TranscendentalSyntax.PartitionGluing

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
glued at one vertex make a tree: the main library's `SitePartition.tree_fuse_union`
(`PartitionGluing`), Lemma 3 backwards. The gluing applies it to each fusion of a member of `S₁`
with one of `S₂` (`union_orth_fuseFamily`). A partition with no site that is orthogonal to the
union of two partitions on apart sites would join a site of each by a path through the blocks of
the union alone, and such a path stays in one block (`SitePartition.blockPath_empty`); so the
partition has a site (`exists_site_of_orth_unionFamily`).

**The key bound.** As in the main library's `PartitionOrthogonality`, the statements on trees ask
`N` to bound the keys of the sites: below the keys the incidence constellation loses links
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`).

**Its contract here.** None of the items of `LocalisedStellar.Core`: only the main library's
partitions, its gluing of two trees (`PartitionGluing`), the sites of a formula and its witness
partitions.

**Changes from the research proofs.** The statements are those of the probe, under the same names,
with the probe's `emptyPart` the main library's `SitePartition.empty`. The probe's gluing of two
trees with its steps (`tree_fuse_union`, `forest_fuse_right`, `noEmpty_fuse`, `fuse_off`) and its
`blockPath_of_emptyPart` are not ported: the gluing and the path lemma are the main library's
`SitePartition.tree_fuse_union`, with the probe's statement up to the order of two implicit
arguments, and `SitePartition.blockPath_empty` (`PartitionGluing`).

**Scope.** Orthogonality of partitions is `PartitionOrthogonality`'s, on partial partitions. The
facts are the main library's kind, and are here because the model's bracketings are what uses them.

**Not here.** The probe's converse and characterisation at a formula's own par, its facts on
literals, and its instances at the root placement. Statements of the research probe
`Probe/RelocParGluing.lean` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Orth Wit union fuse isPart_union isPart_fuse wit_basic
  wit_dual_basic wit_nonempty wit_site partition_tree tree_fuse_union blockPath_empty)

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
  have hxy := blockPath_empty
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
