import TranscendentalSyntax.PartitionOrthogonality

/-!
# Probe (B1): gluing partitions at a par

Research probe for #58 (C3), track B, task B1: pure partition combinatorics in the terms of the
main library's `PartitionOrthogonality`. Nothing here is about constellations.

**The gluing.** Let `P₁` be orthogonal to every partition of a family `S₁` on the sites `L₁`, and
`P₂` to every partition of a family `S₂` on the sites `L₂`, with `L₁` and `L₂` apart. Then
`union P₁ P₂` is orthogonal to every fusion `fuse W₁ W₂ a b` with `W₁ ∈ S₁`, `W₂ ∈ S₂`, `a` a site
of `W₁` and `b` one of `W₂` (`union_orth_fuseFamily`). The fusions form the witness family of a
par (`FuseFamily`, `wit_par`). The proof is lemma 3 backwards (`tree_of_compose`): the contraction
of the fusion against `P₂` is `W₁` (`comp_fuse`), `G(fuse, P₂)` is a forest because it is
`G(W₂, P₂)` with isolated vertices added and the fused block standing for `b`'s block
(`forest_fuse_right`), and every component of `H(fuse, P₂)` meets `L₁` through the fused block,
because `G(W₂, P₂)` is connected (`noEmpty_fuse`).

**Consequences.**
- At a formula's own par, the converse of lemma 2 (`union_orth_wit_par`), so a characterisation
  of `W(A ⅋ B)^⊥` (`orth_wit_par_iff`, with the library's `par_orth_split`).
- At the sequent's root placement: the par of `C₂` at `(1, [])` and `C₃` at `(2, [])`
  (`union_orth_rootPar`), and the iterated par of `C₁` at `(0, [])` with it
  (`union_orth_rootRight`), the family the reflection step of the associativity study needs for
  `P(t₁) ∪ P(u)`.

**Empty domains.** The gluing has no nonemptiness hypothesis: `P₁`, `P₂` or both may be empty.
The empty partition is orthogonal to a family exactly when every member of the family is one
block (`orth_empty_iff`), as at a literal (`empty_orth_wit_literal`), so both sides of a par of two
literals can be empty and their union is still orthogonal to the fusions
(`empty_orth_wit_par_literals`). The fused tree always has a vertex, the fused block. On the dual
side, a partition orthogonal to a union family of two nonempty families on apart sites always has
a site (`exists_site_of_orth_unionFamily`): so for a formula whose top connective is binary, the
hypothesis "not both empty" of `partition_tree` holds by itself (`partition_tree_par`,
`partition_tree_tensor`); it is needed only at a literal, where both empty partitions are
orthogonal to its witnesses and yet not to each other (`not_tree_empty_empty`).
-/

namespace TranscendentalSyntax.MLL.SitePartition.RelocPar

open SourceStellar

/-! ## The witness families of a par and a tensor -/

section Families

/-- **The fusions of two families**: one block of a member of `S₁` fused with one block of a
member of `S₂`. The witness family of a par. -/
def FuseFamily (S₁ S₂ : Part → Prop) : Part → Prop :=
  fun W => ∃ W₁ W₂ x y, S₁ W₁ ∧ S₂ W₂ ∧ W₁ x x ∧ W₂ y y ∧ W = fuse W₁ W₂ x y

/-- **The unions of two families.** The witness family of a tensor. -/
def UnionFamily (S₁ S₂ : Part → Prop) : Part → Prop :=
  fun W => ∃ W₁ W₂, S₁ W₁ ∧ S₂ W₂ ∧ W = union W₁ W₂

/-- **The witness partitions of `A ⅋ B` are the fusions of those of `A` and `B`.** -/
theorem wit_par (a b : Formula) (w : SequentVertex) :
    Wit (.par a b) w = FuseFamily (Wit a (child w .left)) (Wit b (child w .right)) := rfl

/-- **The witness partitions of `A ⊗ B` are the unions of those of `A` and `B`.** -/
theorem wit_tensor (a b : Formula) (w : SequentVertex) :
    Wit (.tensor a b) w = UnionFamily (Wit a (child w .left)) (Wit b (child w .right)) := rfl

/-- **A family of partitions of `L`**: each member a partition with its domain in `L`. -/
def OnSites (S : Part → Prop) (L : StableSite → Prop) : Prop :=
  ∀ W, S W → IsPart W ∧ ∀ ℓ, W ℓ ℓ → L ℓ

theorem onSites_wit (C : Formula) (w : SequentVertex) : OnSites (Wit C w) (formulaSites C w) :=
  fun _ h => ⟨(wit_basic h).1, (wit_basic h).2.1⟩

theorem onSites_wit_dual (C : Formula) (w : SequentVertex) :
    OnSites (Wit C.dual w) (formulaSites C w) :=
  fun _ h => wit_dual_basic h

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

theorem OnSites.unionFamily {S₁ S₂ : Part → Prop} {L₁ L₂ : StableSite → Prop}
    (h₁ : OnSites S₁ L₁) (h₂ : OnSites S₂ L₂) (hap : Apart L₁ L₂) :
    OnSites (UnionFamily S₁ S₂) (sitesUnion L₁ L₂) := by
  rintro _ ⟨W₁, W₂, s₁, s₂, rfl⟩
  obtain ⟨p₁, d₁⟩ := h₁ W₁ s₁
  obtain ⟨p₂, d₂⟩ := h₂ W₂ s₂
  exact ⟨isPart_union p₁ p₂ fun ℓ h h' => hap ℓ (d₁ ℓ h) (d₂ ℓ h'),
    fun ℓ h => h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr (d₂ ℓ h))⟩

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

/-! ## B1: the union of orthogonals is orthogonal to the fusions -/

section Gluing

variable {N : Nat}

/-- **B1, the gluing.** For families `S₁` on `L₁` and `S₂` on `L₂`, apart, with `N` bounding the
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

/-- **The union of two partitions on apart site sets is a partition on their union.** -/
theorem isPart_union_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂) {P₁ P₂ : Part}
    (hP₁ : IsPart P₁) (hP₂ : IsPart P₂) (hd₁ : ∀ ℓ, P₁ ℓ ℓ → L₁ ℓ) (hd₂ : ∀ ℓ, P₂ ℓ ℓ → L₂ ℓ) :
    IsPart (union P₁ P₂) ∧ ∀ ℓ, union P₁ P₂ ℓ ℓ → sitesUnion L₁ L₂ ℓ :=
  ⟨isPart_union hP₁ hP₂ fun ℓ h h' => hap ℓ (hd₁ ℓ h) (hd₂ ℓ h'),
    fun ℓ h => h.elim (fun h => .inl (hd₁ ℓ h)) (fun h => .inr (hd₂ ℓ h))⟩

/-- **The converse of lemma 2**: the union of a partition of the sites of `A` in `W(A)^⊥` and one
of the sites of `B` in `W(B)^⊥` lies in `W(A ⅋ B)^⊥`. -/
theorem union_orth_wit_par {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {PA PB : Part} (pA : IsPart PA)
    (pB : IsPart PB) (dA : ∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ)
    (dB : ∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ) (oA : Orth N (Wit A (child w .left)) PA)
    (oB : Orth N (Wit B (child w .right)) PB) : Orth N (Wit (.par A B) w) (union PA PB) :=
  union_orth_fuseFamily (formulaSites_apart A B w) (onSites_wit A _) (onSites_wit B _) hN pA pB
    dA dB oA oB

/-- **`W(A ⅋ B)^⊥` is exactly the unions of `W(A)^⊥` and `W(B)^⊥`**, on the sites of each side:
lemma 2 (`par_orth_split`) and its converse (`union_orth_wit_par`). -/
theorem orth_wit_par_iff {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {P : Part} (hP : IsPart P)
    (hPd : ∀ ℓ, P ℓ ℓ → formulaSites (.par A B) w ℓ) :
    Orth N (Wit (.par A B) w) P ↔
      ∃ PA PB, IsPart PA ∧ (∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ) ∧
        Orth N (Wit A (child w .left)) PA ∧ IsPart PB ∧
        (∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ) ∧ Orth N (Wit B (child w .right)) PB ∧
        P = union PA PB :=
  ⟨par_orth_split hN hP hPd, fun ⟨_, _, pA, dA, oA, pB, dB, oB, e⟩ =>
    e ▸ union_orth_wit_par hN pA pB dA dB oA oB⟩

end Gluing

/-! ## At the sequent's root placement -/

section Roots

variable {N : Nat}

/-- **The conclusions at distinct roots have apart sites** (the model's `roots_apart`, here for
the partition module, which does not import the model). -/
theorem rootSites_apart (C C' : Formula) {k k' : Nat} (hk : k ≠ k') :
    Apart (formulaSites C (k, [])) (formulaSites C' (k', [])) := fun _ h₁ h₂ =>
  hk ((index_of_below (formulaSites_below C _ h₁)).symm.trans
    (index_of_below (formulaSites_below C' _ h₂)))

/-- **The sites of `C₂` at `(1, [])` and `C₃` at `(2, [])`.** -/
abbrev rootParSites (C₂ C₃ : Formula) : StableSite → Prop :=
  sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))

/-- **The witness partitions of the par of `C₂` at `(1, [])` and `C₃` at `(2, [])`**: the
fusions of `W(C₂)` and `W(C₃)` at their roots. -/
abbrev rootParWit (C₂ C₃ : Formula) : Part → Prop :=
  FuseFamily (Wit C₂ (1, [])) (Wit C₃ (2, []))

/-- **The dual witness partitions there**: the unions of `W(C₂^⊥)` and `W(C₃^⊥)` at the roots. -/
abbrev rootParWitDual (C₂ C₃ : Formula) : Part → Prop :=
  UnionFamily (Wit C₂.dual (1, [])) (Wit C₃.dual (2, []))

/-- **The sites of the sequent `⊢ C₁, C₂, C₃` at its root placement**, bracketed to the right. -/
abbrev rootRightSites (C₁ C₂ C₃ : Formula) : StableSite → Prop :=
  sitesUnion (formulaSites C₁ (0, [])) (rootParSites C₂ C₃)

/-- **The witness partitions of `C₁ ⅋ (C₂ ⅋ C₃)` at the root placement**: the fusions of `W(C₁)`
with the fusions of `W(C₂)` and `W(C₃)`. -/
abbrev rootRightWit (C₁ C₂ C₃ : Formula) : Part → Prop :=
  FuseFamily (Wit C₁ (0, [])) (rootParWit C₂ C₃)

/-- **Its dual witness partitions**: the unions of `W(C₁^⊥)` with the unions of `W(C₂^⊥)` and
`W(C₃^⊥)`. -/
abbrev rootRightWitDual (C₁ C₂ C₃ : Formula) : Part → Prop :=
  UnionFamily (Wit C₁.dual (0, [])) (rootParWitDual C₂ C₃)

theorem rootParSites_apart (C₁ C₂ C₃ : Formula) :
    Apart (formulaSites C₁ (0, [])) (rootParSites C₂ C₃) := fun ℓ h₁ h =>
  h.elim (rootSites_apart C₁ C₂ (by decide) ℓ h₁) (rootSites_apart C₁ C₃ (by decide) ℓ h₁)

theorem onSites_rootParWit (C₂ C₃ : Formula) : OnSites (rootParWit C₂ C₃) (rootParSites C₂ C₃) :=
  (onSites_wit C₂ _).fuseFamily (onSites_wit C₃ _) (rootSites_apart C₂ C₃ (by decide))

theorem onSites_rootParWitDual (C₂ C₃ : Formula) :
    OnSites (rootParWitDual C₂ C₃) (rootParSites C₂ C₃) :=
  (onSites_wit_dual C₂ _).unionFamily (onSites_wit_dual C₃ _) (rootSites_apart C₂ C₃ (by decide))

theorem onSites_rootRightWit (C₁ C₂ C₃ : Formula) :
    OnSites (rootRightWit C₁ C₂ C₃) (rootRightSites C₁ C₂ C₃) :=
  (onSites_wit C₁ _).fuseFamily (onSites_rootParWit C₂ C₃) (rootParSites_apart C₁ C₂ C₃)

theorem onSites_rootRightWitDual (C₁ C₂ C₃ : Formula) :
    OnSites (rootRightWitDual C₁ C₂ C₃) (rootRightSites C₁ C₂ C₃) :=
  (onSites_wit_dual C₁ _).unionFamily (onSites_rootParWitDual C₂ C₃) (rootParSites_apart C₁ C₂ C₃)

/-- **B1 for the par of `C₂` and `C₃` at the root placement**: `P₂ ∪ P₃` is orthogonal to every
fusion of a witness of `C₂` at `(1, [])` with one of `C₃` at `(2, [])`. -/
theorem union_orth_rootPar {C₂ C₃ : Formula} (hN : ∀ ℓ, rootParSites C₂ C₃ ℓ → ℓ.key < N)
    {P₂ P₃ : Part} (hP₂ : IsPart P₂) (hP₃ : IsPart P₃)
    (hd₂ : ∀ ℓ, P₂ ℓ ℓ → formulaSites C₂ (1, []) ℓ) (hd₃ : ∀ ℓ, P₃ ℓ ℓ → formulaSites C₃ (2, []) ℓ)
    (ho₂ : Orth N (Wit C₂ (1, [])) P₂) (ho₃ : Orth N (Wit C₃ (2, [])) P₃) :
    Orth N (rootParWit C₂ C₃) (union P₂ P₃) :=
  union_orth_fuseFamily (rootSites_apart C₂ C₃ (by decide)) (onSites_wit C₂ _) (onSites_wit C₃ _)
    hN hP₂ hP₃ hd₂ hd₃ ho₂ ho₃

/-- **B1, the iterated case at the root placement**: for `P₁` on the sites of `C₁` at `(0, [])`
in `W(C₁)^⊥` and `P₂₃` on the sites of `C₂` at `(1, [])` and `C₃` at `(2, [])`, orthogonal to the
fusions of their witnesses, `P₁ ∪ P₂₃` is orthogonal to every witness of `C₁ ⅋ (C₂ ⅋ C₃)` at the
root placement. With `P₁ = P(t₁)` and `P₂₃ = P(u)`, this is the partition `P(t₁) ∪ P(u)` of the
reflection step. -/
theorem union_orth_rootRight {C₁ C₂ C₃ : Formula}
    (hN : ∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → ℓ.key < N) {P₁ P₂₃ : Part} (hP₁ : IsPart P₁)
    (hP₂₃ : IsPart P₂₃) (hd₁ : ∀ ℓ, P₁ ℓ ℓ → formulaSites C₁ (0, []) ℓ)
    (hd₂₃ : ∀ ℓ, P₂₃ ℓ ℓ → rootParSites C₂ C₃ ℓ) (ho₁ : Orth N (Wit C₁ (0, [])) P₁)
    (ho₂₃ : Orth N (rootParWit C₂ C₃) P₂₃) : Orth N (rootRightWit C₁ C₂ C₃) (union P₁ P₂₃) :=
  union_orth_fuseFamily (rootParSites_apart C₁ C₂ C₃) (onSites_wit C₁ _) (onSites_rootParWit C₂ C₃)
    hN hP₁ hP₂₃ hd₁ hd₂₃ ho₁ ho₂₃

end Roots

/-! ## Empty domains -/

section Empty

variable {N : Nat}

/-- **The empty partition.** -/
def emptyPart : Part := fun _ _ => False

theorem isPart_emptyPart : IsPart emptyPart := ⟨fun h => h, fun h _ => h⟩

/-- **A path through blocks of a partition and the empty one stays in one block.** -/
theorem blockPath_of_emptyPart {W : Part} (hW : IsPart W) {x y : StableSite}
    (h : BlockPath W emptyPart x y) : W x y := by
  induction h with
  | left h => exact h
  | right h => exact h.elim
  | trans _ _ ih₁ ih₂ => exact hW.trans ih₁ ih₂

/-- **The empty partition is orthogonal to `W` exactly when `W` is one block**: a site, and any
two of its sites in one block. -/
theorem tree_emptyPart_iff {W : Part} (hW : IsPart W) :
    Tree N W emptyPart ↔ (∃ x, W x x) ∧ ∀ x y, W x x → W y y → W x y := by
  constructor
  · intro t
    obtain ⟨x, hx⟩ := t.nonempty
    exact ⟨⟨x, hx.elim id False.elim⟩, fun x y hx hy =>
      blockPath_of_emptyPart hW (t.connected x y (.inl hx) (.inl hy))⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨forest_of_subsingleton fun _ _ _ h' => h'.elim, fun x y hx hy => ?_, ⟨x, .inl hx⟩⟩
    exact .left (h x y (hx.elim id False.elim) (hy.elim id False.elim))

/-- **The empty partition is orthogonal to a family exactly when every member is one block.** -/
theorem orth_empty_iff {S : Part → Prop} (hS : ∀ W, S W → IsPart W) :
    Orth N S emptyPart ↔ ∀ W, S W → (∃ x, W x x) ∧ ∀ x y, W x x → W y y → W x y :=
  ⟨fun h W hW => (tree_emptyPart_iff (hS W hW)).mp (h W hW),
    fun h W hW => (tree_emptyPart_iff (hS W hW)).mpr (h W hW)⟩

/-- **At a literal, the empty partition is orthogonal to the witnesses.** -/
theorem empty_orth_wit_literal {C : Formula} {w : SequentVertex}
    (hC : ∀ ℓ, formulaSites C w ℓ → ℓ = .address w) : Orth N (Wit C w) emptyPart :=
  (orth_empty_iff fun _ h => (wit_basic h).1).mpr fun W hW => by
    obtain ⟨p, d, c⟩ := wit_basic hW
    obtain ⟨x, hx⟩ := wit_site hW
    refine ⟨⟨x, hx⟩, fun x y hx hy => ?_⟩
    rw [hC x (d x hx), hC y (d y hy)]
    exact c _ (by rw [← hC x (d x hx)]; exact d x hx)

/-- **Both sides of a par of two literals may be empty**: the union of the two empty partitions
is orthogonal to its witnesses. -/
theorem empty_orth_wit_par_literals {A B : Formula} {w : SequentVertex}
    (hA : ∀ ℓ, formulaSites A (child w .left) ℓ → ℓ = .address (child w .left))
    (hB : ∀ ℓ, formulaSites B (child w .right) ℓ → ℓ = .address (child w .right))
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) :
    Orth N (Wit (.par A B) w) (union emptyPart emptyPart) :=
  union_orth_wit_par hN isPart_emptyPart isPart_emptyPart (fun _ h => h.elim) (fun _ h => h.elim)
    (empty_orth_wit_literal hA) (empty_orth_wit_literal hB)

/-- **A partition orthogonal to the unions of two nonempty families, on apart sites, has a
site**: a site of a member of the first and one of a member of the second lie in different blocks
of their union, so only a block of the partition can join them. -/
theorem exists_site_of_orth_unionFamily {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {S₁ S₂ : Part → Prop} (hS₁ : OnSites S₁ L₁) (hS₂ : OnSites S₂ L₂) {W₁ W₂ : Part}
    (s₁ : S₁ W₁) (s₂ : S₂ W₂) {x y : StableSite} (hx : W₁ x x) (hy : W₂ y y) {Q : Part}
    (hQ : IsPart Q) (ho : Orth N (UnionFamily S₁ S₂) Q) : ∃ ℓ, Q ℓ ℓ := by
  refine Classical.byContradiction fun hne => ?_
  have hQe : Q = emptyPart := funext fun a => funext fun b => propext
    ⟨fun h => hne ⟨a, hQ.left h⟩, False.elim⟩
  obtain ⟨p₁, d₁⟩ := hS₁ W₁ s₁
  obtain ⟨p₂, d₂⟩ := hS₂ W₂ s₂
  have t := ho _ ⟨W₁, W₂, s₁, s₂, rfl⟩
  rw [hQe] at t
  have hxy := blockPath_of_emptyPart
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

/-- **The same at a tensor**: a partition orthogonal to the witnesses of `A ⊗ B` has a site. -/
theorem partition_tree_tensor {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.tensor A B) w ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → formulaSites (.tensor A B) w ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → formulaSites (.tensor A B) w ℓ) (hPo : Orth N (Wit (.tensor A B) w) P)
    (hQo : Orth N (Wit (Formula.tensor A B).dual w) Q) : Tree N P Q := by
  obtain ⟨WA, hWA⟩ := wit_nonempty A (child w .left)
  obtain ⟨WB, hWB⟩ := wit_nonempty B (child w .right)
  obtain ⟨x, hx⟩ := wit_site hWA
  obtain ⟨y, hy⟩ := wit_site hWB
  obtain ⟨ℓ, hℓ⟩ := exists_site_of_orth_unionFamily (formulaSites_apart A B w)
    (onSites_wit A _) (onSites_wit B _) hWA hWB hx hy hP hPo
  exact partition_tree hN hP hQ hPd hQd hPo hQo ⟨ℓ, .inl hℓ⟩

/-- **At a literal, "not both empty" cannot be dropped**: the two empty partitions are orthogonal
to the witnesses of the literal and of its dual, and not to each other. -/
theorem not_tree_empty_empty : ¬ Tree N emptyPart emptyPart := fun t => by
  obtain ⟨x, hx⟩ := t.nonempty
  exact hx.elim id id

end Empty

end TranscendentalSyntax.MLL.SitePartition.RelocPar
