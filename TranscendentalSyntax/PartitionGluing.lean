import TranscendentalSyntax.DerivationPartitions

/-!
# Gluing two trees of partitions at one block of each

Supporting lemmas for `CellNetWitnesses`: the gluing that the `⊗` step of Theorem W needs, from
`PartitionOrthogonality`'s lemma 3 (`forest_compose`, `tree_of_compose`) and `comp_fuse`.

- **The gluing** (`tree_fuse_union`). Let `G(U₁, Q₁)` and `G(U₂, Q₂)` be trees, with `U₁` and `Q₁`
  on a set of sites `L₁` and `U₂` and `Q₂` off it. Fusing the block of a site `a` of `U₁` with the
  block of a site `b` of `U₂` gives the tree `G(fuse U₁ U₂ a b, Q₁ ∪ Q₂)`. The proof is lemma 3
  (⇐), contracting `H(fuse U₁ U₂ a b, Q₂)`:
  - that graph is a forest, by lemma 3's acyclicity applied on the other side with nothing to
    contract against (`forest_fuse_right`), since `fuse U₁ U₂ a b ∘ ∅` is `U₂` on `U₂`'s side
    (`comp_fuse_empty`, with `blockPath_empty`);
  - no block of the contraction is empty: every site of the second side reaches `b` in
    `G(U₂, Q₂)`, and the fused block joins `b` to `a`;
  - the contraction is `U₁` (`comp_fuse`), and `G(U₁, Q₁)` is the first tree.
- **Reassociation** (`fuse_union_union`): a fusion beside the union of two partitions that miss
  the fused sites is the fusion of the unions.
- **Single sites** (`forest_of_singletons`): `G(P, Q)` is a forest when every block of `Q` is a
  single site.

**Its place.** A supporting module (role S): the partition lemmas of the `⊗` and axiom steps of
Theorem W (`CellNetWitnesses`; #58, C3).

**The hypotheses of the gluing.**
- `a` must lie in `U₁`'s domain, and `b` in `U₂`'s. Without either, the fusion is the union, the
  two trees are not joined, and the glued graph is not connected (by hand).
- The side conditions on `L₁` make the fusion a partition (`isPart_fuse`).
- `N` bounds the keys for lemma 3 only. The domain of `Q₂` need not lie in that of `U₂`.

**Copies.** Three of these lemmas are in `Experiments` (role X), and are proved again here, in the
namespace of the partitions, for the main library:
- `tree_fuse_union` has the statement of `LocalisedStellar.tree_fuse_union`
  (`LocalisedStellar.PartitionGluing`), whose proof also goes through lemma 3 (⇐). The forest is
  proved differently: `LocalisedStellar.forest_fuse_right` relabels `G(W₂, P₂)` and needs no key
  bound, while `forest_fuse_right` here is lemma 3's acyclicity with nothing to contract against;
- `blockPath_empty` is `LocalisedStellar.rel_of_blockPath_empty`, in the same module;
- `forest_of_singletons` is `LocalisedStellar.forest_of_singletons` (`LocalisedStellar.FusedWires`).

This is a known duplication, for a later consolidation into `PartitionOrthogonality`.

**Sources.** In graph terms, the gluing identifies a vertex of one tree with a vertex of another,
which gives a tree; that is standard. The form for partial partitions and the Lean proofs are ours
(#58, C3).
-/

namespace TranscendentalSyntax.MLL.SitePartition

open SourceStellar

/-- **A path through `P` and nothing is a step of `P`**, for a partition `P`. -/
theorem blockPath_empty {P : Part} (hP : IsPart P) {x y : StableSite}
    (h : BlockPath P empty x y) : P x y := by
  induction h with
  | left h => exact h
  | right h => exact h.elim
  | trans _ _ ih₁ ih₂ => exact hP.trans ih₁ ih₂

/-- **`fuse U₁ U₂ a b ∘ ∅ = U₂`** on the side `L₂` of `U₂`, when `U₁` lies off `L₂`. -/
theorem comp_fuse_empty {L₂ : StableSite → Prop} {U₁ U₂ : Part} (h₁ : IsPart U₁) (h₂ : IsPart U₂)
    (hU₁ : ∀ ℓ, U₁ ℓ ℓ → ¬ L₂ ℓ) (hU₂ : ∀ ℓ, U₂ ℓ ℓ → L₂ ℓ) {a b : StableSite} :
    comp (fuse U₁ U₂ a b) empty L₂ = U₂ := by
  have pF : IsPart (fuse U₁ U₂ a b) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hU₁ ℓ h (hU₂ ℓ h')) a b
  funext x y
  apply propext
  constructor
  · rintro ⟨lx, -, ly, -, hp⟩
    rcases blockPath_empty pF hp with h | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd lx (hU₁ x (h₁.left h))
    · exact h
    · exact absurd lx (hU₁ x (h₁.left h))
    · exact absurd ly (hU₁ y (h₁.left h))
  · intro h
    exact ⟨hU₂ x (h₂.left h), .inr (.inl (h₂.left h)), hU₂ y (h₂.right h),
      .inr (.inl (h₂.right h)), .left (.inr (.inl h))⟩

/-- **`H(fuse U₁ U₂ a b, Q₂)` is a forest when `G(U₂, Q₂)` is**, with `U₂` and `Q₂` on `L₂` and
`U₁` off it: lemma 3's acyclicity with `Y = ∅`. -/
theorem forest_fuse_right {N : Nat} {L₂ : StableSite → Prop} {U₁ U₂ Q₂ : Part}
    (h₁ : IsPart U₁) (h₂ : IsPart U₂) (hQ₂ : IsPart Q₂)
    (hU₁ : ∀ ℓ, U₁ ℓ ℓ → ¬ L₂ ℓ) (hU₂ : ∀ ℓ, U₂ ℓ ℓ → L₂ ℓ) (hQ₂L : ∀ ℓ, Q₂ ℓ ℓ → L₂ ℓ)
    {a b : StableSite} (hN : ∀ ℓ, Dom (fuse U₁ U₂ a b) empty ℓ → ℓ.key < N)
    (hf : Forest N U₂ Q₂) : Forest N (fuse U₁ U₂ a b) Q₂ := by
  have pF : IsPart (fuse U₁ U₂ a b) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hU₁ ℓ h (hU₂ ℓ h')) a b
  have S : Setting L₂ (fuse U₁ U₂ a b) Q₂ empty :=
    ⟨pF, hQ₂, isPart_empty, hQ₂L, fun _ h => h.elim⟩
  have h := (forest_compose S hN).mpr
    ⟨forest_of_subsingleton fun _ _ _ h => h.elim, by rwa [comp_fuse_empty h₁ h₂ hU₁ hU₂]⟩
  rwa [union_empty] at h

/-- **The gluing of the `⊗` step**: two trees `G(U₁, Q₁)` and `G(U₂, Q₂)` on apart sides, glued
at the block of `a` in `U₁` and the block of `b` in `U₂`, give the tree
`G(fuse U₁ U₂ a b, Q₁ ∪ Q₂)`. -/
theorem tree_fuse_union {N : Nat} {L₁ : StableSite → Prop} {U₁ U₂ Q₁ Q₂ : Part}
    (h₁ : IsPart U₁) (h₂ : IsPart U₂) (hQ₁ : IsPart Q₁) (hQ₂ : IsPart Q₂)
    (hU₁ : ∀ ℓ, U₁ ℓ ℓ → L₁ ℓ) (hU₂ : ∀ ℓ, U₂ ℓ ℓ → ¬ L₁ ℓ)
    (hQ₁L : ∀ ℓ, Q₁ ℓ ℓ → L₁ ℓ) (hQ₂L : ∀ ℓ, Q₂ ℓ ℓ → ¬ L₁ ℓ)
    {a b : StableSite} (ha : U₁ a a) (hb : U₂ b b)
    (hN : ∀ ℓ, Dom (fuse U₁ U₂ a b) Q₂ ℓ → ℓ.key < N)
    (t₁ : Tree N U₁ Q₁) (t₂ : Tree N U₂ Q₂) : Tree N (fuse U₁ U₂ a b) (union Q₁ Q₂) := by
  have pF : IsPart (fuse U₁ U₂ a b) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hU₂ ℓ h' (hU₁ ℓ h)) a b
  have S : Setting L₁ (fuse U₁ U₂ a b) Q₁ Q₂ := ⟨pF, hQ₁, hQ₂, hQ₁L, hQ₂L⟩
  have hf : Forest N (fuse U₁ U₂ a b) Q₂ :=
    forest_fuse_right (L₂ := fun ℓ => ¬ L₁ ℓ) h₁ h₂ hQ₂ (fun ℓ h h' => h' (hU₁ ℓ h)) hU₂ hQ₂L
      (fun ℓ h => hN ℓ (h.elim .inl fun h => h.elim)) t₂.forest
  -- the fused block joins `a` to every site of the second side
  have hne : NoEmpty (fuse U₁ U₂ a b) Q₂ L₁ := by
    intro z hz
    by_cases hl : L₁ z
    · have hfz : fuse U₁ U₂ a b z z := hz.elim id fun h => (hQ₂L z h hl).elim
      exact ⟨z, hl, hfz, .left hfz⟩
    · have hz₂ : Dom U₂ Q₂ z := by
        rcases hz with (h | h | ⟨h, -⟩ | ⟨-, h⟩) | h
        · exact (hl (hU₁ z (h₁.left h))).elim
        · exact .inl h
        · exact (hl (hU₁ z (h₁.left h))).elim
        · exact (hl (hU₁ z (h₁.left h))).elim
        · exact .inr h
      have hp : BlockPath U₂ Q₂ b z := t₂.connected b z (.inl hb) hz₂
      have hp' : BlockPath (fuse U₁ U₂ a b) Q₂ b z :=
        hp.lift (fun _ _ h => .left (.inr (.inl h))) (fun _ _ h => .right h)
      exact ⟨a, hU₁ a ha, .inl ha, .trans (.left (.inr (.inr (.inl ⟨ha, hb⟩)))) hp'⟩
  have ht : Tree N (comp (fuse U₁ U₂ a b) Q₂ L₁) Q₁ := by
    rw [comp_fuse h₁ h₂ hU₁ hU₂ hQ₂L hQ₂]
    exact t₁
  exact tree_of_compose S hN hf hne ht

/-- **Reassociation of a fusion**: `fuse W₁ W₂ a b ∪ (R₁ ∪ R₂) = fuse (W₁ ∪ R₁) (W₂ ∪ R₂) a b`,
when `a` is not in `R₁`'s domain and `b` is not in `R₂`'s. -/
theorem fuse_union_union {W₁ W₂ R₁ R₂ : Part} (h₁ : IsPart R₁) (h₂ : IsPart R₂)
    {a b : StableSite} (ha : ¬ R₁ a a) (hb : ¬ R₂ b b) :
    union (fuse W₁ W₂ a b) (union R₁ R₂) = fuse (union W₁ R₁) (union W₂ R₂) a b := by
  funext x y
  apply propext
  constructor
  · rintro ((h | h | ⟨h, h'⟩ | ⟨h, h'⟩) | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl ⟨.inl h, .inl h'⟩))
    · exact .inr (.inr (.inr ⟨.inl h, .inl h'⟩))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))
  · rintro ((h | h) | (h | h) | ⟨h | h, h' | h'⟩ | ⟨h | h, h' | h'⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inr h)
    · exact .inl (.inr (.inr (.inl ⟨h, h'⟩)))
    · exact (hb (h₂.right h')).elim
    · exact (ha (h₁.right h)).elim
    · exact (ha (h₁.right h)).elim
    · exact .inl (.inr (.inr (.inr ⟨h, h'⟩)))
    · exact (ha (h₁.right h')).elim
    · exact (hb (h₂.right h)).elim
    · exact (hb (h₂.right h)).elim

/-- **A forest when the blocks of `Q` are single sites.** A walk that does not go back cannot leave
a block of `Q` by another link than the one it came in by, so it has at most two traversals, and
cannot return. -/
theorem forest_of_singletons {N : Nat} {P Q : Part} (hQ : ∀ x y, Q x y → x = y) :
    Forest N P Q := by
  have refs : ∀ d : DependencyDart (incidence N P Q) selectStable, ∃ ℓ, P ℓ ℓ ∧ Q ℓ ℓ ∧
      ((d.tailRef = (2 * blockIndex P ℓ, ℓ.key) ∧
          d.headRef = (2 * blockIndex Q ℓ + 1, ℓ.key)) ∨
        (d.tailRef = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧
          d.headRef = (2 * blockIndex P ℓ, ℓ.key))) := fun d => by
    obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
    obtain ⟨ℓ, hp, hq, H⟩ := incidence_dual hv hw hd
    exact ⟨ℓ, hp, hq, H.elim (fun ⟨a, b, _⟩ => .inl ⟨a, b⟩) (fun ⟨a, b, _⟩ => .inr ⟨a, b⟩)⟩
  -- the index of a block of `Q` is its site's key
  have bQ : ∀ ℓ, Q ℓ ℓ → blockIndex Q ℓ = ℓ.key := fun ℓ h => by
    unfold blockIndex
    rw [hQ _ _ (canon_spec h)]
  -- a traversal into a block of `Q` can only be followed by its reverse
  have back : ∀ u v : DependencyDart (incidence N P Q) selectStable, v.tail = u.head →
      u.headRef.1 % 2 = 1 → u.Reverses v := fun u v hc hodd => by
    obtain ⟨ℓ, hp, hq, H⟩ := refs u
    obtain ⟨ℓ', hp', hq', H'⟩ := refs v
    have c : v.tailRef.1 = u.headRef.1 := hc
    rw [DependencyDart.reverses_iff]
    rcases H with ⟨a, b⟩ | ⟨a, b⟩
    · rcases H' with ⟨a', b'⟩ | ⟨a', b'⟩
      · rw [a', b] at c
        simp only at c
        omega
      · rw [a', b] at c
        simp only at c
        have e : ℓ'.key = ℓ.key := by rw [← bQ ℓ' hq', ← bQ ℓ hq]; omega
        obtain rfl := StableSite.key_injective e
        exact ⟨a'.trans b.symm, b'.trans a.symm⟩
    · rw [b] at hodd
      simp only at hodd
      omega
  -- a walk past a block of `Q` stops there
  have stuck : ∀ u l : DependencyDart (incidence N P Q) selectStable, DependencyWalk u l →
      u.headRef.1 % 2 = 1 → l = u := fun u l w hodd => by
    cases w with
    | single => rfl
    | cons chain forward _ => exact (forward (back _ _ chain hodd)).elim
  intro t l w hcl
  cases w with
  | single =>
      obtain ⟨ℓ, -, -, H⟩ := refs t
      have e₁ : t.tail = t.tailRef.1 := rfl
      have e₂ : t.head = t.headRef.1 := rfl
      rcases H with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at e₁ <;> rw [b] at e₂ <;> simp only at e₁ e₂ <;>
        omega
  | @cons _ u _ chain forward rest =>
      obtain ⟨ℓ, hp, hq, H⟩ := refs t
      rcases H with ⟨a, b⟩ | ⟨a, b⟩
      · exact forward (back t u chain (by rw [b]; simp only; omega))
      · obtain ⟨ℓ', hp', hq', H'⟩ := refs u
        have c : u.tailRef.1 = t.headRef.1 := chain
        rcases H' with ⟨a', b'⟩ | ⟨a', b'⟩
        · have hl := stuck u l rest (by rw [b']; simp only; omega)
          rw [hl] at hcl
          have c' : u.headRef.1 = t.tailRef.1 := hcl
          rw [b', a] at c'
          simp only at c'
          have e : ℓ'.key = ℓ.key := by rw [← bQ ℓ' hq', ← bQ ℓ hq]; omega
          obtain rfl := StableSite.key_injective e
          exact forward ((DependencyDart.reverses_iff).mpr ⟨a'.trans b.symm, b'.trans a.symm⟩)
        · rw [a', b] at c
          simp only at c
          omega

end TranscendentalSyntax.MLL.SitePartition
