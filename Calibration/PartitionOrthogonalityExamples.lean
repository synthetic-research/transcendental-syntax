import TranscendentalSyntax.DerivationPartitions

/-!
# Partition orthogonality on small cases

A calibration of `PartitionOrthogonality` and `DerivationPartitions` (#58, C3), on syntax alone:
partial partitions of stable sites, their incidence constellations, and the witness partitions
of a formula; no execution, behaviour or basis. The sites are the address sites `a` and `b` of
`⊢ X₀, X₀^⊥` at its root placement, `(0, ε)` and `(1, ε)`, with keys `3` and `5`, and `N = 64`
bounds them.

- **A tree** (`path_tree`): the block `{a, b}`, the axiom partition of the axiom link, against the
  blocks `{a}` and `{b}` is a path of three vertices, by `ax_tree`.
- **A cycle** (`double_not_forest`, `double_not_tree`): `{a, b}` against itself is two vertices
  joined by two links, a double link, so not a forest (`no_double`).
- **Disconnection** (`singles_not_connected`, `singles_not_tree`): `{a}, {b}` against itself is two
  components, each one link.
- **`N` must bound the keys** (`double_tree_below_keys`): with `N = 0` no ray has a position, the
  two links disappear, and `{a, b}` against itself passes for a tree. So `partition_tree` and
  `links_tree` ask `N` to bound the keys of the sites.
- **Partiality** (`single_empty_tree`, `empty_not_tree`, `empty_orth_atom`, `empty_orth_negAtom`,
  `partition_tree_needs_a_vertex`): the empty partition is orthogonal to `{a}`, one vertex and no
  link, but not to itself, which has no vertex. It lies in `W(X₀)^⊥` and in `W(X₀^⊥)^⊥` at `a`.
  So on partial partitions the orthogonal of the witness partitions of a literal contains a
  partition that is not total, and `partition_tree`'s hypothesis that `P` and `Q` are not both
  empty cannot be dropped: every other hypothesis holds for `P = Q = ∅` at `X₀`.
- **Not every organisation is a witness partition** (`cross_not_wit`): in
  `(a₀ ⅋ a₁) ⅋ (a₂ ⊗ a₃)` at `(0, ε)` (`C₄`), the partition `⟨[0,2],[1,3]⟩` of its leaves
  (`cross`: a partition, `cross_isPart`, of exactly the leaves, `cross_dom`) is no witness
  partition, since every witness partition puts `a₀` and `a₁` in one block (`wit_C₄`). That it is
  an organisation in Acclavio–Maieli's sense (CSL 2020, Def 37), from the derivation that splits
  `⊢ a₀, a₁, a₂ ⊗ a₃` into `⊢ a₀, a₂` and `⊢ a₁, a₃`, is by hand: the library does not define
  organisations.
-/

namespace TranscendentalSyntax.MLL.PartitionOrthogonalityExamples

open SitePartition

/-! ## Two sites -/

/-- The address of `X₀` in `⊢ X₀, X₀^⊥` at its root placement. -/
def u : SequentVertex := (0, [])

/-- The address of `X₀^⊥`. -/
def v : SequentVertex := (1, [])

/-- **The block `{a, b}`**: the axiom partition of the axiom link `(u, v)`. -/
abbrev pairBlock : Part := linkPart [(u, v)]

/-- **The blocks `{a}` and `{b}`.** -/
abbrev singles : Part := union (single (.address u)) (single (.address v))

theorem pairBlock_isPart : IsPart pairBlock := isPart_linkPart_single u v

theorem pairBlock_rel {x y : StableSite} (hx : x = .address u ∨ x = .address v)
    (hy : y = .address u ∨ y = .address v) : pairBlock x y :=
  linkPart_single.mpr ⟨hx, hy⟩

/-! ## A tree, a cycle, a disconnection -/

/-- **A tree**: `{a, b}` against `{a}` and `{b}`, a path of three vertices. -/
theorem path_tree : Tree 64 pairBlock singles :=
  ax_tree (by decide) (by decide) (by decide) (isPart_single _) (isPart_single _)
    (fun _ h => h.1) (fun _ h => h.1)

/-- **A cycle**: `{a, b}` against itself has two links between its two vertices, at `a` and at
`b`, so it is not a forest. -/
theorem double_not_forest : ¬ Forest 64 pairBlock pairBlock := fun hac => by
  have ha : pairBlock (.address u) (.address u) := pairBlock_rel (.inl rfl) (.inl rfl)
  have hb : pairBlock (.address v) (.address v) := pairBlock_rel (.inr rfl) (.inr rfl)
  have e := blockIndex_eq pairBlock_isPart (pairBlock_rel (.inr rfl) (.inl rfl))
  have r₁ := incidence_left (N := 64) (Q := pairBlock) ha (by decide)
  have r₂ := incidence_right (N := 64) (P := pairBlock) ha (by decide)
  have r₃ := incidence_left (N := 64) (Q := pairBlock) hb (by decide)
  have r₄ := incidence_right (N := 64) (P := pairBlock) hb (by decide)
  rw [e] at r₃ r₄
  exact no_double hac r₁ r₂ (dual_site_stable _) r₃ r₄ (dual_site_stable _) (by decide)

theorem double_not_tree : ¬ Tree 64 pairBlock pairBlock := fun h => double_not_forest h.forest

/-- **A disconnection**: `{a}, {b}` against itself joins no site to another. -/
theorem singles_not_connected : ¬ Connected singles singles := fun h => by
  have same : ∀ {x y : StableSite}, BlockPath singles singles x y → x = y := by
    intro x y h
    induction h with
    | left h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    | right h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact absurd (same (h (.address u) (.address v) (.inl (.inl ⟨rfl, rfl⟩))
    (.inl (.inr ⟨rfl, rfl⟩)))) (by decide)

theorem singles_not_tree : ¬ Tree 64 singles singles := fun h =>
  singles_not_connected h.connected

/-- **`N` must bound the keys**: below `0` no ray has a position, so `{a, b}` against itself has
no link and passes for a tree. -/
theorem double_tree_below_keys : Tree 0 pairBlock pairBlock where
  forest := fun t _ _ _ => by
    obtain ⟨_, _, hv, hw, hd⟩ := t.linkedRefs
    obtain ⟨_, _, _, h, _⟩ := incidence_dual_lt hv hw hd
    exact absurd h (Nat.not_lt_zero _)
  connected := fun _ _ hx hy => .left (pairBlock_rel (linkPart_single.mp (hx.elim id id)).1
    (linkPart_single.mp (hy.elim id id)).1)
  nonempty := ⟨.address u, .inl (pairBlock_rel (.inl rfl) (.inl rfl))⟩

/-! ## Partiality -/

/-- **The empty partition against one block**: one vertex and no link, a tree. -/
theorem single_empty_tree (N : Nat) (ℓ : StableSite) : Tree N (single ℓ) empty :=
  tree_single_site (fun _ h => h.elim (fun h => h.1) (fun h => h.elim)) (.inl ⟨rfl, rfl⟩)

/-- **The empty partition against itself**: no vertex, so no tree. -/
theorem empty_not_tree (N : Nat) : ¬ Tree N empty empty := fun h =>
  let ⟨_, hx⟩ := h.nonempty
  hx.elim id id

/-- **The empty partition is in `W(Xᵢ)^⊥`.** -/
theorem empty_orth_atom (N i : Nat) (w : SequentVertex) : Orth N (Wit (.atom i) w) empty :=
  fun _ (h : _ = single (.address w)) => h ▸ single_empty_tree N _

/-- **The empty partition is in `W(Xᵢ^⊥)^⊥`.** -/
theorem empty_orth_negAtom (N i : Nat) (w : SequentVertex) : Orth N (Wit (.negAtom i) w) empty :=
  fun _ (h : _ = single (.address w)) => h ▸ single_empty_tree N _

/-- **`partition_tree` needs a vertex**: at `X₀` with `N = 64`, `P = Q = ∅` meets every hypothesis
of `partition_tree` but that they are not both empty, and they are not orthogonal. -/
theorem partition_tree_needs_a_vertex :
    (∀ ℓ, formulaSites (.atom 0) u ℓ → ℓ.key < 64) ∧ IsPart empty ∧
      (∀ ℓ, empty ℓ ℓ → formulaSites (.atom 0) u ℓ) ∧ Orth 64 (Wit (.atom 0) u) empty ∧
      Orth 64 (Wit (Formula.atom 0).dual u) empty ∧ ¬ Tree 64 empty empty :=
  ⟨fun _ h => h ▸ by decide, isPart_empty, fun _ h => h.elim, empty_orth_atom 64 0 u,
    empty_orth_negAtom 64 0 u, empty_not_tree 64⟩

/-! ## An organisation that is not a witness partition -/

/-- `(a₀ ⅋ a₁) ⅋ (a₂ ⊗ a₃)`. -/
def C₄ : Formula := .par (.par (.atom 0) (.atom 1)) (.tensor (.atom 2) (.atom 3))

/-- The leaf of `C₄` at the route `π` from its root `(0, ε)`. -/
def leaf (π : List Branch) : StableSite := .address (0, π)

/-- **`⟨[0,2],[1,3]⟩`**: `a₀` with `a₂`, and `a₁` with `a₃`. -/
def cross : Part := fun x y =>
  (x ∈ [leaf [.left, .left], leaf [.right, .left]] ∧
      y ∈ [leaf [.left, .left], leaf [.right, .left]]) ∨
    (x ∈ [leaf [.left, .right], leaf [.right, .right]] ∧
      y ∈ [leaf [.left, .right], leaf [.right, .right]])

/-- **`cross` is a partition**: its two blocks are apart. -/
theorem cross_isPart : IsPart cross where
  symm := fun h => h.elim (fun ⟨h₁, h₂⟩ => .inl ⟨h₂, h₁⟩) (fun ⟨h₁, h₂⟩ => .inr ⟨h₂, h₁⟩)
  trans := by
    have apart : ∀ {y : StableSite}, y ∈ [leaf [.left, .left], leaf [.right, .left]] →
        y ∈ [leaf [.left, .right], leaf [.right, .right]] → False := by
      intro y h h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
      rcases h with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
    rintro x y z (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩)
    · exact .inl ⟨h₁, h₄⟩
    · exact (apart h₂ h₃).elim
    · exact (apart h₃ h₂).elim
    · exact .inr ⟨h₁, h₄⟩

/-- **`cross` is a partition of exactly the leaves of `C₄`.** -/
theorem cross_dom (ℓ : StableSite) : cross ℓ ℓ ↔ formulaSites C₄ (0, []) ℓ := by
  show _ ↔ (ℓ = leaf [.left, .left] ∨ ℓ = leaf [.left, .right]) ∨
    (ℓ = leaf [.right, .left] ∨ ℓ = leaf [.right, .right])
  simp only [cross, List.mem_cons, List.not_mem_nil, or_false, and_self]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp

/-- **Every witness partition of `C₄` puts `a₀` and `a₁` in one block**: the fusion at the inner
`⅋` joins them, and the outer one keeps that block. -/
theorem wit_C₄ {W : Part} (h : Wit C₄ (0, []) W) :
    W (leaf [.left, .left]) (leaf [.left, .right]) := by
  obtain ⟨W₁, W₂, x, y, h₁, -, -, -, rfl⟩ := h
  obtain ⟨V₁, V₂, x', y', rfl, rfl, hx', hy', rfl⟩ := h₁
  obtain ⟨rfl, -⟩ := hx'
  obtain ⟨rfl, -⟩ := hy'
  exact .inl (.inr (.inr (.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)))

/-- **`⟨[0,2],[1,3]⟩` is not a witness partition of `(a₀ ⅋ a₁) ⅋ (a₂ ⊗ a₃)`**: it keeps `a₀` and
`a₁` apart. -/
theorem cross_not_wit : ¬ Wit C₄ (0, []) cross := fun h =>
  absurd (wit_C₄ h) (by unfold cross; decide)

end TranscendentalSyntax.MLL.PartitionOrthogonalityExamples
