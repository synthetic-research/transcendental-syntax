import Probe.LinearComposition

/-!
# Research probe (#58, C3): linear arrows and their pairings (review 19's question)

**Never merged into main.** Part of the probe of review 19 on the linear sector of the localised
stellar model, branch `research/c3-linear-sector`.

**Linearity of variables does not imply binarity of stars.** A linear member pairs its leaves
(`pairPart`: two leaves in one block when one star carries one variable at both), and groups the
pairs into stars (`starPartition`). The pairing refines the grouping (`pairPart_le_starPartition`).
The forgetful map keeps the pairing and forgets the grouping.

**Euler's formula for forests of two partitions** (`forest_count_le`, `tree_iff_forest_count`).
A forest `G(P, Q)` with a vertex has at most one link fewer than vertices; it is a tree exactly
when it has exactly one link fewer. The count of a tree is the library's `tree_count`; the forest
inequality is proved by the same induction (a site in one domain only, or alone in its block, is
removed), and a forest with the tree's count is connected, since a second component would give
two links fewer than vertices.

**The image** (`linMember_pairing_forest`): the pairing of a linear member is a forest with every
member of the dual witness family, the forest pole, which is MLL+MIX correctness (ES2022's
`⊥fin`): splitting each star into its pairs refines a tree to a forest (`forest_mono`).

**The fibres** (`linMember_iff_forest_count`): a G-shaped constellation with linear classes is a
linear member exactly when its grouping is a forest with every member of the dual witness family
and has `k⊗ + 1` blocks. So over a pairing, the groupings that the tree condition admits are those
with `k⊗ + 1` groups that create no cycle with any member of the family.

**The example of review 19** (`review19_example`): at `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, the fused linear
star and the two binary stars have the same pairing (`pairPart_splitStars`); the first is a
linear member (`fusedStar_linMember`) and the second is not a member (`splitStars_not_placed`).
More generally, with no tensor every sign-tested member has one star
(`starCount_eq_one_of_noTensor`).

**Not in Lean** (research notes, [hand] and [computed]): that every MLL+MIX-correct pairing is
in the image (Fleury–Retoré's sequentialisation for MLL+MIX, then MIX by axiom fusion in G), and
the criterion for the groupings that keep acyclicity with one member `W` of the family (the
bipartite graph of the groups and the components of `G(W, pairing)`, one edge per pair, is a
forest).
-/

namespace TranscendentalSyntax.MLL.ProbeLinear

open SourceStellar
open LocalisedStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth DualWitFamily
  blockCount siteCount edgeCount without isPart_without forest_mono forest_symm
  blockCount_without_alone blockCount_without_other siteCount_erase siteCount_congr
  siteCount_eq_zero not_forest_of_leafless siteCount_or blockCount_union isPart_union union
  tree_count Rep edgeCount_comm siteCount_dom_comm exists_rep dualWitFamily_basic)

open Classical

/-! ## Euler's formula for forests of two partitions -/

section Euler

variable {N : Nat}

/-- **A partition with a site has a block.** -/
theorem one_le_blockCount {P : Part} (hP : IsPart P) (hN : ∀ x, P x x → x.key < N)
    {x : StableSite} (hx : P x x) : 1 ≤ blockCount N P := by
  obtain ⟨r, hr, hrep⟩ := exists_rep hP hx
  have := siteCount_erase (N := N) (A := Rep P) hrep (hN r (hP.right hr))
  unfold blockCount
  omega

/-- **The forest inequality, for fewer than `m` sites.** -/
def ForestHyp (N m : Nat) : Prop :=
  ∀ {P Q : Part}, IsPart P → IsPart Q → (∀ x, Dom P Q x → x.key < N) →
    siteCount N (Dom P Q) < m → Forest N P Q → (∃ x, Dom P Q x) →
      edgeCount N P Q + 1 ≤ blockCount N P + blockCount N Q

/-- **A site in the domain of `P` only** is removed: its block goes if it was alone there, and no
link goes. -/
theorem forest_pendant_step {m : Nat} (ih : ForestHyp N m) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N) (hm : siteCount N (Dom P Q) = m)
    (hf : Forest N P Q) {x : StableSite} (hx : P x x) (hxq : ¬ Q x x) :
    edgeCount N P Q + 1 ≤ blockCount N P + blockCount N Q := by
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
  have hf' : Forest N (without P x) Q := forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h) hf
  have hN' : ∀ y, Dom (without P x) Q y → y.key < N := fun y hy => hN y ((hdom y).mp hy).1
  have e₁ : edgeCount N (without P x) Q = edgeCount N P Q := siteCount_congr fun y _ =>
    ⟨fun ⟨h, h'⟩ => ⟨h.1, h'⟩, fun ⟨h, h'⟩ =>
      ⟨⟨h, fun e => hxq (e ▸ h'), fun e => hxq (e ▸ h')⟩, h'⟩⟩
  by_cases hs : ∀ y, P x y → y = x
  · have e₂ : blockCount N (without P x) + 1 = blockCount N P :=
      blockCount_without_alone hP hx hs (hN x (.inl hx))
    by_cases hrest : ∃ y, Dom P Q y ∧ y ≠ x
    · obtain ⟨y, hy, hyx⟩ := hrest
      have := ih hP' hQ hN' hcount hf' ⟨y, (hdom y).mpr ⟨hy, hyx⟩⟩
      omega
    · have e₀ : edgeCount N P Q = 0 := siteCount_eq_zero fun y _ h => by
        by_cases hyx : y = x
        · exact hxq (hyx ▸ h.2)
        · exact hrest ⟨y, .inl h.1, hyx⟩
      have := one_le_blockCount (N := N) hP (fun y hy => hN y (.inl hy)) hx
      omega
  · obtain ⟨z, hz, hzx⟩ : ∃ z, P x z ∧ z ≠ x := by
      refine Classical.byContradiction fun hn => hs fun y hy => ?_
      exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
    have e₂ : blockCount N (without P x) = blockCount N P :=
      blockCount_without_other hP hz hzx (fun y hy => hN y (.inl hy))
    have := ih hP' hQ hN' hcount hf' ⟨z, .inl ⟨hP.right hz, hzx, hzx⟩⟩
    omega

/-- **A site alone in its block of `P`, when every site is in both domains**, is removed with its
block of `P` and one link (and its block of `Q`, if alone there too). -/
theorem forest_leaf_step {m : Nat} (ih : ForestHyp N m) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N) (hm : siteCount N (Dom P Q) = m)
    (hf : Forest N P Q) (hboth : ∀ y, Dom P Q y → P y y ∧ Q y y) {x : StableSite} (hx : P x x)
    (hs : ∀ y, P x y → y = x) :
    edgeCount N P Q + 1 ≤ blockCount N P + blockCount N Q := by
  have hxq : Q x x := (hboth x (.inl hx)).2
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
  have hf' : Forest N (without P x) (without Q x) :=
    forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h.1) hf
  have hN' : ∀ y, Dom (without P x) (without Q x) y → y.key < N :=
    fun y hy => hN y ((hdom y).mp hy).1
  have e₁ : edgeCount N (without P x) (without Q x) + 1 = edgeCount N P Q := by
    unfold edgeCount
    rw [siteCount_erase (A := fun y => P y y ∧ Q y y) ⟨hx, hxq⟩ (hN x (.inl hx))]
    congr 1
    exact siteCount_congr fun y _ => ⟨fun ⟨h, h'⟩ => ⟨⟨h.1, h'.1⟩, h.2.1⟩,
      fun ⟨⟨h, h'⟩, hy⟩ => ⟨⟨h, hy, hy⟩, ⟨h', hy, hy⟩⟩⟩
  have e₂ : blockCount N (without P x) + 1 = blockCount N P :=
    blockCount_without_alone hP hx hs (hN x (.inl hx))
  by_cases hq : ∀ y, Q x y → y = x
  · have e₃ : blockCount N (without Q x) + 1 = blockCount N Q :=
      blockCount_without_alone hQ hxq hq (hN x (.inr hxq))
    by_cases hrest : ∃ y, Dom P Q y ∧ y ≠ x
    · obtain ⟨y, hy, hyx⟩ := hrest
      have := ih hP' hQ' hN' hcount hf' ⟨y, (hdom y).mpr ⟨hy, hyx⟩⟩
      omega
    · have e₀ : edgeCount N (without P x) (without Q x) = 0 := siteCount_eq_zero fun y _ h =>
        hrest ⟨y, .inl h.1.1, h.1.2.1⟩
      omega
  · obtain ⟨z, hz, hzx⟩ : ∃ z, Q x z ∧ z ≠ x := by
      refine Classical.byContradiction fun hn => hq fun y hy => ?_
      exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
    have e₃ : blockCount N (without Q x) = blockCount N Q :=
      blockCount_without_other hQ hz hzx (fun y hy => hN y (.inr hy))
    have := ih hP' hQ' hN' hcount hf' ⟨z, .inr ⟨hQ.right hz, hzx, hzx⟩⟩
    omega

/-- **The forest inequality**: a forest `G(P, Q)` with a vertex has at most one link fewer than
vertices, `#(dom P ∩ dom Q) + 1 ≤ #blocks(P) + #blocks(Q)`. By the induction of `tree_count`, with
no connectivity: a site in one domain only, or alone in its block, is removed; otherwise every
block has two sites, and there is a cycle (`not_forest_of_leafless`). -/
theorem forest_count_le {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) (hf : Forest N P Q) (hne : ∃ x, Dom P Q x) :
    edgeCount N P Q + 1 ≤ blockCount N P + blockCount N Q := by
  suffices h : ∀ m, ForestHyp N m from h _ hP hQ hN (Nat.lt_succ_self _) hf hne
  intro m
  induction m with
  | zero => intro P Q _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
      intro P Q hP hQ hN hlt hf hne
      by_cases hlt' : siteCount N (Dom P Q) < m
      · exact ih hP hQ hN hlt' hf hne
      have hm : siteCount N (Dom P Q) = m := by omega
      have hN' : ∀ x, Dom Q P x → x.key < N := fun x h => hN x h.symm
      have hm' : siteCount N (Dom Q P) = m := siteCount_dom_comm.trans hm
      by_cases hA : ∃ x, P x x ∧ ¬ Q x x
      · obtain ⟨x, hx, hxq⟩ := hA
        exact forest_pendant_step ih hP hQ hN hm hf hx hxq
      by_cases hA' : ∃ x, Q x x ∧ ¬ P x x
      · obtain ⟨x, hx, hxp⟩ := hA'
        have h := forest_pendant_step ih hQ hP hN' hm' (forest_symm hf) hx hxp
        rw [edgeCount_comm] at h
        omega
      have hboth : ∀ y, Dom P Q y → P y y ∧ Q y y := fun y hy => by
        rcases hy with h | h
        · exact ⟨h, Classical.byContradiction fun h' => hA ⟨y, h, h'⟩⟩
        · exact ⟨Classical.byContradiction fun h' => hA' ⟨y, h, h'⟩, h⟩
      by_cases hB : ∃ x, P x x ∧ ∀ y, P x y → y = x
      · obtain ⟨x, hx, hs⟩ := hB
        exact forest_leaf_step ih hP hQ hN hm hf hboth hx hs
      by_cases hB' : ∃ x, Q x x ∧ ∀ y, Q x y → y = x
      · obtain ⟨x, hx, hs⟩ := hB'
        have h := forest_leaf_step ih hQ hP hN' hm' (forest_symm hf)
          (fun y hy => (hboth y hy.symm).symm) hx hs
        rw [edgeCount_comm] at h
        omega
      exfalso
      obtain ⟨x₀, h₀⟩ := hne
      refine not_forest_of_leafless hP hQ hN hboth (fun x hx => ?_) (fun x hx => ?_) h₀ hf
      · refine Classical.byContradiction fun hn => hB ⟨x, hx, fun y hy => ?_⟩
        exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩
      · refine Classical.byContradiction fun hn => hB' ⟨x, hx, fun y hy => ?_⟩
        exact Classical.byContradiction fun hyx => hn ⟨y, hy, hyx⟩

/-- **A forest with the count of a tree is connected**: a second component would make the two
parts' forest inequalities give two links fewer than vertices. -/
theorem connected_of_forest_count {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) (hf : Forest N P Q)
    (hc : edgeCount N P Q + 1 = blockCount N P + blockCount N Q) : Connected P Q := by
  intro x y hx hy
  refine Classical.byContradiction fun hxy => ?_
  have closedP : ∀ a b, P a b → (BlockPath P Q x a ↔ BlockPath P Q x b) := fun a b h =>
    ⟨fun ha => .trans ha (.left h), fun hb => .trans hb (.left (hP.symm h))⟩
  have closedQ : ∀ a b, Q a b → (BlockPath P Q x a ↔ BlockPath P Q x b) := fun a b h =>
    ⟨fun ha => .trans ha (.right h), fun hb => .trans hb (.right (hQ.symm h))⟩
  let PK : Part := fun a b => P a b ∧ BlockPath P Q x a
  let PR : Part := fun a b => P a b ∧ ¬ BlockPath P Q x a
  let QK : Part := fun a b => Q a b ∧ BlockPath P Q x a
  let QR : Part := fun a b => Q a b ∧ ¬ BlockPath P Q x a
  have hPK : IsPart PK := ⟨fun ⟨h, ha⟩ => ⟨hP.symm h, (closedP _ _ h).mp ha⟩,
    fun ⟨h, ha⟩ ⟨h', _⟩ => ⟨hP.trans h h', ha⟩⟩
  have hPR : IsPart PR := ⟨fun ⟨h, ha⟩ => ⟨hP.symm h, fun hb => ha ((closedP _ _ h).mpr hb)⟩,
    fun ⟨h, ha⟩ ⟨h', _⟩ => ⟨hP.trans h h', ha⟩⟩
  have hQK : IsPart QK := ⟨fun ⟨h, ha⟩ => ⟨hQ.symm h, (closedQ _ _ h).mp ha⟩,
    fun ⟨h, ha⟩ ⟨h', _⟩ => ⟨hQ.trans h h', ha⟩⟩
  have hQR : IsPart QR := ⟨fun ⟨h, ha⟩ => ⟨hQ.symm h, fun hb => ha ((closedQ _ _ h).mpr hb)⟩,
    fun ⟨h, ha⟩ ⟨h', _⟩ => ⟨hQ.trans h h', ha⟩⟩
  have eP : union PK PR = P := funext fun a => funext fun b => propext
    ⟨fun h => h.elim (·.1) (·.1), fun h => by
      by_cases ha : BlockPath P Q x a
      · exact .inl ⟨h, ha⟩
      · exact .inr ⟨h, ha⟩⟩
  have eQ : union QK QR = Q := funext fun a => funext fun b => propext
    ⟨fun h => h.elim (·.1) (·.1), fun h => by
      by_cases ha : BlockPath P Q x a
      · exact .inl ⟨h, ha⟩
      · exact .inr ⟨h, ha⟩⟩
  have bP := blockCount_union (N := N) hPK hPR fun z h h' => h'.2 h.2
  have bQ := blockCount_union (N := N) hQK hQR fun z h h' => h'.2 h.2
  rw [eP] at bP
  rw [eQ] at bQ
  have eE : edgeCount N P Q = edgeCount N PK QK + edgeCount N PR QR := by
    unfold edgeCount
    rw [← siteCount_or fun z h h' => h'.1.2 h.1.2]
    refine siteCount_congr fun z _ => ⟨fun ⟨hp, hq⟩ => ?_, fun h => ?_⟩
    · by_cases hz : BlockPath P Q x z
      · exact .inl ⟨⟨hp, hz⟩, ⟨hq, hz⟩⟩
      · exact .inr ⟨⟨hp, hz⟩, ⟨hq, hz⟩⟩
    · rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a.1, b.1⟩
      · exact ⟨a.1, b.1⟩
  have hxx : BlockPath P Q x x := hx.elim .left .right
  have fK : Forest N PK QK := forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h.1) hf
  have fR : Forest N PR QR := forest_mono hP hQ (fun _ _ h => h.1) (fun _ _ h => h.1) hf
  have nK : ∃ z, Dom PK QK z := ⟨x, hx.elim (fun h => .inl ⟨h, hxx⟩) (fun h => .inr ⟨h, hxx⟩)⟩
  have nR : ∃ z, Dom PR QR z := ⟨y, hy.elim (fun h => .inl ⟨h, hxy⟩) (fun h => .inr ⟨h, hxy⟩)⟩
  have iK := forest_count_le hPK hQK
    (fun z hz => hN z (hz.elim (fun h => .inl h.1) (fun h => .inr h.1))) fK nK
  have iR := forest_count_le hPR hQR
    (fun z hz => hN z (hz.elim (fun h => .inl h.1) (fun h => .inr h.1))) fR nR
  omega

/-- **Euler's formula for trees of two partitions**: `G(P, Q)` is a tree exactly when it is a
forest with a vertex and one link fewer than vertices. -/
theorem tree_iff_forest_count {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hN : ∀ x, Dom P Q x → x.key < N) :
    Tree N P Q ↔ Forest N P Q ∧ (∃ x, Dom P Q x) ∧
      edgeCount N P Q + 1 = blockCount N P + blockCount N Q :=
  ⟨fun ht => ⟨ht.forest, ht.nonempty, tree_count hP hQ hN ht⟩,
    fun ⟨hf, hne, hc⟩ => ⟨hf, connected_of_forest_count hP hQ hN hf hc, hne⟩⟩

end Euler

/-! ## The pairing of a constellation -/

section Pairing

variable {Θ : Placement} {Ψ Φ : RawConstellation signature}

/-- **The pairing of a constellation**: two leaves in one block when one star carries one variable
at both. For a linear member, its blocks are pairs of a positive and a negative leaf. -/
def pairPart (Ψ : RawConstellation signature) : Part :=
  fun x y => ∃ (k p p' : Nat) (b b' : Bool) (z : Nat),
    Ψ.rayRef k p = some (siteRay b x (.var z)) ∧ Ψ.rayRef k p' = some (siteRay b' y (.var z))

/-- **The pairing is a partition**: a leaf carries one ray. -/
theorem isPart_pairPart (hv : VariableSide Θ Ψ) : IsPart (pairPart Ψ) := by
  refine ⟨fun ⟨k, p, p', b, b', z, h, h'⟩ => ⟨k, p', p, b', b, z, h', h⟩, ?_⟩
  rintro x y w ⟨k, p, p', b, b', z, h₁, h₂⟩ ⟨k₂, q, q', c, c', z₂, h₃, h₄⟩
  obtain ⟨rfl, rfl, -, e⟩ := ray_unique hv h₂ h₃
  obtain rfl := Term.var.inj e
  exact ⟨k, p, q', b, c', z, h₁, h₄⟩

/-- **The pairing refines the grouping**: a class is in one star. -/
theorem pairPart_le_starPartition (hv : VariableSide Θ Ψ) {x y : StableSite}
    (h : pairPart Ψ x y) : starPartition Ψ (placedSign Θ) x y := by
  obtain ⟨k, p, p', b, b', z, h₁, h₂⟩ := h
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h₁
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h₂
  exact ⟨k, ⟨p, _, h₁⟩, ⟨p', _, h₂⟩⟩

/-- **The pairing of a linear member is a linking**: each leaf has exactly one other leaf in its
block, of the opposite sign and on the same atom. -/
theorem pairPart_linking (hv : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ) (hl : LinClasses Ψ) {x : StableSite} (hx : placedSites Θ x) :
    ∃ y, y ≠ x ∧ pairPart Ψ x y ∧ placedSign Θ y = !placedSign Θ x ∧
      (∃ i, PlacedAtom Θ x i ∧ PlacedAtom Θ y i) ∧ ∀ y', pairPart Ψ x y' → y' = x ∨ y' = y := by
  obtain ⟨k, p, t, hk⟩ := hv.cover x hx
  obtain ⟨z, rfl⟩ := hv.vars hk
  obtain ⟨p', y, hy, huniq⟩ := hl hk
  obtain ⟨-, -, hsy⟩ := hv.side.rayRef_siteRay hy
  have hyx : y ≠ x := fun e => by
    subst e
    have := (ray_unique hv hk hy).2.2.1
    cases h : placedSign Θ y <;> rw [h] at this <;> simp at this
  refine ⟨y, hyx, ⟨k, p, p', _, _, z, hk, hy⟩, hsy.symm, (hc hk hy).1, fun y' hxy' => ?_⟩
  obtain ⟨k₁, q, q', c, c', z₁, h₁, h₂⟩ := hxy'
  obtain ⟨rfl, rfl, -, e⟩ := ray_unique hv hk h₁
  obtain rfl := Term.var.inj e
  rcases huniq h₂ with rfl | rfl
  · exact .inl (siteRay_inj (Option.some.inj (h₂.symm.trans hk))).2.1
  · exact .inr (siteRay_inj (Option.some.inj (h₂.symm.trans hy))).2.1

/-- **The image of the forgetful map is MLL+MIX-correct**: the pairing of a linear member is a
forest with every member of the dual witness family, since it refines the member's grouping,
which is a tree with each (`forest_mono`). This is the forest pole, ES2022's `⊥fin`. -/
theorem linMember_pairing_forest (hΘ : PlacedApart Θ) (h : LinMember Θ Φ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W) :
    Forest N W (pairPart (erasePlain Φ)) := by
  have hv := (variableSide_of_signTested hΘ h.1).1
  exact forest_mono (dualWitFamily_basic hΘ hW).1 (isPart_starPartition ⟨hv.side.uniq⟩)
    (fun _ _ h => h) (fun _ _ h => pairPart_le_starPartition hv h) (hv.tree N hN W hW).forest

end Pairing

/-! ## The fibres: which groupings the tree condition admits -/

section Fibres

variable {Θ : Placement} {Ψ : RawConstellation signature}

/-- **The links of `G(W, P)`**: every leaf, for a member `W` of the dual witness family and the
star partition of a constellation holding every leaf. -/
theorem edgeCount_dualWitFamily (hΘ : PlacedApart Θ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W)
    (hcov : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ) :
    edgeCount N W (starPartition Ψ (placedSign Θ)) = placedLeafCount Θ := by
  rw [← siteCount_placedSites Θ hΘ hN]
  refine siteCount_congr fun x _ => ⟨fun h => (dualWitFamily_basic hΘ hW).2.1 x h.1, fun hx => ?_⟩
  obtain ⟨k, hk⟩ := hcov x hx
  exact ⟨(dualWitFamily_basic hΘ hW).2.2 x hx, starPartition_self hk⟩

/-- **The fibre criterion**: a G-shaped constellation with linear classes (every G-net condition
but the tree condition) is a linear member exactly when, for every bound of the keys, its
grouping is a forest with every member of the dual witness family and has `k⊗ + 1` blocks. By
Euler's formula (`tree_iff_forest_count`): `G(W, P)` has the `n` leaves as links and
`(n - k⊗) + #blocks(P)` vertices. -/
theorem linMember_iff_forest_count (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (hG : GShape Θ Ψ)
    (hl : LinClasses Ψ) :
    LinMember Θ Ψ ↔ ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
      (∀ W, DualWitFamily Θ W → Forest N W (starPartition Ψ (placedSign Θ))) ∧
        blockCount N (starPartition Ψ (placedSign Θ)) = placedTensors Θ + 1 := by
  have hloc : Located (placedSites Θ) Ψ := hG.side.universe hG.support.choose_spec |>.2
  have hP : IsPart (starPartition Ψ (placedSign Θ)) := isPart_starPartition ⟨hG.side.uniq⟩
  have hdom : ∀ {N : Nat}, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → ∀ {W : Part},
      DualWitFamily Θ W → ∀ x, Dom W (starPartition Ψ (placedSign Θ)) x → x.key < N :=
    fun hN W hW x hx => hN x (hx.elim (fun h => (dualWitFamily_basic hΘ hW).2.1 x h)
      (fun h => hloc.mem_of_starPartition h))
  have count : ∀ {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part},
      DualWitFamily Θ W →
        (edgeCount N W (starPartition Ψ (placedSign Θ)) + 1 =
            blockCount N W + blockCount N (starPartition Ψ (placedSign Θ)) ↔
          blockCount N (starPartition Ψ (placedSign Θ)) = placedTensors Θ + 1) := by
    intro N hN W hW
    rw [edgeCount_dualWitFamily hΘ hN hW hG.cover]
    have := (dualWitFamily_facts hW hΘ hN).2.2
    omega
  constructor
  · intro h N hN
    have hv := (variableSide_of_signTested hΘ h.1).1
    rw [hG.erased] at hv
    obtain ⟨W₀, hW₀⟩ := SitePartition.exists_dualWitFamily Θ
    refine ⟨fun W hW => (hv.tree N hN W hW).forest, ?_⟩
    have ht := hv.tree N hN W₀ hW₀
    exact (count hN hW₀).mp (tree_count (dualWitFamily_basic hΘ hW₀).1 hP (hdom hN hW₀) ht)
  · intro h
    have htree : ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
        Orth N (DualWitFamily Θ) (starPartition Ψ (placedSign Θ)) := by
      intro N hN W hW
      obtain ⟨hf, hc⟩ := h N hN
      obtain ⟨c₀, hc₀⟩ := SitePartition.formulaSites_nonempty (Θ.head hne).1 (Θ.head hne).2
      refine (tree_iff_forest_count (dualWitFamily_basic hΘ hW).1 hP (hdom hN hW)).mpr
        ⟨hf W hW, ⟨c₀, .inl ((dualWitFamily_basic hΘ hW).2.2 c₀
          ⟨Θ.head hne, List.head_mem hne, hc₀⟩)⟩, (count hN hW).mpr hc⟩
    have hv : VariableSide Θ Ψ := ⟨hG.support, hG.side, hG.cover, hG.vars, hG.holds, htree⟩
    have hs : SignTested Θ Ψ := by
      have := signTested_of_variableSide (Φ := Ψ) hΘ (by rw [hG.erased]; exact hv)
        (by rw [hG.erased]; exact hG.classes) (by rw [hG.erased]; exact hG.polar)
      exact this
    exact ⟨hs, by rw [hG.erased]; exact @hl⟩

end Fibres

/-! ## Placements with no tensor, and the example of review 19 -/

section Example

variable {Θ : Placement} {Φ : RawConstellation signature} {i j : Nat}

/-- **With no tensor, every sign-tested member has one star** (`member_count`: `m + d = k⊗ + 1`,
with no missing leaf). So over any pairing, the only grouping the tree condition admits is the
one star of all the pairs. -/
theorem starCount_eq_one_of_noTensor (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (h0 : placedTensors Θ = 0) (h : SignTested Θ Φ) {M : Nat} (hM : Φ.SupportBelow M) :
    starCount M Φ = 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hc := member_count hΘ hne h.1 hM hN
  rw [missingCount_eq_zero hΘ (isAdmissibleArrow_of_signTest hΘ h.1 h.2) N, h0] at hc
  omega

/-- **The fused star has linear classes**: `x` at the leaves of `Xᵢ` and `Xᵢ^⊥`, `y` at those of
`Xⱼ` and `Xⱼ^⊥`, each once with each sign. -/
theorem fusedStar_linClasses : LinClasses fusedStar := by
  intro k p b ℓ z hr
  obtain ⟨rfl, hp, e⟩ := fusedStar_rayRef.mp hr
  have uniq : ∀ {q : Nat} {b' : Bool} {ℓ'' : StableSite} {z' : Nat},
      fusedStar.rayRef 0 q = some (siteRay b' ℓ'' (.var z')) →
        (z' = 0 ∧ (q = 0 ∨ q = 1)) ∨ (z' = 1 ∧ (q = 2 ∨ q = 3)) := by
    intro q b' ℓ'' z' hq
    obtain ⟨-, hq', e''⟩ := fusedStar_rayRef.mp hq
    rcases fusedRay_cases hq' with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;>
      rw [e3] at e'' <;> obtain ⟨-, -, ez'⟩ := siteRay_inj e'' <;>
      obtain rfl := (Term.var.inj ez').symm
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inl ⟨rfl, .inr rfl⟩
    · exact .inr ⟨rfl, .inl rfl⟩
    · exact .inr ⟨rfl, .inr rfl⟩
  rcases fusedRay_cases hp with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
    rw [e'] at e <;> obtain ⟨rfl, rfl, ez⟩ := siteRay_inj e <;>
    obtain rfl := (Term.var.inj ez).symm
  · refine ⟨1, rootSite 1, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd h (by omega)
  · refine ⟨0, rootSite 0, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact .inr h
    · exact .inl h
    · exact absurd h (by omega)
  · refine ⟨3, rootSite 3, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact absurd h (by omega)
    · exact .inl h
    · exact .inr h
  · refine ⟨2, rootSite 2, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact absurd h (by omega)
    · exact .inr h
    · exact .inl h

/-- **The fused star is a linear member** of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`: sign-tested
(`fusedStar_signTestedAt`), with linear classes. -/
theorem fusedStar_linMember (i j : Nat) :
    LinMember (rootPlacement (fusedSequent i j) 0) fusedStar := by
  refine ⟨(fusedStar_signTestedAt i j).2, ?_⟩
  rw [erasePlain_eq_self_of_not_plain fun k p x hx => by
    obtain ⟨-, hp, rfl⟩ := fusedStar_rayRef.mp hx
    rcases fusedRay_cases hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact siteRay_not_plain]
  exact @fusedStar_linClasses

/-- **The two binary stars with the fused star's pairing**: `[+0(x), −1(x)]` and
`[+2(y), −3(y)]`. -/
def splitStars : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (fusedRay 0) (fusedRay 1),
    binaryStar (fusedRay 2) (fusedRay 3)]

theorem splitStars_rayRef {k p : Nat} {x : Term signature} :
    splitStars.rayRef k p = some x ↔
      (k = 0 ∧ p < 2 ∧ x = fusedRay p) ∨ (k = 1 ∧ p < 2 ∧ x = fusedRay (p + 2)) := by
  unfold splitStars RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    match k, h with
    | 0, h =>
        simp only [List.getElem?_cons_zero, binaryStar] at h
        by_cases hp : p < 2
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          refine .inl ⟨rfl, hp, ?_⟩
          rw [← h]
          rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
        · simp [hp] at h
    | 1, h =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, binaryStar] at h
        by_cases hp : p < 2
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          refine .inr ⟨rfl, hp, ?_⟩
          rw [← h]
          rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
        · simp [hp] at h
    | k + 2, h => simp at h
  · rintro (⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩)
    · simp only [List.getElem?_cons_zero, binaryStar, hp, ↓reduceDIte, Option.some.injEq]
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, binaryStar, hp, ↓reduceDIte,
        Option.some.injEq]
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl

/-- **The two binary stars have the fused star's pairing.** -/
theorem pairPart_splitStars : pairPart splitStars = pairPart fusedStar := by
  funext x y
  apply propext
  constructor
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    rcases splitStars_rayRef.mp h₁ with ⟨rfl, hp, e₁⟩ | ⟨rfl, hp, e₁⟩ <;>
      rcases splitStars_rayRef.mp h₂ with ⟨hk, hp', e₂⟩ | ⟨hk, hp', e₂⟩ <;>
      try (exact absurd hk (by omega))
    · exact ⟨0, p, p', b, b', z, by rw [e₁]; exact fusedStar_rayRef_of (by omega),
        by rw [e₂]; exact fusedStar_rayRef_of (by omega)⟩
    · exact ⟨0, p + 2, p' + 2, b, b', z, by rw [e₁]; exact fusedStar_rayRef_of (by omega),
        by rw [e₂]; exact fusedStar_rayRef_of (by omega)⟩
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    obtain ⟨rfl, hp, e₁⟩ := fusedStar_rayRef.mp h₁
    obtain ⟨-, hp', e₂⟩ := fusedStar_rayRef.mp h₂
    have var : ∀ {q : Nat} {c : Bool} {ℓ : StableSite}, q < 4 →
        fusedRay q = siteRay c ℓ (.var z) → (z = 0 ∧ q < 2) ∨ (z = 1 ∧ 2 ≤ q) := by
      intro q c ℓ hq e
      rcases fusedRay_cases hq with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;>
        rw [e3] at e <;> obtain ⟨-, -, ez⟩ := siteRay_inj e <;>
        obtain rfl := (Term.var.inj ez).symm
      · exact .inl ⟨rfl, by omega⟩
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩
    rcases var hp e₁.symm with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
      rcases var hp' e₂.symm with ⟨hz, hq'⟩ | ⟨hz, hq'⟩ <;> try (exact absurd hz (by omega))
    · exact ⟨0, p, p', b, b', 0, splitStars_rayRef.mpr (.inl ⟨rfl, hq, e₁⟩),
        splitStars_rayRef.mpr (.inl ⟨rfl, hq', e₂⟩)⟩
    · refine ⟨1, p - 2, p' - 2, b, b', 1, splitStars_rayRef.mpr (.inr ⟨rfl, by omega, ?_⟩),
        splitStars_rayRef.mpr (.inr ⟨rfl, by omega, ?_⟩)⟩
      · rw [show p - 2 + 2 = p by omega]
        exact e₁
      · rw [show p' - 2 + 2 = p' by omega]
        exact e₂

theorem splitStars_supportBelow : splitStars.SupportBelow 2 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simpa using this

theorem starCount_splitStars : starCount 2 splitStars = 2 := by
  unfold starCount
  rw [SitePartition.keyCount_succ, SitePartition.keyCount_succ, SitePartition.keyCount]
  have h0 : (splitStars 0).isSome = true := RawConstellation.ofList_isSome_iff.mpr (by simp)
  have h1 : (splitStars 1).isSome = true := RawConstellation.ofList_isSome_iff.mpr (by simp)
  simp [h0, h1]

/-- **The two binary stars are not a member** of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`: a member there has one
star more than its missing leaves, and the placement has no tensor (`member_count`). -/
theorem splitStars_not_placed (i j : Nat) :
    ¬ placed (rootPlacement (fusedSequent i j) 0) splitStars := by
  intro h
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (rootPlacement (fusedSequent i j) 0)
  have hne : rootPlacement (fusedSequent i j) 0 ≠ [] := List.cons_ne_nil _ _
  have hc := member_count (rootPlacement_apart _ 0) hne h splitStars_supportBelow hN
  rw [starCount_splitStars] at hc
  have h0 : placedTensors (rootPlacement (fusedSequent i j) 0) = 0 := rfl
  omega

/-- **Review 19's example**: at `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, the fused linear star and the two binary
stars have the same pairing; the first is a linear member and the second is not a member. -/
theorem review19_example (i j : Nat) :
    pairPart splitStars = pairPart fusedStar ∧
      LinMember (rootPlacement (fusedSequent i j) 0) fusedStar ∧
        ¬ placed (rootPlacement (fusedSequent i j) 0) splitStars :=
  ⟨pairPart_splitStars, fusedStar_linMember i j, splitStars_not_placed i j⟩

end Example

end TranscendentalSyntax.MLL.ProbeLinear
