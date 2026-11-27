import TranscendentalSyntax.PartitionTreeCount

/-!
# The count of a forest of two partitions, and Euler's formula for trees

`PartitionOrthogonality` reads the bipartite incidence multigraph `G(P, Q)` of two partial
partitions of sites through an incidence constellation: `Forest N P Q` is its acyclicity,
`Connected P Q` its connectivity through blocks, and `Tree N P Q` the two with a vertex.
`PartitionTreeCount` proves the count of a tree (`tree_count`). Here, for partitions of sites
whose keys are below `N`, are the count of a forest and its converse, Euler's formula for two
partitions:

- **The forest inequality** (`forest_count_le`): a forest with a vertex has at most one link fewer
  than vertices,

    `#(dom P ∩ dom Q) + 1 ≤ #blocks(P) + #blocks(Q)`.

  The proof is the induction of `tree_count`, on the number of sites (`ForestCountHyp`), with no
  connectivity: a site in one domain only is removed, with its block if it is alone there, and no
  link goes (`forest_pendant_step`); with every site in both domains, a site alone in its block is
  removed with its block and one link, and with its other block if it is alone there too
  (`forest_leaf_step`); otherwise every block has two sites or more, and there is a cycle
  (`not_forest_of_leafless`). A partition with a site has a block (`one_le_blockCount`).
- **A forest with the count of a tree is connected** (`connected_of_forest_count`): split both
  partitions at the sites joined through blocks to one site; a second component would make the
  two parts' forest inequalities give two links fewer than vertices.
- **Euler's formula for trees** (`tree_iff_forest_count`): `Tree N P Q` exactly when `G(P, Q)` is
  a forest with a vertex and `#(dom P ∩ dom Q) + 1 = #blocks(P) + #blocks(Q)`. One direction is
  `tree_count`, the other `connected_of_forest_count`.

As in `PartitionTreeCount`, acyclicity is `Forest`, the library's acyclicity of the incidence
constellation. That it agrees with "no cycle" in the usual sense of graphs is not formalised in
general; the header of `PartitionOrthogonality` records the one direction that is, in
`PartitionTreeGraph`.

**Its place.** Public theory (role P) in the main library: syntax and combinatorics with no
semantics, about the partitions of `PartitionOrthogonality` (#58, C3). It serves the localised
stellar model's linear sector (#58, C3, review 26): which groupings of a pairing the model's tree
condition admits. The statement is the classical count of a forest: a forest with a vertex
has at most one edge fewer than vertices, with equality exactly for a tree. What is new is its
form for partial partitions, where a site in one domain only is no link, and the Lean proof. No
`hMGU`.

**Changes from the research proofs.** The statements and proofs of section `Euler` of the probe
`Probe/LinearPairings.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for
the namespace, the partitions' own, `TranscendentalSyntax.MLL.SitePartition`, for the probe's
`TranscendentalSyntax.MLL.ProbeLinear`, and one name: the statement of the induction, the probe's
`ForestHyp`, is `ForestCountHyp`, as `CountHyp` is in `PartitionTreeCount`.
-/

namespace TranscendentalSyntax.MLL.SitePartition

open SourceStellar

open Classical

/-! ## The count of a forest, and Euler's formula for trees -/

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
def ForestCountHyp (N m : Nat) : Prop :=
  ∀ {P Q : Part}, IsPart P → IsPart Q → (∀ x, Dom P Q x → x.key < N) →
    siteCount N (Dom P Q) < m → Forest N P Q → (∃ x, Dom P Q x) →
      edgeCount N P Q + 1 ≤ blockCount N P + blockCount N Q

/-- **A site in the domain of `P` only** is removed: its block goes if it was alone there, and no
link goes. -/
theorem forest_pendant_step {m : Nat} (ih : ForestCountHyp N m) {P Q : Part} (hP : IsPart P)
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
theorem forest_leaf_step {m : Nat} (ih : ForestCountHyp N m) {P Q : Part} (hP : IsPart P)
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
  suffices h : ∀ m, ForestCountHyp N m from h _ hP hQ hN (Nat.lt_succ_self _) hf hne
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

end TranscendentalSyntax.MLL.SitePartition
