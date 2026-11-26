import Experiments.LocalisedStellar.SequentStarPartitions

/-!
# The localised stellar model: the members of a cut cover its leaves

Collective coverage in the localised stellar model ((V0) in #58, C3): two members cut against each
other cannot both miss a leaf of the cut formula. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.** A member of a placement has at most one ray of the member sign at each site
(`placed_memberSign_unique`); it may have none.
- *Collective coverage* (`coverage_cut`). Let `Φ` be a member of `⊢ A, Γ` and `Ψ` one of `⊢ A^⊥, Δ`,
  at apart placements with `A` and `A^⊥` at one address. At each leaf of `A`, `Φ` or `Ψ` has its ray
  of the member sign. The contexts `Γ` and `Δ` are arbitrary, empty ones included, and nothing is
  asked of the one against the other.
- *One-site witness blocks* (`exists_wit_singletonBlock`). Every leaf `ℓ` of `C` is a one-site block
  `{ℓ}` (`SingletonBlock`) of some witness partition of `C` or of some witness partition of `C^⊥`.
- *A member that misses such a leaf is empty* (`placed_empty_of_singletonBlock`). If a member of
  `⊢ C, Θ` has no member-sign ray at `ℓ`, and a witness partition of `C^⊥` has the block `{ℓ}`, then
  `ℓ` is the only leaf of `C`, `Θ` is empty, and the member is the empty constellation.

Each member alone may miss leaves: `∅` is a member of `⟦⊢ Xᵢ^⊥⟧ᵒ`
(`LocalisedStellarExamples.empty_mem_sequent_negAtom`). A member of `⊢ Xᵢ, Δ` cut against it then
has its ray at that leaf.

**The proof** (#58 issuecomment-7128303583, the first point of its counterexample search).
- *One-site witness blocks*, by induction on `C`. Let `ℓ` be a leaf of the operand `a` of a
  connective. One of `C` and `C^⊥` is a `⊗` there, the other a `⅋`, and by induction `{ℓ}` is a
  block of a witness partition of `a` or of `a^⊥`. At the `⊗`, that partition is united with any
  witness partition of the other operand, and `{ℓ}` stays a block. At the `⅋`, which fuses a block
  of each operand, the fusion is made at another leaf of `a`, so that `{ℓ}` stays a block; if `a`
  has no other leaf, every witness partition of `a` and of `a^⊥` is the one block `{ℓ}`
  (`singletonBlock_of_only`), and the `⊗` applies.
- *An empty member.* The star partition of a member is orthogonal to the unions of witness
  partitions of the duals (`placed_starPartition_orth`). If such a union has the block `{ℓ}` and the
  star partition misses `ℓ`, the two have no site but `ℓ` (`eq_of_tree_of_singletonBlock`). So the
  placement has no other site, and the member, whose every star holds a site (`placed_holdsSite`),
  has no star.
- *Collective coverage.* If both members missed `ℓ`, both would be empty, with empty contexts: a
  member and a test of `A` at one address, so orthogonal. But `∅ ⊎ ∅` has no class.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the empty constellation has no correct saturated class (`not_class_empty`).
- Item 5 [H3]: orthogonality, one class of the union, in the last step.
- Items 6–8 [H1, H2]: the interpretation of every formula and its duality (`interp_dual`).
- Item 9: the n-ary interpretation of placements, of one formula its interpretation
  (`placed_singleton`).
Items 2 and 4 enter through the star partitions of `LocalisedStellar.SequentStarPartitions`. Items 3
and 10 (the selection and the vehicles) are not used.

**Changes from the research proofs.** The statements are those of the probe, with these renamings:
`SingletonBlock` (the probe's `SingletonAt`), `exists_wit_tensor_singletonBlock_left` and `_right`,
`exists_wit_par_singletonBlock_left` and `_right` (its `tensor_left`, `tensor_right`, `par_left` and
`par_right`), `singletonBlock_of_only` (`singleton_of_only`), `exists_wit_singletonBlock`
(`exists_singleton_wit`), `eq_of_blockPath_of_singletonBlock` (`eq_of_blockPath`),
`eq_of_tree_of_singletonBlock` (`eq_of_tree`) and `placed_empty_of_singletonBlock`
(`empty_of_singleton`). In proofs, the probe's `not_singleClass_emptyConstellation` gives way to the
main library's `not_class_empty`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites; MLL without units. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed. The one-site blocks are
facts about the main library's partitions (`SitePartition`), with no constellation in them. Nothing
is executed here, and no most general unifiers (`hMGU`) are used.

**Not here.** What the cut of the two members gives (`LocalisedStellar.FrozenCut`), and that their
designated rays at a leaf are linked (`LocalisedStellar.CutLinks`). Nor the probe's `coverage`, for
one formula, that a member of `⟦C⟧` or the test it meets has its ray at each leaf: it is the case of
`coverage_cut` with empty contexts (`placed_singleton`, `interp_dual`). Statements of the research
probe `Probe/CutCoverage.lean` (branch `research/c3-v0-formula-associativity`, unchanged), under the
names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Wit Dom BlockPath wit_basic wit_nonempty formulaSites_nonempty
  sites_dual placed_keys_bounded exists_dualWitFamily dualWitFamily_basic)

/-! ## One-site blocks of the witness partitions -/

section Witnesses

/-- **`W` has the one-site block `{ℓ}`.** -/
def SingletonBlock (W : Part) (ℓ : StableSite) : Prop := W ℓ ℓ ∧ ∀ y, W ℓ y → y = ℓ

variable {a b : Formula} {w : SequentVertex} {ℓ : StableSite} {W₁ W₂ : Part}

/-- **A one-site block of a witness partition of `a` is one of `a ⊗ b`.** -/
theorem exists_wit_tensor_singletonBlock_left (h₁ : Wit a (child w .left) W₁)
    (hs : SingletonBlock W₁ ℓ) : ∃ W, Wit (.tensor a b) w W ∧ SingletonBlock W ℓ := by
  obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
  refine ⟨SitePartition.union W₁ W₂, ⟨W₁, W₂, h₁, h₂, rfl⟩, .inl hs.1, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact hs.2 y hy
  · exact (formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ hs.1)
      ((wit_basic h₂).2.1 ℓ ((wit_basic h₂).1.left hy))).elim

/-- **A one-site block of a witness partition of `b` is one of `a ⊗ b`.** -/
theorem exists_wit_tensor_singletonBlock_right (h₂ : Wit b (child w .right) W₂)
    (hs : SingletonBlock W₂ ℓ) : ∃ W, Wit (.tensor a b) w W ∧ SingletonBlock W ℓ := by
  obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
  refine ⟨SitePartition.union W₁ W₂, ⟨W₁, W₂, h₁, h₂, rfl⟩, .inr hs.1, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact (formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ ((wit_basic h₁).1.left hy))
      ((wit_basic h₂).2.1 ℓ hs.1)).elim
  · exact hs.2 y hy

/-- **A one-site block of a witness partition of `a` is one of `a ⅋ b`**, if `a` has another leaf:
the `⅋` fuses that leaf's block. -/
theorem exists_wit_par_singletonBlock_left (h₁ : Wit a (child w .left) W₁)
    (hs : SingletonBlock W₁ ℓ) {x : StableSite} (hx : formulaSites a (child w .left) x)
    (hne : x ≠ ℓ) : ∃ W, Wit (.par a b) w W ∧ SingletonBlock W ℓ := by
  obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
  obtain ⟨y, hy⟩ := formulaSites_nonempty b (child w .right)
  refine ⟨SitePartition.fuse W₁ W₂ x y, ⟨W₁, W₂, x, y, h₁, h₂, (wit_basic h₁).2.2 x hx,
    (wit_basic h₂).2.2 y hy, rfl⟩, .inl hs.1, fun z hz => ?_⟩
  have hb : ¬ W₂ ℓ ℓ := fun h => formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ hs.1)
    ((wit_basic h₂).2.1 ℓ h)
  rcases hz with hz | hz | ⟨hz, -⟩ | ⟨hz, -⟩
  · exact hs.2 z hz
  · exact (hb ((wit_basic h₂).1.left hz)).elim
  · exact absurd (hs.2 x hz) hne
  · exact (hb ((wit_basic h₂).1.left hz)).elim

/-- **A one-site block of a witness partition of `b` is one of `a ⅋ b`**, if `b` has another leaf:
the `⅋` fuses that leaf's block. -/
theorem exists_wit_par_singletonBlock_right (h₂ : Wit b (child w .right) W₂)
    (hs : SingletonBlock W₂ ℓ) {y : StableSite} (hy : formulaSites b (child w .right) y)
    (hne : y ≠ ℓ) : ∃ W, Wit (.par a b) w W ∧ SingletonBlock W ℓ := by
  obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
  obtain ⟨x, hx⟩ := formulaSites_nonempty a (child w .left)
  refine ⟨SitePartition.fuse W₁ W₂ x y, ⟨W₁, W₂, x, y, h₁, h₂, (wit_basic h₁).2.2 x hx,
    (wit_basic h₂).2.2 y hy, rfl⟩, .inr (.inl hs.1), fun z hz => ?_⟩
  have ha : ¬ W₁ ℓ ℓ := fun h => formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ h)
    ((wit_basic h₂).2.1 ℓ hs.1)
  rcases hz with hz | hz | ⟨hz, -⟩ | ⟨hz, -⟩
  · exact (ha ((wit_basic h₁).1.left hz)).elim
  · exact hs.2 z hz
  · exact (ha ((wit_basic h₁).1.left hz)).elim
  · exact absurd (hs.2 y hz) hne

/-- **If `ℓ` is the only leaf of `C`, every witness partition of `C` has the one-site block
`{ℓ}`.** -/
theorem singletonBlock_of_only {C : Formula} {u : SequentVertex} {W : Part} (h : Wit C u W)
    (hℓ : formulaSites C u ℓ) (hx : ¬ ∃ x, formulaSites C u x ∧ x ≠ ℓ) : SingletonBlock W ℓ :=
  ⟨(wit_basic h).2.2 ℓ hℓ, fun y hy => Classical.byContradiction fun hne =>
    hx ⟨y, (wit_basic h).2.1 y ((wit_basic h).1.right hy), hne⟩⟩

/-- **Every leaf is a one-site block of some witness partition of the formula or of its dual.** -/
theorem exists_wit_singletonBlock : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ →
      (∃ W, Wit C w W ∧ SingletonBlock W ℓ) ∨ (∃ W, Wit C.dual w W ∧ SingletonBlock W ℓ)
  | .atom _, w, ℓ, h => .inl ⟨_, rfl, ⟨h, h⟩, fun _ hy => hy.2.trans h.symm⟩
  | .negAtom _, w, ℓ, h => .inl ⟨_, rfl, ⟨h, h⟩, fun _ hy => hy.2.trans h.symm⟩
  | .tensor a b, w, ℓ, .inl ha => by
      rcases exists_wit_singletonBlock a (child w .left) ℓ ha with ⟨W₁, h₁, hs⟩ | ⟨W₁, h₁, hs⟩
      · exact .inl (exists_wit_tensor_singletonBlock_left h₁ hs)
      · by_cases hx : ∃ x, formulaSites a (child w .left) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inr (exists_wit_par_singletonBlock_left (a := a.dual) (b := b.dual) h₁ hs
            (by rw [sites_dual]; exact hx) hne)
        · obtain ⟨W, hW⟩ := wit_nonempty a (child w .left)
          exact .inl (exists_wit_tensor_singletonBlock_left hW (singletonBlock_of_only hW ha hx))
  | .tensor a b, w, ℓ, .inr hb => by
      rcases exists_wit_singletonBlock b (child w .right) ℓ hb with ⟨W₂, h₂, hs⟩ | ⟨W₂, h₂, hs⟩
      · exact .inl (exists_wit_tensor_singletonBlock_right h₂ hs)
      · by_cases hx : ∃ x, formulaSites b (child w .right) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inr (exists_wit_par_singletonBlock_right (a := a.dual) (b := b.dual) h₂ hs
            (by rw [sites_dual]; exact hx) hne)
        · obtain ⟨W, hW⟩ := wit_nonempty b (child w .right)
          exact .inl (exists_wit_tensor_singletonBlock_right hW (singletonBlock_of_only hW hb hx))
  | .par a b, w, ℓ, .inl ha => by
      rcases exists_wit_singletonBlock a (child w .left) ℓ ha with ⟨W₁, h₁, hs⟩ | ⟨W₁, h₁, hs⟩
      · by_cases hx : ∃ x, formulaSites a (child w .left) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inl (exists_wit_par_singletonBlock_left h₁ hs hx hne)
        · obtain ⟨W, hW⟩ := wit_nonempty a.dual (child w .left)
          refine .inr (exists_wit_tensor_singletonBlock_left (a := a.dual) (b := b.dual) hW
            (singletonBlock_of_only hW ?_ ?_))
          · rw [sites_dual]; exact ha
          · rw [sites_dual]; exact hx
      · exact .inr (exists_wit_tensor_singletonBlock_left (a := a.dual) (b := b.dual) h₁ hs)
  | .par a b, w, ℓ, .inr hb => by
      rcases exists_wit_singletonBlock b (child w .right) ℓ hb with ⟨W₂, h₂, hs⟩ | ⟨W₂, h₂, hs⟩
      · by_cases hx : ∃ x, formulaSites b (child w .right) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inl (exists_wit_par_singletonBlock_right h₂ hs hx hne)
        · obtain ⟨W, hW⟩ := wit_nonempty b.dual (child w .right)
          refine .inr (exists_wit_tensor_singletonBlock_right (a := a.dual) (b := b.dual) hW
            (singletonBlock_of_only hW ?_ ?_))
          · rw [sites_dual]; exact hb
          · rw [sites_dual]; exact hx
      · exact .inr (exists_wit_tensor_singletonBlock_right (a := a.dual) (b := b.dual) h₂ hs)

end Witnesses

/-! ## A one-site block that the other partition misses -/

section Trees

/-- **A block path that starts at a one-site block `{ℓ}` of `P` which `Q` misses stays at `ℓ`.** -/
theorem eq_of_blockPath_of_singletonBlock {P Q : Part} {ℓ : StableSite} (hP : ∀ y, P ℓ y → y = ℓ)
    (hQ : ∀ y, ¬ Q ℓ y) {x y : StableSite} (h : BlockPath P Q x y) : x = ℓ → y = ℓ := by
  induction h with
  | left h => rintro rfl; exact hP _ h
  | right h => rintro rfl; exact (hQ _ h).elim
  | trans _ _ ih₁ ih₂ => exact fun e => ih₂ (ih₁ e)

/-- **Orthogonal partitions, one of them with the block `{ℓ}` and the other missing `ℓ`, have no
other site.** -/
theorem eq_of_tree_of_singletonBlock {N : Nat} {P Q : Part} {ℓ : StableSite} (ht : Tree N P Q)
    (hs : SingletonBlock P ℓ) (hQp : IsPart Q) (hQ : ¬ Q ℓ ℓ) {x : StableSite} (hx : Dom P Q x) :
    x = ℓ :=
  eq_of_blockPath_of_singletonBlock hs.2 (fun _ hy => hQ (hQp.left hy))
    (ht.connected ℓ x (.inl hs.1) hx) rfl

end Trees

/-! ## Collective coverage of a cut -/

section Cut

/-- **A member that misses a leaf where a witness partition of the dual has a one-site block is
empty**: the formula has no other leaf, the rest of the placement is empty, and the member has no
star. -/
theorem placed_empty_of_singletonBlock {C : Formula} {w : SequentVertex} {Θ : Placement}
    (hap : PlacedApart ((C, w) :: Θ)) {Φ : RawConstellation signature}
    (h : placed ((C, w) :: Θ) Φ) {ℓ : StableSite} {W : Part} (hW : Wit C.dual w W)
    (hs : SingletonBlock W ℓ) (hm : ¬ starPartition Φ (placedSign ((C, w) :: Θ)) ℓ ℓ) :
    (∀ x, formulaSites C w x → x = ℓ) ∧ Θ = [] ∧ ∀ k, Φ k = none := by
  obtain ⟨N, hN⟩ := placed_keys_bounded ((C, w) :: Θ)
  obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
  have hC : formulaSites C w ℓ := by
    have := (wit_basic hW).2.1 ℓ hs.1
    rwa [sites_dual] at this
  have hd₂ := dualWitFamily_basic hap.tail h₂
  have hnot : ∀ x, formulaSites C w x → ¬ placedSites Θ x := fun x hx hΘ =>
    formulaSites_apart_placed hap.head x hx hΘ
  have hV : SingletonBlock (SitePartition.union W W₂) ℓ := by
    refine ⟨.inl hs.1, fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact hs.2 y hy
    · exact (hnot ℓ hC (hd₂.2.1 ℓ (hd₂.1.left hy))).elim
  have ht : Tree N (SitePartition.union W W₂) (starPartition Φ (placedSign ((C, w) :: Θ))) :=
    placed_starPartition_orth hap (List.cons_ne_nil _ _) hN h _ ⟨W, W₂, hW, h₂, rfl⟩
  have pΦ : IsPart (starPartition Φ (placedSign ((C, w) :: Θ))) :=
    isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hap h h₁ h₂⟩
  have honly : ∀ x, Dom (SitePartition.union W W₂)
      (starPartition Φ (placedSign ((C, w) :: Θ))) x → x = ℓ :=
    fun x hx => eq_of_tree_of_singletonBlock ht hV pΦ hm hx
  refine ⟨fun x hx => honly x (.inl (.inl ((wit_basic hW).2.2 x ?_))), ?_, fun k => ?_⟩
  · rw [sites_dual]; exact hx
  · cases Θ with
    | nil => rfl
    | cons c Θ =>
      obtain ⟨x, hx⟩ := formulaSites_nonempty c.1 c.2
      have hxΘ : placedSites (c :: Θ) x := ⟨c, List.mem_cons_self, hx⟩
      have := honly x (.inl (.inr (hd₂.2.2 x hxΘ)))
      subst this
      exact (hnot _ hC hxΘ).elim
  · refine Classical.byContradiction fun hk => ?_
    obtain ⟨ℓ', hh⟩ := placed_holdsSite hap (List.cons_ne_nil _ _) h
      (Option.ne_none_iff_isSome.mp hk)
    have h' := starPartition_self hh
    obtain rfl := honly ℓ' (.inr h')
    exact hm h'

/-- **Collective coverage of a cut, for any contexts.** Let `Φ` be a member of `⊢ A, Γ` and `Ψ` one
of `⊢ A^⊥, Δ`, at apart placements with `A` and `A^⊥` at one address `w`. At each leaf of `A`, `Φ`
or `Ψ` has its ray of the member sign. -/
theorem coverage_cut {A : Formula} {w : SequentVertex} {Γ Δ : Placement}
    (hΓ : PlacedApart ((A, w) :: Γ)) (hΔ : PlacedApart ((A.dual, w) :: Δ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {ℓ : StableSite} (hℓ : formulaSites A w ℓ) :
    starPartition Φ (placedSign ((A, w) :: Γ)) ℓ ℓ ∨
      starPartition Ψ (placedSign ((A.dual, w) :: Δ)) ℓ ℓ := by
  refine Classical.byContradiction fun hne => ?_
  have mΦ : ¬ starPartition Φ (placedSign ((A, w) :: Γ)) ℓ ℓ := fun h => hne (.inl h)
  have mΨ : ¬ starPartition Ψ (placedSign ((A.dual, w) :: Δ)) ℓ ℓ := fun h => hne (.inr h)
  have hdd : A.dual.dual = A := Formula.dual_dual A
  -- both members are empty, and both contexts too
  have hempty : (Γ = [] ∧ ∀ k, Φ k = none) ∧ (Δ = [] ∧ ∀ k, Ψ k = none) := by
    rcases exists_wit_singletonBlock A w ℓ hℓ with ⟨W, hW, hs⟩ | ⟨W, hW, hs⟩
    · have hW' : Wit A.dual.dual w W := by rw [hdd]; exact hW
      obtain ⟨only, eΔ, eΨ⟩ := placed_empty_of_singletonBlock hΔ hΨ hW' hs mΨ
      have only' : ¬ ∃ x, formulaSites A.dual w x ∧ x ≠ ℓ := fun ⟨x, hx, hn⟩ => hn (only x hx)
      obtain ⟨W', hW''⟩ := wit_nonempty A.dual w
      have hs' : SingletonBlock W' ℓ :=
        singletonBlock_of_only hW'' (by rw [sites_dual]; exact hℓ) only'
      obtain ⟨-, eΓ, eΦ⟩ := placed_empty_of_singletonBlock hΓ hΦ hW'' hs' mΦ
      exact ⟨⟨eΓ, eΦ⟩, eΔ, eΨ⟩
    · obtain ⟨only, eΓ, eΦ⟩ := placed_empty_of_singletonBlock hΓ hΦ hW hs mΦ
      have only' : ¬ ∃ x, formulaSites A w x ∧ x ≠ ℓ := fun ⟨x, hx, hn⟩ => hn (only x hx)
      obtain ⟨W', hW'⟩ := wit_nonempty A w
      have hs' : SingletonBlock W' ℓ := singletonBlock_of_only hW' hℓ only'
      have hW'' : Wit A.dual.dual w W' := by rw [hdd]; exact hW'
      obtain ⟨-, eΔ, eΨ⟩ := placed_empty_of_singletonBlock hΔ hΨ hW'' hs' mΨ
      exact ⟨⟨eΓ, eΦ⟩, eΔ, eΨ⟩
  obtain ⟨⟨rfl, eΦ⟩, rfl, eΨ⟩ := hempty
  -- so they are a member and a test of `A` at `w`, both empty
  rw [placed_singleton] at hΦ hΨ
  rw [interp_dual] at hΨ
  obtain ⟨d, -⟩ := (hΨ.2 _ hΦ).2
  have hU : Φ.disjointUnion Ψ = emptyConstellation signature := by
    funext i
    simp only [RawConstellation.disjointUnion, emptyConstellation, eΦ, eΨ, ite_self]
  rw [hU] at d
  exact not_class_empty _ d

end Cut

end TranscendentalSyntax.MLL.LocalisedStellar
