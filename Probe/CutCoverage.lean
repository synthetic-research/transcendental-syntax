import Experiments.LocalisedStellar.TestNormalForms
import Probe.BlockPartitions
import Probe.SequentHoldsSite
import Probe.SequentStarPartition
import Probe.SequentTestSide
import Probe.Bracketing
import Probe.TreeExecutionStructure

/-!
# Probe (research only, #58 C3): collective coverage of a cut's leaves

The two members cut against each other cannot both miss a leaf of the cut formula. So, in the
wired cut, no wire is left with no partner, and no isolated star appears. Written for the frozen
cut (branch `research/c3-v0-frozen-cut`), as the reviews on #58 asked.

- **Singleton witnesses** (`exists_singleton_wit`): every leaf of `C` is a one-site block of some
  witness partition of `C` or of `C^⊥`, by induction on `C`. At a `⅋` a block of another leaf is
  fused instead, unless the side has one leaf only, where every partition of it is that block.
- **Coverage for a formula** (`coverage`): at each leaf of `C`, a member of `⟦C⟧` or the test it
  meets holds its designated ray. From the member's and the test's star partitions being
  orthogonal to the witness partitions (`member_facts`, `tests_starPartition_orth`): where a
  witness has the block `{ℓ}` and the other side misses `ℓ`, the tree says `ℓ` is the only site
  (`eq_of_tree`), so both are empty, and `∅ ⊥ ∅` fails.
- **Coverage for a cut, any contexts** (`coverage_cut`): for `⊢ A, Γ` against `⊢ A^⊥, Δ`, with `A`
  and `A^⊥` at one address, at each leaf of `A` one of the two members holds its designated ray.
  By the placement-general partition facts (stage 7, `placed_starPartition_orth`) and held sites
  (stage 6). Empty contexts are included.

Nothing here uses execution, `hMGU`, the closure of the frozen cut, or unification. Scope: the
localised stellar model of `Experiments/LocalisedStellar`, unchanged, and MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.Coverage

open SourceStellar LocalisedStellar SitePartition

/-- **`W` has the one-site block `{ℓ}`.** -/
def SingletonAt (W : Part) (ℓ : StableSite) : Prop := W ℓ ℓ ∧ ∀ y, W ℓ y → y = ℓ

section Witnesses

variable {a b : Formula} {w : SequentVertex} {ℓ : StableSite} {W₁ W₂ : Part}

theorem tensor_left (h₁ : Wit a (child w .left) W₁) (hs : SingletonAt W₁ ℓ) :
    ∃ W, Wit (.tensor a b) w W ∧ SingletonAt W ℓ := by
  obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
  refine ⟨union W₁ W₂, ⟨W₁, W₂, h₁, h₂, rfl⟩, .inl hs.1, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact hs.2 y hy
  · exact (formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ hs.1)
      ((wit_basic h₂).2.1 ℓ ((wit_basic h₂).1.left hy))).elim

theorem tensor_right (h₂ : Wit b (child w .right) W₂) (hs : SingletonAt W₂ ℓ) :
    ∃ W, Wit (.tensor a b) w W ∧ SingletonAt W ℓ := by
  obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
  refine ⟨union W₁ W₂, ⟨W₁, W₂, h₁, h₂, rfl⟩, .inr hs.1, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact (formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ ((wit_basic h₁).1.left hy))
      ((wit_basic h₂).2.1 ℓ hs.1)).elim
  · exact hs.2 y hy

theorem par_left (h₁ : Wit a (child w .left) W₁) (hs : SingletonAt W₁ ℓ) {x : StableSite}
    (hx : formulaSites a (child w .left) x) (hne : x ≠ ℓ) :
    ∃ W, Wit (.par a b) w W ∧ SingletonAt W ℓ := by
  obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
  obtain ⟨y, hy⟩ := formulaSites_nonempty b (child w .right)
  refine ⟨fuse W₁ W₂ x y, ⟨W₁, W₂, x, y, h₁, h₂, (wit_basic h₁).2.2 x hx,
    (wit_basic h₂).2.2 y hy, rfl⟩, .inl hs.1, fun z hz => ?_⟩
  have hb : ¬ W₂ ℓ ℓ := fun h => formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ hs.1)
    ((wit_basic h₂).2.1 ℓ h)
  rcases hz with hz | hz | ⟨hz, -⟩ | ⟨hz, -⟩
  · exact hs.2 z hz
  · exact (hb ((wit_basic h₂).1.left hz)).elim
  · exact absurd (hs.2 x hz) hne
  · exact (hb ((wit_basic h₂).1.left hz)).elim

theorem par_right (h₂ : Wit b (child w .right) W₂) (hs : SingletonAt W₂ ℓ) {y : StableSite}
    (hy : formulaSites b (child w .right) y) (hne : y ≠ ℓ) :
    ∃ W, Wit (.par a b) w W ∧ SingletonAt W ℓ := by
  obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
  obtain ⟨x, hx⟩ := formulaSites_nonempty a (child w .left)
  refine ⟨fuse W₁ W₂ x y, ⟨W₁, W₂, x, y, h₁, h₂, (wit_basic h₁).2.2 x hx,
    (wit_basic h₂).2.2 y hy, rfl⟩, .inr (.inl hs.1), fun z hz => ?_⟩
  have ha : ¬ W₁ ℓ ℓ := fun h => formulaSites_apart a b w ℓ ((wit_basic h₁).2.1 ℓ h)
    ((wit_basic h₂).2.1 ℓ hs.1)
  rcases hz with hz | hz | ⟨hz, -⟩ | ⟨hz, -⟩
  · exact (ha ((wit_basic h₁).1.left hz)).elim
  · exact hs.2 z hz
  · exact (ha ((wit_basic h₁).1.left hz)).elim
  · exact absurd (hs.2 y hz) hne

theorem singleton_of_only {C : Formula} {u : SequentVertex} {W : Part} (h : Wit C u W)
    (hℓ : formulaSites C u ℓ) (hx : ¬ ∃ x, formulaSites C u x ∧ x ≠ ℓ) : SingletonAt W ℓ :=
  ⟨(wit_basic h).2.2 ℓ hℓ, fun y hy => Classical.byContradiction fun hne =>
    hx ⟨y, (wit_basic h).2.1 y ((wit_basic h).1.right hy), hne⟩⟩

end Witnesses

/-- **Every leaf is a one-site block of some witness partition of the formula or of its dual.** -/
theorem exists_singleton_wit : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ →
      (∃ W, Wit C w W ∧ SingletonAt W ℓ) ∨ (∃ W, Wit C.dual w W ∧ SingletonAt W ℓ)
  | .atom _, w, ℓ, h => .inl ⟨_, rfl, ⟨h, h⟩, fun _ hy => hy.2.trans h.symm⟩
  | .negAtom _, w, ℓ, h => .inl ⟨_, rfl, ⟨h, h⟩, fun _ hy => hy.2.trans h.symm⟩
  | .tensor a b, w, ℓ, .inl ha => by
      rcases exists_singleton_wit a (child w .left) ℓ ha with ⟨W₁, h₁, hs⟩ | ⟨W₁, h₁, hs⟩
      · exact .inl (tensor_left h₁ hs)
      · by_cases hx : ∃ x, formulaSites a (child w .left) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inr (par_left (a := a.dual) (b := b.dual) h₁ hs (by rw [sites_dual]; exact hx) hne)
        · obtain ⟨W, hW⟩ := wit_nonempty a (child w .left)
          exact .inl (tensor_left hW (singleton_of_only hW ha hx))
  | .tensor a b, w, ℓ, .inr hb => by
      rcases exists_singleton_wit b (child w .right) ℓ hb with ⟨W₂, h₂, hs⟩ | ⟨W₂, h₂, hs⟩
      · exact .inl (tensor_right h₂ hs)
      · by_cases hx : ∃ x, formulaSites b (child w .right) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inr (par_right (a := a.dual) (b := b.dual) h₂ hs
            (by rw [sites_dual]; exact hx) hne)
        · obtain ⟨W, hW⟩ := wit_nonempty b (child w .right)
          exact .inl (tensor_right hW (singleton_of_only hW hb hx))
  | .par a b, w, ℓ, .inl ha => by
      rcases exists_singleton_wit a (child w .left) ℓ ha with ⟨W₁, h₁, hs⟩ | ⟨W₁, h₁, hs⟩
      · by_cases hx : ∃ x, formulaSites a (child w .left) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inl (par_left h₁ hs hx hne)
        · obtain ⟨W, hW⟩ := wit_nonempty a.dual (child w .left)
          refine .inr (tensor_left (a := a.dual) (b := b.dual) hW (singleton_of_only hW ?_ ?_))
          · rw [sites_dual]; exact ha
          · rw [sites_dual]; exact hx
      · exact .inr (tensor_left (a := a.dual) (b := b.dual) h₁ hs)
  | .par a b, w, ℓ, .inr hb => by
      rcases exists_singleton_wit b (child w .right) ℓ hb with ⟨W₂, h₂, hs⟩ | ⟨W₂, h₂, hs⟩
      · by_cases hx : ∃ x, formulaSites b (child w .right) x ∧ x ≠ ℓ
        · obtain ⟨x, hx, hne⟩ := hx
          exact .inl (par_right h₂ hs hx hne)
        · obtain ⟨W, hW⟩ := wit_nonempty b.dual (child w .right)
          refine .inr (tensor_right (a := a.dual) (b := b.dual) hW (singleton_of_only hW ?_ ?_))
          · rw [sites_dual]; exact hb
          · rw [sites_dual]; exact hx
      · exact .inr (tensor_right (a := a.dual) (b := b.dual) h₂ hs)


/-! ## A cut leaves no leaf empty -/

theorem eq_of_blockPath {P Q : Part} {ℓ : StableSite} (hP : ∀ y, P ℓ y → y = ℓ)
    (hQ : ∀ y, ¬ Q ℓ y) {x y : StableSite} (h : BlockPath P Q x y) : x = ℓ → y = ℓ := by
  induction h with
  | left h => rintro rfl; exact hP _ h
  | right h => rintro rfl; exact (hQ _ h).elim
  | trans _ _ ih₁ ih₂ => exact fun e => ih₂ (ih₁ e)

/-- **Orthogonal partitions, one of them with the block `{ℓ}` and the other missing `ℓ`, have no
other site.** -/
theorem eq_of_tree {N : Nat} {P Q : Part} {ℓ : StableSite} (ht : Tree N P Q)
    (hs : SingletonAt P ℓ) (hQp : IsPart Q) (hQ : ¬ Q ℓ ℓ) {x : StableSite} (hx : Dom P Q x) :
    x = ℓ :=
  eq_of_blockPath hs.2 (fun _ hy => hQ (hQp.left hy)) (ht.connected ℓ x (.inl hs.1) hx) rfl

/-- **Collective coverage.** At every leaf of `C`, a member of `⟦C⟧` or the test it meets has its
designated ray. -/
theorem coverage {C : Formula} {w : SequentVertex} {M T : RawConstellation signature}
    (hM : interp C w M) (hT : tests C w T) {ℓ : StableSite} (hℓ : formulaSites C w ℓ) :
    starPartition M (leafSign C w) ℓ ℓ ∨ starPartition T (fun ℓ => !leafSign C w ℓ) ℓ ℓ := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨N, hN⟩ := keys_bounded C w
  have hσ : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
  obtain ⟨tM, oM, sM⟩ := member_facts hM hN
  have tT := ((interface_interp_of_hasLeafSigns C w hσ).test_facts hT).1
  have oT := tests_starPartition_orth hσ hN hT
  -- The one site left is `ℓ`, and then both constellations are empty.
  have key : (∀ x, formulaSites C w x → x = ℓ) → False := fun honly => by
    have eM : ∀ k, M k = none := fun k => Classical.byContradiction fun hk => by
      obtain ⟨ℓ', p, t, h⟩ := sM k (Option.ne_none_iff_isSome.mp hk)
      have h' : starPartition M (leafSign C w) ℓ' ℓ' := ⟨k, ⟨p, t, h⟩, ⟨p, t, h⟩⟩
      obtain rfl := honly ℓ' (tM.loc.mem_of_starPartition h')
      exact hne (.inl h')
    have eT : ∀ k, T k = none := fun k => Classical.byContradiction fun hk => by
      obtain ⟨ℓ', p, t, h⟩ := tests_holdsSite hσ hT (Option.ne_none_iff_isSome.mp hk)
      have h' : starPartition T (fun ℓ => !leafSign C w ℓ) ℓ' ℓ' := ⟨k, ⟨p, t, h⟩, ⟨p, t, h⟩⟩
      obtain rfl := honly ℓ' (tT.loc.mem_of_starPartition h')
      exact hne (.inr h')
    have hU : M.disjointUnion T = emptyConstellation signature := by
      funext i
      simp only [RawConstellation.disjointUnion, emptyConstellation, eM, eT, ite_self]
    have h1 := (hT.2 _ hM).2
    rw [hU] at h1
    exact TreeExecution.not_singleClass_emptyConstellation h1
  have pM : IsPart (starPartition M (leafSign C w)) := by
    refine isPart_starPartition ⟨fun h h' => ?_⟩
    have e1 := tM.uniq (ℓ := _) (t := _) (t' := _) (by simpa using h) (by simpa using h')
    exact e1
  have pT : IsPart (starPartition T (fun ℓ => !leafSign C w ℓ)) :=
    isPart_starPartition ⟨fun h h' => tT.uniq h h'⟩
  rcases exists_singleton_wit C w ℓ hℓ with ⟨W, hW, hs⟩ | ⟨W, hW, hs⟩
  · refine key fun x hx => eq_of_tree (oT W hW) hs pT (fun h => hne (.inr h)) (.inl ?_)
    exact (wit_basic hW).2.2 x hx
  · refine key fun x hx => eq_of_tree (oM W hW) hs pM (fun h => hne (.inl h)) (.inl ?_)
    exact (wit_basic hW).2.2 x (by rw [sites_dual]; exact hx)


/-! ## Coverage of the cut formula's leaves, with any contexts -/

open ProbeFormulaAssociativity ProbeBlockDecomposition

/-- **A member that misses a leaf where the dual's witness has a one-site block is empty**, its
formula has no other leaf, and its context is empty. -/
theorem empty_of_singleton {C : Formula} {w : SequentVertex} {Θ : Placement}
    (hap : PlacedApart ((C, w) :: Θ)) {Φ : RawConstellation signature}
    (h : placed ((C, w) :: Θ) Φ) {ℓ : StableSite} {W : Part} (hW : Wit C.dual w W)
    (hs : SingletonAt W ℓ) (hm : ¬ starPartition Φ (placedSign ((C, w) :: Θ)) ℓ ℓ) :
    (∀ x, formulaSites C w x → x = ℓ) ∧ Θ = [] ∧ ∀ k, Φ k = none := by
  obtain ⟨N, hN⟩ := placed_keys_bounded ((C, w) :: Θ)
  obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
  have hC : formulaSites C w ℓ := by
    have := (wit_basic hW).2.1 ℓ hs.1
    rwa [sites_dual] at this
  have hd₂ := dualWitFamily_basic hap.tail h₂
  have hnot : ∀ x, formulaSites C w x → ¬ placedSites Θ x := fun x hx hΘ => by
    obtain ⟨c, hc, hcx⟩ := hΘ
    exact (List.pairwise_cons.mp hap).1 c hc x (formulaSites_below _ _ hx)
      (formulaSites_below _ _ hcx)
  have hV : SingletonAt (SitePartition.union W W₂) ℓ := by
    refine ⟨.inl hs.1, fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact hs.2 y hy
    · exact (hnot ℓ hC (hd₂.2.1 ℓ (hd₂.1.left hy))).elim
  have ht : Tree N (SitePartition.union W W₂) (starPartition Φ (placedSign ((C, w) :: Θ))) :=
    placed_starPartition_orth hap (List.cons_ne_nil _ _) hN h _ ⟨W, W₂, hW, h₂, rfl⟩
  have tΦ := placed_testSide hap h
  have pΦ : IsPart (starPartition Φ (placedSign ((C, w) :: Θ))) :=
    isPart_starPartition ⟨fun h h' => tΦ.uniq (by simpa using h) (by simpa using h')⟩
  have honly : ∀ x, Dom (SitePartition.union W W₂)
      (starPartition Φ (placedSign ((C, w) :: Θ))) x → x = ℓ :=
    fun x hx => eq_of_tree ht hV pΦ hm hx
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
    obtain ⟨ℓ', p, t, hh⟩ := placed_holdsSite hap (List.cons_ne_nil _ _) h
      (Option.ne_none_iff_isSome.mp hk)
    have h' : starPartition Φ (placedSign ((C, w) :: Θ)) ℓ' ℓ' := ⟨k, ⟨p, t, hh⟩, ⟨p, t, hh⟩⟩
    have e := honly ℓ' (.inr h')
    subst e
    exact hm h'

/-- **Collective coverage, for any contexts.** Cut `⊢ A, Γ` against `⊢ A^⊥, Δ` with `A` and `A^⊥`
at one address: at each leaf of `A`, one of the two members has its designated ray. -/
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
  -- Both members are empty, and both contexts too.
  have hempty : (Γ = [] ∧ ∀ k, Φ k = none) ∧ (Δ = [] ∧ ∀ k, Ψ k = none) := by
    rcases exists_singleton_wit A w ℓ hℓ with ⟨W, hW, hs⟩ | ⟨W, hW, hs⟩
    · have hW' : Wit A.dual.dual w W := by rw [hdd]; exact hW
      obtain ⟨only, eΔ, eΨ⟩ := empty_of_singleton hΔ hΨ hW' hs mΨ
      have only' : ¬ ∃ x, formulaSites A.dual w x ∧ x ≠ ℓ := fun ⟨x, hx, hn⟩ => hn (only x hx)
      obtain ⟨W', hW''⟩ := wit_nonempty A.dual w
      have hs' : SingletonAt W' ℓ := singleton_of_only hW'' (by rw [sites_dual]; exact hℓ) only'
      obtain ⟨-, eΓ, eΦ⟩ := empty_of_singleton hΓ hΦ hW'' hs' mΦ
      exact ⟨⟨eΓ, eΦ⟩, eΔ, eΨ⟩
    · obtain ⟨only, eΓ, eΦ⟩ := empty_of_singleton hΓ hΦ hW hs mΦ
      have only' : ¬ ∃ x, formulaSites A w x ∧ x ≠ ℓ := fun ⟨x, hx, hn⟩ => hn (only x hx)
      obtain ⟨W', hW'⟩ := wit_nonempty A w
      have hs' : SingletonAt W' ℓ := singleton_of_only hW' hℓ only'
      have hW'' : Wit A.dual.dual w W' := by rw [hdd]; exact hW'
      obtain ⟨-, eΔ, eΨ⟩ := empty_of_singleton hΔ hΨ hW'' hs' mΨ
      exact ⟨⟨eΓ, eΦ⟩, eΔ, eΨ⟩
  obtain ⟨⟨rfl, eΦ⟩, rfl, eΨ⟩ := hempty
  rw [BlockFacts.placed_singleton] at hΦ hΨ
  rw [interp_dual] at hΨ
  have h1 := (hΨ.2 _ hΦ).2
  have hU : Φ.disjointUnion Ψ = emptyConstellation signature := by
    funext i
    simp only [RawConstellation.disjointUnion, emptyConstellation, eΦ, eΨ, ite_self]
  rw [hU] at h1
  exact TreeExecution.not_singleClass_emptyConstellation h1


end TranscendentalSyntax.MLL.LocalisedStellar.Coverage
