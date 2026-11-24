import Probe.SemicategorySummary
import Probe.ThreeMembers

/-!
# Probe (research only, #58 C3): the identity law fails for morphisms

**The counterexample** (`identity_law_fails_morphism`). The wired composition of morphisms has no
identity law, not only for members of a one-formula sequent (`frozen_identity_fails`) but for
morphisms `A → B`, members of a two-formula sequent `⊢ A^⊥, B`. For the atoms `i`, `j`, `k`:
- `A = Xᵢ^⊥`, so `A^⊥ = Xᵢ`, at `a`, and `B = Xⱼ ⊗ X_k^⊥` at `b`, with leaves `x` (left, a positive
  literal) and `y` (right, a negative literal);
- `f = [+a(X), −y(Y)]` (`twoVarStar`), one star with two *different* variables, which holds the leaf
  of `A^⊥` and the leaf `y` of `B`, and misses `x`;
- `f` is a member of `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`, for every `i`, `j`, `k` (`twoVarStar_mem`);
- the identity of `B` is its η-expanded axiom, the wires of `⊢ B^⊥, B` (track B's `etaWires`), a
  member there (`placed_etaWires`); the theorem is about this identity, not about every candidate
  (for which see `no_left_identity_tensor`, in `Probe/NoIdentity.lean`, which imports this module);
- the composite `wiredCut b b' f id`, with `B` at `b`, `B^⊥` at `b'`, and the composite at `(a, c)`,
  has at least two stars (`twoStars_composite`): in its configuration, `f`'s star and the
  identity's wire of `x`, which `f` misses, lie in different components. So it is not
  `PlainSiteEquivalent` to any constellation with at most one star, in particular not to `f`, nor
  to any relocation of `f`.

**Why `f` is a member** (`twoVarStar_orthogonal`), for an arbitrary test `T` of the sequent.
- The tests of the tensor hold both leaves `x` and `y` in one star (`tensorTest_holds_both`): their
  star partition is orthogonal to the witness partition `{x}`, `{y}` of the tensor. No star of `T`
  holds both `a` and `y` (`tensorTest_not_both`), and every star of `T` holds a site.
- So the links of `f ⊎ T` are `f`'s ray at `a` with `T`'s ray there, if there is one, and `f`'s ray
  at `y` with `T`'s ray there (`twoVarStar_links`). Hence at most one partner per ray, and a tree in
  which every star of `T` reaches `f`'s. The two equations share no variable, so they have a common
  solution, whatever the payloads of `T`'s rays.

**The two components.** In the model's configuration of the composition, `f`'s star reaches only
itself, the wiring's wire of `y` and the identity's wire of `y` (`identityComposite_reach_Y`); the
identity's and the wiring's wires of `x` are the other component. Two stars in different components
are in different classes (`twoStars_of_classes`, through the class of a star), so the execution,
under any freezing, has two stars (`identity_law_fails_any_freezing`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
The membership of `f` uses no `hMGU`; the statements about the composite do.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest classOf classOf_eq_iff isSome_mapRays freeze
  rayRef_union_even rayRef_union_odd supportBelow_union linked_of_linkedRefs isSome_union_of_even
  isSome_union_of_odd)
open LocalisedStellar.CutWiring (cutWirePairs etaWires etaWires_eq_ofPairs placed_etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent underlying_siteRay)
open ProbeFormulaAssociativity (designated_links located_disjointUnion)
open SitePartition (Part IsPart Orth Wit Dom BlockPath single union TestFamily)

/-! ## The star, and the placement `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥` -/

section Tests

variable {i j k : Nat} {a b : SequentVertex}

/-- The placement `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`, `Xᵢ` at `a` and the tensor at `b`. -/
abbrev tensorPlacement (i j k : Nat) (a b : SequentVertex) : Placement :=
  [(Formula.atom i, a), (Formula.tensor (.atom j) (.negAtom k), b)]

/-- The placement, for short. -/
local notation "Θ₀" => tensorPlacement i j k a b

/-- The signs of the tests: the opposite of the members' signs. -/
local notation "τ₀" => fun ℓ => !placedSign (tensorPlacement i j k a b) ℓ

noncomputable def twoVarStar (a y : SequentVertex) : RawConstellation signature :=
  RawConstellation.ofList
    [binaryStar (siteRay true (.address a) X) (siteRay false (.address y) (.var 1))]

theorem twoVarStar_rayRef {a y : SequentVertex} {k p : Nat} {x : Term signature} :
    (twoVarStar a y).rayRef k p = some x ↔ k = 0 ∧ ((p = 0 ∧ x = siteRay true (.address a) X) ∨
      (p = 1 ∧ x = siteRay false (.address y) (.var 1))) := by
  unfold twoVarStar RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero] at h
      by_cases hp0 : p = 0
      · subst hp0
        left
        exact ⟨rfl, by simpa [binaryStar] using h.symm⟩
      · by_cases hp1 : p = 1
        · subst hp1
          right
          exact ⟨rfl, by simpa [binaryStar] using h.symm⟩
        · exfalso
          have : ¬ p < 2 := by omega
          simp [binaryStar, this] at h
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      simp at h
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [binaryStar]

theorem tensor_children_ne (b : SequentVertex) : child b .left ≠ child b .right := by
  intro h
  have := congrArg Prod.snd h
  simp [child] at this

theorem tensor_ne_child (h : PlacedApart Θ₀) (c : Branch) : a ≠ child b c := by
  intro e
  have hap : Apart (Below a) (Below b) := h.head (Formula.tensor (.atom j) (.negAtom k), b)
    List.mem_cons_self
  refine hap (.address a) ⟨[], by simp⟩ ?_
  rw [e]
  exact ⟨[c], by simp [child]⟩

theorem tensorPlacement_sites_iff {ℓ : StableSite} : placedSites Θ₀ ℓ ↔
    ℓ = .address a ∨ ℓ = .address (child b .left) ∨ ℓ = .address (child b .right) := by
  constructor
  · rintro ⟨c, hc, hℓ⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl hℓ
    · rw [List.mem_singleton] at hc
      subst hc
      rcases hℓ with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inl h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inr h⟩

theorem tensorSign_a (h : PlacedApart Θ₀) :
    placedSign Θ₀ (.address a) = true := by
  rw [placedSign_eq_leafSign h (c := (Formula.atom i, a)) List.mem_cons_self
    (show formulaSites _ _ _ from rfl)]
  rfl

theorem tensorSign_y (h : PlacedApart Θ₀) :
    placedSign Θ₀ (.address (child b .right)) = false := by
  rw [placedSign_eq_leafSign h (c := (Formula.tensor (.atom j) (.negAtom k), b))
    (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inr rfl)]
  simp [leafSign, isNegativeLeaf]

theorem tensorSign_x (h : PlacedApart Θ₀) :
    placedSign Θ₀ (.address (child b .left)) = true := by
  rw [placedSign_eq_leafSign h (c := (Formula.tensor (.atom j) (.negAtom k), b))
    (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inl rfl)]
  have := tensor_children_ne b
  simp [leafSign, isNegativeLeaf, this]

/-- **The star `[+a(X), −y(Y)]` is a test side for the member signs' negation**: one ray at `a`, of
member sign `+`, one at `y`, of member sign `−`, and no others. -/
theorem twoVarStar_testSide (h : PlacedApart Θ₀) :
    TestSide (twoVarStar a (child b .right)) (placedSites Θ₀)
      τ₀ := by
  have hne : (.address (child b .right) : StableSite) ≠ .address a := fun e =>
    tensor_ne_child h .right (StableSite.address.inj e).symm
  -- every ray is at a site, with the member's sign of it
  have key : ∀ {k' p : Nat} {x : Term signature},
      (twoVarStar a (child b .right)).rayRef k' p = some x →
      (k' = 0 ∧ p = 0 ∧ x = siteRay true (.address a) X) ∨
        (k' = 0 ∧ p = 1 ∧ x = siteRay false (.address (child b .right)) (.var 1)) := by
    intro k' p x hx
    obtain ⟨hk, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩ := twoVarStar_rayRef.mp hx
    · exact .inl ⟨hk, hp, hx⟩
    · exact .inr ⟨hk, hp, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k' p x hx
    rcases key hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨true, _, _, tensorPlacement_sites_iff.mpr (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨false, _, _, tensorPlacement_sites_iff.mpr (.inr (.inr rfl)),
        (PlainTerm.var 1), rfl⟩
  · intro ℓ k₁ p₁ k₂ p₂ t t' h₁ h₂
    simp only [Bool.not_not] at h₁ h₂
    rcases key h₁ with ⟨rfl, rfl, e₁⟩ | ⟨rfl, rfl, e₁⟩ <;>
      rcases key h₂ with ⟨rfl, rfl, e₂⟩ | ⟨rfl, rfl, e₂⟩
    · rfl
    · exact absurd ((siteRay_inj e₂).2.1.symm.trans (siteRay_inj e₁).2.1) hne
    · exact absurd ((siteRay_inj e₁).2.1.symm.trans (siteRay_inj e₂).2.1) hne
    · rfl
  · intro ℓ k₁ p₁ k₂ p₂ t s h₁ h₂
    rcases key h₂ with ⟨rfl, rfl, e₂⟩ | ⟨rfl, rfl, e₂⟩
    · obtain ⟨hs, rfl, -⟩ := siteRay_inj e₂
      rw [tensorSign_a h] at hs
      cases hs
    · obtain ⟨hs, rfl, -⟩ := siteRay_inj e₂
      rw [tensorSign_y h] at hs
      cases hs
/-- **A test of `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥` holds both leaves of the tensor in one star.** -/
theorem tensorTest_holds_both (h : PlacedApart Θ₀) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N) {T : RawConstellation signature}
    (hT : placedTests Θ₀ T) :
    ∃ m, HoldsSite T τ₀ m (.address (child b .left)) ∧
      HoldsSite T τ₀ m (.address (child b .right)) := by
  obtain ⟨P₁, P₂, p₁, d₁, o₁, h₂, e⟩ := (placedTests_facts _ h hN hT).2.2.1
  obtain ⟨Q₁, Q₂, q₁, dq₁, oq₁, hQ₂, e'⟩ := h₂
  have hx : formulaSites (.tensor (.atom j) (.negAtom k)) b (.address (child b .left)) := Or.inl rfl
  have hy : formulaSites (.tensor (.atom j) (.negAtom k)) b (.address (child b .right)) :=
    Or.inr rfl
  let W : Part := union (single (.address (child b .left))) (single (.address (child b .right)))
  have hW : Wit (.tensor (.atom j) (.negAtom k)) b W := ⟨_, _, rfl, rfl, rfl⟩
  have ht := (oq₁ W hW).connected (.address (child b .left)) (.address (child b .right))
    (.inl (Or.inl ⟨rfl, rfl⟩)) (.inl (Or.inr ⟨rfl, rfl⟩))
  have key : Q₁ (.address (child b .left)) (.address (child b .right)) :=
    Classical.byContradiction fun hno => by
    have hno' : ¬ Q₁ (.address (child b .right)) (.address (child b .left)) :=
      fun hq => hno (q₁.symm hq)
    have step : ∀ {u v : StableSite}, BlockPath W Q₁ u v → u = v := by
      intro u v hp
      induction hp with
      | left hw =>
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rfl
      | right hq =>
        have hu := dq₁ _ (q₁.left hq)
        have hv := dq₁ _ (q₁.left (q₁.symm hq))
        have hcase : ∀ {w : StableSite}, formulaSites (.tensor (.atom j) (.negAtom k)) b w →
            w = .address (child b .left) ∨ w = .address (child b .right) :=
          fun hw => hw.elim .inl .inr
        rcases hcase hu with rfl | rfl <;> rcases hcase hv with rfl | rfl
        · rfl
        · exact (hno hq).elim
        · exact (hno' hq).elim
        · rfl
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact tensor_children_ne b (StableSite.address.inj (step ht))
  have hP : starPartition T τ₀
      (.address (child b .left)) (.address (child b .right)) := by
    rw [e, e']
    exact .inr (.inl key)
  obtain ⟨m, hm₁, hm₂⟩ := hP
  exact ⟨m, hm₁, hm₂⟩

/-- **No star of a test holds both `a` and the negative leaf `y`.** -/
theorem tensorTest_not_both (h : PlacedApart Θ₀) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N) {T : RawConstellation signature}
    (hT : placedTests Θ₀ T) (m : Nat)
    (h₁ : HoldsSite T τ₀ m (.address a))
    (h₂ : HoldsSite T τ₀ m (.address (child b .right))) :
    False := by
  obtain ⟨P₁, P₂, p₁, d₁, o₁, h₃, e⟩ := (placedTests_facts _ h hN hT).2.2.1
  obtain ⟨Q₁, Q₂, q₁, dq₁, oq₁, hQ₂, e'⟩ := h₃
  have hP : starPartition T τ₀ (.address a) (.address (child b .right)) :=
    ⟨m, h₁, h₂⟩
  rw [e, e'] at hP
  have hya : (.address (child b .right) : StableSite) ≠ .address a := fun e =>
    tensor_ne_child h .right (StableSite.address.inj e).symm
  rcases hP with hP | hP | hP
  · -- `P₁ a y`: but the domain of `P₁` is the site of `a`
    have h' := d₁ _ (p₁.left (p₁.symm hP))
    exact hya h'
  · -- `Q₁ a y`: but `a` is not a site of the tensor
    have h' := dq₁ _ (q₁.left hP)
    rcases h' with h' | h'
    · exact tensor_ne_child h .left (StableSite.address.inj h')
    · exact tensor_ne_child h .right (StableSite.address.inj h')
  · subst hQ₂; exact hP.elim


/-- The site of the ray `pf` of the pair star: `a` at `0`, `y` at `1`. -/
def twoVarSite (a b : SequentVertex) (pf : Nat) : StableSite :=
  if pf = 0 then .address a else .address (child b .right)

theorem twoVarSite_zero (a b : SequentVertex) : twoVarSite a b 0 = .address a := rfl

theorem twoVarSite_one (a b : SequentVertex) : twoVarSite a b 1 = .address (child b .right) := rfl

theorem twoVarSite_inj (h : PlacedApart Θ₀) {p q : Nat} (hp : p ≤ 1) (hq : q ≤ 1)
    (he : twoVarSite a b p = twoVarSite a b q) : p = q := by
  rcases Nat.lt_or_ge p 1 with h₁ | h₁ <;> rcases Nat.lt_or_ge q 1 with h₂ | h₂
  · omega
  · have hp0 : p = 0 := by omega
    have hq1 : q = 1 := by omega
    subst hp0 hq1
    exact absurd (StableSite.address.inj he) (tensor_ne_child h .right)
  · have hp1 : p = 1 := by omega
    have hq0 : q = 0 := by omega
    subst hp1 hq0
    exact absurd (StableSite.address.inj he).symm (tensor_ne_child h .right)
  · omega

/-- **The links of `f ⊎ T`**, for a test `T`: `f`'s ray at `a` with `T`'s ray at `a`, or `f`'s ray
at `y` with `T`'s ray at `y`, and no others. -/
theorem twoVarStar_links (h : PlacedApart Θ₀) {T : RawConstellation signature} {N : Nat}
    (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N) (hT : placedTests Θ₀ T)
    {u v : Nat × Nat}
    (hl : ((twoVarStar a (child b .right)).disjointUnion T).LinkedRefs selectStable u v) :
    ∃ (pf kT pT : Nat) (t t' : Term signature),
      pf ≤ 1 ∧
        T.rayRef kT pT =
            some (siteRay (!placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t') ∧
        (twoVarStar a (child b .right)).rayRef 0 pf =
            some (siteRay (placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t) ∧
          ((u = (0, pf) ∧ v = (2 * kT + 1, pT)) ∨ (u = (2 * kT + 1, pT) ∧ v = (0, pf))) := by
  obtain ⟨TS, -, -, -⟩ := placedTests_facts _ h hN hT
  have hw : ∀ {ℓ : StableSite} {k₁ p₁ k₂ p₂ : Nat} {t s : Term signature},
      T.rayRef k₁ p₁ = some (siteRay (placedSign Θ₀ ℓ) ℓ t) →
      (twoVarStar a (child b .right)).rayRef k₂ p₂ =
        some (siteRay (!placedSign Θ₀ ℓ) ℓ s) → False := by
    intro ℓ k₁ p₁ k₂ p₂ t s _ h₂
    rcases twoVarStar_rayRef.mp h₂ with ⟨-, ⟨-, e₂⟩ | ⟨-, e₂⟩⟩
    · obtain ⟨hs, rfl, -⟩ := siteRay_inj e₂
      rw [tensorSign_a h] at hs
      cases hs
    · obtain ⟨hs, rfl, -⟩ := siteRay_inj e₂
      rw [tensorSign_y h] at hs
      cases hs
  obtain ⟨ℓ, k', p', kT, pT, t, t', hf, hTr, hpos⟩ :=
    designated_links (twoVarStar_testSide h) TS hw hl
  obtain ⟨hk0, ⟨hp, e⟩ | ⟨hp, e⟩⟩ := twoVarStar_rayRef.mp hf
  · subst hk0 hp
    obtain ⟨hs, rfl, rfl⟩ := siteRay_inj e
    refine ⟨0, kT, pT, _, t', by omega, hTr, hf, ?_⟩
    simpa using hpos
  · subst hk0 hp
    obtain ⟨hs, rfl, rfl⟩ := siteRay_inj e
    refine ⟨1, kT, pT, _, t', by omega, hTr, hf, ?_⟩
    simpa using hpos



theorem twoVarStar_supportBelow (a y : SequentVertex) : (twoVarStar a y).SupportBelow 1 :=
  fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simpa using this

/-- **`f ⊎ T` has at most one partner per ray.** -/
theorem twoVarStar_union_atMostOnePartner (h : PlacedApart Θ₀) {T : RawConstellation signature}
    {N : Nat} (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N)
    (hT : placedTests Θ₀ T) :
    ((twoVarStar a (child b .right)).disjointUnion T).AtMostOnePartner selectStable := by
  obtain ⟨TS, -, -, -⟩ := placedTests_facts _ h hN hT
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro u v w z z' z'' hu hv hw hd hd'
  obtain ⟨pf, kT, pT, t, t', hpf, hTr, hf, hpos⟩ := twoVarStar_links h hN hT ⟨z, z', hu, hv, hd⟩
  obtain ⟨pf', kT', pT', t₂, t₂', hpf', hTr', hf', hpos'⟩ :=
    twoVarStar_links h hN hT ⟨z, z'', hu, hw, hd'⟩
  rcases hpos with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;> rcases hpos' with ⟨hu₂, hw₂⟩ | ⟨hu₂, hw₂⟩
  · rw [hu₁] at hu₂
    have hpfe : pf = pf' := congrArg Prod.snd hu₂
    subst hpfe
    have hk := TS.uniq hTr hTr'
    simp only [Prod.mk.injEq] at hk
    rw [hv₁, hw₂, hk.1, hk.2]
  · rw [hu₁] at hu₂
    have := congrArg Prod.fst hu₂
    simp only at this
    omega
  · rw [hu₁] at hu₂
    have := congrArg Prod.fst hu₂
    simp only at this
    omega
  · rw [hu₁] at hu₂
    have h1 := congrArg Prod.fst hu₂
    have h2 := congrArg Prod.snd hu₂
    simp only at h1 h2
    have hkT : kT = kT' := by omega
    subst hkT h2
    rw [hTr] at hTr'
    have hℓ := (siteRay_inj (Option.some.inj hTr')).2.1
    have hpfe : pf = pf' := twoVarSite_inj h hpf hpf' hℓ
    rw [hv₁, hw₂, hpfe]


/-- **`f ⊎ T` is acyclic**: `f`'s star is the only star linked to more than one, the links go from
it to `T`'s stars, and no star of `T` is linked to it twice. -/
theorem twoVarStar_union_acyclic (h : PlacedApart Θ₀) {T : RawConstellation signature}
    {N : Nat} (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N)
    (hT : placedTests Θ₀ T) :
    DependencyAcyclic ((twoVarStar a (child b .right)).disjointUnion T) selectStable := by
  obtain ⟨TS, -, -, -⟩ := placedTests_facts _ h hN hT
  have hone : ((twoVarStar a (child b .right)).disjointUnion T).AtMostOnePartner selectStable :=
    twoVarStar_union_atMostOnePartner h hN hT
  refine DependencyAcyclic.of_rank hone (fun n => if n = 0 then 0 else 1) ?_ ?_
  · intro i p j q hl
    obtain ⟨pf, kT, pT, t, t', hpf, hTr, hf, hpos⟩ := twoVarStar_links h hN hT hl
    rcases hpos with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left
      have hi : i = 0 := congrArg Prod.fst hu
      have hj : j = 2 * kT + 1 := congrArg Prod.fst hv
      subst hi hj
      simp
    · right
      have hi : i = 2 * kT + 1 := congrArg Prod.fst hu
      have hj : j = 0 := congrArg Prod.fst hv
      subst hi hj
      simp
  · intro i p q j p' k' q' hl₁ hl₂ hr hr'
    obtain ⟨pf, kT, pT, t, t', hpf, hTr, hf, hpos⟩ := twoVarStar_links h hN hT hl₁
    obtain ⟨pf', kT', pT', t₂, t₂', hpf', hTr', hf', hpos'⟩ := twoVarStar_links h hN hT hl₂
    -- both links go down to `f`'s star
    rcases hpos with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hi : i = 0 := congrArg Prod.fst hu
      subst hi
      simp at hr
    rcases hpos' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · have hi : i = 0 := congrArg Prod.fst hu'
      subst hi
      simp at hr
    have hi : i = 2 * kT + 1 := congrArg Prod.fst hu
    have hp : p = pT := congrArg Prod.snd hu
    have hi' : i = 2 * kT' + 1 := congrArg Prod.fst hu'
    have hq : q = pT' := congrArg Prod.snd hu'
    have hkT : kT = kT' := by omega
    subst hkT
    by_cases hpfe : pf = pf'
    · subst hpfe
      have hk := TS.uniq hTr hTr'
      simp only [Prod.mk.injEq] at hk
      rw [hp, hq, hk.2]
    · exfalso
      have hcase : (pf = 0 ∧ pf' = 1) ∨ (pf = 1 ∧ pf' = 0) := by omega
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tensorTest_not_both h hN hT kT ⟨pT, t', hTr⟩ ⟨pT', t₂', hTr'⟩
      · exact tensorTest_not_both h hN hT kT ⟨pT', t₂', hTr'⟩ ⟨pT, t', hTr⟩



/-- `f`'s ray at `a` is dual to a test's ray at `a`. -/
theorem twoVarStar_linked_a {T : RawConstellation signature}
    {kT pT : Nat} {t : Term signature} (hTr : T.rayRef kT pT = some (siteRay false (.address a) t))
    (ht : PlainTerm t) :
    ((twoVarStar a (child b .right)).disjointUnion T).LinkedRefs selectStable (0, 0)
      (2 * kT + 1, pT) := by
  refine ⟨siteRay true (.address a) X, siteRay false (.address a) t, ?_, ?_, ?_⟩
  · show ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * 0) 0 = _
    rw [rayRef_union_even]
    exact twoVarStar_rayRef.mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · show ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * kT + 1) pT = _
    rw [rayRef_union_odd]
    exact hTr
  · exact (dual_siteRay_iff plainTerm_X ht).mpr ⟨rfl, rfl, unifiable_X t⟩

/-- `f`'s ray at `y` is dual to a test's ray at `y`. -/
theorem twoVarStar_linked_y {T : RawConstellation signature} {kT pT : Nat} {t : Term signature}
    (hTr : T.rayRef kT pT = some (siteRay true (.address (child b .right)) t)) (ht : PlainTerm t) :
    ((twoVarStar a (child b .right)).disjointUnion T).LinkedRefs selectStable (0, 1)
      (2 * kT + 1, pT) := by
  refine ⟨siteRay false (.address (child b .right)) (.var 1),
    siteRay true (.address (child b .right)) t, ?_, ?_, ?_⟩
  · show ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * 0) 1 = _
    rw [rayRef_union_even]
    exact twoVarStar_rayRef.mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · show ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * kT + 1) pT = _
    rw [rayRef_union_odd]
    exact hTr
  · exact (dual_siteRay_iff (PlainTerm.var 1) ht).mpr ⟨rfl, rfl, unifiable_var 1 t⟩

/-- **All stars of `f ⊎ T` reach `f`'s star.** -/
theorem twoVarStar_union_reach (h : PlacedApart Θ₀) {T : RawConstellation signature}
    {N : Nat} (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N)
    (hT : placedTests Θ₀ T) {n : Nat}
    (hn : (((twoVarStar a (child b .right)).disjointUnion T) n).isSome) :
    ((twoVarStar a (child b .right)).disjointUnion T).LinkReach selectStable n 0 := by
  obtain ⟨TS, hUT, -, hold⟩ := placedTests_facts _ h hN hT
  obtain ⟨m, hmx, hmy⟩ := tensorTest_holds_both h hN hT
  have huniq : AtMostOneRayPerSite T τ₀ :=
    ⟨fun h₁ h₂ => TS.uniq h₁ h₂⟩
  -- a star holding `y` is linked to `f`
  have reach_y : ∀ {kT : Nat}, HoldsSite T τ₀ kT
      (.address (child b .right)) →
      ((twoVarStar a (child b .right)).disjointUnion T).LinkReach selectStable (2 * kT + 1) 0 := by
    rintro kT ⟨pT, t, hray⟩
    have hplain : PlainTerm t := (TS.loc.rayRef_siteRay hray).1
    have hray' : T.rayRef kT pT = some (siteRay true (.address (child b .right)) t) := by
      simpa [tensorSign_y h] using hray
    exact (RawConstellation.LinkReach.single
      (linked_of_linkedRefs (twoVarStar_linked_y hray' hplain))).symm
  by_cases hev : n % 2 = 0
  · -- `f`'s star
    rw [isSome_union_of_even hev] at hn
    have := twoVarStar_supportBelow a (child b .right) (n / 2) hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact RawConstellation.LinkReach.refl
  · -- a star of `T`
    have hodd : n % 2 = 1 := by omega
    rw [isSome_union_of_odd hodd] at hn
    obtain ⟨ℓ, hℓ⟩ := hold (n / 2) hn
    have hnk : n = 2 * (n / 2) + 1 := by omega
    have hsite : placedSites Θ₀ ℓ := by
      obtain ⟨p, t, hray⟩ := hℓ
      exact (TS.loc.rayRef_siteRay hray).2
    rcases tensorPlacement_sites_iff.mp hsite with rfl | rfl | rfl
    · obtain ⟨p, t, hray⟩ := hℓ
      have hplain : PlainTerm t := (TS.loc.rayRef_siteRay hray).1
      have hray' : T.rayRef (n / 2) p = some (siteRay false (.address a) t) := by
        simpa [tensorSign_a h] using hray
      rw [hnk]
      exact (RawConstellation.LinkReach.single
        (linked_of_linkedRefs (twoVarStar_linked_a hray' hplain))).symm
    · have hk : n / 2 = m := huniq.star_eq hℓ hmx
      rw [hnk, hk]
      exact reach_y hmy
    · rw [hnk]
      exact reach_y hℓ



/-- **The links of `f ⊎ T` are solved**: `f`'s variables `X` and `Y` take the payloads of `T`'s rays
at `a` and at `y`, and the other stars keep theirs. -/
theorem twoVarStar_union_solved (h : PlacedApart Θ₀) {T : RawConstellation signature}
    {N : Nat} (hN : ∀ ℓ, placedSites Θ₀ ℓ → ℓ.key < N)
    (hT : placedTests Θ₀ T) :
    ∃ κ : Nat → Nat → Term signature,
      ((twoVarStar a (child b .right)).disjointUnion T).LinksSolvedBySubstitutions
        selectStable κ := by
  classical
  obtain ⟨TS, -, -, -⟩ := placedTests_facts _ h hN hT
  obtain ⟨m, -, pY, tY, hrayY⟩ := tensorTest_holds_both h hN hT
  -- the payload of the test's ray at `a`, if there is one
  have exA : ∃ tA : Term signature, ∀ (kT pT : Nat) (t' : Term signature),
      T.rayRef kT pT = some (siteRay false (.address a) t') → tA = t' := by
    by_cases hA : ∃ kT pT t, T.rayRef kT pT = some (siteRay false (.address a) t)
    · obtain ⟨kA, pA, tA, hA⟩ := hA
      refine ⟨tA, fun kT pT t' hT' => ?_⟩
      have h₁ : T.rayRef kA pA = some (siteRay (!placedSign Θ₀ (.address a))
          (.address a) tA) := by rw [tensorSign_a h]; exact hA
      have h₂ : T.rayRef kT pT = some (siteRay (!placedSign Θ₀ (.address a))
          (.address a) t') := by rw [tensorSign_a h]; exact hT'
      have he := TS.uniq h₁ h₂
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2] at hA
      exact (siteRay_inj (Option.some.inj (hA.symm.trans hT'))).2.2
    · exact ⟨X, fun kT pT t' hT' => absurd ⟨kT, pT, t', hT'⟩ hA⟩
  obtain ⟨tA, hA⟩ := exA
  have hY : ∀ (kT pT : Nat) (t' : Term signature),
      T.rayRef kT pT = some (siteRay true (.address (child b .right)) t') → tY = t' := by
    intro kT pT t' hT'
    have h₂ : T.rayRef kT pT = some (siteRay (!placedSign Θ₀ (.address (child b .right)))
        (.address (child b .right)) t') := by rw [tensorSign_y h]; exact hT'
    have h₁ : T.rayRef m pY = some (siteRay (!placedSign Θ₀ (.address (child b .right)))
        (.address (child b .right)) tY) := hrayY
    have he := TS.uniq h₁ h₂
    simp only [Prod.mk.injEq] at he
    have hr : T.rayRef kT pT = some (siteRay true (.address (child b .right)) tY) := by
      have := h₁
      rw [he.1, he.2] at this
      rwa [tensorSign_y h] at this
    exact (siteRay_inj (Option.some.inj (hr.symm.trans hT'))).2.2
  let κ : Nat → Nat → Term signature := fun i v =>
    if i = 0 then (if v = 0 then tA else if v = 1 then tY else .var v) else .var v
  refine ⟨κ, ?_⟩
  intro i' j' s s' hd
  have hl : ((twoVarStar a (child b .right)).disjointUnion T).LinkedRefs selectStable
      (i', s.index.val) (j', s'.index.val) := ⟨s.value, s'.value, s.rayRef_eq, s'.rayRef_eq, hd⟩
  obtain ⟨pf, kT, pT, t, t', hpf, hTr, hf, hpos⟩ := twoVarStar_links h hN hT hl
  have hplain : PlainTerm t' := (TS.loc.rayRef_siteRay hTr).1
  -- the payload of `f`'s ray is the variable `pf`
  have ht : t = .var pf := by
    rcases twoVarStar_rayRef.mp hf with ⟨-, ⟨hp, e⟩ | ⟨hp, e⟩⟩
    · subst hp
      exact (siteRay_inj e).2.2
    · subst hp
      exact (siteRay_inj e).2.2
  -- the substitution of `f`'s variable `pf` is the payload `t'`
  have hσ : (if pf = 0 then tA else if pf = 1 then tY else .var pf) = t' := by
    rcases (by omega : pf = 0 ∨ pf = 1) with rfl | rfl
    · rw [ite_eq_left rfl]
      refine hA kT pT t' ?_
      rw [twoVarSite_zero, tensorSign_a h] at hTr
      exact hTr
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      refine hY kT pT t' ?_
      rw [twoVarSite_one, tensorSign_y h] at hTr
      exact hTr
  have key : Term.subst (κ 0) (Term.underlying (siteRay (placedSign Θ₀ (twoVarSite a b pf))
      (twoVarSite a b pf) t)) = Term.subst (κ (2 * kT + 1)) (Term.underlying (siteRay
        (!placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t')) := by
    rw [ht, underlying_siteRay (PlainTerm.var pf), underlying_siteRay hplain]
    have hκ0 : κ 0 pf = t' := by
      show (if (0 : Nat) = 0 then _ else _) = t'
      rw [ite_eq_left rfl]
      exact hσ
    have hκj : Term.subst (κ (2 * kT + 1)) t' = t' := by
      have e : κ (2 * kT + 1) = fun v => .var v := funext fun v => by
        show (if 2 * kT + 1 = 0 then _ else Term.var v) = .var v
        rw [ite_eq_right (by omega)]
      rw [e]
      exact Term.subst_var t'
    show unaryApp _ (Term.subst (κ 0) (Term.var pf)) = unaryApp _ (Term.subst (κ (2 * kT + 1)) t')
    rw [hκj, show Term.subst (κ 0) (Term.var pf) = κ 0 pf from rfl, hκ0]
  rcases hpos with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hi : i' = 0 := congrArg Prod.fst hu
    have hj : j' = 2 * kT + 1 := congrArg Prod.fst hv
    have hip : s.index.val = pf := congrArg Prod.snd hu
    have hjp : s'.index.val = pT := congrArg Prod.snd hv
    subst hi hj
    have hs : s.value = siteRay (placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t := by
      have h₁ := s.rayRef_eq
      rw [hip] at h₁
      have h₂ : ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * 0) pf =
          (twoVarStar a (child b .right)).rayRef 0 pf := rayRef_union_even 0 pf
      rw [Nat.mul_zero] at h₂
      rw [h₂, hf] at h₁
      exact (Option.some.inj h₁).symm
    have hs' : s'.value = siteRay (!placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t' := by
      have h₁ := s'.rayRef_eq
      rw [hjp, rayRef_union_odd, hTr] at h₁
      exact (Option.some.inj h₁).symm
    rw [hs, hs']
    exact key
  · have hi : i' = 2 * kT + 1 := congrArg Prod.fst hu
    have hj : j' = 0 := congrArg Prod.fst hv
    have hip : s.index.val = pT := congrArg Prod.snd hu
    have hjp : s'.index.val = pf := congrArg Prod.snd hv
    subst hi hj
    have hs' : s'.value = siteRay (placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t := by
      have h₁ := s'.rayRef_eq
      rw [hjp] at h₁
      have h₂ : ((twoVarStar a (child b .right)).disjointUnion T).rayRef (2 * 0) pf =
          (twoVarStar a (child b .right)).rayRef 0 pf := rayRef_union_even 0 pf
      rw [Nat.mul_zero] at h₂
      rw [h₂, hf] at h₁
      exact (Option.some.inj h₁).symm
    have hs : s.value = siteRay (!placedSign Θ₀ (twoVarSite a b pf)) (twoVarSite a b pf) t' := by
      have h₁ := s.rayRef_eq
      rw [hip, rayRef_union_odd, hTr] at h₁
      exact (Option.some.inj h₁).symm
    rw [hs, hs']
    exact key.symm



/-- **The pair star is orthogonal to every test of `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`.** -/
theorem twoVarStar_orthogonal (h : PlacedApart Θ₀) {T : RawConstellation signature}
    (hT : placedTests Θ₀ T) :
    Orthogonal (placedSites Θ₀) (twoVarStar a (child b .right)) T := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ₀
  obtain ⟨TS, hUT, -, -⟩ := placedTests_facts _ h hN hT
  obtain ⟨κ, hκ⟩ := twoVarStar_union_solved h hN hT
  obtain ⟨⟨M, hM⟩, -, -⟩ := hUT.1
  have hsup : ((twoVarStar a (child b .right)).disjointUnion T).SupportBelow (2 * (1 + M)) :=
    supportBelow_union (twoVarStar_supportBelow a (child b .right)) hM
  have hone : ((twoVarStar a (child b .right)).disjointUnion T).AtMostOnePartner selectStable :=
    twoVarStar_union_atMostOnePartner h hN hT
  have hac := twoVarStar_union_acyclic h hN hT
  have hne : Nonempty ((twoVarStar a (child b .right)).disjointUnion T).Occurrence := ⟨⟨0, by
    rw [isSome_union_of_even (by rfl)]
    exact RawConstellation.ofList_isSome_iff.mpr (by simp)⟩⟩
  have hconn : ∀ o o' : ((twoVarStar a (child b .right)).disjointUnion T).Occurrence,
      ((twoVarStar a (child b .right)).disjointUnion T).LinkReach selectStable o.val o'.val :=
    fun o o' => (twoVarStar_union_reach h hN hT o.property).trans
      (twoVarStar_union_reach h hN hT o'.property).symm
  have hsc : ((twoVarStar a (child b .right)).disjointUnion T).SingleClass selectStable :=
    singleClass_of_solvedTreeBySubstitutions hsup hone hac hne hconn hκ
  exact ⟨⟨⟨⟨_, hsup⟩, hone, hsc.finiteClasses⟩,
    located_disjointUnion (twoVarStar_testSide h).loc TS.loc⟩, hsc⟩

theorem twoVarStar_universe (h : PlacedApart Θ₀) :
    Universe (placedSites Θ₀) (twoVarStar a (child b .right)) := by
  refine ⟨?_, (twoVarStar_testSide h).loc⟩
  refine RawConstellation.linearConstellations_of_noLink ?_
    (twoVarStar_supportBelow a (child b .right))
  intro u v x z hx hz hd
  have hne : (.address (child b .right) : StableSite) ≠ .address a := fun e =>
    tensor_ne_child h .right (StableSite.address.inj e).symm
  rcases twoVarStar_rayRef.mp hx with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    rcases twoVarStar_rayRef.mp hz with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  · exact absurd ((dual_siteRay_iff plainTerm_X (PlainTerm.var 1)).mp hd).2.1 hne.symm
  · exact absurd ((dual_siteRay_iff (PlainTerm.var 1) plainTerm_X).mp hd).2.1 hne
  · exact absurd ((dual_siteRay_iff (PlainTerm.var 1) (PlainTerm.var 1)).mp hd).1 (by decide)

/-- **The pair star is a member of `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`** at `a` and `b`. -/
theorem twoVarStar_mem (h : PlacedApart Θ₀) :
    placed Θ₀ (twoVarStar a (child b .right)) :=
  ⟨twoVarStar_universe h, fun _ hT => (twoVarStar_orthogonal h hT).symm⟩

end Tests

/-! ## Two stars -/

/-- **A constellation with two different stars.** -/
def TwoStars (Φ : RawConstellation signature) : Prop :=
  ∃ m n : Nat, m ≠ n ∧ (Φ m).isSome ∧ (Φ n).isSome

theorem TwoStars.of_presentationEquiv {Φ Φ' : RawConstellation signature}
    (e : Φ.PresentationEquiv Φ') (h : TwoStars Φ) : TwoStars Φ' := by
  obtain ⟨m, n, hne, hm, hn⟩ := h
  let o : Φ.Occurrence := ⟨m, hm⟩
  let o' : Φ.Occurrence := ⟨n, hn⟩
  refine ⟨(e.occurrence.forward o).val, (e.occurrence.forward o').val, fun he => hne ?_,
    (e.occurrence.forward o).property, (e.occurrence.forward o').property⟩
  have heq : e.occurrence.forward o = e.occurrence.forward o' := Subtype.ext he
  have hb := congrArg e.occurrence.backward heq
  rw [e.occurrence.leftInv, e.occurrence.leftInv] at hb
  exact congrArg Subtype.val hb

theorem twoStars_mapRays_iff (g : Term signature → Term signature)
    {Φ : RawConstellation signature} :
    TwoStars (Φ.mapRays g) ↔ TwoStars Φ := by
  unfold TwoStars
  simp only [isSome_mapRays]

theorem TwoStars.of_plainSite {Φ Φ' : RawConstellation signature} (h : PlainSiteEquivalent Φ Φ')
    (hΦ : TwoStars Φ) : TwoStars Φ' := by
  obtain ⟨e⟩ := h
  exact (twoStars_mapRays_iff _).mp
    (TwoStars.of_presentationEquiv e ((twoStars_mapRays_iff _).mpr hΦ))

theorem TwoStars.freeze_iff (L : StableSite → Prop) {Φ : RawConstellation signature} :
    TwoStars (freeze L Φ) ↔ TwoStars Φ := twoStars_mapRays_iff _

/-- **An execution has two stars when the constellation has two classes.** -/
theorem twoStars_of_classes
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {R : RawConstellation signature} {N : Nat} (H : SolvableForest R selectStable N)
    (o o' : R.Occurrence) (hne : ¬ R.LinkReach selectStable o.val o'.val) :
    TwoStars (rayInjectiveExecutionRaw hMGU R selectStable) := by
  let b := rayInjectiveExecutionRaw_occurrences hMGU (Φ := R) (A := selectStable)
  let d := classOf H o
  let d' := classOf H o'
  have hd : d ≠ d' := fun he => hne ((classOf_eq_iff H o o').mp he)
  let u := b.backward d
  let u' := b.backward d'
  refine ⟨u.val, u'.val, fun he => hd ?_, u.property, u'.property⟩
  have hu : u = u' := Subtype.ext he
  have := congrArg b.forward hu
  rwa [b.rightInv, b.rightInv] at this



section Identity

variable {j k : Nat}

/-- The formula `Xⱼ ⊗ X_k^⊥`. -/
abbrev tensorB (j k : Nat) : Formula := .tensor (.atom j) (.negAtom k)

abbrev icA : SequentVertex := (0, [])
abbrev icB : SequentVertex := (1, [])
abbrev icB' : SequentVertex := (2, [])
abbrev icC : SequentVertex := (3, [])

theorem tensorWiring_eq : wiring (tensorB j k) icB icB' =
    ofPairs [((false, .address (child icB .left)), (true, .address (child icB' .left))),
      ((true, .address (child icB .right)), (false, .address (child icB' .right)))] := rfl

theorem tensorIdentity_eq : etaWires (Formula.dual (tensorB j k)) icB' icC =
    ofPairs [((true, .address (child icC .left)), (false, .address (child icB' .left))),
      ((true, .address (child icB' .right)), (false, .address (child icC .right)))] := by
  rw [etaWires_eq_ofPairs]
  rfl

/-- The sites of the component of `f`. -/
def compFirstSite (ℓ : StableSite) : Prop :=
  ℓ = .address icA ∨ ℓ = .address (child icB .right) ∨ ℓ = .address (child icB' .right) ∨
    ℓ = .address (child icC .right)

/-- The sites of the other component. -/
def compSecondSite (ℓ : StableSite) : Prop :=
  ℓ = .address (child icB .left) ∨ ℓ = .address (child icB' .left) ∨ ℓ = .address (child icC .left)

theorem firstSite_secondSite {ℓ : StableSite} (h : compFirstSite ℓ)
    (h' : compSecondSite ℓ) : False := by
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;>
    exact absurd (StableSite.address.inj h') (by decide)

theorem pairEnds_two {e₁ e₂ : SignedSite × SignedSite} {q p : Nat} {y : SignedSite} (hp : p < 2)
    (h : (pairEnds [e₁, e₂])[2 * q + p]? = some y) :
    (q = 0 ∧ p = 0 ∧ y = e₁.1) ∨ (q = 0 ∧ p = 1 ∧ y = e₁.2) ∨ (q = 1 ∧ p = 0 ∧ y = e₂.1) ∨
      (q = 1 ∧ p = 1 ∧ y = e₂.2) := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have hq' : q = 0 ∨ q = 1 := by omega
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hq' with rfl | rfl <;> rcases hp' with rfl | rfl <;> simp [pairEnds] at h <;> simp [h]
  · exfalso
    have hlen : (pairEnds [e₁, e₂]).length = 4 := by simp [length_pairEnds]
    have : 2 * q + p < (pairEnds [e₁, e₂]).length := by
      rcases List.getElem?_eq_some_iff.mp h with ⟨hlt, -⟩
      exact hlt
    omega

/-- The model's configuration for the composition of the two-variable star with the identity of
`Xⱼ ⊗ X_k^⊥`. -/
noncomputable abbrev identityComposite (j k : Nat) : RawConstellation signature :=
  compose (twoVarStar icA (child icB .right)) (wiring (tensorB j k) icB icB')
    (etaWires (Formula.dual (tensorB j k)) icB' icC)

theorem identityComposite_rays {n p : Nat} {z : Term signature}
    (h : (identityComposite j k).rayRef n p = some z) :
    ∃ b ℓ t, z = siteRay b ℓ t ∧ PlainTerm t ∧
      (((n = 0 ∨ n = 6 ∨ n = 3) ∧ compFirstSite ℓ) ∨ ((n = 2 ∨ n = 1) ∧ compSecondSite ℓ)) := by
  have h : ((((twoVarStar icA (child icB .right)).disjointUnion
      (wiring (tensorB j k) icB icB')).disjointUnion
        (etaWires (Formula.dual (tensorB j k)) icB' icC))).rayRef n p = some z := h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hm : (n / 2) % 2 = 0
    · rw [ite_eq_left hm] at h
      obtain ⟨hk0, hcase⟩ := twoVarStar_rayRef.mp h
      have hn0 : n = 0 := by omega
      rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨.inl hn0, .inl rfl⟩⟩
      · exact ⟨_, _, _, rfl, .var 1, .inl ⟨.inl hn0, .inr (.inl rfl)⟩⟩
    · rw [ite_eq_right hm] at h
      rw [tensorWiring_eq] at h
      obtain ⟨hp, y, hy, rfl⟩ := rayRef_ofPairs_lt h
      rcases pairEnds_two hp hy with ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩
      · have hn2 : n = 2 := by omega
        exact ⟨_, _, _, rfl, plainTerm_X, .inr ⟨.inl hn2, .inl rfl⟩⟩
      · have hn2 : n = 2 := by omega
        exact ⟨_, _, _, rfl, plainTerm_X, .inr ⟨.inl hn2, .inr (.inl rfl)⟩⟩
      · have hn6 : n = 6 := by omega
        exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨.inr (.inl hn6), .inr (.inl rfl)⟩⟩
      · have hn6 : n = 6 := by omega
        exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨.inr (.inl hn6), .inr (.inr (.inl rfl))⟩⟩
  · rw [ite_eq_right hn] at h
    rw [tensorIdentity_eq] at h
    obtain ⟨hp, y, hy, rfl⟩ := rayRef_ofPairs_lt h
    rcases pairEnds_two hp hy with ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩ | ⟨hq, -, rfl⟩
    · have hn1 : n = 1 := by omega
      exact ⟨_, _, _, rfl, plainTerm_X, .inr ⟨.inr hn1, .inr (.inr rfl)⟩⟩
    · have hn1 : n = 1 := by omega
      exact ⟨_, _, _, rfl, plainTerm_X, .inr ⟨.inr hn1, .inr (.inl rfl)⟩⟩
    · have hn3 : n = 3 := by omega
      exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨.inr (.inr hn3), .inr (.inr (.inl rfl))⟩⟩
    · have hn3 : n = 3 := by omega
      exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨.inr (.inr hn3), .inr (.inr (.inr rfl))⟩⟩

/-- The stars of the component of `f`'s star. -/
def firstComponent (n : Nat) : Prop := n = 0 ∨ n = 6 ∨ n = 3

/-- **A star of the first component is linked only to stars of the first component.** -/
theorem identityComposite_linked_Y {i j' : Nat} (hi : firstComponent i)
    (hl : (identityComposite j k).Linked selectStable i j') : firstComponent j' := by
  obtain ⟨r, s, hd⟩ := hl
  obtain ⟨b, ℓ, t, hr, ht, hcase⟩ := identityComposite_rays r.rayRef_eq
  obtain ⟨b', ℓ', t', hs, ht', hcase'⟩ := identityComposite_rays s.rayRef_eq
  rw [hr, hs] at hd
  have hℓ : ℓ = ℓ' := ((dual_siteRay_iff ht ht').mp hd).2.1
  have hY : compFirstSite ℓ := by
    rcases hcase with ⟨-, h⟩ | ⟨h, h'⟩
    · exact h
    · exfalso
      rcases hi with rfl | rfl | rfl <;> rcases h with h | h <;> omega
  rcases hcase' with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · exact absurd (hℓ ▸ hY) (fun hy => firstSite_secondSite hy h)

theorem identityComposite_reach_Y {n : Nat}
    (h : (identityComposite j k).LinkReach selectStable 0 n) : firstComponent n := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hl ih => exact identityComposite_linked_Y ih hl

/-- **The star of `f` and the other component's star are not joined by links.** -/
theorem identityComposite_not_reach :
    ¬ (identityComposite j k).LinkReach selectStable 0 1 := fun h => by
  rcases identityComposite_reach_Y h with h | h | h <;> omega


/-! ## The composite has two stars, and the identity law fails -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {i j k : Nat}

/-- **The addresses are apart**: the root placement of `Xᵢ`, `B`, `B^⊥`, `B`. -/
theorem identity_apart (i j k : Nat) :
    PlacedApart [(Formula.atom i, icA), (tensorB j k, icB),
      (Formula.dual (tensorB j k), icB'),
      (tensorB j k, icC)] :=
  rootPlacement_apart [Formula.atom i, tensorB j k,
    Formula.dual (tensorB j k), tensorB j k] 0

/-- **The star is a member**: `f ∈ ⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`, with `Xᵢ` at `icA`. -/
theorem twoVarStar_isMorphism (i j k : Nat) :
    IsMorphism (.negAtom i) (tensorB j k) icA icB
      (twoVarStar icA (child icB .right)) where
  apart := (identity_apart i j k).sublist (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  mem := twoVarStar_mem ((identity_apart i j k).sublist
    (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))

/-- **The identity of `B`** at `icB'` and `icC`: the η-expansion's wires, a member of
`⊢ B^⊥, B` (`placed_etaWires`). -/
theorem identityMorphism_isMorphism (j k : Nat) :
    IsMorphism (tensorB j k) (tensorB j k) icB' icC
      (etaWires (Formula.dual (tensorB j k)) icB' icC) where
  apart := by
    have h := (identity_apart 0 j k).sublist (List.Sublist.refl _) |>.tail.tail
    exact h
  mem := by
    have hap : MLL.Apart (Below icB') (Below icC) :=
      (identity_apart 0 j k).tail.tail.head (tensorB j k, icC)
        List.mem_cons_self
    have h := placed_etaWires (Formula.dual (tensorB j k)) hap
    rw [Formula.dual_dual] at h
    exact h

include hMGU in
/-- **The composite's configuration is a solvable forest for the site colours**: from T3's one-class
tree with any test of the conclusion. -/
theorem identityComposite_forest (i j k : Nat) :
    ∃ N, SolvableForest (identityComposite j k) selectStable N := by
  obtain ⟨T, hT⟩ := ProbeBlockDecomposition.placedTests_inhabited
    ([(Formula.atom i, icA)] ++ ([] ++ [(tensorB j k, icC)]))
  have hap : PlacedApart ((tensorB j k, icB) ::
      (tensorB j k, icB') ::
      ([(Formula.atom i, icA)] ++ ([] ++ [(tensorB j k, icC)]))) :=
    placedApart_of_snd_perm (identity_apart i j k)
      ((List.Perm.swap icB icA [icB', icC]).trans ((List.Perm.swap icB' icA [icC]).cons icB))
  have hf : placed ((tensorB j k, icB) :: [(Formula.atom i, icA)])
      (twoVarStar icA (child icB .right)) :=
    placed_perm (List.Perm.swap _ _ _) (twoVarStar_isMorphism i j k).mem
  have hK : placed ((Formula.dual (tensorB j k), icB) ::
      (tensorB j k, icB') :: [])
      (wiring (tensorB j k) icB icB') :=
    placed_wiring hap
  have hT3 := three_members_oneClassTree hMGU hap hf hK (identityMorphism_isMorphism j k).mem hT
  obtain ⟨N, hN⟩ := hT3.supportBelow
  obtain ⟨κ, hκ⟩ := hT3.solvable
  have H : SolvableForest (((twoVarStar icA (child icB .right)).disjointUnion
      (wiring (tensorB j k) icB icB')).disjointUnion
        (etaWires (Formula.dual (tensorB j k)) icB' icC) |>.disjointUnion T)
      selectStable N := ⟨hN, hT3.partner, hT3.acyclic, κ, hκ⟩
  exact ⟨N, LocalisedStellar.FrozenCutCoherence.SolvableForest.left H⟩

/-- **`f` has at most one star.** -/
theorem not_twoStars_twoVarStar (a y : SequentVertex) : ¬ TwoStars (twoVarStar a y) := by
  rintro ⟨m, n, hne, hm, hn⟩
  have h₁ := twoVarStar_supportBelow a y m hm
  have h₂ := twoVarStar_supportBelow a y n hn
  omega

/-- **The configuration has the two stars**: `f`'s, with the ray `+a(X)`, and the identity's wire of
`x`, with the ray `+x_c(X)`. They are in different components (`identityComposite_not_reach`). -/
theorem identityComposite_stars_isSome (j k : Nat) :
    ((identityComposite j k) 0).isSome ∧ ((identityComposite j k) 1).isSome := by
  have h0 : (identityComposite j k).rayRef 0 0 = some (siteRay true (.address icA) X) := by
    show (((twoVarStar icA (child icB .right)).disjointUnion
        (wiring (tensorB j k) icB icB')).disjointUnion
          (etaWires (Formula.dual (tensorB j k)) icB' icC)).rayRef 0 0 = _
    rw [show (0 : Nat) = 2 * 0 from rfl, rayRef_union_even, show (0 : Nat) = 2 * 0 from rfl,
      rayRef_union_even]
    exact twoVarStar_rayRef.mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have h1 : (identityComposite j k).rayRef 1 0 =
      some (siteRay true (.address (child icC .left)) X) := by
    show (((twoVarStar icA (child icB .right)).disjointUnion
        (wiring (tensorB j k) icB icB')).disjointUnion
          (etaWires (Formula.dual (tensorB j k)) icB' icC)).rayRef (2 * 0 + 1) 0 = _
    rw [rayRef_union_odd, tensorIdentity_eq]
    rfl
  exact ⟨RawConstellation.isSome_of_rayRef h0, RawConstellation.isSome_of_rayRef h1⟩

include hMGU in
/-- **The execution of the composite has at least two stars.** -/
theorem twoStars_execution (i j k : Nat) : TwoStars (rayInjectiveExecutionRaw hMGU
    (identityComposite j k) selectStable) := by
  obtain ⟨N, H⟩ := identityComposite_forest hMGU i j k
  obtain ⟨h0, h1⟩ := identityComposite_stars_isSome j k
  exact twoStars_of_classes hMGU H ⟨0, h0⟩ ⟨1, h1⟩ identityComposite_not_reach

include hMGU in
/-- **The composite of `f` with the identity of `Xⱼ ⊗ X_k^⊥` has at least two stars**, at the
addresses `icA`, `icC`. -/
theorem twoStars_composite (i j k : Nat) :
    TwoStars (wiredCut hMGU (tensorB j k) icB icB' (twoVarStar icA (child icB .right))
      (etaWires (Formula.dual (tensorB j k)) icB' icC)) := by
  have hf : placed ((tensorB j k, icB) :: [(Formula.atom i, icA)])
      (twoVarStar icA (child icB .right)) :=
    placed_perm (List.Perm.swap _ _ _) (twoVarStar_isMorphism i j k).mem
  have hap : PlacedApart ((tensorB j k, icB) ::
      (tensorB j k, icB') ::
      ([(Formula.atom i, icA)] ++ [(tensorB j k, icC)])) :=
    placedApart_of_snd_perm (identity_apart i j k)
      ((List.Perm.swap icB icA [icB', icC]).trans ((List.Perm.swap icB' icA [icC]).cons icB))
  obtain ⟨e⟩ := exWiredCut_equivalent hMGU hap hf (identityMorphism_isMorphism j k).mem
  exact TwoStars.of_presentationEquiv e
    ((TwoStars.freeze_iff _).mpr (twoStars_execution hMGU i j k))

/-- **Relocating a constellation keeps its stars.** -/
theorem twoStars_relocate_iff (ρ : SiteRelocation) {Φ : RawConstellation signature} :
    TwoStars (ρ.relocate Φ) ↔ TwoStars Φ := twoStars_mapRays_iff _

/-- **The identity law fails for morphisms** (with the η-expanded axiom as the identity). For all
atoms `i`, `j`, `k`, with `A = Xᵢ^⊥` and `B = Xⱼ ⊗ X_k^⊥`, there are apart addresses, a morphism
`f : A → B` and the identity `id` of `B`, the η-expansion's wires of `⊢ B^⊥, B`, such that the
composite of `f` with it has at least two stars, and so is not `PlainSiteEquivalent` to any
constellation with at most one star: not to `f`, nor to any relocation of `f`. -/
theorem identity_law_fails_morphism (i j k : Nat) :
    ∃ (A B : Formula) (a b b' c : SequentVertex) (f idB : RawConstellation signature),
      PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] ∧
        IsMorphism A B a b f ∧ IsMorphism B B b' c idB ∧ idB = etaWires B.dual b' c ∧
        ¬ TwoStars f ∧ TwoStars (wiredCut hMGU B b b' f idB) ∧
        (∀ f' : RawConstellation signature, ¬ TwoStars f' →
          ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) f') ∧
        ∀ ρ : SiteRelocation,
          ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) (ρ.relocate f) := by
  have hTS := twoStars_composite hMGU i j k
  refine ⟨.negAtom i, .tensor (.atom j) (.negAtom k), icA, icB, icB', icC,
    twoVarStar icA (child icB .right), etaWires (Formula.dual (tensorB j k)) icB' icC,
    identity_apart i j k, twoVarStar_isMorphism i j k, identityMorphism_isMorphism j k, rfl,
    not_twoStars_twoVarStar _ _, hTS,
    fun f' hf' h => hf' (TwoStars.of_plainSite h hTS), fun ρ h => ?_⟩
  have hρ : TwoStars (ρ.relocate (twoVarStar icA (child icB .right))) := TwoStars.of_plainSite h hTS
  exact not_twoStars_twoVarStar _ _ ((twoStars_relocate_iff ρ).mp hρ)

/-- **The identity law fails at the morphism `f` itself**: `¬ PlainSiteEquivalent (f ∘ id) f`, with
`f` and the composite in their own addresses. -/
theorem identity_law_fails_morphism_self (i j k : Nat) :
    ∃ (A B : Formula) (a b b' c : SequentVertex) (f idB : RawConstellation signature),
      PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] ∧ IsMorphism A B a b f ∧
        IsMorphism B B b' c idB ∧ idB = etaWires B.dual b' c ∧
        ¬ PlainSiteEquivalent (wiredCut hMGU B b b' f idB) f := by
  obtain ⟨A, B, a, b, b', c, f, idB, hap, hf, hid, he, hone, -, hall, -⟩ :=
    identity_law_fails_morphism hMGU i j k
  exact ⟨A, B, a, b, b', c, f, idB, hap, hf, hid, he, hall f hone⟩

/-- **Whatever sites are frozen**, the executed composite of `f` with the identity is not
`PlainSiteEquivalent` to a constellation with at most one star. -/
theorem identity_law_fails_any_freezing (i j k : Nat) (L₁ : StableSite → Prop)
    {f' : RawConstellation signature} (hf' : ¬ TwoStars f') :
    ¬ PlainSiteEquivalent
      (freeze L₁ (rayInjectiveExecutionRaw hMGU (identityComposite j k) selectStable)) f' :=
  fun h => hf' (TwoStars.of_plainSite h
    ((TwoStars.freeze_iff L₁).mpr (twoStars_execution hMGU i j k)))

end Composite

end Identity

end TranscendentalSyntax.MLL.ProbeFrozenCut
