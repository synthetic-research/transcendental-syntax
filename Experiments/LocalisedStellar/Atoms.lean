import Experiments.LocalisedStellar.Representation

/-!
# The localised stellar model: atomic typing at the axiom

Atomic typing over the basis of the localised stellar model ((V0) in #58, C3). For distinct
addresses `u` and `v`, the axiom's vehicle `W_{u,v} = [+s_u(X), −s_v(X)]` (`wire u v`) is a member
of `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v`, the interpretation of the placement `[(Xᵢ, u), (Xᵢ^⊥, v)]`
(`typed_realised`), and for `i ≠ j` it is not a member of `⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v`
(`mistyped_rejected`). So one-class interaction recovers atomic typing from the indexed basis.
Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What this shows, and what it does not.** The basis `Ωᵒ_i(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}` already
encodes the identity of the atom in a payload, `i·Y`. What is proved is that unification and the
observation by one class recover typing from that encoding: the test `[−s_u(i·U)]` of `Xᵢ` and
the test `[+s_v(j·V)]` of `Xⱼ^⊥` (a generator of `Ωᵒ_j(v)`) both constrain the one variable of
the wire, which cannot be an instance of `i·U` and of `j·V` unless `i = j`. It is not shown that
typing emerges from untyped interaction.

**Its contract here** (the items and hypotheses of `LocalisedStellar.Core`'s header).
- Items 1, 4 and 5 [H3]: one-class counting on the library's ray-injective execution, in `𝒰ᵒ`.
  The gluing theorem (`gluing_universe_singleClass`): `A ⊎ (M ⊎ B)` (`gluing`), with `M` one star
  with two site rays at two distinct sites (`twoRay`) and `A`, `B` sides (`Side`) whose special
  rays have the signs opposite to `M`'s rays at their sites, lies in `𝒰ᵒ` at the two sites and is
  exactly one class, when `B` has its star and one substitution per star solves the two links.
- Item 2 [H4]: links of site rays, by sign, site and unification of the payloads; the links of a
  gluing are the two through the middle star (`linkedRefs_gluing`).
- Items 6–8 [H1, H2]: the tests of `Xᵢ` at `u` are `¬Ωᵒ_i(u)` and those of `Xⱼ^⊥` at `v` are
  `¬¬Ωᵒ_j(v)`, each negation at its own site (`tests`), with the shapes of the tests and members
  of the basis (`test_side`, `member_side_neg_neg`).
- Item 9: `⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v` is the interpretation `placed [(.atom i, u), (.negAtom j, v)]`, the
  n-ary par of the placement.
- Item 10: the axiom's vehicle `wire u v`, one star with two site rays (`wire_eq_twoRay`).
- Item 3: the same holds for every selection of the site colours, all colours among them
  (`typed_realisedFor`, `mistyped_rejectedFor`).

**The typed axiom** (`typed_realised`). Every test of the placement is `a ⊎ (b ⊎ ∅)`, with `a` a
test of `Xᵢ` at `u`, so no star or one star with one negative ray `−s_u(t)`, `t` unifying with
`i·Y`, and `b` a test of `Xᵢ^⊥` at `v`, one star with one positive ray `+s_v(s)`, `s` unifying with
every plain payload that unifies with `i·Y`. The gluing theorem makes `a ⊎ (W_{u,v} ⊎ b)` one
class (`orthogonal_wire`).

**The mistyped axiom** (`mistyped_rejected`). For `i ≠ j`, the union
`[−s_u(i·U)] ⊎ (W_{u,v} ⊎ [+s_v(j·V)])` (`wireUnion`) has both links, each pairwise unifiable, and
no correct saturated class at all (`mistyped_no_class`): the path of its two links is jointly
inconsistent, and #359's negative lemma `LinkPath.no_class` turns that into the absence of any
class. So the wire fails the test `[−s_u(i·U)] ⊎ ([+s_v(j·V)] ⊎ ∅)` of the placement.

**Changes from the research proofs.** The statements are those of the research probes, under the
names here, with these changes:
- *Of form, not of content.* `typed_realised` and `mistyped_rejected` are stated with `placed`,
  and `orthogonal_wire` with `tests`, where the probes use their own `oaxiomPar i j u v`,
  `otests i u` and `otestsNeg j v`. These are `placed [(.atom i, u), (.negAtom j, v)]`,
  `tests (.atom i) u` and `tests (.negAtom j) v` by definition (`rfl`), so they are not promoted.
- *Of proof.* `mistyped_no_class` is proved from `LinkPath.no_class`, as
  `MatchingExamples.mismatch_no_diagram` is, instead of the probe's walk through a correct saturated
  diagram (`ProbeV0.unif_of_class`); that walk and its helpers are not promoted. The statement is
  unchanged.
- *New.* `typed_realisedFor` and `mistyped_rejectedFor`, through `placedFor_eq`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`, under its
hypotheses H1–H4: counting classes, on the library's ray-injective execution, #292's linear base
and stable sites; the atomic axiom at two distinct addresses, against the tests of its placement.
Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed.

From the research probes `Probe/V0Objective.lean` (the gluing theorem and gate 1),
`Probe/V0Experiment.lean` (the mistyped union) and `Probe/V0ColourSelection.lean` (`side_oneRay`)
of branch `research/c3-v0-completeness`, unchanged, under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The gluing of two sides through a two-ray star

`G = A ⊎ (M ⊎ B)`, where `M = [c₁ℓ₁(w₁), c₂ℓ₂(w₂)]` is one star with two site rays at two
distinct sites, `A` a side at `ℓ₁` whose special ray has the sign opposite to `M`'s first ray, and
`B` a side at `ℓ₂` likewise for `M`'s second ray. Then each end of `M` has at most one partner, no
link joins `A` to `B` or lies inside `A` or `B`, the two link equations have a joint solution by
one substitution per star when one is given, and so `G` is one class. -/

section Gluing

variable {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ ta tb : Term signature}
  {A B : RawConstellation signature} {ra rb : Nat × Nat}

/-- **`[c₁ℓ₁(w₁), c₂ℓ₂(w₂)]`**: one star with two site rays, the middle star of a gluing. -/
abbrev twoRay (c₁ : Bool) (ℓ₁ : StableSite) (w₁ : Term signature) (c₂ : Bool) (ℓ₂ : StableSite)
    (w₂ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (siteRay c₁ ℓ₁ w₁) (siteRay c₂ ℓ₂ w₂)]

/-- **`A ⊎ (M ⊎ B)`**: `A` and `B` glued through `M`. `A`'s stars are at the even indices, `M`'s
at the indices `4k + 1` and `B`'s at the indices `4k + 3`. -/
abbrev gluing (A M B : RawConstellation signature) : RawConstellation signature :=
  A.disjointUnion (M.disjointUnion B)

/-- **The rays of a gluing.** -/
theorem rayRef_gluing {M : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : (gluing A M B).rayRef n p = some x) :
    (n % 2 = 0 ∧ A.rayRef (n / 2) p = some x) ∨ (n % 4 = 1 ∧ M.rayRef (n / 4) p = some x) ∨
      (n % 4 = 3 ∧ B.rayRef (n / 4) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)

theorem rayRef_gluing_left {M : RawConstellation signature} (k p : Nat) :
    (gluing A M B).rayRef (2 * k) p = A.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem rayRef_gluing_right {M : RawConstellation signature} (k p : Nat) :
    (gluing A M B).rayRef (4 * k + 3) p = B.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (4 * k + 3) % 2 = 1 by omega, show (4 * k + 3) / 2 = 2 * k + 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]

/-- **The rays of the two-ray star**: `c₁ℓ₁(w₁)` at `(0, 0)` and `c₂ℓ₂(w₂)` at `(0, 1)`. -/
theorem twoRay_rayRef {n p : Nat} {x : Term signature}
    (h : (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = siteRay c₁ ℓ₁ w₁) ∨ (p = 1 ∧ x = siteRay c₂ ℓ₂ w₂)) := by
  obtain ⟨rfl, hp, rfl⟩ := RawConstellation.rayRef_ofList_singleton h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- **The middle star of a gluing is at the index `1`.** -/
theorem rayRef_gluing_middle (p : Nat) :
    (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).rayRef 1 p = (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef 0 p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (1 : Nat) % 2 = 1 by omega, show (1 : Nat) / 2 = 0 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  rfl

/-- **The stars of a gluing.** -/
theorem isSome_gluing {M : RawConstellation signature} {n : Nat} (h : ((gluing A M B) n).isSome) :
    (n % 2 = 0 ∧ (A (n / 2)).isSome) ∨ (n % 4 = 1 ∧ (M (n / 4)).isSome) ∨
      (n % 4 = 3 ∧ (B (n / 4)).isSome) := by
  change ((A.disjointUnion (M.disjointUnion B)) n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)

/-- **A site ray of a side has a plain payload, at the side's site.** -/
theorem Side.plain_of_rayRef {X : RawConstellation signature} {ℓ : StableSite} {c b : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ c t r) {k p : Nat}
    {ℓ' : StableSite} (h : X.rayRef k p = some (siteRay b ℓ' s)) : PlainTerm s ∧ ℓ' = ℓ := by
  rcases hS.loc _ _ _ h with ⟨b', ℓ'', s', hℓ, hs', he⟩ | hp
  · obtain ⟨-, rfl, rfl⟩ := siteRay_inj he; exact ⟨hs', hℓ⟩
  · exact absurd hp siteRay_not_plain

/-- **No link inside a side.** -/
theorem Side.not_dual {X : RawConstellation signature} {ℓ : StableSite} {b : Bool}
    {t : Term signature} {r : Nat × Nat} (hS : Side X ℓ b t r) {k p k' p' : Nat}
    {x y : Term signature} (hx : X.rayRef k p = some x) (hy : X.rayRef k' p' = some y) :
    ¬ Dual selectStable x y := fun hd => by
  obtain ⟨c', ℓ'', t1, t2, -, -, -, -, rfl, rfl, hu⟩ :=
    dual_located (hS.loc _ _ _ hx) (hS.loc _ _ _ hy) hd
  obtain ⟨-, rfl⟩ := hS.plain_of_rayRef hx
  have spec : ∀ {k p t'}, X.rayRef k p = some (siteRay b ℓ'' t') → t' = t := fun {k p t'} h => by
    have hq := hS.uniq _ _ _ h
    have e := hS.special (by rw [← hq]; exact RawConstellation.isSome_of_rayRef h)
    rw [← hq] at e
    rw [e] at h
    exact (siteRay_inj (Option.some.inj h)).2.2.symm
  by_cases hc : c' = b
  · subst hc
    rw [spec hx] at hu
    exact hS.free _ _ _ hy hu
  · rw [Bool.not_eq.mpr hc] at hy
    rw [spec hy] at hu
    rw [Bool.eq_not_of_ne hc] at hx
    exact hS.free _ _ _ hx hu.symm

/-- **A link between a side's ray and a ray `cℓ'(s)`** of the sign opposite to the special ray:
the side's ray is the special one, and the sites agree. -/
theorem Side.special_of_dual {X : RawConstellation signature} {ℓ ℓ' : StableSite} {c : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ (!c) t r) (hs : PlainTerm s)
    {k p : Nat} {x : Term signature} (hx : X.rayRef k p = some x)
    (hd : Dual selectStable x (siteRay c ℓ' s)) : (k, p) = r ∧ x = siteRay (!c) ℓ t ∧ ℓ' = ℓ := by
  rcases hS.loc _ _ _ hx with ⟨b, ℓ'', t1, rfl, ht1, rfl⟩ | hp
  · obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff ht1 hs).mp hd
    subst hb
    have hq := hS.uniq _ _ _ hx
    have e := hS.special (by rw [← hq]; exact RawConstellation.isSome_of_rayRef hx)
    rw [← hq] at e
    rw [e] at hx
    exact ⟨hq, (Option.some.inj hx).symm, rfl⟩
  · exact absurd hd (not_dual_plain_left hp)

/-- **A side's ray linked to a site ray at `ℓ'`**: `ℓ'` is the side's site. -/
theorem Side.site_eq_of_dual {X : RawConstellation signature} {ℓ ℓ' : StableSite} {b c' : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ b t r) (hs : PlainTerm s)
    {k p : Nat} {x : Term signature} (hx : X.rayRef k p = some x)
    (hd : Dual selectStable x (siteRay c' ℓ' s)) : ℓ' = ℓ := by
  rcases hS.loc _ _ _ hx with ⟨b, ℓ'', t1, rfl, ht1, rfl⟩ | hp
  · exact ((dual_siteRay_iff ht1 hs).mp hd).2.1.symm
  · exact absurd hd (not_dual_plain_left hp)

/-- **A link between two sides joins their sites.** -/
theorem Side.site_eq_of_dual_side {X Y : RawConstellation signature} {ℓ ℓ' : StableSite}
    {b b' : Bool} {t t' : Term signature} {r r' : Nat × Nat} (hX : Side X ℓ b t r)
    (hY : Side Y ℓ' b' t' r') {k p k' p' : Nat} {x y : Term signature}
    (hx : X.rayRef k p = some x) (hy : Y.rayRef k' p' = some y) (hd : Dual selectStable x y) :
    ℓ = ℓ' := by
  obtain ⟨-, ℓ'', -, -, h1, h2, -⟩ := dual_located (hX.loc _ _ _ hx) (hY.loc _ _ _ hy) hd
  exact h1.symm.trans h2

theorem pair_eq_of_div_two {n p a b : Nat} (h : (n / 2, p) = (a, b)) (hn : n % 2 = 0) :
    (n, p) = (2 * a, b) := by
  simp only [Prod.mk.injEq] at h ⊢; omega

theorem pair_eq_of_div_four {n p a b : Nat} (h : (n / 4, p) = (a, b)) (hn : n % 4 = 3) :
    (n, p) = (4 * a + 3, b) := by
  simp only [Prod.mk.injEq] at h ⊢; omega

/-- **The two rays of a two-ray star at distinct sites are not linked**, to each other or to
themselves. -/
theorem twoRay_not_dual {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ : Term signature}
    (hℓ : ℓ₁ ≠ ℓ₂) (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂) {x y : Term signature}
    (hx : x = siteRay c₁ ℓ₁ w₁ ∨ x = siteRay c₂ ℓ₂ w₂)
    (hy : y = siteRay c₁ ℓ₁ w₁ ∨ y = siteRay c₂ ℓ₂ w₂) : ¬ Dual selectStable x y := fun hd => by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd ((dual_siteRay_iff hw₁ hw₁).mp hd).1 (by simp)
  · exact hℓ ((dual_siteRay_iff hw₁ hw₂).mp hd).2.1
  · exact hℓ ((dual_siteRay_iff hw₂ hw₁).mp hd).2.1.symm
  · exact absurd ((dual_siteRay_iff hw₂ hw₂).mp hd).1 (by simp)

/-- **The links of a gluing**: the special ray of `A` with the middle star's first ray, and the
middle star's second ray with the special ray of `B`. -/
theorem linkedRefs_gluing (hA : Side A ℓ₁ (!c₁) ta ra) (hB : Side B ℓ₂ (!c₂) tb rb)
    (hℓ : ℓ₁ ≠ ℓ₂) (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂) (a b : Nat × Nat)
    (h : (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).LinkedRefs selectStable a b) :
    (a = (2 * ra.1, ra.2) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (2 * ra.1, ra.2)) ∨
      (a = (4 * rb.1 + 3, rb.2) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (4 * rb.1 + 3, rb.2)) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have midv : ∀ {n p z}, n % 4 = 1 → (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef (n / 4) p = some z →
      (n = 1 ∧ p = 0 ∧ z = siteRay c₁ ℓ₁ w₁) ∨ (n = 1 ∧ p = 1 ∧ z = siteRay c₂ ℓ₂ w₂) := by
    intro n p z hn hz
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := twoRay_rayRef hz
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr ⟨by omega, rfl, rfl⟩
  rcases rayRef_gluing hx with ⟨ha, hx⟩ | ⟨ha, hx⟩ | ⟨ha, hx⟩ <;>
    rcases rayRef_gluing hy with ⟨hb, hy⟩ | ⟨hb, hy⟩ | ⟨hb, hy⟩
  · exact absurd hd (hA.not_dual hx hy)
  · rcases midv hb hy with ⟨hb1, hb2, rfl⟩ | ⟨hb1, hb2, rfl⟩
    · obtain ⟨hq, -, -⟩ := hA.special_of_dual hw₁ hx hd
      exact .inl ⟨pair_eq_of_div_two hq ha, Prod.ext hb1 hb2⟩
    · exact absurd (hA.site_eq_of_dual hw₂ hx hd) hℓ.symm
  · exact absurd (hA.site_eq_of_dual_side hB hx hy hd) hℓ
  · rcases midv ha hx with ⟨ha1, ha2, rfl⟩ | ⟨ha1, ha2, rfl⟩
    · obtain ⟨hq, -, -⟩ := hA.special_of_dual hw₁ hy hd.symm
      exact .inr (.inl ⟨Prod.ext ha1 ha2, pair_eq_of_div_two hq hb⟩)
    · exact absurd (hA.site_eq_of_dual hw₂ hy hd.symm) hℓ.symm
  · rcases midv ha hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases midv hb hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact absurd hd (twoRay_not_dual (c₁ := c₁) (c₂ := c₂) hℓ hw₁ hw₂
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl))
  · rcases midv ha hx with ⟨ha1, ha2, rfl⟩ | ⟨ha1, ha2, rfl⟩
    · exact absurd (hB.site_eq_of_dual hw₁ hy hd.symm) hℓ
    · obtain ⟨hq, -, -⟩ := hB.special_of_dual hw₂ hy hd.symm
      exact .inr (.inr (.inr ⟨Prod.ext ha1 ha2, pair_eq_of_div_four hq hb⟩))
  · exact absurd (hB.site_eq_of_dual_side hA hx hy hd) hℓ.symm
  · rcases midv hb hy with ⟨hb1, hb2, rfl⟩ | ⟨hb1, hb2, rfl⟩
    · exact absurd (hB.site_eq_of_dual hw₁ hx hd) hℓ
    · obtain ⟨hq, -, -⟩ := hB.special_of_dual hw₂ hx hd
      exact .inr (.inr (.inl ⟨pair_eq_of_div_four hq ha, Prod.ext hb1 hb2⟩))
  · exact absurd hd (hB.not_dual hx hy)

/-- **The gluing theorem.** `A ⊎ (M ⊎ B)` is in `𝒰ᵒ` at `{ℓ₁, ℓ₂}` and has exactly one correct
saturated class, when `A` and `B` are sides with special rays of the signs opposite to `M`'s
rays there, `B` has its star, and one substitution per star solves the two link equations
(`α` on `A`'s star, `μ` on `M`, `β` on `B`'s). `A` may have no star. -/
theorem gluing_universe_singleClass (hA : Side A ℓ₁ (!c₁) ta ra) (hB : Side B ℓ₂ (!c₂) tb rb)
    (hBne : (B rb.1).isSome) (hℓ : ℓ₁ ≠ ℓ₂) (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂)
    {NA NB : Nat} (hNA : A.SupportBelow NA) (hNB : B.SupportBelow NB)
    {α μ β : Nat → Term signature}
    (hj : Term.subst α ta = Term.subst μ w₁ ∧ Term.subst μ w₂ = Term.subst β tb) :
    Universe (fun ℓ => ℓ = ℓ₁ ∨ ℓ = ℓ₂) (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B) ∧
      (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).SingleClass selectStable := by
  let M := twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂
  let G := gluing A M B
  have links := linkedRefs_gluing hA hB hℓ hw₁ hw₂
  have hNM : M.SupportBelow 1 := fun i hi => by
    have := RawConstellation.ofList_isSome_iff.mp hi; simp at this; omega
  have hN : G.SupportBelow _ := hNA.disjointUnion (hNM.disjointUnion hNB)
  have hone : G.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
          ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  -- the values at the four linked references
  have v10 : G.rayRef 1 0 = some (siteRay c₁ ℓ₁ w₁) := by rw [rayRef_gluing_middle]; rfl
  have v11 : G.rayRef 1 1 = some (siteRay c₂ ℓ₂ w₂) := by rw [rayRef_gluing_middle]; rfl
  have vA : (A ra.1).isSome → G.rayRef (2 * ra.1) ra.2 = some (siteRay (!c₁) ℓ₁ ta) := fun h => by
    rw [rayRef_gluing_left]; exact hA.special h
  have vB : G.rayRef (4 * rb.1 + 3) rb.2 = some (siteRay (!c₂) ℓ₂ tb) := by
    rw [rayRef_gluing_right]; exact hB.special hBne
  have valA : ∀ {i} (q : IndexedRay G i), (i, q.index.val) = (2 * ra.1, ra.2) →
      q.value = siteRay (!c₁) ℓ₁ ta := fun q h => by
    have hq := q.rayRef_eq
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    rw [hp, rayRef_gluing_left] at hq
    rw [hA.special (RawConstellation.isSome_of_rayRef hq)] at hq
    exact (Option.some.inj hq).symm
  have hκ : G.LinksSolvedBySubstitutions selectStable
      (fun n => if n = 1 then μ else if n % 2 = 0 then α else β) := by
    intro i j s' s'' hd
    have e1 : Term.subst α (Term.underlying (siteRay (!c₁) ℓ₁ ta)) =
        Term.subst μ (Term.underlying (siteRay c₁ ℓ₁ w₁)) := by
      rw [subst_underlying_siteRay _ _ _ hA.plain, subst_underlying_siteRay _ _ _ hw₁, hj.1]
    have e2 : Term.subst μ (Term.underlying (siteRay c₂ ℓ₂ w₂)) =
        Term.subst β (Term.underlying (siteRay (!c₂) ℓ₂ tb)) := by
      rw [subst_underlying_siteRay _ _ _ hB.plain, subst_underlying_siteRay _ _ _ hw₂, hj.2]
    have kA : (if 2 * ra.1 = 1 then μ else if 2 * ra.1 % 2 = 0 then α else β) = α := by
      simp only [show 2 * ra.1 ≠ 1 by omega, show 2 * ra.1 % 2 = 0 by omega, ↓reduceIte]
    have kB : (if 4 * rb.1 + 3 = 1 then μ else if (4 * rb.1 + 3) % 2 = 0 then α else β) = β := by
      simp only [show 4 * rb.1 + 3 ≠ 1 by omega, show ¬ (4 * rb.1 + 3) % 2 = 0 by omega,
        ↓reduceIte]
    rcases links (i, s'.index.val) (j, s''.index.val) ⟨_, _, s'.rayRef_eq, s''.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [valA s' h1, value_of_rayRef s'' h2 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1
    · rw [valA s'' h2, value_of_rayRef s' h1 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1.symm
    · rw [value_of_rayRef s' h1 vB, value_of_rayRef s'' h2 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2.symm
    · rw [value_of_rayRef s'' h2 vB, value_of_rayRef s' h1 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2
  have hac : DependencyAcyclic G selectStable := by
    refine DependencyAcyclic.of_grading hone (fun n => n % 2 + n % 4 / 3) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' hl hl' => ?_) (fun i p q j p' k q' h h' hl hl' => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have dA : (A ra.1).isSome → G.LinkedRefs selectStable (1, 0) (2 * ra.1, ra.2) := fun h =>
    ⟨_, _, v10, vA h, (dual_siteRay_iff hw₁ hA.plain).mpr
      ⟨by rw [Bool.not_not], rfl, μ, α, hj.1.symm⟩⟩
  have dB : G.LinkedRefs selectStable (1, 1) (4 * rb.1 + 3, rb.2) :=
    ⟨_, _, v11, vB, (dual_siteRay_iff hw₂ hB.plain).mpr ⟨by rw [Bool.not_not], rfl, μ, β, hj.2⟩⟩
  have reach1 : ∀ o : G.Occurrence, G.LinkReach selectStable 1 o.val := fun o => by
    rcases isSome_gluing o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hA.occ _ h2
      have ho : o.val = 2 * ra.1 := by omega
      rw [this] at h2
      obtain ⟨v, w, hv, hw, hd⟩ := dA h2
      rw [ho]
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
    · have h0 : o.val / 4 = 0 := by
        have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
      rw [show o.val = 1 by omega]
      exact .refl
    · have := hB.occ _ h2
      rw [show o.val = 4 * rb.1 + 3 by omega]
      obtain ⟨v, w, hv, hw, hd⟩ := dB
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
  have occ1 : (G 1).isSome := by
    change ((A.disjointUnion (M.disjointUnion B)) 1).isSome = true
    unfold RawConstellation.disjointUnion; rfl
  refine ⟨⟨⟨⟨_, hN⟩, hone, hone.finiteClasses_of_linksSolvedBySubstitutions hN hκ hac⟩,
    fun n p x hx => ?_⟩, (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mpr
      ⟨⟨⟨1, occ1⟩⟩, fun o o' => (reach1 o).symm.trans (reach1 o')⟩⟩
  rcases rayRef_gluing hx with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact (hA.loc _ _ _ hx).mono fun _ h => .inl h
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨c₁, ℓ₁, w₁, .inl rfl, hw₁, rfl⟩
    · exact .inl ⟨c₂, ℓ₂, w₂, .inr rfl, hw₂, rfl⟩
  · exact (hB.loc _ _ _ hx).mono fun _ h => .inr h

/-- **A one-ray constellation is a side**, with its ray special. -/
theorem side_oneRay (c : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    Side (oneRay c ℓ t) ℓ c t (0, 0) where
  plain := ht
  loc := fun _ _ _ hx => by
    obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx
    exact .inl ⟨c, ℓ, t, rfl, ht, rfl⟩
  occ := fun _ hk => by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp at this
    omega
  special := fun _ => rfl
  uniq := fun _ _ _ h => by
    obtain ⟨rfl, rfl, -⟩ := rayRef_ofList_unaryStar h
    rfl
  free := fun _ _ _ h => by
    obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar h
    exact absurd (siteRay_inj he).1.symm (by simp)

end Gluing

/-! ## The typed atomic axiom (gate 1 of the probes) -/

section Axiom

variable {u v : SequentVertex}

/-- **The axiom's vehicle is a two-ray star**, `[+s_u(X), −s_v(X)]`. -/
theorem wire_eq_twoRay (u v : SequentVertex) :
    wire u v = twoRay true (.address u) X false (.address v) X := rfl

/-- **The sites of `u` and `v` are those of the placement `[(Xᵢ, u), (Xⱼ^⊥, v)]`.** -/
theorem placedSites_of_sitesUnion {i j : Nat} :
    ∀ ℓ, sitesUnion (addressSite u) (addressSite v) ℓ →
      placedSites [(.atom i, u), (.negAtom j, v)] ℓ :=
  fun _ h => h.elim (fun h => ⟨_, List.mem_cons_self, h⟩)
    (fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)

/-- **The wire lies in `𝒰ᵒ` at the placement's sites**: it has no link, and its rays are at `u`
and `v`. -/
theorem wire_universe {i j : Nat} (huv : u ≠ v) :
    Universe (placedSites [(.atom i, u), (.negAtom j, v)]) (wire u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (wire u v).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩
  · rw [wire_eq_twoRay] at hx hy
    obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := false) hne plainTerm_X plainTerm_X
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · rw [wire_eq_twoRay] at hx
    obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (j := j) _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (i := i) _ (.inr rfl), plainTerm_X, rfl⟩

/-- **The gluing theorem at the axiom.** For every test `a` of `Xᵢ` at `u` and every test `b` of
`Xᵢ^⊥` at `v`, `a` is orthogonal to `W_{u,v} ⊎ b` at `u` and `v`: `a ⊎ (W_{u,v} ⊎ b)` is in `𝒰ᵒ`
there, with one class. -/
theorem orthogonal_wire (huv : u ≠ v) {i : Nat} {a b : RawConstellation signature}
    (ha : tests (.atom i) u a) (hb : tests (.negAtom i) v b) :
    Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a ((wire u v).disjointUnion b) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  obtain ⟨t, ra, hA, hAu⟩ := test_side ha
  obtain ⟨s, rb, hB, hBne, hBu⟩ := member_side_neg_neg hb
  -- a joint solution: one substitution per star
  have joint : ∃ t' α μ β, Side a (.address u) false t' ra ∧
      Term.subst α t' = Term.subst μ X ∧ Term.subst μ X = Term.subst β s := by
    by_cases hr : (a ra.1).isSome
    · obtain ⟨α, β, e⟩ := hBu t hA.plain (hAu hr).symm
      exact ⟨t, α, fun _ => Term.subst α t, β, hA, rfl, e⟩
    · exact ⟨X, fun _ => Term.subst Term.var s, fun _ => Term.subst Term.var s, Term.var,
        hA.empty hr, rfl, rfl⟩
  obtain ⟨t', α, μ, β, hA', hj⟩ := joint
  exact gluing_universe_singleClass (c₁ := true) (c₂ := false) hA' hB hBne hne plainTerm_X
    plainTerm_X ha.1.1.1.choose_spec hb.1.1.1.choose_spec hj

/-- `(a ⊎ (b ⊎ ∅)) ⊎ W` presents `a ⊎ (W ⊎ b)`. -/
noncomputable def axiomEquiv (a b W : RawConstellation signature) :
    ((a.disjointUnion (b.disjointUnion (emptyConstellation signature))).disjointUnion
      W).PresentationEquiv (a.disjointUnion (W.disjointUnion b)) :=
  (((RawConstellation.PresentationEquiv.refl a).disjointUnion
      (RawConstellation.disjointUnion_empty_right b)).disjointUnion
      (RawConstellation.PresentationEquiv.refl W)).trans
    ((RawConstellation.disjointUnion_assoc a b W).trans
      ((RawConstellation.PresentationEquiv.refl a).disjointUnion
        (RawConstellation.disjointUnion_comm b W)))

/-- **The typed atomic axiom is realised**, for every `i` and `u ≠ v`: the wire is in
`⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v`, against all tests `a ⊎ (b ⊎ ∅)`. -/
theorem typed_realised (huv : u ≠ v) (i : Nat) :
    placed [(.atom i, u), (.negAtom i, v)] (wire u v) := by
  refine ⟨wire_universe huv, ?_⟩
  rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
  exact (orthogonal_wire huv ha hb).of_equiv (axiomEquiv a b (wire u v)).symm
    placedSites_of_sitesUnion

end Axiom

/-! ## The mistyped atomic axiom

The union `[−s_u(t)] ⊎ (W_{u,v} ⊎ [+s_v(s)])` is the gluing of the one-ray sides `[−s_u(t)]` and
`[+s_v(s)]` through the wire, so its links are the two through the wire, whatever the payloads.
For `t = i·U` and `s = j·V` with `i ≠ j`, the path of the two links is jointly inconsistent, and
#359's `LinkPath.no_class` leaves the union with no correct saturated class. -/

section Mistyped

variable {u v : SequentVertex}

/-- `[−s_u(t)] ⊎ (W_{u,v} ⊎ [+s_v(s)])`. -/
abbrev wireUnion (u v : SequentVertex) (t s : Term signature) : RawConstellation signature :=
  (oneRay false (.address u) t).disjointUnion
    ((wire u v).disjointUnion (oneRay true (.address v) s))

/-- The links of the wire's union, from those of a gluing. -/
private theorem linkedRefs_wireUnion (huv : u ≠ v) {t s : Term signature} (ht : PlainTerm t)
    (hs : PlainTerm s) (a b : Nat × Nat) (h : (wireUnion u v t s).LinkedRefs selectStable a b) :
    (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨ (a = (3, 0) ∧ b = (1, 1)) ∨
      (a = (1, 1) ∧ b = (3, 0)) :=
  linkedRefs_gluing (c₁ := true) (c₂ := false) (side_oneRay false (.address u) ht)
    (side_oneRay true (.address v) hs) (fun e => huv (StableSite.address.inj e)) plainTerm_X
    plainTerm_X a b h

/-- The wire's union has at most one partner per ray. -/
private theorem wireUnion_atMostOnePartner (huv : u ≠ v) {t s : Term signature} (ht : PlainTerm t)
    (hs : PlainTerm s) : (wireUnion u v t s).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c x y y' ha hb hc hd hd' => by
    have links := linkedRefs_wireUnion huv ht hs
    rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases links a c ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
        ⟨h1', h2'⟩ <;>
      rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega

/-- Every star of the wire's union reaches its first star, `[−s_u(t)]`. -/
private theorem wireUnion_reach {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    (o : (wireUnion u v t s).Occurrence) : (wireUnion u v t s).LinkReach selectStable o.val 0 := by
  have v00 : (wireUnion u v t s).rayRef 0 0 = some (siteRay false (.address u) t) :=
    rayRef_oneRay_union_zero
  have v10 : (wireUnion u v t s).rayRef 1 0 = some (siteRay true (.address u) X) := rfl
  have v11 : (wireUnion u v t s).rayRef 1 1 = some (siteRay false (.address v) X) := rfl
  have v30 : (wireUnion u v t s).rayRef 3 0 = some (siteRay true (.address v) s) := rfl
  have l10 : (wireUnion u v t s).Linked selectStable 1 0 :=
    RawConstellation.linked_of_rayRef (a := (1, 0)) (b := (0, 0)) v10 v00
      ((dual_siteRay_iff plainTerm_X ht).mpr ⟨rfl, rfl, unifiable_X t⟩)
  have l31 : (wireUnion u v t s).Linked selectStable 3 1 :=
    RawConstellation.linked_of_rayRef (a := (3, 0)) (b := (1, 1)) v30 v11
      ((dual_siteRay_iff hs plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X s).symm⟩)
  rcases isSome_gluing o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (side_oneRay false (.address u) ht).occ _ h2
    rw [show o.val = 0 by simp only at this; omega]
    exact .refl
  · have := eq_zero_of_ofList_singleton_isSome _ h2
    rw [show o.val = 1 by omega]
    exact .single l10
  · have := (side_oneRay true (.address v) hs).occ _ h2
    rw [show o.val = 3 by simp only at this; omega]
    exact .tail (.single l31) l10

/-- The path of the two links of the wire's union: `−s_u(t)` to the wire's `+s_u(X)`, and the
wire's `−s_v(X)` to `+s_v(s)`. -/
private def wirePath {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) :
    LinkPath (wireUnion u v t s) selectStable where
  len := 2
  star := fun | 0 => 0 | 1 => 1 | _ => 3
  out := fun | 0 => 0 | _ => 1
  inn := fun _ => 0
  outVal := fun | 0 => siteRay false (.address u) t | _ => siteRay false (.address v) X
  inVal := fun | 1 => siteRay true (.address u) X | _ => siteRay true (.address v) s
  out_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact rayRef_oneRay_union_zero
    · rfl
  in_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rfl
    · rfl
  dual := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (dual_siteRay_iff ht plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X t).symm⟩
    · exact (dual_siteRay_iff plainTerm_X hs).mpr ⟨rfl, rfl, unifiable_X s⟩

/-- For `i ≠ j` the path is jointly inconsistent: the wire's variable would be `i·x₀` and
`j·x₂`. -/
private theorem wirePath_not_solvable {i j : Nat} (hij : i ≠ j) :
    ¬ (wirePath (u := u) (v := v) (plainTerm_indexX i) (plainTerm_indexX j)).Solvable := by
  rintro ⟨x, h⟩
  have h0 : Term.subst (fun _ => x 0) (Term.underlying (siteRay false (.address u)
      (dot (indexTerm i) X))) = Term.subst (fun _ => x 1)
        (Term.underlying (siteRay true (.address u) X)) := h 0 (show 0 < 2 by decide)
  have h1 : Term.subst (fun _ => x 1) (Term.underlying (siteRay false (.address v) X)) =
      Term.subst (fun _ => x 2) (Term.underlying (siteRay true (.address v)
        (dot (indexTerm j) X))) := h 1 (show 1 < 2 by decide)
  rw [subst_underlying_siteRay _ _ _ (plainTerm_indexX i),
    subst_underlying_siteRay _ _ _ plainTerm_X] at h0
  rw [subst_underlying_siteRay _ _ _ plainTerm_X,
    subst_underlying_siteRay _ _ _ (plainTerm_indexX j)] at h1
  have e0 := app_plain_const_inj (arity_site _) h0
  have e1 := app_plain_const_inj (arity_site _) h1
  rw [subst_dot, subst_indexTerm] at e0
  rw [subst_dot, subst_indexTerm] at e1
  exact hij (indexTerm_injective (dot_inj (e0.trans e1)).1)

/-- The index numerals have no variable. -/
private theorem not_hasVar_indexTerm (x : Nat) : ∀ i, ¬ (indexTerm i).HasVar x
  | 0 => noVar_branchTerm _ x
  | i + 1 => fun ⟨k, hk⟩ => by
      change (if k.val = 0 then branchTerm .left else indexTerm i).HasVar x at hk
      by_cases h : k.val = 0
      · simp only [h, ↓reduceIte] at hk
        exact noVar_branchTerm _ x hk
      · simp only [h, ↓reduceIte] at hk
        exact not_hasVar_indexTerm x i hk

/-- `i·X` has the variable `X` and no other. -/
private theorem hasVar_indexX_iff (i x : Nat) : (dot (indexTerm i) X).HasVar x ↔ x = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k.val = 0
    · simp only [h, ↓reduceIte] at hk
      exact absurd hk (not_hasVar_indexTerm x i)
    · simp only [h, ↓reduceIte] at hk
      exact hk.symm
  · rintro rfl
    exact ⟨⟨1, by decide⟩, rfl⟩

/-- A site ray has the variables of its payload. -/
private theorem hasVar_siteRay_iff (b : Bool) (ℓ : StableSite) (t : Term signature) (x : Nat) :
    (siteRay b ℓ t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, arity_site ℓ⟩, h⟩⟩

/-- The rays of the mistyped union have the one variable `0`. -/
private theorem wireUnion_oneVariable (i j : Nat) :
    (wireUnion u v (dot (indexTerm i) X) (dot (indexTerm j) X)).OneVariable := fun r => by
  have one : ∀ (b : Bool) (ℓ : StableSite) (t : Term signature), (∀ x, t.HasVar x ↔ x = 0) →
      (siteRay b ℓ t).HasVar 0 ∧ ∀ x, (siteRay b ℓ t).HasVar x → x = 0 := fun b ℓ t ht =>
    ⟨(hasVar_siteRay_iff b ℓ t 0).mpr ((ht 0).mpr rfl),
      fun x hx => (ht x).mp ((hasVar_siteRay_iff b ℓ t x).mp hx)⟩
  have hX : ∀ x, (X : Term signature).HasVar x ↔ x = 0 := fun _ => eq_comm
  rcases rayRef_gluing r.rayRef_eq with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar h
    rw [he]
    exact one _ _ _ (hasVar_indexX_iff i)
  · rw [wire_eq_twoRay] at h
    obtain ⟨-, (⟨-, he⟩ | ⟨-, he⟩)⟩ := twoRay_rayRef h <;> rw [he] <;> exact one _ _ _ hX
  · obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar h
    rw [he]
    exact one _ _ _ (hasVar_indexX_iff j)

/-- **The mistyped union has no correct saturated class**, for `i ≠ j`: both links
`+s_u(X)`–`−s_u(i·U)` and `−s_v(X)`–`+s_v(j·V)` exist, but no solution puts one term for the wire's
`X` that is an instance of `i·U` and of `j·V`. -/
theorem mistyped_no_class (huv : u ≠ v) {i j : Nat} (hij : i ≠ j)
    (D : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (wireUnion u v (dot (indexTerm i) X) (dot (indexTerm j) X))) selectStable) :
    False :=
  (wirePath (plainTerm_indexX i) (plainTerm_indexX j)).no_class (wireUnion_oneVariable i j)
    (wireUnion_atMostOnePartner huv (plainTerm_indexX i) (plainTerm_indexX j))
    (wireUnion_reach (plainTerm_indexX i) (plainTerm_indexX j)) (wirePath_not_solvable hij) D

/-- **The mistyped atomic axiom is rejected**: for `i ≠ j` and `u ≠ v`, the wire is not in
`⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v`, failing the test `[−s_u(i·U)] ⊎ ([+s_v(j·V)] ⊎ ∅)`. -/
theorem mistyped_rejected (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ placed [(.atom i, u), (.negAtom j, v)] (wire u v) := by
  intro h
  have ha : tests (.atom i) u (oneRay false (.address u) (dot (indexTerm i) X)) :=
    oneRay_test (plainTerm_indexX i) ⟨Term.var, Term.var, rfl⟩
  have hb : tests (.negAtom j) v (oneRay true (.address v) (dot (indexTerm j) X)) :=
    PreBehaviour.subset_biorthogonalIn (fun _ _ => Orthogonal.symm) (fun _ h => h.1) _
      (generators_mem _ (.inr rfl))
  have hT := h.2 _ ⟨_, _, ha, ⟨_, _, hb, rfl, rfl⟩, rfl⟩
  obtain ⟨D, -⟩ := RawConstellation.SingleClass.of_presentationEquiv (axiomEquiv _ _ _) hT.2
  exact mistyped_no_class huv hij D

end Mistyped

/-! ## Every selection of the site colours (item 3) -/

section Selection

variable {S : Bool → Nat → Prop} {u v : SequentVertex}

/-- **The typed atomic axiom is realised for every selection of the site colours**, all colours
among them. -/
theorem typed_realisedFor (hS : SelectsSites S) (huv : u ≠ v) (i : Nat) :
    placedFor S [(.atom i, u), (.negAtom i, v)] (wire u v) := by
  rw [placedFor_eq hS]; exact typed_realised huv i

/-- **The mistyped atomic axiom is rejected for every selection of the site colours.** -/
theorem mistyped_rejectedFor (hS : SelectsSites S) (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ placedFor S [(.atom i, u), (.negAtom j, v)] (wire u v) := by
  rw [placedFor_eq hS]; exact mistyped_rejected huv hij

end Selection

end TranscendentalSyntax.MLL.LocalisedStellar
