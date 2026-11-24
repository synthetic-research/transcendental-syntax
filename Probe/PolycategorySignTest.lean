import Probe.PolycategoryTensorTests

/-!
# Probe (research only, #58 C3): one test for definability up to erasing (P9 d′, step 2)

Track P. Every result is [Lean].

**The sign test** (`signTest Θ`) of a placement `Θ`: `blank = [X]` and one one-ray test star for
each leaf, with the colour `l` when the members' sign at the leaf is `+` and `r` when it is `−`
(`signColour`; `placedTest` of `PolycategoryColourTests`).

**(A) The theorem** (`signTest_iff_definable`). For every nonempty apart `Θ` with
`2(k⊗ + 1) = n` (`k⊗` the tensors of `Θ`, `n` its leaves) and every admissible arrow `Φ` over `Θ`,
`(∃ a definable Φ' with SameErased Φ Φ') ↔ Orthogonal (placedSites Θ) (signTest Θ) Φ`. No linking,
no disjunction. Also `signTest_iff_erasePlain_definable`: the right side holds exactly when `E Φ`
(`erasePlain Φ`) is definable.
- **Where the count is used**: in the direction from the test to the definable arrow only, in
  `no_three_leaves`. Passing the test makes every star of `E Φ` hold two leaves in conflict
  (`orthogonal_placedTest_iff`), so of opposite signs with one variable; with the number of stars
  `k⊗ + 1` (`admissible_starCount`) and the leaves held once, no star holds three leaves, so each
  star of `E Φ` is a wire (`wireShaped_of_conflict`) and `E Φ` is definable. The converse needs no
  count: the stars of a definable arrow are wires, whose leaves are in conflict.
- **Instances** (`signTest_atomic_iff`, `signTest_tensor_iff`): at `⊢ Xᵢ, Xᵢ^⊥` the sign test agrees
  with `T_sep` on the admissible arrows; at `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` with the disjunction of the two
  linkings' tests. The tests are written out in `signTest_atomic`, `signTest_tensor`, and
  `signTest_atomic_equiv` says the atomic one presents `T_sep`.

**(C) The count is needed** (`signTest_count_needed`). At `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`
(`2(k⊗ + 1) = 2`, `n = 4`), the fused-wires star `[+0(x), −1(x), +2(y), −3(y)]` is an admissible
arrow that passes the sign test, and there is no definable arrow there at all
(`fused_no_definable`, through `pairing_count_of_wireShaped`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part IsPart siteOf siteOf_key)
open ProbeDerivations (WireShaped)
open ProbeResidual (erasePlain keepRays ofFn_listStar)
open ProbeFormulaAssociativity (placed_holdsSite rootPlacement_ne_nil)

/-! ## The pigeonhole -/

section Pigeonhole

open Classical

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **Each star holds exactly two leaves.** With `2(k⊗ + 1) = n`, an admissible arrow whose stars
each hold two leaves has no star with three: it has `k⊗ + 1` stars (`admissible_starCount`), and
its leaves are held once. -/
theorem no_three_leaves (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ)
    (h2 : ∀ k, (Φ k).isSome → ∃ x y, x ≠ y ∧ HoldsSite Φ (placedSign Θ) k x ∧
      HoldsSite Φ (placedSign Θ) k y) {k : Nat} {x y z : StableSite}
    (hx : HoldsSite Φ (placedSign Θ) k x) (hy : HoldsSite Φ (placedSign Θ) k y)
    (hz : HoldsSite Φ (placedSign Θ) k z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  obtain ⟨M, hM⟩ := h.arrow.mem.1.1.1
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hmem := h.arrow.mem
  have hu := placed_atMostOneRayPerSite hΘ hmem
  have hP := isPart_starPartition hu
  have hl : Located (placedSites Θ) Φ := hmem.1.2
  have hm := admissible_starCount hΘ hne h hM hN
  have hb := blockCount_starPartition hΘ hne hmem hM hN
  have hd0 := missingCount_eq_zero hΘ h N
  have hheld : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Φ (placedSign Θ) k ℓ := fun ℓ hℓ =>
    Classical.byContradiction fun hn' => by
      have := siteCount_erase (N := N) (A := fun ℓ => placedSites Θ ℓ ∧
        ¬ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ) ⟨hℓ, hn'⟩ (hN ℓ hℓ)
      unfold missingCount at hd0
      omega
  have hdom : siteCount N (fun x => starPartition Φ (placedSign Θ) x x) = placedLeaves Θ := by
    rw [← siteCount_placedSites Θ hΘ hN]
    exact siteCount_congr fun x _ => ⟨hl.mem_of_starPartition, fun hx => by
      obtain ⟨k, hk⟩ := hheld x hx
      exact starPartition_self hk⟩
  have hp : ∀ x, starPartition Φ (placedSign Θ) x x →
      ∃ y, starPartition Φ (placedSign Θ) x y ∧ y ≠ x := fun x ⟨k, hx, _⟩ => by
    have hk : (Φ k).isSome := by
      obtain ⟨p, t, hp⟩ := hx
      exact RawConstellation.isSome_of_rayRef hp
    obtain ⟨y, z, hyz, hy, hz⟩ := h2 k hk
    by_cases hyx : y = x
    · exact ⟨z, ⟨k, hx, hz⟩, fun hzx => hyz (hyx.trans hzx.symm)⟩
    · exact ⟨y, ⟨k, hx, hy⟩, hyx⟩
  have hcount := (blockCount_two hP (fun x hx => hN x (hl.mem_of_starPartition hx)) hp).2.1
    ⟨x, y, z, ⟨k, hx, hy⟩, ⟨k, hx, hz⟩, hxy.symm, hxz.symm, hyz⟩
  rw [hb, hdom] at hcount
  omega

/-! ## The sign colours -/

/-- **The colour of the members' sign** at a leaf: `l` for `+`, `r` for `−`. -/
def signColour (Θ : Placement) (ℓ : StableSite) : Branch :=
  if placedSign Θ ℓ then .left else .right

/-- **Different colours are opposite signs.** -/
theorem signColour_ne {ℓ ℓ' : StableSite} (h : signColour Θ ℓ ≠ signColour Θ ℓ') :
    placedSign Θ ℓ' = !placedSign Θ ℓ := by
  unfold signColour at h
  cases h₁ : placedSign Θ ℓ <;> cases h₂ : placedSign Θ ℓ' <;> simp_all

/-- **An admissible arrow without plain rays whose stars are in conflict for the sign colours is
wire-shaped**, when `2(k⊗ + 1) = n`: each star has exactly two rays, at leaves of opposite signs,
with one variable. -/
theorem wireShaped_of_conflict (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ)
    (hnp : ∀ {k p x}, Φ.rayRef k p = some x → ¬ PlainTerm x)
    (hC : ∀ k, (Φ k).isSome → ConflictAt (placedSign Θ) (signColour Θ) Φ k) : WireShaped Φ := by
  have hl : Located (placedSites Θ) Φ := h.arrow.mem.1.2
  have hu := placed_atMostOneRayPerSite hΘ h.arrow.mem
  -- two leaves in each star
  have h2 : ∀ k, (Φ k).isSome → ∃ x y, x ≠ y ∧ HoldsSite Φ (placedSign Θ) k x ∧
      HoldsSite Φ (placedSign Θ) k y := fun k hk => by
    obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hne'⟩ := hC k hk
    exact ⟨ℓ, ℓ', fun e => hne' (e ▸ rfl), ⟨p, _, hr⟩, ⟨p', _, hr'⟩⟩
  intro k s hs
  have hk : (Φ k).isSome := by rw [hs]; rfl
  obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hc⟩ := hC k hk
  have hℓ : ℓ ≠ ℓ' := fun e => hc (e ▸ rfl)
  have hsg := signColour_ne hc
  have hrs := rayRef_of_star hs
  -- every ray of the star is a site ray of the members' sign
  have hsite : ∀ q (hq : q < s.1), ∃ w t, s.2 ⟨q, hq⟩ = siteRay (placedSign Θ w) w t :=
    fun q hq => by
      have hx : Φ.rayRef k q = some (s.2 ⟨q, hq⟩) := by rw [hrs, dite_eq_left hq]
      rcases hl k q _ hx with ⟨b, w, t, hw, -, e⟩ | hp
      · rw [e] at hx
        obtain ⟨rfl, -⟩ := sign_of_admissible hΘ h hx
        exact ⟨w, t, e⟩
      · exact absurd hp (hnp hx)
  have hat : ∀ {q : Nat} {w : StableSite} {t : Term signature},
      Φ.rayRef k q = some (siteRay (placedSign Θ w) w t) → q < s.1 ∧
        ∃ hq : q < s.1, s.2 ⟨q, hq⟩ = siteRay (placedSign Θ w) w t := fun {q w t} hq => by
    rw [hrs] at hq
    split at hq
    · rename_i h'
      exact ⟨h', h', Option.some.inj hq⟩
    · cases hq
  have ref : ∀ {q : Nat} (hq : q < s.1) {w : StableSite} {t : Term signature},
      s.2 ⟨q, hq⟩ = siteRay (placedSign Θ w) w t →
        Φ.rayRef k q = some (siteRay (placedSign Θ w) w t) := fun {q} hq {w t} e => by
    rw [hrs, dite_eq_left hq, e]
  -- at most two rays
  have hle : s.1 ≤ 2 := by
    refine Nat.le_of_not_lt fun hgt => ?_
    obtain ⟨w₀, t₀, e₀⟩ := hsite 0 (by omega)
    obtain ⟨w₁, t₁, e₁⟩ := hsite 1 (by omega)
    obtain ⟨w₂, t₂, e₂⟩ := hsite 2 hgt
    have ne : ∀ {w w' : StableSite} {q q' : Nat} {t t' : Term signature}, q ≠ q' →
        Φ.rayRef k q = some (siteRay (placedSign Θ w) w t) →
          Φ.rayRef k q' = some (siteRay (placedSign Θ w') w' t') → w ≠ w' :=
      fun hqq hx hy e => by
        subst e
        exact hqq (congrArg Prod.snd (hu.eq hx hy))
    exact no_three_leaves hΘ hne h hn h2 ⟨0, _, ref _ e₀⟩ ⟨1, _, ref _ e₁⟩ ⟨2, _, ref _ e₂⟩
      (ne (by decide) (ref _ e₀) (ref _ e₁)) (ne (by decide) (ref _ e₀) (ref _ e₂))
      (ne (by decide) (ref _ e₁) (ref _ e₂))
  obtain ⟨hp, hp', e⟩ := hat hr
  obtain ⟨hq, hq', e'⟩ := hat hr'
  have hpp : p ≠ p' := fun hp₀ => by
    subst hp₀
    exact hℓ (siteRay_inj (e.symm.trans e')).2.1
  have hs2 : s.1 = 2 := by omega
  obtain ⟨n, f⟩ := s
  simp only at hs2
  subst hs2
  rcases (show (p = 0 ∧ p' = 1) ∨ (p = 1 ∧ p' = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨placedSign Θ ℓ, ℓ, ℓ', x, ?_⟩
    unfold binaryStar
    congr 1
    funext q
    match q with
    | ⟨0, _⟩ => exact e
    | ⟨1, _⟩ =>
        show f _ = siteRay (!placedSign Θ ℓ) ℓ' (.var x)
        rw [← hsg]
        exact e'
    | ⟨_ + 2, hq₀⟩ => exact absurd hq₀ (by omega)
  · refine ⟨placedSign Θ ℓ', ℓ', ℓ, x, ?_⟩
    unfold binaryStar
    congr 1
    funext q
    match q with
    | ⟨0, _⟩ => exact e'
    | ⟨1, _⟩ =>
        show f _ = siteRay (!placedSign Θ ℓ') ℓ (.var x)
        rw [hsg, Bool.not_not]
        exact e
    | ⟨_ + 2, hq₀⟩ => exact absurd hq₀ (by omega)

/-! ## The theorem -/

/-- **The sign test**: the test of `Θ` that colours each leaf by the members' sign. -/
noncomputable def signTest (Θ : Placement) : RawConstellation signature :=
  placedTest Θ (signColour Θ)

/-- **The definable arrows pass the sign test**: their stars are wires, whose two leaves have
opposite signs and one variable. -/
theorem orthogonal_signTest_of_definable (hΘ : PlacedApart Θ) (h : IsDefinableArrow Θ Φ) :
    Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  refine (orthogonal_placedTest_iff hΘ h.admissible).mpr ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hr)
    obtain ⟨b, ℓ₀, ℓ₁, x, rfl⟩ := h.wires k s hs
    obtain rfl : t = .var x := by
      rcases rayRef_binary hs hr with ⟨-, e⟩ | ⟨-, e⟩ <;> exact (siteRay_inj e).2.2
    exact (unifiable_var x _).symm
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨b, ℓ₀, ℓ₁, x, rfl⟩ := h.wires k s hs
    have h₀ := rayRef_binary_zero hs
    have h₁ := rayRef_binary_one hs
    obtain ⟨hb₀, -⟩ := sign_of_admissible hΘ h.admissible h₀
    obtain ⟨hb₁, -⟩ := sign_of_admissible hΘ h.admissible h₁
    refine ⟨0, 1, ℓ₀, ℓ₁, x, by rw [← hb₀]; exact h₀, by rw [← hb₁]; exact h₁, fun e => ?_⟩
    unfold signColour at e
    rw [← hb₀, ← hb₁] at e
    cases b <;> simp at e

/-- **The sign test, with the count.** For an admissible arrow `Φ` over a nonempty placement with
`2(k⊗ + 1) = n`, `Φ` passes the sign test exactly when `Φ` without its plain rays is definable. -/
theorem signTest_iff_erasePlain_definable (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ) :
    IsDefinableArrow Θ (erasePlain Φ) ↔ Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  have hΘ := h.arrow.apart
  have hE : IsAdmissibleArrow Θ (erasePlain Φ) := isAdmissibleArrow_erasePlain_iff.mpr h
  constructor
  · intro hd
    rw [orthogonal_sameErased_iff (sameErased_erasePlain Φ)]
    exact orthogonal_signTest_of_definable hΘ hd
  · intro hT
    refine ⟨hE, ?_⟩
    rw [orthogonal_sameErased_iff (sameErased_erasePlain Φ)] at hT
    exact wireShaped_of_conflict hΘ hne hE hn
      (fun hx => (ProbeResidual.rayRef_keepRays hx).1) ((orthogonal_placedTest_iff hΘ hE).mp hT).2

/-- **The theorem.** For an admissible arrow `Φ` over a nonempty placement with `2(k⊗ + 1) = n`,
there is a definable arrow `Φ'` with `Φ ~E Φ'` exactly when `Φ` passes the sign test. One test, no
linking. The count is used in the direction from the test to the definable arrow only. -/
theorem signTest_iff_definable (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ) :
    (∃ Φ', IsDefinableArrow Θ Φ' ∧ SameErased Φ Φ') ↔
      Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  constructor
  · rintro ⟨Φ', hd, e⟩
    rw [orthogonal_sameErased_iff e]
    exact orthogonal_signTest_of_definable h.arrow.apart hd
  · intro hT
    exact ⟨erasePlain Φ, (signTest_iff_erasePlain_definable hne h hn).mpr hT,
      sameErased_erasePlain Φ⟩

end Pigeonhole

/-! ## The atomic sequent and the tensor sequent -/

section Instances

variable {i j : Nat} {Φ : RawConstellation signature}

/-- **At the atomic sequent, the sign test and `T_sep` agree**, on the admissible arrows. -/
theorem signTest_atomic_iff (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    Orthogonal (placedSites (Θ₀ i)) (signTest (Θ₀ i)) Φ ↔ Orthogonal L₀ testSep Φ :=
  (signTest_iff_definable (List.cons_ne_nil _ _) h rfl).symm.trans (definable_upToErased_iff h)

/-- **At the tensor sequent, the sign test is the disjunction of the two linkings' tests**, on the
admissible arrows. -/
theorem signTest_tensor_iff (h : IsAdmissibleArrow (Θt i j) Φ) :
    Orthogonal (placedSites (Θt i j)) (signTest (Θt i j)) Φ ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) tensorColour) Φ ∨
        Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) crossColour) Φ :=
  (signTest_iff_definable (List.cons_ne_nil _ _) h rfl).symm.trans
    (tensor_definable_upToErased_iff h)

/-- **The sign test at the atomic sequent**, written out: `[X] ⊎ [−0(l)] ⊎ [+1(r)]`. -/
theorem signTest_atomic (i : Nat) : signTest (Θ₀ i) =
    blank.disjointUnion (RawConstellation.ofList
      [unaryStar (siteRay false (.address (0, [])) (branchTerm .left)),
        unaryStar (siteRay true (.address (1, [])) (branchTerm .right))]) := rfl

/-- **The atomic sign test presents `T_sep`.** -/
theorem signTest_atomic_equiv (i : Nat) :
    (signTest (Θ₀ i)).PresentationEquivalent testSep := by
  refine ⟨(RawConstellation.PresentationEquiv.refl blank).disjointUnion
    ((RawConstellation.ofListAppend
        [unaryStar (siteRay false (.address (0, [])) (branchTerm .left))]
        [unaryStar (siteRay true (.address (1, [])) (branchTerm .right))]).trans
      ((RawConstellation.PresentationEquiv.refl _).disjointUnion ?_))⟩
  exact (RawConstellation.disjointUnion_empty_right _).symm

/-- **The sign test at the tensor sequent**, written out. -/
theorem signTest_tensor (i j : Nat) : signTest (Θt i j) =
    blank.disjointUnion (RawConstellation.ofList
      [unaryStar (siteRay false (.address u₀) (branchTerm .left)),
        unaryStar (siteRay false (.address u₁) (branchTerm .left)),
        unaryStar (siteRay true (.address v₁) (branchTerm .right)),
        unaryStar (siteRay true (.address v₂) (branchTerm .right))]) := rfl

end Instances

/-! ## The count is needed -/

section Count

variable {i j : Nat}

/-- The placement of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`. -/
abbrev Θf (i j : Nat) : Placement := rootPlacement (fusedSequent i j) 0

/-- **The count fails** at the fused sequent: no tensor, four leaves. -/
theorem fused_count_ne : 2 * (placedTensors (Θf i j) + 1) ≠ placedLeaves (Θf i j) := by
  show 2 * (0 + 1) ≠ 4
  decide

/-- **No definable arrow is there**: a wire-shaped admissible arrow has the count. -/
theorem fused_no_definable (i j : Nat) : ¬ ∃ Φ', IsDefinableArrow (Θf i j) Φ' := by
  rintro ⟨Φ', hd⟩
  exact fused_count_ne (pairing_count_of_wireShaped hd.admissible.arrow.apart
    (List.cons_ne_nil _ _) hd.admissible hd.wires)

/-- **The fused star passes the sign test**: it has two leaves of opposite signs with one
variable, twice, in one star. -/
theorem fusedStar_signTest (i j : Nat) :
    Orthogonal (placedSites (Θf i j)) (signTest (Θf i j)) fusedStar := by
  have h := fusedStar_isAdmissibleArrow i j
  refine (orthogonal_placedTest_iff h.arrow.apart h).mpr ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · obtain ⟨-, hp, e⟩ := fusedStar_rayRef.mp hr
    rcases fusedRay_cases hp with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
      (rw [e'] at e; obtain rfl := (siteRay_inj e).2.2; exact (unifiable_var _ _).symm)
  · have hk' : k < 1 := fusedStar_supportBelow k hk
    obtain rfl : k = 0 := by omega
    exact ⟨0, 1, rootSite 0, rootSite 1, 0, fusedStar_rayRef_of (by decide),
      fusedStar_rayRef_of (by decide),
      fun e => Branch.noConfusion (show Branch.left = Branch.right from e)⟩

/-- **Without the count the theorem fails**: the fused star is an admissible arrow, it passes the
sign test, and no definable arrow is `~E` it. -/
theorem signTest_count_needed (i j : Nat) :
    IsAdmissibleArrow (Θf i j) fusedStar ∧
      Orthogonal (placedSites (Θf i j)) (signTest (Θf i j)) fusedStar ∧
        ¬ ∃ Φ', IsDefinableArrow (Θf i j) Φ' ∧ SameErased fusedStar Φ' :=
  ⟨fusedStar_isAdmissibleArrow i j, fusedStar_signTest i j, fun ⟨Φ', hd, _⟩ =>
    fused_no_definable i j ⟨Φ', hd⟩⟩

end Count

end TranscendentalSyntax.MLL.ProbeMultiplicative
