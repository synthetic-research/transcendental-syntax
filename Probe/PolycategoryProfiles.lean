import Probe.PolycategoryVarMembers

/-!
# Probe (research only, #58 C3): the excess profile of a constellation (track D)

Track D. Every result is [Lean]; the composition law by components is [hand] (track D's note).

**The excess of a star** (`excess N Φ k`): the leaves at which the star `k` has a site ray, of
either sign, counted below `N` (`held`), less `2`. **The excess profile** is the multiset of the
excesses of the stars, given by its multiplicities (`excessCount N M Φ e`: the stars below `M` of
excess `e`); its values at `e ≥ 1` are the profile, zeros omitted. Both are properties of the
constellation alone: no placement enters them.

- **The total is the defect** (`defect_eq_excess_sum`, `excess_nonneg`). For a sign-tested member
  `Φ` of a nonempty apart `Θ`, `δ(Θ)` is the sum of the excesses over the stars of `Φ`, and each
  excess is at least `0`: the held leaves are those of the members' sign (`siteAt_iff_holdsSite`),
  and the sum is `defect_eq_starSum`; each star is a polar conflict at two leaves.
- **Invariance.** The multiplicities do not change under erasing plain rays
  (`excessCount_erasePlain`), equivalence of presentations (`excessCount_presentationEquiv`), the
  equality `~E` (`excessCount_sameErased`), and relocation (`excessCount_relocate`, for a
  constellation located at the moved sites, with the bounds of the keys moved along;
  `excessCount_moves` for a move of placements, which keeps the sign-tested members,
  `signTested_moves`). Under exchange there is nothing to prove: the profile does not see the
  placement, and exchange keeps the sign-tested members (`signTested_perm`).
- **The total is additive under cut** (`excess_sum_cut`): for sign-tested `f` and `g`, the excesses
  of their wired cut sum to those of `f` plus those of `g`, the additive defect law
  (`defect_cut`) read through `defect_eq_excess_sum` on the three sides.

Not here: the composition law component by component (the composite's star of a component of the
cut has the sum of the excesses of its stars), which is by hand in the note, nor any statement on
the profiles a sequent realises.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` only where the cut executes.
-/

namespace TranscendentalSyntax.MLL.ProbeProfiles

open SourceStellar LocalisedStellar
open ProbeMultiplicative (keyCount keyCount_congr keyCount_image siteCount siteCount_congr
  heldCount starSum defect defect_eq_starSum defect_cut two_le_heldCount SignTested
  isAdmissibleArrow_of_signTest sign_of_admissible polarConflict_of_signTest signColour
  keepRays_isSome SameErased signTest_perm wiredCut_signTest_general placedApart_cutLeft
  placedApart_cutRight not_signTested_nil plainTerm_ray_iff)
open ProbeFrozenCut (placed_perm)
open LocalisedStellar.FrozenCutRelocation (Moves)
open ProbeMultiplicative (signTest_relocate)
open ProbeResidual (erasePlain rayRef_keepRays rayRef_keepRays_of)
open LocalisedStellar.FrozenCutRelocation (forgetSite forgetSite_of_not_plain
  plainTerm_forgetSite_iff)
open ProbeFrozenCut (wiredCut)
open SitePartition (siteOf siteOf_key)

/-! ## The excess of a star, and the profile -/

section Defs

/-- **The star `k` has a site ray at `ℓ`**, of either sign. -/
def SiteAt (Φ : RawConstellation signature) (k : Nat) (ℓ : StableSite) : Prop :=
  ∃ p b t, Φ.rayRef k p = some (siteRay b ℓ t)

/-- **The leaves held by the star `k`**: the sites of its site rays, counted below `N`. -/
noncomputable def held (N : Nat) (Φ : RawConstellation signature) (k : Nat) : Nat :=
  siteCount N (SiteAt Φ k)

/-- **The excess of the star `k`**: its held leaves less `2`. -/
noncomputable def excess (N : Nat) (Φ : RawConstellation signature) (k : Nat) : Int :=
  (held N Φ k : Int) - 2

/-- **The excess profile, by multiplicities**: the number of stars below `M` of excess `e`. The
profile proper is its restriction to `e ≥ 1`. -/
noncomputable def excessCount (N M : Nat) (Φ : RawConstellation signature) (e : Nat) : Nat :=
  keyCount M fun k => (Φ k).isSome ∧ held N Φ k = e + 2

end Defs

/-! ## The total is the defect -/

section Total

variable {Θ : Placement} {Φ : RawConstellation signature} {N M : Nat}

/-- **A sign-tested member holds a leaf exactly with a ray of the members' sign.** -/
theorem siteAt_iff_holdsSite (hΘ : PlacedApart Θ) (h : SignTested Θ Φ) {k : Nat}
    {ℓ : StableSite} : SiteAt Φ k ℓ ↔ HoldsSite Φ (placedSign Θ) k ℓ := by
  have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
  constructor
  · rintro ⟨p, b, t, hr⟩
    obtain ⟨rfl, -⟩ := sign_of_admissible hΘ ha hr
    exact ⟨p, t, hr⟩
  · rintro ⟨p, t, hr⟩
    exact ⟨p, _, t, hr⟩

theorem held_eq_heldCount (hΘ : PlacedApart Θ) (h : SignTested Θ Φ) (k : Nat) :
    held N Φ k = heldCount N Φ (placedSign Θ) k :=
  siteCount_congr fun _ _ => siteAt_iff_holdsSite hΘ h

theorem starSum_congr {f g : Nat → Int} (h : ∀ k, (Φ k).isSome → f k = g k) :
    ∀ M, starSum Φ f M = starSum Φ g M
  | 0 => rfl
  | M + 1 => by
      show starSum Φ f M + _ = starSum Φ g M + _
      rw [starSum_congr h M]
      by_cases hM : (Φ M).isSome = true
      · rw [ite_eq_left hM, ite_eq_left hM, h M hM]
      · rw [ite_eq_right hM, ite_eq_right hM]

/-- **The excesses of a sign-tested member sum to the defect.** -/
theorem defect_eq_excess_sum (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTested Θ Φ)
    (hM : Φ.SupportBelow M) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    defect Θ = starSum Φ (excess N Φ) M := by
  rw [defect_eq_starSum hΘ hne (c := signColour Θ) h.1 h.2 hM hN]
  exact starSum_congr (fun k _ => by rw [excess, held_eq_heldCount hΘ h]) M

/-- **Each excess is at least `0`**: a star of a sign-tested member is a polar conflict, at two
leaves of opposite member signs. -/
theorem excess_nonneg (hΘ : PlacedApart Θ) (h : SignTested Θ Φ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {k : Nat} (hk : (Φ k).isSome) :
    0 ≤ excess N Φ k := by
  have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
  obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := polarConflict_of_signTest hΘ h.1 h.2 k hk
  obtain ⟨e₁, hℓ⟩ := sign_of_admissible hΘ ha hr
  obtain ⟨e₂, hℓ'⟩ := sign_of_admissible hΘ ha hr'
  have hne : ℓ ≠ ℓ' := by
    rintro rfl
    have := e₁.trans e₂.symm
    cases b <;> simp at this
  have hs₁ : HoldsSite Φ (placedSign Θ) k ℓ := ⟨p, .var z, by rw [← e₁]; exact hr⟩
  have hs₂ : HoldsSite Φ (placedSign Θ) k ℓ' := ⟨p', .var z, by rw [← e₂]; exact hr'⟩
  have h₂ := two_le_heldCount (N := N) hne hs₁ hs₂ (hN ℓ hℓ) (hN ℓ' hℓ')
  rw [excess, held_eq_heldCount hΘ h]
  omega

end Total

/-! ## Invariance -/

section Invariance

variable {Φ Φ' : RawConstellation signature} {N M M' : Nat}

theorem siteAt_erasePlain {k : Nat} {ℓ : StableSite} :
    SiteAt (erasePlain Φ) k ℓ ↔ SiteAt Φ k ℓ := by
  constructor
  · rintro ⟨p, b, t, hr⟩
    obtain ⟨-, q, hq⟩ := rayRef_keepRays hr
    exact ⟨q, b, t, hq⟩
  · rintro ⟨p, b, t, hr⟩
    obtain ⟨q, hq⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hr siteRay_not_plain
    exact ⟨q, b, t, hq⟩

/-- **Erasing the plain rays keeps the profile**: they hold no leaf. -/
theorem excessCount_erasePlain (e : Nat) : excessCount N M (erasePlain Φ) e = excessCount N M Φ e :=
  keyCount_congr fun k _ => by
    rw [show (erasePlain Φ k).isSome = (Φ k).isSome from keepRays_isSome _ Φ k]
    rw [show held N (erasePlain Φ) k = held N Φ k from
      siteCount_congr fun _ _ => siteAt_erasePlain]

theorem siteAt_forgetSite {k : Nat} {ℓ : StableSite} :
    SiteAt (Φ.mapRays forgetSite) k ℓ ↔ SiteAt Φ k ℓ := by
  constructor
  · rintro ⟨p, b, t, hr⟩
    rw [TreeExecution.rayRef_mapRays] at hr
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp hr
    have hnp : ¬ PlainTerm y := fun hp =>
      siteRay_not_plain (e ▸ plainTerm_forgetSite_iff.mpr hp)
    rw [forgetSite_of_not_plain hnp] at e
    exact ⟨p, b, t, e ▸ hy⟩
  · rintro ⟨p, b, t, hr⟩
    refine ⟨p, b, t, ?_⟩
    rw [TreeExecution.rayRef_mapRays, hr]
    exact congrArg some (forgetSite_of_not_plain siteRay_not_plain)

theorem excessCount_forgetSite (e : Nat) :
    excessCount N M (Φ.mapRays forgetSite) e = excessCount N M Φ e :=
  keyCount_congr fun k _ => by
    rw [TreeExecution.isSome_mapRays,
      show held N (Φ.mapRays forgetSite) k = held N Φ k from
        siteCount_congr fun _ _ => siteAt_forgetSite]

/-- **A site ray is carried along an equivalence of presentations**, to the corresponding star. -/
theorem siteAt_of_presentationEquiv (e : Φ.PresentationEquiv Φ') (o : Φ.Occurrence)
    {ℓ : StableSite} (h : SiteAt Φ o.val ℓ) : SiteAt Φ' (e.occurrence.forward o).val ℓ := by
  obtain ⟨p, b, t, hr⟩ := h
  obtain ⟨r, -, hv⟩ := RawConstellation.exists_ray_of_rayRef hr
  have h₁ := (e.ray r).rayRef_eq
  rw [e.ray_value, hv, rename_siteRay] at h₁
  exact ⟨_, b, _, h₁⟩

theorem siteAt_presentationEquiv_iff (e : Φ.PresentationEquiv Φ') (o : Φ.Occurrence)
    {ℓ : StableSite} : SiteAt Φ' (e.occurrence.forward o).val ℓ ↔ SiteAt Φ o.val ℓ := by
  refine ⟨fun h => ?_, siteAt_of_presentationEquiv e o⟩
  have h' := siteAt_of_presentationEquiv e.symm (e.occurrence.forward o) h
  rwa [show e.symm.occurrence.forward (e.occurrence.forward o) = o from
    e.occurrence.leftInv o] at h'

/-- **Counting the stars with a property along an equivalence of presentations.** -/
theorem keyCount_presentationEquiv (e : Φ.PresentationEquiv Φ') (hM : Φ.SupportBelow M)
    (hM' : Φ'.SupportBelow M') {P P' : Nat → Prop}
    (hP : ∀ o : Φ.Occurrence, P o.val ↔ P' (e.occurrence.forward o).val) :
    keyCount M (fun k => (Φ k).isSome ∧ P k) = keyCount M' (fun k => (Φ' k).isSome ∧ P' k) := by
  classical
  let f : Nat → Nat := fun k =>
    if hk : (Φ k).isSome then (e.occurrence.forward ⟨k, hk⟩).val else 0
  have hf : ∀ k (hk : (Φ k).isSome), f k = (e.occurrence.forward ⟨k, hk⟩).val :=
    fun k hk => dite_eq_left hk
  rw [keyCount_image (N := M') (f := f)
    (fun k _ ⟨hk, _⟩ => by rw [hf k hk]; exact hM' _ (e.occurrence.forward ⟨k, hk⟩).property)
    (fun k k' _ _ ⟨hk, _⟩ ⟨hk', _⟩ hkk => by
      rw [hf k hk, hf k' hk'] at hkk
      have := congrArg e.occurrence.backward (Subtype.ext hkk)
      rw [e.occurrence.leftInv, e.occurrence.leftInv] at this
      exact congrArg Subtype.val this)]
  refine keyCount_congr fun j _ => ⟨fun ⟨k, _, ⟨hk, hPk⟩, hfk⟩ => ?_, fun ⟨hj, hP'j⟩ => ?_⟩
  · rw [hf k hk] at hfk
    subst hfk
    exact ⟨(e.occurrence.forward ⟨k, hk⟩).property, (hP ⟨k, hk⟩).mp hPk⟩
  · have ho : e.occurrence.forward (e.occurrence.backward ⟨j, hj⟩) = ⟨j, hj⟩ :=
      e.occurrence.rightInv _
    refine ⟨(e.occurrence.backward ⟨j, hj⟩).val, hM _ (e.occurrence.backward ⟨j, hj⟩).property,
      ⟨(e.occurrence.backward ⟨j, hj⟩).property, (hP _).mpr (by rw [ho]; exact hP'j)⟩, ?_⟩
    rw [hf _ (e.occurrence.backward ⟨j, hj⟩).property]
    exact congrArg Subtype.val ho

/-- **Equivalent presentations have the same profile.** -/
theorem excessCount_presentationEquiv (e : Φ.PresentationEquiv Φ') (hM : Φ.SupportBelow M)
    (hM' : Φ'.SupportBelow M') (d : Nat) : excessCount N M Φ d = excessCount N M' Φ' d :=
  keyCount_presentationEquiv e hM hM' fun o => by
    rw [show held N Φ' (e.occurrence.forward o).val = held N Φ o.val from
      siteCount_congr fun _ _ => siteAt_presentationEquiv_iff e o]

/-- **The profile does not see `~E`**: two constellations equal up to erasing their plain rays have
the same profile. -/
theorem excessCount_sameErased (h : SameErased Φ Φ') (hM : Φ.SupportBelow M)
    (hM' : Φ'.SupportBelow M') (d : Nat) : excessCount N M Φ d = excessCount N M' Φ' d := by
  obtain ⟨e⟩ := h
  have sb : ∀ {Ψ : RawConstellation signature} {K : Nat}, Ψ.SupportBelow K →
      ((erasePlain Ψ).mapRays forgetSite).SupportBelow K := fun {Ψ K} hK k hk => by
    rw [TreeExecution.isSome_mapRays] at hk
    exact hK k ((keepRays_isSome _ Ψ k).symm.trans hk)
  rw [← excessCount_erasePlain (Φ := Φ), ← excessCount_forgetSite (Φ := erasePlain Φ),
    excessCount_presentationEquiv e (sb hM) (sb hM') d, excessCount_forgetSite,
    excessCount_erasePlain]

/-- **A relocated star has its site rays at the images of the sites.** -/
theorem siteAt_relocate {ρ : SiteRelocation} {L : StableSite → Prop} (hl : Located L Φ)
    {k : Nat} {ℓ' : StableSite} :
    SiteAt (ρ.relocate Φ) k ℓ' ↔ ∃ ℓ, SiteAt Φ k ℓ ∧ ρ.map ℓ = ℓ' := by
  have hray : ∀ p, (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray := fun p =>
    TreeExecution.rayRef_mapRays _ _ _ _
  constructor
  · rintro ⟨p, b, t, hr⟩
    rw [hray] at hr
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hr
    rcases hl k p x hx with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hpl
    · rw [relocate_siteRay] at e
      obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
      exact ⟨ℓ₀, ⟨p, b₀, t₀, hx⟩, rfl⟩
    · exact absurd (e ▸ (plainTerm_ray_iff ρ x).mpr hpl) siteRay_not_plain
  · rintro ⟨ℓ, ⟨p, b, t, hr⟩, rfl⟩
    refine ⟨p, b, t, ?_⟩
    rw [hray, hr]
    exact congrArg some (relocate_siteRay ρ b ℓ t)

/-- **Relocation keeps the leaves held by each star**, with the bounds of the keys moved along. -/
theorem held_relocate {ρ : SiteRelocation} {L : StableSite → Prop} (hl : Located L Φ)
    {N N' : Nat} (hN : ∀ ℓ, L ℓ → ℓ.key < N) (hN' : ∀ ℓ, L ℓ → (ρ.map ℓ).key < N') (k : Nat) :
    held N' (ρ.relocate Φ) k = held N Φ k := by
  have hL : ∀ {x}, SiteAt Φ k x → L x := fun ⟨_, _, _, hr⟩ => (hl.rayRef_siteRay hr).2
  unfold held siteCount
  rw [keyCount_image (M := N) (N := N') (f := fun j => (ρ.map (siteOf j)).key)
    (fun j _ ⟨x, hx, e⟩ => by rw [← e, siteOf_key]; exact hN' x (hL hx))
    (fun j j' _ _ ⟨x, hx, e⟩ ⟨x', hx', e'⟩ hjj => by
      subst e e'
      rw [siteOf_key, siteOf_key] at hjj
      rw [ρ.injective (StableSite.key_injective hjj)])]
  refine keyCount_congr fun i _ => ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨j, _, ⟨x, hx, e⟩, hj⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (siteAt_relocate hl).mp hy
    exact ⟨x.key, hN x (hL hx), ⟨x, hx, rfl⟩, by rw [siteOf_key]; exact e⟩
  · refine ⟨ρ.map x, (siteAt_relocate hl).mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [← hj, ← e, siteOf_key]

/-- **Relocation keeps the profile**, for a constellation located at the moved sites. -/
theorem excessCount_relocate {ρ : SiteRelocation} {L : StableSite → Prop} (hl : Located L Φ)
    {N N' : Nat} (hN : ∀ ℓ, L ℓ → ℓ.key < N) (hN' : ∀ ℓ, L ℓ → (ρ.map ℓ).key < N') (d : Nat) :
    excessCount N' M (ρ.relocate Φ) d = excessCount N M Φ d :=
  keyCount_congr fun k _ => by
    rw [show ((ρ.relocate Φ) k).isSome = (Φ k).isSome from TreeExecution.isSome_mapRays _ _ k,
      held_relocate hl hN hN' k]

/-- **Relocation along a move of placements keeps the profile of a member.** -/
theorem excessCount_moves {ρ : SiteRelocation} {Θ Θ' : Placement} (hρ : Moves ρ Θ Θ')
    (h : placed Θ Φ) {N N' : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    (hN' : ∀ ℓ, placedSites Θ' ℓ → ℓ.key < N') (d : Nat) :
    excessCount N' M (ρ.relocate Φ) d = excessCount N M Φ d :=
  excessCount_relocate h.1.2 hN (fun ℓ hℓ => hN' _ (by rw [← hρ.imageSites]; exact ⟨ℓ, hℓ, rfl⟩)) d

/-- **And the sign-tested members** (`Moves.placed_iff`, `signTest_relocate`). -/
theorem signTested_moves {ρ : SiteRelocation} {Θ Θ' : Placement} (hρ : Moves ρ Θ Θ')
    (hΘ : PlacedApart Θ) (h : SignTested Θ Φ) : SignTested Θ' (ρ.relocate Φ) :=
  ⟨hρ.placed_iff.mpr h.1, signTest_relocate hρ hΘ h.1 h.2⟩

/-- **Exchange keeps the sign-tested members** (`placed_perm`, `signTest_perm`); the profile does
not see the placement. -/
theorem signTested_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') (hΘ : PlacedApart Θ)
    (h : SignTested Θ Φ) : SignTested Θ' Φ :=
  ⟨placed_perm p h.1, signTest_perm p hΘ h.1 h.2⟩

end Invariance

/-! ## The total under cut -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **The total excess is additive under cut**: the excesses of the wired cut of two sign-tested
members sum to theirs. -/
theorem excess_sum_cut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : SignTested ((A, w) :: Γ) f) (hg : SignTested ((A.dual, v) :: Δ) g) {Mf Mg Mc N : Nat}
    (hMf : f.SupportBelow Mf) (hMg : g.SupportBelow Mg)
    (hMc : (wiredCut hMGU A w v f g).SupportBelow Mc)
    (hNf : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → ℓ.key < N)
    (hNg : ∀ ℓ, placedSites ((A.dual, v) :: Δ) ℓ → ℓ.key < N)
    (hNc : ∀ ℓ, placedSites (Γ ++ Δ) ℓ → ℓ.key < N) :
    starSum (wiredCut hMGU A w v f g) (excess N (wiredCut hMGU A w v f g)) Mc =
      starSum f (excess N f) Mf + starSum g (excess N g) Mg := by
  have hc := wiredCut_signTest_general hMGU hap hf.1 hg.1 hf.2 hg.2
  have hne : Γ ++ Δ ≠ [] := fun e => not_signTested_nil (e ▸ hc)
  rw [← defect_eq_excess_sum hap.tail.tail hne hc hMc hNc,
    ← defect_eq_excess_sum (placedApart_cutLeft hap) (List.cons_ne_nil _ _) hf hMf hNf,
    ← defect_eq_excess_sum (placedApart_cutRight hap) (List.cons_ne_nil _ _) hg hMg hNg]
  exact defect_cut

end Cut

end TranscendentalSyntax.MLL.ProbeProfiles
