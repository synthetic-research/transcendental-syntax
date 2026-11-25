import Experiments.LocalisedStellar.CutDerivationImage

/-!
# The localised stellar model: the three conditions of definability

A constellation presents the vehicle of a derivation of `⊢ Γ`, with no cut and no MIX, exactly when
it is a member of `⊢ Γ`, admissible at every entry, and wire-shaped (`oneVehicle_iff_wireShaped`, up
to presentation, with no `hMGU`): from a derivation by soundness and the admissibility of its
vehicle (`oneVehicle_admissible`); to a derivation by the model's completeness. So a constellation
is the interpretation of a derivation, up to the sites of plain rays, exactly when it presents the
vehicle of a derivation of the library without MIX (`definable_iff_oneVehicle`, with `hMGU`). In the
localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**The three conditions are independent**: for each, an example with the other two that is not
definable.
- *Membership* (`membership_independent`): the wire between the leaves of `⊢ X₀, X₁^⊥`
  (`mistypedWire`), admissible and wire-shaped (`mistypedWire_admissible`,
  `mistypedWire_wireShaped`), not a member (`mistypedWire_not_mem`); the sequent has no derivation
  (`no_cutDerivation_mistyped`), since in a sequent with a derivation there are as many leaves `Xᵢ`
  as leaves `Xᵢ^⊥` (`CutDerivation.sequentIndexBalance_eq_zero`).
- *Admissibility* (`admissibility_independent`): the wire between the two leaves of `⊢ X₀^⊥ ⊗ X₀^⊥`,
  a member and wire-shaped, has a positive ray at a negative leaf.
- *Wire shape* (`wireShape_independent`): the generic member of any nonempty sequent is admissible
  and not wire-shaped (`generic_not_wireShaped`).

**What it does not say.** At the root placement (`LocalisedStellar.DefinableArrows` has any apart
placement). No completeness and no fullness is claimed.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CutDerivationImage`, through its theorems. Derivations with cut enter through
their interpretation (`LocalisedStellar.CutDerivations`).

**Changes from the research proofs.** The statements of the probe `Probe/DefinableConditions.lean`,
of branch `research/c3-v0-formula-associativity`, unchanged but for library forms.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure

/-! ## The conditions, without `hMGU` -/

section Vehicles

variable {Γ : List Formula} {Φ : RawConstellation signature}

/-- **The vehicle of a derivation is admissible** at every entry: each leaf is an end of a link, and
the rays have the members' sign. -/
theorem oneVehicle_admissible (d : Derivation Γ) :
    ∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 d.oneVehicle := by
  intro c hc
  refine admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_
  have hs := placedSign_eq_leafSign (rootPlacement_apart Γ 0) hc hℓ
  rw [← hs]
  constructor
  · rintro ⟨k, p, t, h⟩
    obtain ⟨ℓ', w, -, -, e⟩ := (oneVehicle_vehicleSide d).isSiteRay h
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    rfl
  · rintro rfl
    have hsite : placedSites (rootPlacement Γ 0) ℓ := ⟨c, hc, hℓ⟩
    rw [placedSites_rootPlacement] at hsite
    obtain ⟨x, hx, rfl⟩ := hsite
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp
      (d.isLinking.mem_iff.mpr (mem_leafVertices_iff.mpr hx))
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    have hr : ∃ p b, d.oneVehicle.rayRef n p = some (siteRay b (.address x) X) := by
      rcases List.mem_cons.mp hxe with rfl | hxe
      · exact ⟨0, true, rayRef_oneLinkingVehicle_zero d.linking hn⟩
      · rw [List.mem_singleton.mp hxe]
        exact ⟨1, false, rayRef_oneLinkingVehicle_one d.linking hn⟩
    obtain ⟨p, b, hr⟩ := hr
    obtain ⟨ℓ', w, -, -, e⟩ := (oneVehicle_vehicleSide d).isSiteRay hr
    obtain ⟨hb, hℓ', -⟩ := siteRay_inj e
    rw [← hℓ'] at hb
    exact ⟨n, p, X, by rw [← hb]; exact hr⟩

/-- **The three conditions, without `hMGU`.** A constellation presents the vehicle of a derivation
of `⊢ Γ` of the library, with no cut and no MIX, exactly when it is a member of `⊢ Γ`, admissible at
every entry, and wire-shaped. -/
theorem oneVehicle_iff_wireShaped (Φ : RawConstellation signature) :
    (∃ d : Derivation Γ, d.MixFree ∧ Φ.PresentationEquivalent d.oneVehicle) ↔
      sequent Γ Φ ∧ (∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) ∧ WireShaped Φ := by
  constructor
  · rintro ⟨d, hm, hΦ⟩
    have e := PlainSiteEquivalent.of_equivalent hΦ
    exact ⟨e.placed_iff.mpr (oneVehicle_mem_sequent d hm),
      fun c hc => (admissibleAt_plainSite e).mpr (oneVehicle_admissible d c hc),
      wireShaped_of_vehicle hΦ⟩
  · rintro ⟨h, ha, hw⟩
    obtain ⟨L, hL, hΦ⟩ := (wireShaped_iff h ha).mp hw
    have e := PlainSiteEquivalent.of_equivalent hΦ
    have hp := polarityOriented_of_admissible hL (e.placed_iff.mp h) fun c hc =>
      (admissibleAt_plainSite e).mp (ha c hc)
    obtain ⟨-, -, d, hm, -, hd⟩ := completeness hL hp hΦ h
    exact ⟨d, hm, hd⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **So definable is presenting the vehicle of a derivation** of the library, with no cut and no
MIX. -/
theorem definable_iff_oneVehicle (Φ : RawConstellation signature) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ d : Derivation Γ, d.MixFree ∧ Φ.PresentationEquivalent d.oneVehicle :=
  (definable_iff_wireShaped hMGU Φ).trans (oneVehicle_iff_wireShaped Φ).symm

end Vehicles

/-! ## Membership -/

section Membership

/-- The number of positive leaves of index `i` of a formula, minus the number of negative ones. -/
def indexBalance (i : Nat) : Formula → Int
  | .atom j => if j = i then 1 else 0
  | .negAtom j => if j = i then -1 else 0
  | .tensor a b => indexBalance i a + indexBalance i b
  | .par a b => indexBalance i a + indexBalance i b

theorem indexBalance_dual (i : Nat) : ∀ A : Formula, indexBalance i A.dual = -indexBalance i A
  | .atom j => by
      show (if j = i then (-1 : Int) else 0) = -(if j = i then 1 else 0)
      split <;> rfl
  | .negAtom j => by
      show (if j = i then (1 : Int) else 0) = -(if j = i then -1 else 0)
      split <;> rfl
  | .tensor a b => by
      show indexBalance i a.dual + indexBalance i b.dual = -(indexBalance i a + indexBalance i b)
      rw [indexBalance_dual i a, indexBalance_dual i b]
      omega
  | .par a b => by
      show indexBalance i a.dual + indexBalance i b.dual = -(indexBalance i a + indexBalance i b)
      rw [indexBalance_dual i a, indexBalance_dual i b]
      omega

/-- The same, of a sequent. -/
def sequentIndexBalance (i : Nat) : List Formula → Int
  | [] => 0
  | A :: Γ => indexBalance i A + sequentIndexBalance i Γ

theorem sequentIndexBalance_append (i : Nat) : ∀ Γ Δ : List Formula,
    sequentIndexBalance i (Γ ++ Δ) = sequentIndexBalance i Γ + sequentIndexBalance i Δ
  | [], Δ => by
      show sequentIndexBalance i Δ = 0 + sequentIndexBalance i Δ
      omega
  | A :: Γ, Δ => by
      show indexBalance i A + sequentIndexBalance i (Γ ++ Δ) =
        indexBalance i A + sequentIndexBalance i Γ + sequentIndexBalance i Δ
      rw [sequentIndexBalance_append i Γ Δ]
      omega

/-- **A sequent with a derivation, with cut, is balanced at each index**: as many leaves `Xᵢ` as
leaves `Xᵢ^⊥`. No `hMGU`. -/
theorem CutDerivation.sequentIndexBalance_eq_zero (i : Nat) : ∀ {Γ : List Formula},
    CutDerivation Γ → sequentIndexBalance i Γ = 0
  | _, .ax j => by
      show (if j = i then (1 : Int) else 0) + ((if j = i then (-1 : Int) else 0) + 0) = 0
      split <;> rfl
  | _, .par (A := A) (B := B) (Γ := Γ) d => by
      have h : indexBalance i A + (indexBalance i B + sequentIndexBalance i Γ) = 0 :=
        sequentIndexBalance_eq_zero i d
      show indexBalance i A + indexBalance i B + sequentIndexBalance i Γ = 0
      omega
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e => by
      have h : indexBalance i A + sequentIndexBalance i Γ = 0 := sequentIndexBalance_eq_zero i d
      have h' : indexBalance i B + sequentIndexBalance i Δ = 0 := sequentIndexBalance_eq_zero i e
      show indexBalance i A + indexBalance i B + sequentIndexBalance i (Γ ++ Δ) = 0
      rw [sequentIndexBalance_append]
      omega
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d => by
      have h := sequentIndexBalance_eq_zero i d
      rw [sequentIndexBalance_append] at h ⊢
      have h' : sequentIndexBalance i Γ + (indexBalance i A + (indexBalance i B +
          sequentIndexBalance i Δ)) = 0 := h
      show sequentIndexBalance i Γ + (indexBalance i B + (indexBalance i A +
        sequentIndexBalance i Δ)) = 0
      omega
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e => by
      have h : indexBalance i A + sequentIndexBalance i Γ = 0 := sequentIndexBalance_eq_zero i d
      have h' : indexBalance i A.dual + sequentIndexBalance i Δ = 0 :=
        sequentIndexBalance_eq_zero i e
      rw [indexBalance_dual] at h'
      rw [sequentIndexBalance_append]
      omega

/-- **`⊢ X₀, X₁^⊥` has no derivation**, with cut or without. -/
theorem no_cutDerivation_mistyped (d : CutDerivation [.atom 0, .negAtom 1]) : False := by
  have h : (1 : Int) + (0 + 0) = 0 := d.sequentIndexBalance_eq_zero 0
  omega

/-- **The wire between a leaf of `X₀` and one of `X₁^⊥`**, at the root placement of `⊢ X₀, X₁^⊥`. -/
noncomputable abbrev mistypedWire : RawConstellation signature :=
  oneLinkingVehicle [(((0 : Nat), ([] : List Branch)), (1, []))]

/-- **It is admissible at both entries**, as the canonical identity of an atom is. -/
theorem mistypedWire_admissible :
    ∀ c ∈ rootPlacement [.atom 0, .negAtom 1] 0, AdmissibleAt c.1 c.2 mistypedWire := by
  intro c hc
  have hap : Apart (Below ((0 : Nat), ([] : List Branch)))
      (Below ((1 : Nat), ([] : List Branch))) := apart_of_index (by decide)
  have hl : AdmissibleAt (.atom 0) (0, []) (etaWires (.atom 0) (0, []) (1, [])) :=
    admissibleAt_etaWires_left hap
  have hr : AdmissibleAt (Formula.atom 0).dual (1, []) (etaWires (.atom 0) (0, []) (1, [])) :=
    admissibleAt_etaWires_right hap
  have hc' : c = (.atom 0, (0, [])) ∨ c = (.negAtom 1, (1, [])) := by
    simpa [rootPlacement] using hc
  rcases hc' with rfl | rfl
  · exact hl
  · exact ⟨hr.complete, hr.rightSigns⟩

/-- **It is wire-shaped.** -/
theorem mistypedWire_wireShaped : WireShaped mistypedWire :=
  wireShaped_of_vehicle ⟨RawConstellation.PresentationEquiv.refl _⟩

/-- **It is not a member of `⊢ X₀, X₁^⊥`** (the model's `mistyped_rejected`). -/
theorem mistypedWire_not_mem : ¬ sequent [.atom 0, .negAtom 1] mistypedWire := fun h =>
  mistyped_rejected (u := (0, [])) (v := (1, [])) (by decide) (i := 0) (j := 1) (by decide) h

end Membership

/-! ## Wire shape -/

section Shape

/-- **A generic member is not wire-shaped**: the variables of each of its stars are distinct. -/
theorem generic_not_wireShaped {G : RawConstellation signature} {S : StableSite → Prop}
    {σ : StableSite → Bool} (hg : GenericSide G S σ) (hne : ∃ ℓ, S ℓ) : ¬ WireShaped G := by
  intro hw
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨k, p, v, h⟩ := hg.cover ℓ hℓ
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨b, ℓ₀, ℓ₁, x, rfl⟩ := hw k s hs
  have h₀ : G.rayRef k 0 = some (siteRay b ℓ₀ (.var x)) := by
    simp only [RawConstellation.rayRef, hs]
    rfl
  have h₁ : G.rayRef k 1 = some (siteRay (!b) ℓ₁ (.var x)) := by
    simp only [RawConstellation.rayRef, hs]
    rfl
  -- both are rays of the generic side, with one variable
  obtain ⟨m₀, v₀, e₀⟩ := hg.var h₀
  obtain ⟨m₁, v₁, e₁⟩ := hg.var h₁
  obtain ⟨-, rfl, hv₀⟩ := siteRay_inj e₀
  obtain ⟨-, rfl, hv₁⟩ := siteRay_inj e₁
  rw [e₀] at h₀
  rw [e₁, ← hv₁, hv₀] at h₁
  exact absurd (hg.distinct h₀ h₁) Nat.zero_ne_one

end Shape

/-! ## The three conditions are independent -/

section Independence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Membership**: the wire of `⊢ X₀, X₁^⊥` is admissible at every entry and wire-shaped; it is not
a member, so it is not definable; and the sequent has no derivation. -/
theorem membership_independent :
    (∀ c ∈ rootPlacement [.atom 0, .negAtom 1] 0, AdmissibleAt c.1 c.2 mistypedWire) ∧
      WireShaped mistypedWire ∧ ¬ sequent [.atom 0, .negAtom 1] mistypedWire ∧
      (¬ ∃ d : CutDerivation [.atom 0, .negAtom 1], PlainSiteEquivalent mistypedWire
        (d.interp hMGU (rootPlacement [.atom 0, .negAtom 1] 0))) ∧
      ∀ _ : CutDerivation [.atom 0, .negAtom 1], False :=
  ⟨mistypedWire_admissible, mistypedWire_wireShaped, mistypedWire_not_mem,
    fun h => mistypedWire_not_mem ((definable_iff_wireShaped hMGU _).mp h).1,
    no_cutDerivation_mistyped⟩

/-- **Admissibility**: the wire between the two leaves of `⊢ X₀^⊥ ⊗ X₀^⊥` is a member and
wire-shaped; it is not admissible, so it is not definable; and the sequent has no derivation. -/
theorem admissibility_independent :
    sequent [negAtomTensor] (oneLinkingVehicle negLeavesLinking) ∧
      WireShaped (oneLinkingVehicle negLeavesLinking) ∧
      (¬ ∀ c ∈ rootPlacement [negAtomTensor] 0,
        AdmissibleAt c.1 c.2 (oneLinkingVehicle negLeavesLinking)) ∧
      (¬ ∃ d : CutDerivation [negAtomTensor], PlainSiteEquivalent
        (oneLinkingVehicle negLeavesLinking)
        (d.interp hMGU (rootPlacement [negAtomTensor] 0))) ∧
      ∀ _ : CutDerivation [negAtomTensor], False :=
  ⟨negLeavesLinking_mem_sequent,
    wireShaped_of_vehicle ⟨RawConstellation.PresentationEquiv.refl _⟩,
    negLeavesLinking_not_admissible,
    fun h => negLeavesLinking_not_admissible ((definable_iff_wireShaped hMGU _).mp h).2.1,
    no_cutDerivation_negAtomTensor⟩

/-- **Wire shape**: every nonempty sequent has a member, admissible at every entry, that is not
wire-shaped and is not definable: the generic one. -/
theorem wireShape_independent {Γ : List Formula} (hne : Γ ≠ []) :
    ∃ Φ, sequent Γ Φ ∧ (∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) ∧ ¬ WireShaped Φ ∧
      ¬ ∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0)) := by
  have hap := rootPlacement_apart Γ 0
  have hne' : rootPlacement Γ 0 ≠ [] := fun h => hne (by
    have := map_fst_rootPlacement Γ 0
    rw [h] at this
    exact this.symm)
  obtain ⟨G, hm, hg⟩ := exists_generic_placed hne' hap
  have hsite : ∃ ℓ, placedSites (rootPlacement Γ 0) ℓ := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne'
    obtain ⟨ℓ, hℓ⟩ := SitePartition.formulaSites_nonempty c.1 c.2
    exact ⟨ℓ, c, hc, hℓ⟩
  have hw := generic_not_wireShaped hg hsite
  exact ⟨G, hm, fun c hc => admissibleAt_of_generic hap hg hc, hw,
    fun h => hw ((definable_iff_wireShaped hMGU G).mp h).2.2⟩

end Independence

end TranscendentalSyntax.MLL.LocalisedStellar
