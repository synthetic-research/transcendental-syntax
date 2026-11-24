import Probe.FrozenCutStages

/-!
# Probe (#58, C3), task C7: coherence of frozen cuts

Research probe, never merged. Under `hMGU`. The **frozen contraction** of `X` at the sites of `L`
(`frozenContraction`) is `freeze L (contracted hMGU X (siteColours L))`, and the **frozen cut** of
`X` and `Y` at `L` (`frozenCut`) is the frozen contraction of `X ⊎ Y`. Every equivalence here is of
presentations: a bijection of the stars and, for each star, a bijection of its rays and one renaming
of its variables.

**C7a, locality.** With no link across `X` and `Y` for the selection
(`RawConstellation.NoLinkAcross`),
- `contracted (X ⊎ Y) ≅ contracted X ⊎ contracted Y` (`contracted_disjointUnion`, the library's
  `rayInjectiveExecutionRaw_disjointUnion` through C1's `execution_presentationEquivalent`), and
- the same for the frozen contraction (`frozenContraction_disjointUnion`), as freezing distributes
  over the union, by an equality.

There is no hypothesis on locations, support, acyclicity or solvability. A constellation with no ray
with a colour of `L` is the special case that the contraction keeps as it is
(`frozenContraction_disjointUnion_right`, `_left`). The absence of links across is not enough to
keep `Y` as it is: `Y` is its own frozen contraction at `L` exactly when it has no ray with a colour
of `L` (`frozenContraction_equivalent_self_iff`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence

open SourceStellar
open TreeExecution
open FrozenCutStages

/-! ## C7a: locality of the contraction -/

section Locality

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {B : Bool → Nat → Prop}

/-- **Contracting respects presentations.** -/
theorem contracted_equivalent {R R' : RawConstellation σ} (h : R.PresentationEquivalent R') :
    (contracted hMGU R B).PresentationEquivalent (contracted hMGU R' B) := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := R) (B := B)
  obtain ⟨b⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := B) e
  obtain ⟨c⟩ := execution_presentationEquivalent hMGU (R := R') (B := B)
  exact ⟨(a.symm.trans b).trans c⟩

/-- **Contracting a constellation with no link changes nothing**, up to the choice of
presentation. -/
theorem contracted_of_unlinked {Y : RawConstellation σ} (h : DependencyEdge Y B → False) :
    (contracted hMGU Y B).PresentationEquivalent Y := by
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := Y) (B := B)
  exact ⟨a.symm.trans (rayInjectiveExecutionRaw_unlinked hMGU h)⟩

/-- **C7a, locality.** With no link across `X` and `Y`, contracting their union contracts each, up
to the choice of presentation. Nothing else is assumed. -/
theorem contracted_disjointUnion {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B) :
    (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
      ((contracted hMGU X B).disjointUnion (contracted hMGU Y B)) := by
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := X.disjointUnion Y) (B := B)
  obtain ⟨x⟩ := execution_presentationEquivalent hMGU (R := X) (B := B)
  obtain ⟨y⟩ := execution_presentationEquivalent hMGU (R := Y) (B := B)
  exact ⟨(a.symm.trans (rayInjectiveExecutionRaw_disjointUnion hMGU h)).trans (x.disjointUnion y)⟩

/-- **C7a, with a constellation that has no link**, across or of its own: it stays as it is. -/
theorem contracted_disjointUnion_of_unlinked {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B)
    (hY : DependencyEdge Y B → False) :
    (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
      ((contracted hMGU X B).disjointUnion Y) := by
  obtain ⟨e⟩ := contracted_disjointUnion hMGU h
  obtain ⟨y⟩ := contracted_of_unlinked hMGU hY
  exact ⟨e.trans ((RawConstellation.PresentationEquiv.refl _).disjointUnion y)⟩

end Locality

/-! ## Freezing -/

section Freezing

variable {L₁ L₂ : StableSite → Prop}

/-- **A colour of `L₁ ∪ L₂` is a colour of `L₁` or of `L₂`.** -/
theorem hasSelectedColour_siteOr {t : Term signature} :
    HasSelectedColour (siteColours (siteOr L₁ L₂)) t ↔
      HasSelectedColour (siteColours L₁) t ∨ HasSelectedColour (siteColours L₂) t := by
  have h : siteColours (siteOr L₁ L₂) = fun p f => siteColours L₁ p f ∨ siteColours L₂ p f := by
    funext p f
    refine propext ⟨?_, ?_⟩
    · rintro ⟨ℓ, hℓ | hℓ, e⟩
      · exact .inl ⟨ℓ, hℓ, e⟩
      · exact .inr ⟨ℓ, hℓ, e⟩
    · rintro (⟨ℓ, hℓ, e⟩ | ⟨ℓ, hℓ, e⟩)
      · exact ⟨ℓ, .inl hℓ, e⟩
      · exact ⟨ℓ, .inr hℓ, e⟩
  rw [h, hasSelectedColour_or]

/-- **No ray has a colour of no site.** -/
theorem not_hasSelectedColour_noSite {t : Term signature} :
    ¬ HasSelectedColour (siteColours fun _ => False) t := fun h =>
  not_hasSelectedColour_none (HasSelectedColour.mono (fun _ _ ⟨_, h, _⟩ => h) h)

theorem siteOr_comm (L₁ L₂ : StableSite → Prop) : siteOr L₁ L₂ = siteOr L₂ L₁ :=
  funext fun _ => propext Or.comm

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`**, ray by ray. -/
theorem freezeRay_freezeRay (t : Term signature) :
    freezeRay L₂ (freezeRay L₁ t) = freezeRay (siteOr L₁ L₂) t := by
  by_cases h₁ : HasSelectedColour (siteColours L₁) t
  · rw [freezeRay_of_not (not_hasSelectedColour_freezeRay h₁), freezeRay_of_sel h₁,
      freezeRay_of_sel (hasSelectedColour_siteOr.mpr (.inl h₁))]
  · rw [freezeRay_of_not h₁]
    by_cases h₂ : HasSelectedColour (siteColours L₂) t
    · rw [freezeRay_of_sel h₂, freezeRay_of_sel (hasSelectedColour_siteOr.mpr (.inr h₂))]
    · rw [freezeRay_of_not h₂,
        freezeRay_of_not fun h => (hasSelectedColour_siteOr.mp h).elim h₁ h₂]

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`.** -/
theorem freeze_freeze (Ψ : RawConstellation signature) :
    freeze L₂ (freeze L₁ Ψ) = freeze (siteOr L₁ L₂) Ψ := by
  funext i
  unfold freeze RawConstellation.mapRays
  cases Ψ i with
  | none => rfl
  | some s =>
      obtain ⟨n, f⟩ := s
      show (some ⟨n, fun k => freezeRay L₂ (freezeRay L₁ (f k))⟩ : Option (RawStar signature)) =
        some ⟨n, fun k => freezeRay (siteOr L₁ L₂) (f k)⟩
      congr 2
      funext k
      exact freezeRay_freezeRay (f k)

/-- A ray of a frozen constellation is a ray, frozen. -/
theorem freeze_ray {L : StableSite → Prop} {Ψ : RawConstellation signature} {k p : Nat}
    {y : Term signature} (h : (freeze L Ψ).rayRef k p = some y) :
    ∃ x, Ψ.rayRef k p = some x ∧ y = freezeRay L x := by
  have hr : (Ψ.rayRef k p).map (freezeRay L) = some y := (rayRef_mapRays _ _ _ _).symm.trans h
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨x, hx, he.symm⟩

/-- A frozen ray, at its place. -/
theorem freeze_rayRef {L : StableSite → Prop} {Ψ : RawConstellation signature} {k p : Nat}
    {x : Term signature} (h : Ψ.rayRef k p = some x) :
    (freeze L Ψ).rayRef k p = some (freezeRay L x) :=
  (rayRef_mapRays _ _ _ _).trans (by rw [h]; rfl)

/-- **A frozen constellation has no ray with a colour of the frozen sites.** -/
theorem noSelectedRay_freeze (L : StableSite → Prop) (Ψ : RawConstellation signature) :
    (freeze L Ψ).NoSelectedRay (siteColours L) := by
  intro j s hs
  obtain ⟨x, -, hx⟩ := freeze_ray s.rayRef_eq
  rw [hx] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not hL] at hs
    exact hL hs

/-- **Freezing adds no ray with a selected colour.** -/
theorem noSelectedRay_freeze_of {B : Bool → Nat → Prop} {L : StableSite → Prop}
    {Ψ : RawConstellation signature} (h : Ψ.NoSelectedRay B) : (freeze L Ψ).NoSelectedRay B := by
  intro j s hs
  obtain ⟨x, hx, he⟩ := freeze_ray s.rayRef_eq
  rw [he] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not hL] at hs
    exact NoSelectedRay.rayRef h hx hs

/-- **Freezing changes nothing when there is nothing to freeze.** -/
theorem freeze_eq_self {L : StableSite → Prop} {Ψ : RawConstellation signature}
    (h : Ψ.NoSelectedRay (siteColours L)) : freeze L Ψ = Ψ :=
  TreeExecution.mapRays_eq_self fun _ _ _ hx => freezeRay_of_not (NoSelectedRay.rayRef h hx)

/-- **Having no ray with a selected colour respects presentations.** -/
theorem noSelectedRay_of_equivalent {σ : Signature} {B : Bool → Nat → Prop}
    {Φ Φ' : RawConstellation σ} (h : Φ.PresentationEquivalent Φ') (hΦ : Φ.NoSelectedRay B) :
    Φ'.NoSelectedRay B := by
  obtain ⟨e⟩ := h
  intro j s hs
  refine hΦ (e.symm.ray s) ?_
  rw [e.symm.ray_value s]
  exact (hasSelectedColour_rename B _ _).mpr hs

/-- **Contracting adds no ray with a selected colour**: its rays are plain instances of rays. -/
theorem noSelectedRay_contracted
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {B B' : Bool → Nat → Prop} {X : RawConstellation signature} (h : X.NoSelectedRay B') :
    (contracted hMGU X B).NoSelectedRay B' := by
  intro j s hs
  obtain ⟨x, α, hα, hx, he⟩ := freeRay_rayRef_of_contracted hMGU s.rayRef_eq
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  refine NoSelectedRay.rayRef h (rayRef_portRef d q) (HasSelectedColour.of_subst_plain hα ?_)
  rw [← he]
  exact hs

end Freezing

/-! ## The frozen contraction, the frozen cut, and C7a for them -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L K K' : StableSite → Prop} {X Y : RawConstellation signature}

/-- **The frozen contraction** of `X` at the sites of `L`: contracted for their colours, and frozen
at them. -/
noncomputable abbrev frozenContraction (L : StableSite → Prop) (X : RawConstellation signature) :
    RawConstellation signature :=
  freeze L (contracted hMGU X (siteColours L))

/-- **The frozen cut** of `X` and `Y` at the interface `L`: the frozen contraction of `X ⊎ Y`. -/
noncomputable abbrev frozenCut (L : StableSite → Prop) (X Y : RawConstellation signature) :
    RawConstellation signature :=
  frozenContraction hMGU L (X.disjointUnion Y)

/-- **The frozen contraction respects presentations.** -/
theorem frozenContraction_equivalent {X' : RawConstellation signature}
    (h : X.PresentationEquivalent X') :
    (frozenContraction hMGU L X).PresentationEquivalent (frozenContraction hMGU L X') := by
  obtain ⟨e⟩ := contracted_equivalent hMGU (B := siteColours L) h
  exact ⟨FrozenCutChecks.freeze_equiv L e⟩

/-- **C7a, locality of the frozen contraction**: with no link across `X` and `Y` for the colours of
`L`, the frozen contraction of their union is the union of their frozen contractions. -/
theorem frozenContraction_disjointUnion (h : X.NoLinkAcross Y (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e⟩ := contracted_disjointUnion hMGU h
  have e' := FrozenCutChecks.freeze_equiv L e
  rw [show freeze L ((contracted hMGU X (siteColours L)).disjointUnion
      (contracted hMGU Y (siteColours L))) = (frozenContraction hMGU L X).disjointUnion
      (frozenContraction hMGU L Y) from mapRays_disjointUnion _ _ _] at e'
  exact ⟨e'⟩

/-- **A constellation is its own frozen contraction at `L`, up to the choice of presentation,
exactly when it has no ray with a colour of `L`**: a ray of such a colour is consumed or frozen. -/
theorem frozenContraction_equivalent_self_iff :
    (frozenContraction hMGU L Y).PresentationEquivalent Y ↔ Y.NoSelectedRay (siteColours L) := by
  refine ⟨fun h => noSelectedRay_of_equivalent h (noSelectedRay_freeze L _), fun h => ?_⟩
  obtain ⟨e⟩ := contracted_of_unlinked hMGU (B := siteColours L) h.no_dependencyEdge
  have e' := FrozenCutChecks.freeze_equiv L e
  rw [freeze_eq_self h] at e'
  exact ⟨e'⟩

/-- **C7a, with `Y` without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_right (hY : Y.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion Y) := by
  obtain ⟨e⟩ := frozenContraction_disjointUnion hMGU (X := X) hY.noLinkAcross
  obtain ⟨y⟩ := (frozenContraction_equivalent_self_iff hMGU).mpr hY
  exact ⟨e.trans ((RawConstellation.PresentationEquiv.refl _).disjointUnion y)⟩

/-- **C7a, with `X` without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_left (hX : X.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      (X.disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e⟩ := frozenContraction_disjointUnion hMGU (X := X) (Y := Y) (L := L)
    fun r _ => ⟨fun hd => hX r hd.1, fun hd => hX r hd.2.1⟩
  obtain ⟨x⟩ := (frozenContraction_equivalent_self_iff hMGU).mpr hX
  exact ⟨e.trans (x.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩

/-- **Sites at which `X` has no ray change nothing.** -/
theorem frozenContraction_siteOr_right (h : X.NoSelectedRay (siteColours K')) :
    (frozenContraction hMGU (siteOr K K') X).PresentationEquivalent
      (frozenContraction hMGU K X) := by
  have hcol : ∀ {t : Term signature}, ¬ HasSelectedColour (siteColours K') t →
      (HasSelectedColour (siteColours (siteOr K K')) t ↔ HasSelectedColour (siteColours K) t) :=
    fun ht => hasSelectedColour_siteOr.trans (or_iff_left ht)
  have hsame : X.SameLinks (siteColours (siteOr K K')) (siteColours K) := fun r s =>
    ⟨fun hd => ⟨(hcol (h r)).mp hd.1, (hcol (h s)).mp hd.2.1, hd.2.2⟩,
      fun hd => ⟨(hcol (h r)).mpr hd.1, (hcol (h s)).mpr hd.2.1, hd.2.2⟩⟩
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := X) (B := siteColours (siteOr K K'))
  obtain ⟨b⟩ := execution_presentationEquivalent hMGU (R := X) (B := siteColours K)
  have e := FrozenCutChecks.freeze_equiv (siteOr K K')
    ((a.symm.trans (rayInjectiveExecutionRaw_reselect hMGU hsame)).trans b)
  rw [← freeze_freeze (contracted hMGU X (siteColours K)),
    freeze_eq_self (noSelectedRay_freeze_of (noSelectedRay_contracted hMGU h))] at e
  exact ⟨e⟩

theorem frozenContraction_siteOr_left (h : X.NoSelectedRay (siteColours K)) :
    (frozenContraction hMGU (siteOr K K') X).PresentationEquivalent
      (frozenContraction hMGU K' X) := by
  rw [siteOr_comm]
  exact frozenContraction_siteOr_right hMGU h

end Frozen

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence
