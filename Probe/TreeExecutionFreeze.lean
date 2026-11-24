import Probe.TreeExecutionReflection

/-!
# Probe (#58, C3, track C), task C4: freezing

Research probe, never merged. The contracted constellation `Ψ` (and `Ex_{B₁}(R)`) keeps the free
rays of `R` with a colour of `L₁`; they have no partner beside any `u` without such rays
(`leftover_noPartner`). Freezing colour-erases them, so that `Ψ` is located at the remaining sites.

- **(a) The freezing** (`freezeRay`, `freeze`): every ray with a colour in `siteColours L₁` is
  replaced by its colour-erased term (`Term.underlying`, as the library's `eraseUnlinked` does),
  through the library's `RawConstellation.mapRays`. It depends on `L₁` and `Ψ` only.
- **(b) A link-for-link correspondence** (`freeze_linkCorrespondence`, from
  `linkCorrespondence_freeze` and `freeze_disjointUnion`): if
  no ray of `Ψ ⊎ u` with a colour of `L₁` has a partner, and `u` has no such ray, then `Ψ ⊎ u` and
  `(freeze L₁ Ψ) ⊎ u` correspond link for link (`RawConstellation.LinkCorrespondence`); so at most
  one partner, finitely many classes, exactly one class, acyclicity and connectivity hold for one
  exactly when they hold for the other (`freeze_transfer`, through
  `RayInjectiveCorrectSaturatedDiagram.acrossBijection` and the library's transports).
- **(c) Location** (`freeze_located`): if `Ψ` is located at `sitesUnion L₁ L₂₃`, `freeze L₁ Ψ` is
  located at `L₂₃`: its rays at sites of `L₁` become plain padding.
- **(d) The instance for the assembly** (`freeze_contracted`, `freeze_execution`): with `R` located
  at `sitesUnion L₁ L₂₃`, `L₁` and `L₂₃` apart, and `u` located at `L₂₃`, the five properties
  transfer between `(freeze L₁ Ψ) ⊎ u` and `Ψ ⊎ u`, for `Ψ = contracted hMGU R (siteColours L₁)` and
  for `Ψ = rayInjectiveExecutionRaw hMGU R (siteColours L₁)`, and `freeze L₁ Ψ` is located at
  `L₂₃`.
- **(e) The linear base of `freeze L₁ Ψ` alone** (`freeze_linear`, `freeze_universe`,
  `freeze_contracted_universe`): under the hypothesis that `Ψ` alone has no link, with bounded
  support (which the contracted constellation of a solvable forest has,
  `contracted_supportBelow`), `freeze L₁ Ψ` is in the linear base, and in `𝒰ᵒ_{L₂₃}`. That `Ψ`
  alone has no link is a fact of the model (a member's own rays at a site do not link, by the
  generic tests) that this probe does not derive.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

/-! ## Mapping rays, by reference -/

section MapRays

variable {σ : Signature}

theorem rayRef_mapRays (f : Term σ → Term σ) (Φ : RawConstellation σ) (i p : Nat) :
    (Φ.mapRays f).rayRef i p = (Φ.rayRef i p).map f := by
  unfold RawConstellation.rayRef RawConstellation.mapRays
  cases Φ i with
  | none => rfl
  | some s =>
      show (if h : p < s.1 then some (f (s.2 ⟨p, h⟩)) else none) =
        (if h : p < s.1 then some (s.2 ⟨p, h⟩) else none).map f
      split <;> rfl

theorem mapRays_disjointUnion (f : Term σ → Term σ) (Φ Ψ : RawConstellation σ) :
    (Φ.disjointUnion Ψ).mapRays f = (Φ.mapRays f).disjointUnion (Ψ.mapRays f) := by
  funext k
  unfold RawConstellation.mapRays RawConstellation.disjointUnion
  split <;> rfl

/-- **Mapping rays that `f` fixes changes nothing.** -/
theorem mapRays_eq_self {f : Term σ → Term σ} {Φ : RawConstellation σ}
    (h : ∀ (i p : Nat) (x : Term σ), Φ.rayRef i p = some x → f x = x) : Φ.mapRays f = Φ := by
  funext i
  unfold RawConstellation.mapRays
  cases hΦ : Φ i with
  | none => rfl
  | some s =>
      obtain ⟨n, g⟩ := s
      show some (⟨n, fun k => f (g k)⟩ : RawStar σ) = some ⟨n, g⟩
      congr 2
      funext k
      exact h i k.val (g k) (IndexedRay.rayRef_eq ⟨n, g, hΦ, k⟩)

theorem isSome_mapRays (f : Term σ → Term σ) (Φ : RawConstellation σ) (i : Nat) :
    ((Φ.mapRays f) i).isSome = (Φ i).isSome := by
  unfold RawConstellation.mapRays
  rw [Option.isSome_map]

end MapRays

/-! ## (a) The freezing -/

section Freezing

variable {L₁ : StableSite → Prop}

open Classical in
/-- **Freezing a ray**: colour-erased if it has a colour of `L₁`, unchanged otherwise. -/
noncomputable def freezeRay (L₁ : StableSite → Prop) (t : Term signature) : Term signature :=
  if HasSelectedColour (siteColours L₁) t then Term.underlying t else t

/-- **(a) The freezing of `Ψ` at `L₁`**: every ray with a colour of `L₁` colour-erased. -/
noncomputable def freeze (L₁ : StableSite → Prop) (Ψ : RawConstellation signature) :
    RawConstellation signature :=
  Ψ.mapRays (freezeRay L₁)

theorem freezeRay_of_not {t : Term signature} (h : ¬ HasSelectedColour (siteColours L₁) t) :
    freezeRay L₁ t = t := by
  unfold freezeRay
  rw [ite_eq_right h]

theorem freezeRay_of_sel {t : Term signature} (h : HasSelectedColour (siteColours L₁) t) :
    freezeRay L₁ t = Term.underlying t := by
  unfold freezeRay
  rw [ite_eq_left h]

/-- **Freezing keeps the colour-erased term.** -/
theorem underlying_freezeRay (t : Term signature) :
    Term.underlying (freezeRay L₁ t) = Term.underlying t := by
  unfold freezeRay
  split
  · exact (PlainTerm.underlying_is_plain t).underlying_eq
  · rfl

/-- **A frozen ray of `L₁` has no colour of any selection.** -/
theorem not_hasSelectedColour_freezeRay {S : Bool → Nat → Prop} {t : Term signature}
    (h : HasSelectedColour (siteColours L₁) t) : ¬ HasSelectedColour S (freezeRay L₁ t) := by
  rw [freezeRay_of_sel h]
  exact PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t)

end Freezing

/-! ## (b) A link-for-link correspondence -/

section Correspondence

variable {L₁ : StableSite → Prop}

/-- **(b) Freezing is a link-for-link correspondence when the rays it erases have no partner**:
an erased ray has no colour, so no partner, and had none; the other rays stay; and erasure keeps
the colour-erased terms, so the link solutions. -/
theorem linkCorrespondence_freeze {S : Bool → Nat → Prop} {Φ : RawConstellation signature}
    (hno : ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j),
      HasSelectedColour (siteColours L₁) r.value → ¬ Dual S r.value s.value) :
    Φ.LinkCorrespondence (Φ.mapRays (freezeRay L₁)) S S where
  shape := RawConstellation.mapRays_shape _ Φ
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    by_cases hrB : HasSelectedColour (siteColours L₁) r.value
    · exact ⟨fun hd => absurd hd (hno r s hrB),
        fun hd => absurd hd.1 (not_hasSelectedColour_freezeRay hrB)⟩
    · by_cases hsB : HasSelectedColour (siteColours L₁) s.value
      · exact ⟨fun hd => absurd hd.symm (hno s r hsB),
          fun hd => absurd hd.2.1 (not_hasSelectedColour_freezeRay hsB)⟩
      · rw [freezeRay_of_not hrB, freezeRay_of_not hsB]
  solutions r s r' s' hr hs _ := SameLinkSolutions.of_underlying
    (by rw [RawConstellation.mapRays_value r' r hr.symm, underlying_freezeRay])
    (by rw [RawConstellation.mapRays_value s' s hs.symm, underlying_freezeRay])

/-- **Freezing `Ψ` beside `u` is freezing `Ψ ⊎ u`**, when `u` has no ray of `L₁`. -/
theorem freeze_disjointUnion {Ψ u : RawConstellation signature}
    (hu₁ : u.NoSelectedRay (siteColours L₁)) :
    (Ψ.disjointUnion u).mapRays (freezeRay L₁) = (freeze L₁ Ψ).disjointUnion u := by
  rw [mapRays_disjointUnion, mapRays_eq_self (Φ := u) fun _ _ _ hx =>
    freezeRay_of_not (NoSelectedRay.rayRef hu₁ hx)]
  rfl

/-- **(b) `Ψ ⊎ u` and `(freeze L₁ Ψ) ⊎ u` correspond link for link**, when no ray of `Ψ ⊎ u` with
a colour of `L₁` has a partner there, and `u` has no such ray. Their correct saturated classes then
correspond one to one (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`). -/
theorem freeze_linkCorrespondence {Ψ u : RawConstellation signature}
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hno : ∀ {i j : Nat} (r : IndexedRay (Ψ.disjointUnion u) i) (s : IndexedRay (Ψ.disjointUnion u) j),
      HasSelectedColour (siteColours L₁) r.value → ¬ Dual selectStable r.value s.value) :
    (Ψ.disjointUnion u).LinkCorrespondence ((freeze L₁ Ψ).disjointUnion u) selectStable
      selectStable := by
  have h := linkCorrespondence_freeze (L₁ := L₁) hno
  rwa [freeze_disjointUnion hu₁] at h

/-- **Reach is carried by a link-for-link correspondence.** -/
theorem LinkCorrespondence.linkReach {σ : Signature} {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' S S') {i j : Nat}
    (hr : R.LinkReach S i j) : R'.LinkReach S' i j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact ih.tail ⟨r.across h.shape, s.across h.shape, (h.dual_iff r s _ _ rfl rfl).mp hd⟩

/-- **Connectivity is carried by a link-for-link correspondence.** -/
theorem LinkCorrespondence.connected {σ : Signature} {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' S S')
    (hc : ∀ o o' : R.Occurrence, R.LinkReach S o.val o'.val) :
    ∀ o o' : R'.Occurrence, R'.LinkReach S' o.val o'.val := fun o o' =>
  LinkCorrespondence.linkReach h
    (hc ⟨o.val, RawConstellation.occurs_of_shape h.symm.shape o.property⟩
      ⟨o'.val, RawConstellation.occurs_of_shape h.symm.shape o'.property⟩)

/-- **The five properties hold on both sides of a link-for-link correspondence**, or on
neither. -/
theorem LinkCorrespondence.transfer {σ : Signature} {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' S S') :
    (R'.AtMostOnePartner S' ↔ R.AtMostOnePartner S) ∧
      (R'.FiniteClasses S' ↔ R.FiniteClasses S) ∧
      (R'.SingleClass S' ↔ R.SingleClass S) ∧
      (DependencyAcyclic R' S' ↔ DependencyAcyclic R S) ∧
      ((∀ o o' : R'.Occurrence, R'.LinkReach S' o.val o'.val) ↔
        ∀ o o' : R.Occurrence, R.LinkReach S o.val o'.val) :=
  ⟨⟨h.symm.atMostOnePartner, h.atMostOnePartner⟩, ⟨h.symm.finiteClasses, h.finiteClasses⟩,
    ⟨h.symm.singleClass, h.singleClass⟩,
    ⟨DependencyAcyclic.of_linkCorrespondence h, DependencyAcyclic.of_linkCorrespondence h.symm⟩,
    ⟨LinkCorrespondence.connected h.symm, LinkCorrespondence.connected h⟩⟩

/-- **(b) The five properties transfer between `(freeze L₁ Ψ) ⊎ u` and `Ψ ⊎ u`**, when no ray of
`Ψ ⊎ u` with a colour of `L₁` has a partner there, and `u` has no such ray. -/
theorem freeze_transfer {Ψ u : RawConstellation signature} (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hno : ∀ {i j : Nat} (r : IndexedRay (Ψ.disjointUnion u) i) (s : IndexedRay (Ψ.disjointUnion u) j),
      HasSelectedColour (siteColours L₁) r.value → ¬ Dual selectStable r.value s.value) :
    (((freeze L₁ Ψ).disjointUnion u).AtMostOnePartner selectStable ↔
        (Ψ.disjointUnion u).AtMostOnePartner selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).FiniteClasses selectStable ↔
        (Ψ.disjointUnion u).FiniteClasses selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).SingleClass selectStable ↔
        (Ψ.disjointUnion u).SingleClass selectStable) ∧
      (DependencyAcyclic ((freeze L₁ Ψ).disjointUnion u) selectStable ↔
        DependencyAcyclic (Ψ.disjointUnion u) selectStable) ∧
      ((∀ o o' : ((freeze L₁ Ψ).disjointUnion u).Occurrence,
          ((freeze L₁ Ψ).disjointUnion u).LinkReach selectStable o.val o'.val) ↔
        ∀ o o' : (Ψ.disjointUnion u).Occurrence,
          (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val) := by
  exact LinkCorrespondence.transfer (freeze_linkCorrespondence hu₁ hno)

end Correspondence

/-! ## (c) Location -/

section Location

variable {L₁ L₂₃ : StableSite → Prop}

/-- **(c) Frozen at `L₁`, a constellation located at `L₁ ∪ L₂₃` is located at `L₂₃`**: a ray at a
site of `L₁` has a colour of `L₁` and becomes plain padding, which `LocatedRay` admits; the other
rays stay, at sites of `L₂₃`, or as padding. -/
theorem freeze_located {Ψ : RawConstellation signature} (hΨ : Located (sitesUnion L₁ L₂₃) Ψ) :
    Located L₂₃ (freeze L₁ Ψ) := by
  intro k p y hy
  unfold freeze at hy
  rw [rayRef_mapRays] at hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  rcases hΨ _ _ _ hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · by_cases h₁ : L₁ ℓ
    · rw [freezeRay_of_sel ((hasSelectedColour_siteRay ht).mpr h₁)]
      exact .inr (PlainTerm.underlying_is_plain _)
    · rw [freezeRay_of_not (fun h => h₁ ((hasSelectedColour_siteRay ht).mp h))]
      exact .inl ⟨b, ℓ, t, hℓ.resolve_left h₁, ht, rfl⟩
  · rw [freezeRay_of_not (PlainTerm.not_hasSelectedColour hp)]
    exact .inr hp

/-- **A constellation located at sites apart from `L₁` has no ray of `L₁`.** -/
theorem noSelectedRay_of_apart (hap : Apart L₁ L₂₃) {u : RawConstellation signature}
    (hu : Located L₂₃ u) : u.NoSelectedRay (siteColours L₁) := by
  intro j s hs
  rcases hu _ _ _ s.rayRef_eq with ⟨b, ℓ, t, hℓ, ht, he⟩ | hp
  · rw [he] at hs
    exact hap ℓ ((hasSelectedColour_siteRay ht).mp hs) hℓ
  · exact PlainTerm.not_hasSelectedColour hp hs

end Location

/-! ## (d) The instance for the assembly -/

section Instance

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂₃ : StableSite → Prop} {R u : RawConstellation signature}

/-- **(d) For the contracted constellation `Ψ`**: with `R` located at `sitesUnion L₁ L₂₃`, `L₁`
and `L₂₃` apart, and `u` located at `L₂₃`, the five properties transfer between
`(freeze L₁ Ψ) ⊎ u` and `Ψ ⊎ u`, and `freeze L₁ Ψ` is located at `L₂₃`. No tree hypothesis is
needed: the leftover rays of `L₁` never have a partner (`leftover_noPartner`). -/
theorem freeze_contracted (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    (hu : Located L₂₃ u) :
    let Ψ := contracted hMGU R (siteColours L₁)
    ((((freeze L₁ Ψ).disjointUnion u).AtMostOnePartner selectStable ↔
        (Ψ.disjointUnion u).AtMostOnePartner selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).FiniteClasses selectStable ↔
        (Ψ.disjointUnion u).FiniteClasses selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).SingleClass selectStable ↔
        (Ψ.disjointUnion u).SingleClass selectStable) ∧
      (DependencyAcyclic ((freeze L₁ Ψ).disjointUnion u) selectStable ↔
        DependencyAcyclic (Ψ.disjointUnion u) selectStable) ∧
      ((∀ o o' : ((freeze L₁ Ψ).disjointUnion u).Occurrence,
          ((freeze L₁ Ψ).disjointUnion u).LinkReach selectStable o.val o'.val) ↔
        ∀ o o' : (Ψ.disjointUnion u).Occurrence,
          (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val)) ∧
      Located L₂₃ (freeze L₁ Ψ) := by
  intro Ψ
  have hu₁ : u.NoSelectedRay (siteColours L₁) := noSelectedRay_of_apart hap hu
  refine ⟨freeze_transfer hu₁ fun r s hr => ?_, freeze_located (contracted_located hMGU hR)⟩
  exact leftover_noPartner hMGU hR hu hu₁ (a := (_, r.index.val)) (b := (_, s.index.val))
    r.rayRef_eq s.rayRef_eq hr

/-- **(d) For `Ex_{B₁}(R)` itself**, under the same hypotheses. -/
theorem freeze_execution (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    (hu : Located L₂₃ u) :
    let Ψ := rayInjectiveExecutionRaw hMGU R (siteColours L₁)
    ((((freeze L₁ Ψ).disjointUnion u).AtMostOnePartner selectStable ↔
        (Ψ.disjointUnion u).AtMostOnePartner selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).FiniteClasses selectStable ↔
        (Ψ.disjointUnion u).FiniteClasses selectStable) ∧
      (((freeze L₁ Ψ).disjointUnion u).SingleClass selectStable ↔
        (Ψ.disjointUnion u).SingleClass selectStable) ∧
      (DependencyAcyclic ((freeze L₁ Ψ).disjointUnion u) selectStable ↔
        DependencyAcyclic (Ψ.disjointUnion u) selectStable) ∧
      ((∀ o o' : ((freeze L₁ Ψ).disjointUnion u).Occurrence,
          ((freeze L₁ Ψ).disjointUnion u).LinkReach selectStable o.val o'.val) ↔
        ∀ o o' : (Ψ.disjointUnion u).Occurrence,
          (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val)) ∧
      Located L₂₃ (freeze L₁ Ψ) := by
  intro Ψ
  have hu₁ : u.NoSelectedRay (siteColours L₁) := noSelectedRay_of_apart hap hu
  obtain ⟨e⟩ := execution_presentationEquivalent hMGU (R := R) (B := siteColours L₁)
  exact ⟨freeze_transfer hu₁ fun r s hr => execution_leftover_noPartner hMGU hR hu hu₁ r s hr,
    freeze_located (Located.of_presentationEquiv e.symm (contracted_located hMGU hR))⟩

end Instance

/-! ## (e) The linear base of the frozen constellation alone -/

section Linear

variable {L₁ L₂₃ : StableSite → Prop}

/-- **Freezing adds no link**: a link of the frozen constellation is between rays it keeps. -/
theorem freeze_noLink {Ψ : RawConstellation signature}
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    ∀ (a b : Nat × Nat) (v w : Term signature), (freeze L₁ Ψ).rayRef a.1 a.2 = some v →
      (freeze L₁ Ψ).rayRef b.1 b.2 = some w → ¬ Dual selectStable v w := by
  intro a b v w ha hb hd
  unfold freeze at ha hb
  rw [rayRef_mapRays] at ha hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hxB : ¬ HasSelectedColour (siteColours L₁) x := fun h =>
    not_hasSelectedColour_freezeRay h hd.1
  have hyB : ¬ HasSelectedColour (siteColours L₁) y := fun h =>
    not_hasSelectedColour_freezeRay h hd.2.1
  rw [freezeRay_of_not hxB, freezeRay_of_not hyB] at hd
  exact hno a b x y hx hy hd

/-- **(e) The frozen constellation alone is in the linear base** (bounded support, at most one
partner, finitely many classes), when `Ψ` has bounded support and no link of its own. -/
theorem freeze_linear {Ψ : RawConstellation signature} {N : Nat} (hN : Ψ.SupportBelow N)
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    LinearConstellations selectStable (freeze L₁ Ψ) :=
  RawConstellation.linearConstellations_of_noLink (freeze_noLink hno)
    (fun i hi => hN i (by rwa [freeze, isSome_mapRays] at hi))

/-- **(e) So it is in `𝒰ᵒ_{L₂₃}`**, when `Ψ` is located at `sitesUnion L₁ L₂₃`. -/
theorem freeze_universe {Ψ : RawConstellation signature} {N : Nat} (hN : Ψ.SupportBelow N)
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w)
    (hΨ : Located (sitesUnion L₁ L₂₃) Ψ) : Universe L₂₃ (freeze L₁ Ψ) :=
  ⟨freeze_linear hN hno, freeze_located hΨ⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The contracted constellation of a solvable forest has bounded support**: one star per class,
finitely many. -/
theorem contracted_supportBelow {B : Bool → Nat → Prop} {R : RawConstellation signature} {N : Nat}
    (H : SolvableForest R B N) : ∃ M, (contracted hMGU R B).SupportBelow M := by
  obtain ⟨κ, hκ⟩ := H.solvable
  obtain ⟨l, hl⟩ := RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions
    H.support H.partner hκ H.acyclic
  exact ⟨_, supportBelow_ofFamily hl⟩

/-- **(e) For the contracted constellation of a solvable forest located at `sitesUnion L₁ L₂₃`**:
if it has no link of its own, its freezing at `L₁` is in `𝒰ᵒ_{L₂₃}`. -/
theorem freeze_contracted_universe {R : RawConstellation signature} {N : Nat}
    (H : SolvableForest R (siteColours L₁) N) (hR : Located (sitesUnion L₁ L₂₃) R)
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature),
      (contracted hMGU R (siteColours L₁)).rayRef a.1 a.2 = some v →
      (contracted hMGU R (siteColours L₁)).rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    Universe L₂₃ (freeze L₁ (contracted hMGU R (siteColours L₁))) :=
  let ⟨_, hM⟩ := contracted_supportBelow hMGU H
  freeze_universe hM hno (contracted_located hMGU hR)

end Linear

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
