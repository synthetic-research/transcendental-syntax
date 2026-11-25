import Experiments.LocalisedStellar.FrozenCut
import TranscendentalSyntax.ExecutionUnion

/-!
# The localised stellar model: locality of the contraction

With no link across two constellations, contracting their union contracts each of them, and
contracting and freezing it contracts and freezes each of them, in the localised stellar model ((V0)
in #58, C3). Like the rest of the model, this is an experimental alternative in the blueprint's
sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Locality* (`contracted_disjointUnion`), over any signature and any selection: with no link across
  `X` and `Y`, contracting their union contracts each, up to presentation. Nothing else is assumed:
  no location, support, acyclicity or solvability.
  ```lean
  theorem contracted_disjointUnion
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
      {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B) :
      (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
        ((contracted hMGU X B).disjointUnion (contracted hMGU Y B))
  ```
  A constellation with no link is contracted to itself (`contracted_of_unlinked`), and contracting
  respects presentations (`contracted_congr`).
- *Freezing.* Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂` (`freeze_freeze`), an equality. A
  constellation frozen at `L` has no ray with a colour of `L` (`noSelectedRay_freeze`), and when
  there is none, freezing changes nothing (`freeze_of_noSelectedRay`). Freezing and contracting add
  no ray with a selected colour (`noSelectedRay_freeze_of`, `noSelectedRay_contracted`).
- *The frozen contraction.* It respects presentations, as the frozen cut does in both arguments
  (`frozenContraction_congr`, `frozenCut_congr`), and it is local
  (`frozenContraction_disjointUnion`). A constellation is its own frozen contraction at `L`, up to
  presentation, exactly when it has no ray with a colour of `L`
  (`frozenContraction_equiv_self_iff`). That it has no link for `L` is not enough: a ray there
  without partner is frozen. A side without rays at `L` stays as it is
  (`frozenContraction_disjointUnion_right`, `frozenContraction_disjointUnion_left`), and sites where
  there is no ray change nothing (`frozenContraction_sitesUnion`, on either side of the union,
  `frozenContraction_sitesUnion_left`).
- *A frozen cut with a bystander* (`frozenCut_bystander`): a union whose second part has no ray at
  the interface is cut as its first part is, beside the second, up to presentation.

Every equivalence is of presentations (`RawConstellation.PresentationEquivalent`): a bijection of
the stars and, for each star, a bijection of its rays and one permutation of the variables.

**The proof** (#58 issuecomment-7130001595, its C7a). The main library executes a union with no link
across side by side (`rayInjectiveExecutionRaw_disjointUnion`), and the contracted constellation
presents the execution (`execution_equiv_contracted`). Freezing respects presentations
(`freeze_presentationEquiv`), and acts ray by ray.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction.
- Item 2 [H4]: the colours of sites, in what is frozen.
Items 4–10 are not used, and item 3 (the selection) is an arbitrary one, or the colours of some
sites.

**Changes from the research proofs.** The statements are those of the probe, with
`contracted_congr`, `frozenContraction_congr` and `frozenContraction_equiv_self_iff` its
`contracted_equivalent`, `frozenContraction_equivalent` and `frozenContraction_equivalent_self_iff`,
`frozenContraction_sitesUnion` and `frozenContraction_sitesUnion_left` its
`frozenContraction_siteOr_right` and `frozenContraction_siteOr_left`, and `noSelectedRay_congr` and
`freeze_of_noSelectedRay` its `noSelectedRay_of_equivalent` and `freeze_eq_self`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** Two frozen cuts, in `LocalisedStellar.CutCoherence`. The example that a side with no
link across need not stay as it is, which bounds the last facts, is `left_needs_noSelectedRay` (on
`frozenCut_left`), in `LocalisedStellar.ContractionCounterexamples`. Statements of the research
probes `Probe/FrozenCutCoherence.lean` (its locality and its facts on freezing),
`Probe/WiredAssoc.lean` (its `frozenCut_congr`) and `Probe/ArrowNormalisationLaws.lean` (its
`frozenCut_bystander`), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Locality of the contraction -/

section Locality

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {B : Bool → Nat → Prop}

/-- **Contracting respects presentations.** -/
theorem contracted_congr {R R' : RawConstellation σ} (h : R.PresentationEquivalent R') :
    (contracted hMGU R B).PresentationEquivalent (contracted hMGU R' B) := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := R) (B := B)
  obtain ⟨b⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := B) e
  obtain ⟨c⟩ := execution_equiv_contracted hMGU (R := R') (B := B)
  exact ⟨(a.symm.trans b).trans c⟩

/-- **Contracting a constellation with no link changes nothing**, up to the choice of
presentation. -/
theorem contracted_of_unlinked {Y : RawConstellation σ} (h : DependencyEdge Y B → False) :
    (contracted hMGU Y B).PresentationEquivalent Y := by
  obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := Y) (B := B)
  exact ⟨a.symm.trans (rayInjectiveExecutionRaw_unlinked hMGU h)⟩

/-- **Locality.** With no link across `X` and `Y`, contracting their union contracts each, up to the
choice of presentation. Nothing else is assumed. -/
theorem contracted_disjointUnion {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B) :
    (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
      ((contracted hMGU X B).disjointUnion (contracted hMGU Y B)) := by
  obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := X.disjointUnion Y) (B := B)
  obtain ⟨x⟩ := execution_equiv_contracted hMGU (R := X) (B := B)
  obtain ⟨y⟩ := execution_equiv_contracted hMGU (R := Y) (B := B)
  exact ⟨(a.symm.trans (rayInjectiveExecutionRaw_disjointUnion hMGU h)).trans (x.disjointUnion y)⟩

end Locality

/-! ## Freezing: twice, and nothing to freeze -/

section Freezing

variable {L L₁ L₂ : StableSite → Prop}

/-- **A colour of `L₁ ∪ L₂` is a colour of `L₁` or of `L₂`.** -/
theorem hasSelectedColour_sitesUnion {t : Term signature} :
    HasSelectedColour (siteColours (sitesUnion L₁ L₂)) t ↔
      HasSelectedColour (siteColours L₁) t ∨ HasSelectedColour (siteColours L₂) t := by
  have h : siteColours (sitesUnion L₁ L₂) = fun p f => siteColours L₁ p f ∨ siteColours L₂ p f := by
    funext p f
    refine propext ⟨?_, ?_⟩
    · rintro ⟨ℓ, hℓ | hℓ, e⟩
      · exact .inl ⟨ℓ, hℓ, e⟩
      · exact .inr ⟨ℓ, hℓ, e⟩
    · rintro (⟨ℓ, hℓ, e⟩ | ⟨ℓ, hℓ, e⟩)
      · exact ⟨ℓ, .inl hℓ, e⟩
      · exact ⟨ℓ, .inr hℓ, e⟩
  rw [h, hasSelectedColour_or]

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`**, ray by ray. -/
theorem freezeRay_freezeRay (t : Term signature) :
    freezeRay L₂ (freezeRay L₁ t) = freezeRay (sitesUnion L₁ L₂) t := by
  by_cases h₁ : HasSelectedColour (siteColours L₁) t
  · rw [freezeRay_of_not_selected (not_hasSelectedColour_freezeRay h₁), freezeRay_of_selected h₁,
      freezeRay_of_selected (hasSelectedColour_sitesUnion.mpr (.inl h₁))]
  · rw [freezeRay_of_not_selected h₁]
    by_cases h₂ : HasSelectedColour (siteColours L₂) t
    · rw [freezeRay_of_selected h₂,
        freezeRay_of_selected (hasSelectedColour_sitesUnion.mpr (.inr h₂))]
    · rw [freezeRay_of_not_selected h₂,
        freezeRay_of_not_selected fun h => (hasSelectedColour_sitesUnion.mp h).elim h₁ h₂]

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`.** -/
theorem freeze_freeze (Ψ : RawConstellation signature) :
    freeze L₂ (freeze L₁ Ψ) = freeze (sitesUnion L₁ L₂) Ψ := by
  unfold freeze
  rw [SiteRelocation.mapRays_mapRays]
  exact congrArg Ψ.mapRays (funext fun t => freezeRay_freezeRay t)

/-- A ray of a frozen constellation is a ray, frozen. -/
theorem exists_rayRef_of_freeze {Ψ : RawConstellation signature} {k p : Nat} {y : Term signature}
    (h : (freeze L Ψ).rayRef k p = some y) : ∃ x, Ψ.rayRef k p = some x ∧ y = freezeRay L x := by
  rw [freeze, RawConstellation.rayRef_mapRays] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, hx, rfl⟩

/-- **Freezing adds no ray with a selected colour.** -/
theorem noSelectedRay_freeze_of {B : Bool → Nat → Prop} {Ψ : RawConstellation signature}
    (h : Ψ.NoSelectedRay B) : (freeze L Ψ).NoSelectedRay B := by
  intro j s hs
  obtain ⟨x, hx, he⟩ := exists_rayRef_of_freeze s.rayRef_eq
  rw [he] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not_selected hL] at hs
    exact not_hasSelectedColour_of_noSelectedRay h hx hs

/-- **A frozen constellation has no ray with a colour of the frozen sites.** -/
theorem noSelectedRay_freeze (L : StableSite → Prop) (Ψ : RawConstellation signature) :
    (freeze L Ψ).NoSelectedRay (siteColours L) := by
  intro j s hs
  obtain ⟨x, -, he⟩ := exists_rayRef_of_freeze s.rayRef_eq
  rw [he] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not_selected hL] at hs
    exact hL hs

/-- **Freezing changes nothing when there is nothing to freeze.** -/
theorem freeze_of_noSelectedRay {Ψ : RawConstellation signature}
    (h : Ψ.NoSelectedRay (siteColours L)) : freeze L Ψ = Ψ :=
  RawConstellation.mapRays_eq_self fun r => freezeRay_of_not_selected (h r)

/-- **Having no ray with a selected colour respects presentations.** -/
theorem noSelectedRay_congr {σ : Signature} {B : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}
    (h : Φ.PresentationEquivalent Φ') (hΦ : Φ.NoSelectedRay B) : Φ'.NoSelectedRay B := by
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
  obtain ⟨x, α, hα, hx, he⟩ := freeRayExecution_rayRef_of_contracted hMGU s.rayRef_eq
  obtain ⟨d, q, -, -, rfl⟩ := freeRayExecution_rayRef_iff.mp hx
  refine not_hasSelectedColour_of_noSelectedRay h (rayRef_freeRayRef d q)
    (HasSelectedColour.of_subst_plain hα ?_)
  rw [← he]
  exact hs

end Freezing

/-! ## Locality of the frozen contraction -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {X X' Y Y' : RawConstellation signature}

/-- **The frozen contraction respects presentations.** -/
theorem frozenContraction_congr (h : X.PresentationEquivalent X') :
    (frozenContraction hMGU L X).PresentationEquivalent (frozenContraction hMGU L X') := by
  obtain ⟨e⟩ := contracted_congr hMGU (B := siteColours L) h
  exact ⟨freeze_presentationEquiv L e⟩

/-- **The frozen cut respects presentations**, in both arguments. -/
theorem frozenCut_congr (hX : X.PresentationEquivalent X') (hY : Y.PresentationEquivalent Y') :
    (frozenCut hMGU L X Y).PresentationEquivalent (frozenCut hMGU L X' Y') := by
  obtain ⟨e⟩ := hX
  obtain ⟨e'⟩ := hY
  exact frozenContraction_congr hMGU ⟨e.disjointUnion e'⟩

/-- **Locality of the frozen contraction**: with no link across `X` and `Y` for the colours of `L`,
the frozen contraction of their union is the union of their frozen contractions, up to the choice of
presentation. -/
theorem frozenContraction_disjointUnion (h : X.NoLinkAcross Y (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e⟩ := contracted_disjointUnion hMGU h
  have e' := freeze_presentationEquiv L e
  rw [show freeze L ((contracted hMGU X (siteColours L)).disjointUnion
      (contracted hMGU Y (siteColours L))) = (frozenContraction hMGU L X).disjointUnion
      (frozenContraction hMGU L Y) from RawConstellation.mapRays_disjointUnion _ _ _] at e'
  exact ⟨e'⟩

/-- **A constellation is its own frozen contraction at `L`, up to the choice of presentation,
exactly when it has no ray with a colour of `L`**: a ray of such a colour is consumed or frozen. -/
theorem frozenContraction_equiv_self_iff :
    (frozenContraction hMGU L Y).PresentationEquivalent Y ↔ Y.NoSelectedRay (siteColours L) := by
  refine ⟨fun h => noSelectedRay_congr h (noSelectedRay_freeze L _), fun h => ?_⟩
  obtain ⟨e⟩ := contracted_of_unlinked hMGU (B := siteColours L) h.no_dependencyEdge
  have e' := freeze_presentationEquiv L e
  rw [freeze_of_noSelectedRay h] at e'
  exact ⟨e'⟩

/-- **Locality, with a right side without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_right (hY : Y.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion Y) := by
  obtain ⟨e⟩ := frozenContraction_disjointUnion hMGU (X := X) hY.noLinkAcross
  obtain ⟨y⟩ := (frozenContraction_equiv_self_iff hMGU).mpr hY
  exact ⟨e.trans ((RawConstellation.PresentationEquiv.refl _).disjointUnion y)⟩

/-- **Locality, with a left side without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_left (hX : X.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      (X.disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e₁⟩ := frozenContraction_congr hMGU (L := L)
    ⟨RawConstellation.disjointUnion_comm X Y⟩
  obtain ⟨e₂⟩ := frozenContraction_disjointUnion_right hMGU (X := Y) hX
  exact ⟨(e₁.trans e₂).trans (RawConstellation.disjointUnion_comm _ X)⟩

/-- **Sites at which `X` has no ray change nothing.** -/
theorem frozenContraction_sitesUnion (h : X.NoSelectedRay (siteColours L₂)) :
    (frozenContraction hMGU (sitesUnion L₁ L₂) X).PresentationEquivalent
      (frozenContraction hMGU L₁ X) := by
  have hcol : ∀ {t : Term signature}, ¬ HasSelectedColour (siteColours L₂) t →
      (HasSelectedColour (siteColours (sitesUnion L₁ L₂)) t ↔
        HasSelectedColour (siteColours L₁) t) :=
    fun ht => hasSelectedColour_sitesUnion.trans (or_iff_left ht)
  have hsame : X.SameLinks (siteColours (sitesUnion L₁ L₂)) (siteColours L₁) := fun r s =>
    ⟨fun hd => ⟨(hcol (h r)).mp hd.1, (hcol (h s)).mp hd.2.1, hd.2.2⟩,
      fun hd => ⟨(hcol (h r)).mpr hd.1, (hcol (h s)).mpr hd.2.1, hd.2.2⟩⟩
  obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := X) (B := siteColours (sitesUnion L₁ L₂))
  obtain ⟨b⟩ := execution_equiv_contracted hMGU (R := X) (B := siteColours L₁)
  have e := freeze_presentationEquiv (sitesUnion L₁ L₂)
    ((a.symm.trans (rayInjectiveExecutionRaw_reselect hMGU hsame)).trans b)
  rw [← freeze_freeze (contracted hMGU X (siteColours L₁)),
    freeze_of_noSelectedRay (noSelectedRay_freeze_of (noSelectedRay_contracted hMGU h))] at e
  exact ⟨e⟩

/-- **And so do those on the left.** -/
theorem frozenContraction_sitesUnion_left (h : X.NoSelectedRay (siteColours L₁)) :
    (frozenContraction hMGU (sitesUnion L₁ L₂) X).PresentationEquivalent
      (frozenContraction hMGU L₂ X) := by
  rw [sitesUnion_comm]
  exact frozenContraction_sitesUnion hMGU h

end Frozen

/-! ## A frozen cut with a bystander -/

section Bystander

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {f g h : RawConstellation signature} {L S : StableSite → Prop}

/-- **A frozen cut with a bystander**: a union whose second part has no ray at the interface is cut
as its first part is, beside the second, up to presentation. -/
theorem frozenCut_bystander (hS : Apart L S) (hg : Located S g) :
    (frozenCut hMGU L (f.disjointUnion g) h).PresentationEquivalent
      ((frozenCut hMGU L f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := L)
    ⟨(RawConstellation.disjointUnion_assoc f g h).trans
      (((RawConstellation.PresentationEquiv.refl f).disjointUnion
        (RawConstellation.disjointUnion_comm g h)).trans
        (RawConstellation.disjointUnion_assoc f h g).symm)⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion_right hMGU (X := f.disjointUnion h) (Y := g)
    (L := L) (noSelectedRay_of_apart hS hg)
  exact ⟨a.trans b⟩

end Bystander

end TranscendentalSyntax.MLL.LocalisedStellar
