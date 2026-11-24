import Experiments.LocalisedStellar.Core

/-!
# The localised stellar model: the colours of a set of sites

The selection of the colours of a set `L` of sites, in both polarities (`siteColours L`), and the
links of located rays for it, in the localised stellar model ((V0) in #58, C3). Executing a
constellation for `siteColours L` contracts its links at the sites of `L` and leaves the others.
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.** For rays located anywhere in the model (`LocatedRay`):
- *Membership.* A site ray has a colour of `siteColours L` exactly when its site is in `L`
  (`hasSelectedColour_siteRay_iff`). The selection grows with the sites, up to `selectStable`
  (`siteColours_le_selectStable`, `siteColours_le_sitesUnion_left`,
  `siteColours_le_sitesUnion_right`). A constellation located apart from `L` has no such ray
  (`noSelectedRay_of_apart`).
- *Links.* Linked located rays share their site, so a link at a ray of `siteColours L` ends at one
  (`siteColours_closed`), and a link for the sites of `L₁ ∪ L₂` is one for `L₁` or for `L₂`
  (`dual_or_of_sitesUnion`). A ray at a site of `L₂`, apart from `L₁`, has no partner for `L₁`
  (`not_dual_of_apart`).
- *Plain instances.* A plain instance of a located ray is located where the ray is
  (`LocatedRay.subst_plain`). Linked plain instances have linked originals (`dual_of_subst_plain`),
  and plain instances of linked located rays are linked when their colour-erased terms unify
  (`dual_subst_of_unify`).
- *Unions* of located constellations are located (`Located.disjointUnion`,
  `Located.disjointUnion_same`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 2 [H4]: site rays, located rays and their links (`dual_siteRay_iff`, `dual_located`).
- Item 3 is not used: `selectStable` selects every stable site, and `siteColours L` the sites of
  `L`.
No behaviour, test or class enters.

**Changes from the research proofs.** The statements are those of the probes, with these
renamings: `siteColours_le_selectStable` (the probe's `siteColours_le`),
`siteColours_le_sitesUnion_left` and `_right` (`siteColours_le_left` and `siteColours_le_right`),
`hasSelectedColour_siteRay_iff` (`hasSelectedColour_siteRay`),
`not_hasSelectedColour_of_noSelectedRay` (`NoSelectedRay.rayRef`), `dual_or_of_sitesUnion`
(`dual_or_of_siteOr`) and `Located.disjointUnion_same` (`located_disjointUnion`). The probe's
`siteOr` is the main library's `sitesUnion`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: site rays with plain
payloads, at stable sites. Not ES2022 as printed, and no equivalence with ES2022's semantics is
claimed. No most general unifiers (`hMGU`) are used.

Statements of the research probes `Probe/TreeExecutionStructure.lean`,
`Probe/TreeExecutionContraction.lean`, `Probe/TreeExecutionFreeze.lean`,
`Probe/FrozenCutStages.lean` and `Probe/AssocCore.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The colours of a set of sites -/

section Colours

variable {L L₁ L₂ : StableSite → Prop}

/-- **The colours of the sites of `L₁`**, in both polarities. -/
def siteColours (L₁ : StableSite → Prop) : Bool → Nat → Prop :=
  fun _ f => ∃ ℓ : StableSite, L₁ ℓ ∧ f = ℓ.colour

theorem siteColours_le_selectStable (L₁ : StableSite → Prop) :
    ∀ b f, siteColours L₁ b f → selectStable b f :=
  fun _ _ ⟨ℓ, _, h⟩ => ⟨ℓ, h⟩

theorem siteColours_le_sitesUnion_left :
    ∀ b f, siteColours L₁ b f → siteColours (sitesUnion L₁ L₂) b f :=
  fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, .inl h, e⟩

theorem siteColours_le_sitesUnion_right :
    ∀ b f, siteColours L₂ b f → siteColours (sitesUnion L₁ L₂) b f :=
  fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, .inr h, e⟩

/-- **A site ray has a colour of `L₁` exactly when its site is in `L₁`.** -/
theorem hasSelectedColour_siteRay_iff {L₁ : StableSite → Prop} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (siteColours L₁) (siteRay b ℓ t) ↔ L₁ ℓ := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  constructor
  · rintro ⟨ℓ', h, e⟩
    rwa [StableSite.colour_injective e]
  · intro h
    exact ⟨ℓ, h, rfl⟩

/-- **No ray of `u` has a colour of `B`**, by reference. -/
theorem not_hasSelectedColour_of_noSelectedRay {B : Bool → Nat → Prop}
    {u : RawConstellation signature} (h : u.NoSelectedRay B) {k p : Nat} {x : Term signature}
    (hx : u.rayRef k p = some x) : ¬ HasSelectedColour B x := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  exact h r

/-- **A constellation located at sites apart from `L₁` has no ray of `L₁`.** -/
theorem noSelectedRay_of_apart (hap : Apart L₁ L₂) {u : RawConstellation signature}
    (hu : Located L₂ u) : u.NoSelectedRay (siteColours L₁) := by
  intro j s hs
  rcases hu _ _ _ s.rayRef_eq with ⟨b, ℓ, t, hℓ, ht, he⟩ | hp
  · rw [he] at hs
    exact hap ℓ ((hasSelectedColour_siteRay_iff ht).mp hs) hℓ
  · exact PlainTerm.not_hasSelectedColour hp hs

end Colours

/-! ## Links -/

section Links

variable {L L₁ L₂ : StableSite → Prop}

/-- **A link at a ray of `L₁` ends at a ray of `L₁`**: linked located rays share their site. -/
theorem siteColours_closed {L₁ L L' : StableSite → Prop} {x y : Term signature}
    (hx : LocatedRay L x) (hy : LocatedRay L' y) (hd : Dual selectStable x y)
    (h : HasSelectedColour (siteColours L₁) x) : HasSelectedColour (siteColours L₁) y := by
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hy hd
  exact (hasSelectedColour_siteRay_iff hs).mpr ((hasSelectedColour_siteRay_iff ht).mp h)

/-- **A link for the colours of `L₁ ∪ L₂` is a link for one of them**: linked located rays share
their site. -/
theorem dual_or_of_sitesUnion {x z : Term signature} {L' : StableSite → Prop}
    (hx : LocatedRay L x) (hz : LocatedRay L' z)
    (hd : Dual (siteColours (sitesUnion L₁ L₂)) x z) :
    Dual (siteColours L₁) x z ∨ Dual (siteColours L₂) x z := by
  have hd' : Dual selectStable x z := Dual.mono (siteColours_le_selectStable _) hd
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hz hd'
  rcases (hasSelectedColour_siteRay_iff ht).mp hd.1 with h | h
  · exact .inl ⟨(hasSelectedColour_siteRay_iff ht).mpr h,
      (hasSelectedColour_siteRay_iff hs).mpr h, hd.2.2⟩
  · exact .inr ⟨(hasSelectedColour_siteRay_iff ht).mpr h,
      (hasSelectedColour_siteRay_iff hs).mpr h, hd.2.2⟩

/-- **A located ray with a colour of `L₂`, at sites apart from `L₁`, has no partner for `L₁`.** -/
theorem not_dual_of_apart (hap : Apart L₁ L₂) {x z : Term signature} (hx : LocatedRay L x)
    (h : HasSelectedColour (siteColours L₂) x) : ¬ Dual (siteColours L₁) x z := by
  intro hd
  rcases hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · exact hap ℓ ((hasSelectedColour_siteRay_iff ht).mp hd.1)
      ((hasSelectedColour_siteRay_iff ht).mp h)
  · exact PlainTerm.not_hasSelectedColour hp h

end Links

/-! ## Plain instances -/

section Instances

/-- **A plain instance of a located ray is located there.** -/
theorem LocatedRay.subst_plain {L : StableSite → Prop} {x : Term signature} (h : LocatedRay L x)
    {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z)) : LocatedRay L (Term.subst α x) := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, Term.subst α t, hℓ, ht.subst_closed α hα, rfl⟩
  · exact .inr (h.subst_closed α hα)

/-- **A link between plain instances is a link between the rays.** -/
theorem dual_of_subst_plain {S : Bool → Nat → Prop} {α β : Nat → Term signature}
    (hα : ∀ z, PlainTerm (α z)) (hβ : ∀ z, PlainTerm (β z)) {x y : Term signature}
    (h : Dual S (Term.subst α x) (Term.subst β y)) : Dual S x y :=
  SourceDualDescent.dual_of_subst S α β x y (HasSelectedColour.of_subst_plain hα h.1)
    (HasSelectedColour.of_subst_plain hβ h.2.1) h

/-- **Colour erasure commutes with a plain substitution.** -/
theorem underlying_subst_plain {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z))
    (t : Term signature) : Term.underlying (Term.subst α t) = Term.subst α (Term.underlying t) := by
  rw [Term.underlying_subst]
  congr 1
  funext z
  exact (hα z).underlying_eq

/-- **Plain instances of two linked located rays are linked when their colour-erased terms unify**,
with variables kept apart: the instances stay at the same site with the same signs, and their
payloads unify. -/
theorem dual_subst_of_unify {L L' : StableSite → Prop} {x y : Term signature}
    (hx : LocatedRay L x) (hy : LocatedRay L' y) (hd : Dual selectStable x y)
    {α β τ τ' : Nat → Term signature} (hα : ∀ z, PlainTerm (α z)) (hβ : ∀ z, PlainTerm (β z))
    (he : Term.subst τ (Term.underlying (Term.subst α x)) =
      Term.subst τ' (Term.underlying (Term.subst β y))) :
    Dual selectStable (Term.subst α x) (Term.subst β y) := by
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hy hd
  have hαt : PlainTerm (Term.subst α t) := ht.subst_closed α hα
  have hβs : PlainTerm (Term.subst β s) := hs.subst_closed β hβ
  change Dual selectStable (siteRay c ℓ (Term.subst α t)) (siteRay (!c) ℓ (Term.subst β s))
  change Term.subst τ (Term.underlying (siteRay c ℓ (Term.subst α t))) =
    Term.subst τ' (Term.underlying (siteRay (!c) ℓ (Term.subst β s))) at he
  rw [subst_underlying_siteRay _ _ _ hαt, subst_underlying_siteRay _ _ _ hβs] at he
  injection he with _ hargs
  have := congrFun hargs ⟨0, arity_site ℓ⟩
  exact (dual_siteRay_iff hαt hβs).mpr ⟨by simp, rfl, τ, τ', this⟩

end Instances

/-! ## Unions -/

section Unions

/-- **A union of located constellations is located.** -/
theorem Located.disjointUnion {L L' : StableSite → Prop} {Φ Ψ : RawConstellation signature}
    (hΦ : Located L Φ) (hΨ : Located L' Ψ) :
    Located (fun ℓ => L ℓ ∨ L' ℓ) (Φ.disjointUnion Ψ) := fun k p x hx => by
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact (hΦ _ _ _ hx).mono fun _ h => .inl h
  · exact (hΨ _ _ _ hx).mono fun _ h => .inr h

/-- **A union of constellations located at one set of sites is located there.** -/
theorem Located.disjointUnion_same {L : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : Located L X) (hY : Located L Y) : Located L (X.disjointUnion Y) :=
  (hX.disjointUnion hY).mono fun _ h => h.elim id id

end Unions

end TranscendentalSyntax.MLL.LocalisedStellar
