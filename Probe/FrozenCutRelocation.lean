import Probe.FrozenCutCoherence
import Probe.CutWiringMembership

/-!
# Probe (R0, #58 C3): the frozen cut and relocation

Research probe, never merged. Under `hMGU`. How the frozen contraction of track C
(`FrozenCutCoherence.frozenContraction`: contract at the sites of `L`, then freeze there) behaves
under the model's relocations `ρ.relocate`.

- **Contraction along a link-for-link correspondence** (`contracted_across`): if `R` and `R'`
  correspond link for link, their contractions correspond star by star, each free ray of `R'` being
  the free ray of `R` at its place, under one principal solution.
- **Contraction commutes with relocation** (`contracted_relocate`), up to the choice of
  presentation, for located constellations, with no hypothesis on links or partners.
- **The frozen contraction of `ρX`, exactly** (`frozenContraction_relocate`): relocate the
  contraction, then freeze. Freezing first and relocating after differs at the frozen rays: `±ℓ(t)`
  becomes the plain ray `(ρℓ)(t)` in one order and `ℓ(t)` in the other (`freezeRay_ray_siteRay`,
  `ray_freezeRay_siteRay`), as a relocation does not move a plain ray. The two orders agree when no
  ray is left at a site of `L` that `ρ` moves (`frozenContraction_relocate_of_fixed`,
  `frozenContraction_relocate_of_noSelectedRay`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation

open SourceStellar
open TreeExecution
open FrozenCutCoherence (frozenContraction frozenCut frozenContraction_equivalent
  contracted_of_unlinked contracted_equivalent)
open FrozenCutStages (siteOr)

/-! ## Contraction along a link-for-link correspondence -/

section Across

variable {σ : Signature}

/-- **A family with its rays mapped.** -/
theorem mapRays_ofFamily {ι : Type} (code : ι → Nat) (star : ι → RawStar σ) (f : Term σ → Term σ) :
    (RawConstellation.ofFamily code star).mapRays f =
      RawConstellation.ofFamily code fun i => (star i).mapRays f := by
  funext k
  unfold RawConstellation.mapRays RawConstellation.ofFamily
  split <;> rfl

/-- **Variant stars stay variants under a map of rays that commutes with renamings.** -/
theorem variant_mapRays {g : Term σ → Term σ}
    (hg : ∀ (π : VariablePermutation) (t : Term σ),
      Term.rename π.forward (g t) = g (Term.rename π.forward t))
    {a b : RawStar σ} (h : a.Variant b) : (a.mapRays g).Variant (b.mapRays g) := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => (hg ρ (a.2 i)).trans (congrArg g (hρ i))⟩

/-- **Contraction along a link-for-link correspondence.** Let `R` and `R'` correspond link for link
(#205), for the selections `B` and `B'`, and let `f` and `g` be maps of rays, `g` commuting with the
renamings of variables, such that on every ray of `R` with no partner `f`, after a plain
substitution, is `g`, after the same substitution, on the ray of `R'` at its position. Then the
contraction of `R'` mapped by `g` and that of `R` mapped by `f` are equivalent presentations.
Corresponding classes have the same principal solution (the links' equations have the same
solutions), and the free rays have no partner. -/
theorem contracted_across (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R R' : RawConstellation σ} {B B' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' B B')
    {f g : Term σ → Term σ}
    (hg : ∀ (π : VariablePermutation) (t : Term σ),
      Term.rename π.forward (g t) = g (Term.rename π.forward t))
    (hfg : ∀ {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i), r.index.val = r'.index.val →
      (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value) →
      ∀ α : Nat → Term σ, (∀ z, PlainTerm (α z)) →
        g (Term.subst α r'.value) = f (Term.subst α r.value)) :
    ((contracted hMGU R' B').mapRays g).PresentationEquivalent
      ((contracted hMGU R B).mapRays f) := by
  have key : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
      ((contractedStar hMGU d).mapRays f).Variant
        ((contractedStar hMGU (d.across h)).mapRays g) := by
    intro d
    let δ' := presentedDiagramOver (d.onRaw.across h)
    let m := d.onRaw.acrossMap h
    let u' : δ'.PrincipalProblemSolution := m.principalProblemSolution
      (PresentedDiagram.across_satisfied_iff (h := h)) (solutionOf hMGU d)
    let P : (d.across h).Presentation := ⟨δ', rfl, u'⟩
    let Q : (d.across h).Presentation := ⟨presentedDiagramOver (d.across h).onRaw,
      (d.across h).onRaw_class, solutionOf hMGU (d.across h)⟩
    have e₁ : (outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).Variant
        (contractedStar hMGU (d.across h)) := Quotient.exact (P.outputStar_eq Q)
    have e₂ : ((contractedStar hMGU d).mapRays f).Variant
        ((outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).mapRays g) := by
      refine ⟨(presentedDiagramOver d.onRaw).freePortOrder.trans
        (m.freePortBijection.symm.trans δ'.freePortOrder.symm),
        VariablePermutation.identity, fun q => ?_⟩
      -- the free port, its ray in `R`, and that ray's counterpart in `R'`
      let p := freePortAt d q
      let p' : {p // FreePort δ' p} := m.freePortBijection.backward p
      obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort p.val p.property.1
      have hv : (presentedDiagramOver d.onRaw).freeRayValue p = r.value :=
        (presentedDiagramOver d.onRaw).freeRayValue_eq p r hr
      have hv' : δ'.freeRayValue p' = (r.across h.shape).value :=
        δ'.freeRayValue_eq p' (r.across h.shape) hr
      have hno : ∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value := fun j s hd =>
        noPartner_portRef d q (rayRef_portRef d q) (b := (j, s.index.val)) s.rayRef_eq
          (by rw [show (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = r.value from hv]
              exact hd)
      have hL : ((contractedStar hMGU d).mapRays f).2 q =
          f (Term.subst (vertexSubst hMGU d p.val.vertex) r.value) := by
        show f ((contractedStar hMGU d).2 q) = _
        rw [contractedStar_ray hMGU d q, show (presentedDiagramOver d.onRaw).freeRayValue
          (freePortAt d q) = r.value from hv]
      have hR : ((outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).mapRays g).2
          (δ'.freePortOrder.backward p') =
          g (Term.subst (vertexSubst hMGU d p.val.vertex) (r.across h.shape).value) := by
        have h₁ : (u'.actualisation (δ'.freePortOrder.forward
            (δ'.freePortOrder.backward p'))).toSource (ScopeCode.forFin _) =
            (u'.actualisation p').toSource (ScopeCode.forFin _) :=
          congrArg (fun x => (u'.actualisation x).toSource (ScopeCode.forFin _))
            (δ'.freePortOrder.rightInv p')
        have h₂ : (u'.actualisation p').toSource (ScopeCode.forFin _) =
            Term.subst (vertexSubst hMGU d p.val.vertex) (δ'.freeRayValue p') :=
          SourceDualDescent.toSource_subst_fromTerm _ _ _ _
        exact congrArg g (h₁.trans (h₂.trans (congrArg _ hv')))
      show Term.rename id (((contractedStar hMGU d).mapRays f).2 q) = _
      rw [Term.rename_id, hL]
      exact (hfg r (r.across h.shape) rfl hno _ (plainTerm_vertexSubst hMGU d _)).symm.trans hR.symm
    exact e₂.trans (variant_mapRays hg e₁)
  rw [show (contracted hMGU R' B').mapRays g = _ from mapRays_ofFamily _ _ _,
    show (contracted hMGU R B).mapRays f = _ from mapRays_ofFamily _ _ _]
  exact ⟨(RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.acrossBijection h) key).symm⟩

end Across

/-! ## Mapped rays, and presentations -/

section Map

/-- **A map of rays that commutes with renamings respects presentations.** -/
noncomputable def mapRays_equiv {g : Term signature → Term signature}
    (hg : ∀ (π : VariablePermutation) (t : Term signature),
      Term.rename π.forward (g t) = g (Term.rename π.forward t))
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') :
    (Φ.mapRays g).PresentationEquiv (Φ'.mapRays g) where
  occurrence :=
    { forward := fun o => ⟨(e.occurrence.forward ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ' _).symm ▸ (e.occurrence.forward _).property⟩
      backward := fun o =>
        ⟨(e.occurrence.backward ⟨o.val, (isSome_mapRays _ Φ' _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ _).symm ▸ (e.occurrence.backward _).property⟩
      leftInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.leftInv]
      rightInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.rightInv] }
  star := fun o => by
    have h : (Φ o.val).isSome := (isSome_mapRays _ Φ _) ▸ o.property
    let v := e.star ⟨o.val, h⟩
    have h1 := FrozenCutChecks.starAt_mapRays g Φ o h
    have h2 := FrozenCutChecks.starAt_mapRays g Φ'
      ⟨(e.occurrence.forward ⟨o.val, h⟩).val, (isSome_mapRays _ Φ' _).symm ▸
        (e.occurrence.forward ⟨o.val, h⟩).property⟩ (e.occurrence.forward ⟨o.val, h⟩).property
    refine (RawStar.VariantMap.ofEq h1).trans
      ((?_ : RawStar.VariantMap _ _).trans (RawStar.VariantMap.ofEq h2.symm))
    exact ⟨v.rays, v.permutation, fun i => by
      show Term.rename v.permutation.forward (g _) = g _
      rw [hg, v.maps i]⟩

theorem mapRays_id (Φ : RawConstellation signature) : Φ.mapRays id = Φ :=
  RawConstellation.mapRays_eq_self fun _ => rfl

/-- **Maps of rays that agree on the rays of a constellation map it alike.** -/
theorem mapRays_congr_ref {f g : Term signature → Term signature} {Φ : RawConstellation signature}
    (h : ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → f x = g x) :
    Φ.mapRays f = Φ.mapRays g :=
  RawConstellation.mapRays_congr fun r => h _ _ _ r.rayRef_eq

theorem mapRays_comp (f g : Term signature → Term signature) (Φ : RawConstellation signature) :
    (Φ.mapRays g).mapRays f = Φ.mapRays fun t => f (g t) :=
  SiteRelocation.mapRays_mapRays f g Φ

end Map

/-! ## Contraction commutes with relocation -/

section Relocate

variable {ρ : SiteRelocation} {L M : StableSite → Prop}

/-- **Relocating a ray commutes with a plain substitution**: the colour at its head is the same
before and after; a variable becomes a plain ray, which is not moved. -/
theorem subst_ray {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z)) (t : Term signature) :
    Term.subst α (ρ.ray t) = ρ.ray (Term.subst α t) := by
  cases t with
  | var x => exact (ρ.ray_plain (hα x)).symm
  | app h args =>
    cases h with
    | plain f => rfl
    | colour b f hf => rfl

/-- **And with a renaming of variables.** -/
theorem rename_ray (π : Nat → Nat) (t : Term signature) :
    Term.rename π (ρ.ray t) = ρ.ray (Term.rename π t) := by
  cases t with
  | var x => rfl
  | app h args => cases h <;> rfl

theorem imageSites_map {ℓ : StableSite} : ρ.imageSites L (ρ.map ℓ) ↔ L ℓ :=
  ⟨fun ⟨_, h, e⟩ => ρ.injective e ▸ h, fun h => ⟨ℓ, h, rfl⟩⟩

/-- **A located ray has a colour of `L` exactly when its relocation has a colour of `ρL`.** -/
theorem hasSelectedColour_ray {t : Term signature} (ht : LocatedRay M t) :
    HasSelectedColour (siteColours (ρ.imageSites L)) (ρ.ray t) ↔
      HasSelectedColour (siteColours L) t := by
  rcases ht with ⟨b, ℓ, u, -, hu, rfl⟩ | hp
  · rw [relocate_siteRay, hasSelectedColour_siteRay hu, hasSelectedColour_siteRay hu,
      imageSites_map]
  · rw [ρ.ray_plain hp]
    exact ⟨fun h => absurd h (PlainTerm.not_hasSelectedColour hp),
      fun h => absurd h (PlainTerm.not_hasSelectedColour hp)⟩

theorem objectiveRay_of_located {t : Term signature} (ht : LocatedRay M t) : ObjectiveRay t := by
  rcases ht with ⟨b, ℓ, u, -, hu, rfl⟩ | hp
  · exact .inr ⟨b, ℓ.colour, ℓ.colour_colourable, fun _ => u, rfl, fun _ => hu⟩
  · exact .inl hp

/-- **Located rays are linked at `L` exactly when their relocations are linked at `ρL`.** -/
theorem dual_ray {x y : Term signature} (hx : LocatedRay M x) (hy : LocatedRay M y) :
    Dual (siteColours L) x y ↔ Dual (siteColours (ρ.imageSites L)) (ρ.ray x) (ρ.ray y) := by
  have h := ρ.dual_ray_iff (objectiveRay_of_located hx) (objectiveRay_of_located hy)
  constructor
  · intro hd
    exact ⟨(hasSelectedColour_ray hx).mpr hd.1, (hasSelectedColour_ray hy).mpr hd.2.1,
      (h.mp (Dual.mono (siteColours_le _) hd)).2.2⟩
  · intro hd
    exact ⟨(hasSelectedColour_ray hx).mp hd.1, (hasSelectedColour_ray hy).mp hd.2.1,
      (h.mpr (Dual.mono (siteColours_le _) hd)).2.2⟩

/-- **A located constellation corresponds link for link to its relocation**, for the colours of
`L` and those of `ρL`. -/
theorem linkCorrespondence_relocate {X : RawConstellation signature} (hX : Located M X) :
    X.LinkCorrespondence (ρ.relocate X) (siteColours L) (siteColours (ρ.imageSites L)) where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact dual_ray (hX _ _ _ r.rayRef_eq) (hX _ _ _ s.rayRef_eq)
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact ρ.solutions (objectiveRay_of_located (hX _ _ _ r.rayRef_eq))
      (objectiveRay_of_located (hX _ _ _ s.rayRef_eq)) (Dual.mono (siteColours_le _) hd)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Contraction commutes with relocation**, up to the choice of presentation: for a located `X`,
contracting `ρX` at the sites of `ρL` is relocating the contraction of `X` at the sites of `L`. -/
theorem contracted_relocate {X : RawConstellation signature} (hX : Located M X) :
    (contracted hMGU (ρ.relocate X) (siteColours (ρ.imageSites L))).PresentationEquivalent
      (ρ.relocate (contracted hMGU X (siteColours L))) := by
  have h := contracted_across hMGU (linkCorrespondence_relocate (ρ := ρ) (L := L) hX) (f := ρ.ray)
    (g := id) (fun _ _ => rfl) fun r r' hr _ α hα => by
      show Term.subst α r'.value = _
      rw [RawConstellation.mapRays_value r' r hr.symm, subst_ray hα]
  rwa [mapRays_id] at h

end Relocate

/-! ## Freezing after relocating, and before -/

section Freeze

variable {ρ : SiteRelocation} {L M : StableSite → Prop} {b : Bool} {ℓ : StableSite}
  {t : Term signature}

/-- **The colour-erased site ray** is the plain ray `ℓ(t)`, its symbol the site's. -/
theorem underlying_siteRay (ht : PlainTerm t) :
    Term.underlying (siteRay b ℓ t) = unaryApp ℓ.colour t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]
  rfl

theorem plainTerm_unaryApp {f : Nat} (ht : PlainTerm t) : PlainTerm (unaryApp f t) :=
  .app f _ fun _ => ht

/-- **A ray at a site of `L`, frozen.** -/
theorem freezeRay_siteRay (ht : PlainTerm t) (h : L ℓ) :
    freezeRay L (siteRay b ℓ t) = unaryApp ℓ.colour t := by
  rw [freezeRay_of_sel ((hasSelectedColour_siteRay ht).mpr h), underlying_siteRay ht]

/-- **A ray at another site is kept.** -/
theorem freezeRay_siteRay_of_not (ht : PlainTerm t) (h : ¬ L ℓ) :
    freezeRay L (siteRay b ℓ t) = siteRay b ℓ t :=
  freezeRay_of_not fun h' => h ((hasSelectedColour_siteRay ht).mp h')

/-- **A plain ray is kept.** -/
theorem freezeRay_plain (ht : PlainTerm t) : freezeRay L t = t :=
  freezeRay_of_not (PlainTerm.not_hasSelectedColour ht)

/-- **Relocated, then frozen**, the ray `±ℓ(t)` at a site of `L` is the plain ray `(ρℓ)(t)`, at the
image site. -/
theorem freezeRay_ray_siteRay (ht : PlainTerm t) (h : L ℓ) :
    freezeRay (ρ.imageSites L) (ρ.ray (siteRay b ℓ t)) = unaryApp (ρ.map ℓ).colour t := by
  rw [relocate_siteRay, freezeRay_siteRay ht (imageSites_map.mpr h)]

/-- **Frozen, then relocated**, it is the plain ray `ℓ(t)`, at the old site: the relocation does not
move a plain ray. -/
theorem ray_freezeRay_siteRay (ht : PlainTerm t) (h : L ℓ) :
    ρ.ray (freezeRay L (siteRay b ℓ t)) = unaryApp ℓ.colour t := by
  rw [freezeRay_siteRay ht h, ρ.ray_plain (plainTerm_unaryApp ht)]

/-- **Every other located ray** is the same in the two orders. -/
theorem freezeRay_ray_of_not (ht : LocatedRay M t)
    (h : ¬ HasSelectedColour (siteColours L) t) :
    freezeRay (ρ.imageSites L) (ρ.ray t) = ρ.ray (freezeRay L t) := by
  rw [freezeRay_of_not h, freezeRay_of_not fun h' => h ((hasSelectedColour_ray ht).mp h')]

/-- **Freezing commutes with a relocation that fixes the sites of the frozen rays.** -/
theorem freeze_relocate {Ψ : RawConstellation signature} (hΨ : Located M Ψ)
    (hfix : ∀ (k p : Nat) (b : Bool) (ℓ : StableSite) (t : Term signature),
      Ψ.rayRef k p = some (siteRay b ℓ t) → L ℓ → ρ.map ℓ = ℓ) :
    freeze (ρ.imageSites L) (ρ.relocate Ψ) = ρ.relocate (freeze L Ψ) := by
  show (Ψ.mapRays ρ.ray).mapRays (freezeRay _) = (Ψ.mapRays (freezeRay L)).mapRays ρ.ray
  rw [mapRays_comp, mapRays_comp]
  refine mapRays_congr_ref fun k p x hx => ?_
  rcases hΨ k p x hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · by_cases h : L ℓ
    · rw [freezeRay_ray_siteRay ht h, ray_freezeRay_siteRay ht h, hfix k p b ℓ t hx h]
    · exact freezeRay_ray_of_not (M := fun _ => True) (.inl ⟨b, ℓ, t, trivial, ht, rfl⟩)
        fun h' => h ((hasSelectedColour_siteRay ht).mp h')
  · exact freezeRay_ray_of_not (M := M) (.inr hp) (PlainTerm.not_hasSelectedColour hp)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen contraction of a relocated constellation, exactly**: it is the contraction,
relocated, then frozen. Not in general the frozen contraction, relocated
(see the module text): the two differ at the frozen rays, where `±ℓ(t)` becomes
`(ρℓ)(t)` (`freezeRay_ray_siteRay`) against `ℓ(t)` (`ray_freezeRay_siteRay`). -/
theorem frozenContraction_relocate {X : RawConstellation signature} (hX : Located M X) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (freeze (ρ.imageSites L) (ρ.relocate (contracted hMGU X (siteColours L)))) := by
  obtain ⟨e⟩ := contracted_relocate hMGU (ρ := ρ) (L := L) hX
  exact ⟨FrozenCutChecks.freeze_equiv _ e⟩

/-- **Exact commutation, when the relocation fixes the sites of the frozen rays**: no ray of the
contraction is left at a site of `L` that the relocation moves. -/
theorem frozenContraction_relocate_of_fixed {X : RawConstellation signature} (hX : Located M X)
    (hfix : ∀ (k p : Nat) (b : Bool) (ℓ : StableSite) (t : Term signature),
      (contracted hMGU X (siteColours L)).rayRef k p = some (siteRay b ℓ t) → L ℓ →
        ρ.map ℓ = ℓ) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU L X)) := by
  have h := frozenContraction_relocate hMGU (ρ := ρ) (L := L) hX
  rwa [freeze_relocate (contracted_located hMGU hX) hfix] at h

/-- **Exact commutation, when nothing is frozen**: the contraction of `X` has no ray left at a site
of `L`. -/
theorem frozenContraction_relocate_of_noSelectedRay {X : RawConstellation signature}
    (hX : Located M X)
    (hno : (contracted hMGU X (siteColours L)).NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU L X)) :=
  frozenContraction_relocate_of_fixed hMGU hX fun _ _ _ _ _ hx hℓ =>
    absurd ((hasSelectedColour_siteRay (((contracted_located hMGU hX).rayRef_siteRay hx).1)).mpr hℓ)
      (NoSelectedRay.rayRef hno hx)

end Freeze

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation
