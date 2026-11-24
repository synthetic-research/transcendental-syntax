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
open BlockFacts (relocTrans relocTrans_map swapReloc swapReloc_fix swapReloc_movesBelow freshIndex
  lt_freshIndex)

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

/-! ## Forgetting the sites of plain rays -/

section Forget

variable {t t' : Term signature}

/-- **A plain site ray**: the plain ray `ℓ(u)`, with a site's symbol at its head and a plain
payload, as freezing makes of a site ray `±ℓ(u)`. -/
def PlainSiteRay (t : Term signature) : Prop :=
  ∃ (ℓ : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u

/-- The site whose symbol stands for every site, in a plain site ray whose site is forgotten. -/
abbrev anySite : StableSite := .address (0, [])

open Classical in
/-- **A ray, its site forgotten if it is a plain site ray**: the plain ray `ℓ(u)` becomes
`anySite(u)`, whatever the site `ℓ`; every other ray is kept, the site rays `±ℓ(u)` among them. -/
noncomputable def forgetSite (t : Term signature) : Term signature :=
  if h : PlainSiteRay t then unaryApp anySite.colour h.choose_spec.choose else t

theorem unaryApp_inj {ℓ ℓ' : StableSite} {u u' : Term signature}
    (h : unaryApp ℓ.colour u = unaryApp ℓ'.colour u') : ℓ = ℓ' ∧ u = u' := by
  unfold unaryApp at h
  injection h with hh ha
  injection hh with hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ
  exact ⟨rfl, congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩⟩

theorem forgetSite_unaryApp (ℓ : StableSite) {u : Term signature} (hu : PlainTerm u) :
    forgetSite (unaryApp ℓ.colour u) = unaryApp anySite.colour u := by
  have h : PlainSiteRay (unaryApp ℓ.colour u) := ⟨ℓ, u, hu, rfl⟩
  unfold forgetSite
  rw [dite_eq_left h, ← (unaryApp_inj h.choose_spec.choose_spec.2).2]

theorem forgetSite_of_not (h : ¬ PlainSiteRay t) : forgetSite t = t := by
  unfold forgetSite
  rw [dite_eq_right h]

theorem PlainSiteRay.plainTerm (h : PlainSiteRay t) : PlainTerm t := by
  obtain ⟨ℓ, u, hu, rfl⟩ := h
  exact plainTerm_unaryApp hu

theorem PlainSiteRay.forgetSite (h : PlainSiteRay t) : PlainSiteRay (forgetSite t) := by
  obtain ⟨ℓ, u, hu, rfl⟩ := h
  rw [forgetSite_unaryApp ℓ hu]
  exact ⟨anySite, u, hu, rfl⟩

/-- **Only plain rays change.** -/
theorem forgetSite_of_not_plain (h : ¬ PlainTerm t) : forgetSite t = t :=
  forgetSite_of_not fun h' => h h'.plainTerm

/-- **A ray is plain exactly when it is plain with its site forgotten.** -/
theorem plainTerm_forgetSite_iff : PlainTerm (forgetSite t) ↔ PlainTerm t := by
  by_cases h : PlainSiteRay t
  · exact ⟨fun _ => h.plainTerm, fun _ => h.forgetSite.plainTerm⟩
  · rw [forgetSite_of_not h]

/-- **Forgetting twice is forgetting once.** -/
theorem forgetSite_forgetSite (t : Term signature) : forgetSite (forgetSite t) = forgetSite t := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu, forgetSite_unaryApp anySite hu]
  · rw [forgetSite_of_not h, forgetSite_of_not h]

/-- **A renaming reflects plain site rays.** -/
theorem PlainSiteRay.of_rename {π : Nat → Nat} (h : PlainSiteRay (Term.rename π t)) :
    PlainSiteRay t := by
  obtain ⟨ℓ, u, hu, e⟩ := h
  cases t with
  | var x => cases e
  | app head args =>
    change Term.app head (fun i => Term.rename π (args i)) = unaryApp ℓ.colour u at e
    unfold unaryApp at e
    injection e with hh ha
    subst hh
    have ha' : ∀ i, Term.rename π (args i) = u := fun i => congrFun (eq_of_heq ha) i
    have hone : ∀ i : Fin (Head.plain (σ := signature) ℓ.colour).arity,
        i = ⟨0, arity_site ℓ⟩ := fun i => by
      apply Fin.ext
      have hi : i.val < signature.arity ℓ.colour := i.isLt
      have h1 : signature.arity ℓ.colour = 1 := arity_of_colourable ℓ.colour_colourable
      show i.val = 0
      omega
    refine ⟨ℓ, args ⟨0, arity_site ℓ⟩, ?_, ?_⟩
    · refine PlainTerm.of_subst (fun x => .var (π x)) _ ?_
      rw [← Term.rename_eq_subst, ha']
      exact hu
    · unfold unaryApp
      congr 1
      funext i
      rw [hone i]

/-- **Forgetting commutes with the renamings of variables.** -/
theorem rename_forgetSite (π : Nat → Nat) (t : Term signature) :
    Term.rename π (forgetSite t) = forgetSite (Term.rename π t) := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu]
    exact (forgetSite_unaryApp ℓ (PlainTerm.rename π hu)).symm
  · rw [forgetSite_of_not h, forgetSite_of_not fun h' => h h'.of_rename]

/-- **A plain instance of a ray does not see, up to forgetting, whether the ray's site was
forgotten.** -/
theorem forgetSite_subst {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z))
    (t : Term signature) :
    forgetSite (Term.subst α (forgetSite t)) = forgetSite (Term.subst α t) := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu]
    exact (forgetSite_unaryApp anySite (hu.subst_closed α hα)).trans
      (forgetSite_unaryApp ℓ (hu.subst_closed α hα)).symm
  · rw [forgetSite_of_not h]

/-- **A map of rays that keeps plain rays does not see, up to forgetting, whether a site was
forgotten.** -/
theorem forgetSite_comp {F : Term signature → Term signature} (hF : ∀ t, PlainTerm t → F t = t)
    (t : Term signature) : forgetSite (F (forgetSite t)) = forgetSite (F t) := by
  by_cases h : PlainSiteRay t
  · rw [hF _ h.forgetSite.plainTerm, hF t h.plainTerm, forgetSite_forgetSite]
  · rw [forgetSite_of_not h]

/-- **Two rays agree, their sites forgotten, exactly when they are one ray, or `ℓ(u)` and `ℓ'(u)`,
plain, for one payload `u` and two sites.** -/
theorem forgetSite_eq_iff : forgetSite t = forgetSite t' ↔ t = t' ∨
    ∃ (ℓ ℓ' : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u ∧
      t' = unaryApp ℓ'.colour u := by
  constructor
  · intro h
    by_cases ht : PlainSiteRay t
    · obtain ⟨ℓ, u, hu, rfl⟩ := ht
      rw [forgetSite_unaryApp ℓ hu] at h
      by_cases ht' : PlainSiteRay t'
      · obtain ⟨ℓ', u', hu', rfl⟩ := ht'
        rw [forgetSite_unaryApp ℓ' hu'] at h
        obtain ⟨-, rfl⟩ := unaryApp_inj h
        exact .inr ⟨ℓ, ℓ', u, hu, rfl, rfl⟩
      · rw [forgetSite_of_not ht'] at h
        exact absurd ⟨anySite, u, hu, h.symm⟩ ht'
    · rw [forgetSite_of_not ht] at h
      by_cases ht' : PlainSiteRay t'
      · obtain ⟨ℓ', u', hu', rfl⟩ := ht'
        rw [forgetSite_unaryApp ℓ' hu'] at h
        exact absurd ⟨anySite, u', hu', h⟩ ht
      · rw [forgetSite_of_not ht'] at h
        exact .inl h
  · rintro (rfl | ⟨ℓ, ℓ', u, hu, rfl, rfl⟩)
    · rfl
    · rw [forgetSite_unaryApp ℓ hu, forgetSite_unaryApp ℓ' hu]

end Forget

/-! ## Equivalence up to the sites of plain rays -/

section Equivalent

variable {Φ Φ' Φ'' Ψ Ψ' : RawConstellation signature}

/-- **Two constellations are equivalent up to the sites of plain rays** when, the sites of their
plain site rays forgotten, they are equivalent presentations: a bijection of the stars and, for
each star, a bijection of its rays and one renaming of its variables, under which corresponding
rays are one ray, or `ℓ(u)` and `ℓ'(u)`, plain, for one payload `u` (`plainSiteEquivalent_iff`).
Finer than equality of the site-visible parts: the plain rays are there, with their payloads. -/
def PlainSiteEquivalent (Φ Φ' : RawConstellation signature) : Prop :=
  (Φ.mapRays forgetSite).PresentationEquivalent (Φ'.mapRays forgetSite)

namespace PlainSiteEquivalent

theorem refl (Φ : RawConstellation signature) : PlainSiteEquivalent Φ Φ :=
  ⟨RawConstellation.PresentationEquiv.refl _⟩

theorem symm (h : PlainSiteEquivalent Φ Φ') : PlainSiteEquivalent Φ' Φ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem trans (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Φ' Φ'') :
    PlainSiteEquivalent Φ Φ'' :=
  let ⟨e⟩ := h; let ⟨e'⟩ := h'; ⟨e.trans e'⟩

/-- **Equivalent presentations are equivalent up to the sites of plain rays.** -/
theorem of_equivalent (h : Φ.PresentationEquivalent Φ') : PlainSiteEquivalent Φ Φ' :=
  let ⟨e⟩ := h; ⟨mapRays_equiv (fun π t => rename_forgetSite π.forward t) e⟩

/-- **A union of equivalent constellations is equivalent.** -/
theorem disjointUnion (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  unfold PlainSiteEquivalent
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_disjointUnion]
  exact ⟨e.disjointUnion e'⟩

/-- **A map of rays that keeps plain rays and commutes with renamings respects the
equivalence.** -/
theorem mapRays {F : Term signature → Term signature} (hF : ∀ t, PlainTerm t → F t = t)
    (hr : ∀ (π : VariablePermutation) (t : Term signature),
      Term.rename π.forward (F t) = F (Term.rename π.forward t))
    (h : PlainSiteEquivalent Φ Φ') : PlainSiteEquivalent (Φ.mapRays F) (Φ'.mapRays F) := by
  obtain ⟨e⟩ := h
  have key : ∀ X : RawConstellation signature, (X.mapRays F).mapRays forgetSite =
      (X.mapRays forgetSite).mapRays fun t => forgetSite (F t) := fun X => by
    rw [mapRays_comp, mapRays_comp]
    exact mapRays_congr_ref fun _ _ x _ => (forgetSite_comp hF x).symm
  unfold PlainSiteEquivalent
  rw [key, key]
  refine ⟨mapRays_equiv (fun π t => ?_) e⟩
  rw [rename_forgetSite, hr]

/-- **Relocation respects the equivalence.** -/
theorem relocate (ρ : SiteRelocation) (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (ρ.relocate Φ) (ρ.relocate Φ') :=
  h.mapRays (fun _ ht => ρ.ray_plain ht) fun π t => rename_ray π.forward t

/-- **Freezing respects the equivalence.** -/
theorem freeze (L : StableSite → Prop) (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (freeze L Φ) (freeze L Φ') :=
  h.mapRays (fun _ ht => freezeRay_plain ht) fun π t =>
    FrozenCutChecks.freezeRay_rename L π.forward t

end PlainSiteEquivalent

/-- **A constellation corresponds link for link to itself with its plain sites forgotten**, for
every selection: plain rays have no partner. -/
theorem linkCorrespondence_forget (S : Bool → Nat → Prop) (Φ : RawConstellation signature) :
    Φ.LinkCorrespondence (Φ.mapRays forgetSite) S S where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    by_cases h : PlainTerm r.value
    · exact ⟨fun hd => absurd hd (not_dual_plain_left h),
        fun hd => absurd hd (not_dual_plain_left (plainTerm_forgetSite_iff.mpr h))⟩
    · by_cases h' : PlainTerm s.value
      · exact ⟨fun hd => absurd hd (not_dual_plain_right h'),
          fun hd => absurd hd (not_dual_plain_right (plainTerm_forgetSite_iff.mpr h'))⟩
      · rw [forgetSite_of_not_plain h, forgetSite_of_not_plain h']
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm,
      forgetSite_of_not_plain fun h => not_dual_plain_left h hd,
      forgetSite_of_not_plain fun h => not_dual_plain_right h hd]
    exact SameLinkSolutions.of_underlying rfl rfl

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Contraction does not see, up to forgetting, whether plain sites were forgotten.** -/
theorem contracted_forget (B : Bool → Nat → Prop) (Φ : RawConstellation signature) :
    PlainSiteEquivalent (contracted hMGU (Φ.mapRays forgetSite) B) (contracted hMGU Φ B) :=
  contracted_across hMGU (linkCorrespondence_forget B Φ)
    (fun π t => rename_forgetSite π.forward t) fun r r' hr _ α hα => by
      rw [RawConstellation.mapRays_value r' r hr.symm]
      exact forgetSite_subst hα r.value

namespace PlainSiteEquivalent

include hMGU in
/-- **Contraction respects the equivalence**, for every selection. -/
theorem contracted {B : Bool → Nat → Prop} (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (contracted hMGU Φ B) (contracted hMGU Φ' B) :=
  ((contracted_forget hMGU B Φ).symm.trans (of_equivalent (contracted_equivalent hMGU h))).trans
    (contracted_forget hMGU B Φ')

include hMGU in
/-- **So does the frozen contraction.** -/
theorem frozenContraction {L : StableSite → Prop} (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (frozenContraction hMGU L Φ) (frozenContraction hMGU L Φ') :=
  (h.contracted hMGU).freeze L

include hMGU in
/-- **And the frozen cut**, on both sides. -/
theorem frozenCut {L : StableSite → Prop} (h : PlainSiteEquivalent Φ Φ')
    (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (frozenCut hMGU L Φ Ψ) (frozenCut hMGU L Φ' Ψ') :=
  (h.disjointUnion h').frozenContraction hMGU

end PlainSiteEquivalent

end Contraction

end Equivalent

/-! ## What the equivalence is, star by star -/

section Characterisation

variable {Φ Φ' : RawConstellation signature}

/-- **One ray up to the site of a plain ray**: the same ray, or `ℓ(u)` and `ℓ'(u)`, plain, for one
payload `u` and two sites. -/
def SameRayUpToSite (t t' : Term signature) : Prop :=
  t = t' ∨ ∃ (ℓ ℓ' : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u ∧
    t' = unaryApp ℓ'.colour u

/-- **The equivalence, star by star**: a bijection of the stars and, for each star, a bijection of
its rays and one renaming of its variables, under which corresponding rays are the same up to the
site of a plain ray. -/
theorem plainSiteEquivalent_iff : PlainSiteEquivalent Φ Φ' ↔
    ∃ b : IndexBijection Φ.Occurrence Φ'.Occurrence, ∀ o : Φ.Occurrence,
      ∃ (π : IndexBijection (Fin (Φ.starAt o).1) (Fin (Φ'.starAt (b.forward o)).1))
        (ν : VariablePermutation), ∀ i : Fin (Φ.starAt o).1,
          SameRayUpToSite (Term.rename ν.forward ((Φ.starAt o).2 i))
            ((Φ'.starAt (b.forward o)).2 (π.forward i)) := by
  constructor
  · rintro ⟨e⟩
    let up : Φ.Occurrence → (Φ.mapRays forgetSite).Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ _).symm ▸ o.property⟩
    let down : (Φ'.mapRays forgetSite).Occurrence → Φ'.Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ' _) ▸ o.property⟩
    let up' : Φ'.Occurrence → (Φ'.mapRays forgetSite).Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ' _).symm ▸ o.property⟩
    let down' : (Φ.mapRays forgetSite).Occurrence → Φ.Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩
    let b : IndexBijection Φ.Occurrence Φ'.Occurrence :=
      { forward := fun o => down (e.occurrence.forward (up o))
        backward := fun o => down' (e.occurrence.backward (up' o))
        leftInv := fun o => by
          have h := congrArg Subtype.val (e.occurrence.leftInv (up o))
          exact Subtype.ext h
        rightInv := fun o => by
          have h := congrArg Subtype.val (e.occurrence.rightInv (up' o))
          exact Subtype.ext h }
    refine ⟨b, fun o => ?_⟩
    have h1 := FrozenCutChecks.starAt_mapRays forgetSite Φ (up o) o.property
    have h2 := FrozenCutChecks.starAt_mapRays forgetSite Φ' (e.occurrence.forward (up o))
      (b.forward o).property
    let v : RawStar.VariantMap (RawStar.mapRays forgetSite (Φ.starAt o))
        (RawStar.mapRays forgetSite (Φ'.starAt (b.forward o))) :=
      (RawStar.VariantMap.ofEq h1.symm).trans ((e.star (up o)).trans (RawStar.VariantMap.ofEq h2))
    refine ⟨v.rays, v.permutation, fun i => forgetSite_eq_iff.mp ?_⟩
    rw [← rename_forgetSite]
    exact v.maps i
  · rintro ⟨b, hb⟩
    let up : Φ'.Occurrence → (Φ'.mapRays forgetSite).Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ' _).symm ▸ o.property⟩
    let down : (Φ.mapRays forgetSite).Occurrence → Φ.Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩
    let up' : Φ.Occurrence → (Φ.mapRays forgetSite).Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ _).symm ▸ o.property⟩
    let down' : (Φ'.mapRays forgetSite).Occurrence → Φ'.Occurrence := fun o =>
      ⟨o.val, (isSome_mapRays _ Φ' _) ▸ o.property⟩
    let c : IndexBijection (Φ.mapRays forgetSite).Occurrence (Φ'.mapRays forgetSite).Occurrence :=
      { forward := fun o => up (b.forward (down o))
        backward := fun o => up' (b.backward (down' o))
        leftInv := fun o => by
          have h := congrArg Subtype.val (b.leftInv (down o))
          exact Subtype.ext h
        rightInv := fun o => by
          have h := congrArg Subtype.val (b.rightInv (down' o))
          exact Subtype.ext h }
    refine ⟨⟨c, fun o => ?_⟩⟩
    let π := Classical.choose (hb (down o))
    let ν := Classical.choose (Classical.choose_spec (hb (down o)))
    have hν := Classical.choose_spec (Classical.choose_spec (hb (down o)))
    have h1 := FrozenCutChecks.starAt_mapRays forgetSite Φ o (down o).property
    have h2 := FrozenCutChecks.starAt_mapRays forgetSite Φ' (up (b.forward (down o)))
      (b.forward (down o)).property
    refine (RawStar.VariantMap.ofEq h1).trans
      ((?_ : RawStar.VariantMap _ _).trans (RawStar.VariantMap.ofEq h2.symm))
    exact ⟨π, ν, fun i => by
      show Term.rename ν.forward (forgetSite _) = forgetSite _
      rw [rename_forgetSite]
      exact forgetSite_eq_iff.mpr (hν i)⟩

end Characterisation

/-! ## The equivalence is invisible to the model -/

section Invisible

variable {L : StableSite → Prop} {Φ Φ' Ψ T : RawConstellation signature}

theorem locatedRay_forgetSite_iff {t : Term signature} :
    LocatedRay L (forgetSite t) ↔ LocatedRay L t := by
  by_cases h : PlainTerm t
  · exact ⟨fun _ => .inr h, fun _ => .inr (plainTerm_forgetSite_iff.mpr h)⟩
  · rw [forgetSite_of_not_plain h]

theorem located_forget_iff : Located L (Φ.mapRays forgetSite) ↔ Located L Φ := by
  constructor
  · intro h k p x hx
    refine locatedRay_forgetSite_iff.mp (h k p (forgetSite x) ?_)
    rw [rayRef_mapRays, hx]
    rfl
  · intro h k p x hx
    rw [rayRef_mapRays] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact locatedRay_forgetSite_iff.mpr (h k p y hy)

/-- **The universe does not see plain sites forgotten.** -/
theorem universe_forget_iff : Universe L (Φ.mapRays forgetSite) ↔ Universe L Φ := by
  have lc := linkCorrespondence_forget selectStable Φ
  refine and_congr ?_ located_forget_iff
  exact ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩,
      lc.symm.atMostOnePartner hone, lc.symm.finiteClasses hf⟩,
    fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mpr hN⟩,
      lc.atMostOnePartner hone, lc.finiteClasses hf⟩⟩

/-- **Nor does counting classes.** -/
theorem singleClass_forget_iff :
    (Φ.mapRays forgetSite).SingleClass selectStable ↔ Φ.SingleClass selectStable :=
  ⟨(linkCorrespondence_forget selectStable Φ).symm.singleClass,
    (linkCorrespondence_forget selectStable Φ).singleClass⟩

namespace PlainSiteEquivalent

theorem universe_iff (h : PlainSiteEquivalent Φ Φ') : Universe L Φ ↔ Universe L Φ' := by
  obtain ⟨e⟩ := h
  rw [← universe_forget_iff, ← universe_forget_iff (Φ := Φ')]
  exact ⟨fun h => h.of_equiv (fun _ h => h) e, fun h => h.of_equiv (fun _ h => h) e.symm⟩

theorem singleClass_iff (h : PlainSiteEquivalent Φ Φ') :
    Φ.SingleClass selectStable ↔ Φ'.SingleClass selectStable := by
  obtain ⟨e⟩ := h
  rw [← singleClass_forget_iff, ← singleClass_forget_iff (Φ := Φ')]
  exact ⟨RawConstellation.SingleClass.of_presentationEquiv e,
    RawConstellation.SingleClass.of_presentationEquiv e.symm⟩

/-- **Orthogonality does not see the sites of plain rays.** -/
theorem orthogonal_iff (h : PlainSiteEquivalent Φ Φ') :
    Orthogonal L T Φ ↔ Orthogonal L T Φ' :=
  have hu := (PlainSiteEquivalent.refl T).disjointUnion h
  and_congr hu.universe_iff hu.singleClass_iff

/-- **So membership of a negation does not.** -/
theorem neg_iff (h : PlainSiteEquivalent Φ Φ') {A : PreBehaviour signature} :
    neg L A Φ ↔ neg L A Φ' :=
  and_congr h.universe_iff (forall_congr' fun _ => imp_congr_right fun _ => h.orthogonal_iff)

/-- **Nor membership of the interpretation of a placement.** -/
theorem placed_iff (h : PlainSiteEquivalent Φ Φ') {Θ : Placement} : placed Θ Φ ↔ placed Θ Φ' :=
  h.neg_iff

/-- **Nor membership of the interpretation of a formula.** -/
theorem interp_iff (h : PlainSiteEquivalent Φ Φ') {C : Formula} {w : SequentVertex} :
    interp C w Φ ↔ interp C w Φ' := by
  rw [← neg_neg_interp C w]
  exact h.neg_iff

end PlainSiteEquivalent

end Invisible

/-! ## R0: the frozen contraction and relocation, up to the sites of plain rays -/

section Main

variable {ρ : SiteRelocation} {L M : StableSite → Prop}

/-- **Freezing and relocating in either order agree, the sites of plain rays forgotten.** -/
theorem freeze_relocate_forget {Ψ : RawConstellation signature} (hΨ : Located M Ψ) :
    (freeze (ρ.imageSites L) (ρ.relocate Ψ)).mapRays forgetSite =
      (ρ.relocate (freeze L Ψ)).mapRays forgetSite := by
  show ((Ψ.mapRays ρ.ray).mapRays (freezeRay _)).mapRays forgetSite =
    ((Ψ.mapRays (freezeRay L)).mapRays ρ.ray).mapRays forgetSite
  rw [mapRays_comp, mapRays_comp, mapRays_comp, mapRays_comp]
  refine mapRays_congr_ref fun k p x hx => ?_
  rcases hΨ k p x hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · by_cases h : L ℓ
    · rw [freezeRay_ray_siteRay ht h, ray_freezeRay_siteRay ht h, forgetSite_unaryApp _ ht,
        forgetSite_unaryApp _ ht]
    · rw [freezeRay_ray_of_not (M := fun _ => True) (.inl ⟨b, ℓ, t, trivial, ht, rfl⟩)
        fun h' => h ((hasSelectedColour_siteRay ht).mp h')]
  · rw [freezeRay_ray_of_not (M := M) (.inr hp) (PlainTerm.not_hasSelectedColour hp)]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **R0: the frozen contraction commutes with relocation, up to the sites of plain rays.** For a
located `X`, the frozen contraction of `ρX` at the sites of `ρL` is the relocated frozen contraction
of `X` at the sites of `L`, up to the choice of presentation and the sites of the plain rays
(`PlainSiteEquivalent`). Up to the choice of presentation alone it is not
(`not_frozenContraction_relocate`). -/
theorem frozenContraction_relocate_sites {X : RawConstellation signature} (hX : Located M X) :
    PlainSiteEquivalent (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X))
      (ρ.relocate (frozenContraction hMGU L X)) := by
  refine (PlainSiteEquivalent.of_equivalent (frozenContraction_relocate hMGU hX)).trans ?_
  unfold PlainSiteEquivalent
  rw [freeze_relocate_forget (contracted_located hMGU hX)]
  exact ⟨RawConstellation.PresentationEquiv.refl _⟩

/-- **The frozen cut of two relocated constellations**, up to the sites of plain rays. -/
theorem frozenCut_relocate_sites {X Y : RawConstellation signature} {M' : StableSite → Prop}
    (hX : Located M X) (hY : Located M' Y) :
    PlainSiteEquivalent (frozenCut hMGU (ρ.imageSites L) (ρ.relocate X) (ρ.relocate Y))
      (ρ.relocate (frozenCut hMGU L X Y)) := by
  have h := frozenContraction_relocate_sites hMGU (ρ := ρ) (L := L)
    (Located.disjointUnion hX hY)
  rwa [SiteRelocation.relocate_disjointUnion] at h

end Main

/-! ## Placements moved by a relocation -/

section Placements

variable {ρ σ : SiteRelocation} {Θ Θ' Θ₁ Θ₂ : Placement}

theorem movesBelow_comp {w w' w'' : SequentVertex} (h : ρ.MovesBelow w w')
    (h' : σ.MovesBelow w' w'') : (relocTrans ρ σ).MovesBelow w w'' := fun π => by
  rw [relocTrans_map, h π, h' π]

/-- **`ρ` moves the placement `Θ` onto `Θ'`**: the same formulas in the same order, the subtree of
each address moved onto that of its new one. -/
inductive Moves (ρ : SiteRelocation) : Placement → Placement → Prop where
  | nil : Moves ρ [] []
  | cons (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') {Θ Θ' : Placement}
      (t : Moves ρ Θ Θ') : Moves ρ ((C, w) :: Θ) ((C, w') :: Θ')

namespace Moves

theorem append {Θ₁' Θ₂' : Placement} (h₁ : Moves ρ Θ₁ Θ₁') (h₂ : Moves ρ Θ₂ Θ₂') :
    Moves ρ (Θ₁ ++ Θ₂) (Θ₁' ++ Θ₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons C h _ ih => exact .cons C h ih

/-- **A placement whose addresses keep their subtrees.** -/
theorem of_fixed : ∀ {Θ : Placement}, (∀ c ∈ Θ, ρ.MovesBelow c.2 c.2) → Moves ρ Θ Θ
  | [], _ => .nil
  | (C, _) :: _, h => .cons C (h _ List.mem_cons_self)
      (of_fixed fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **The placement at the addresses that a map gives.** -/
theorem of_map (g : SequentVertex → SequentVertex) :
    ∀ {Θ : Placement}, (∀ c ∈ Θ, ρ.MovesBelow c.2 (g c.2)) →
      Moves ρ Θ (Θ.map fun c => (c.1, g c.2))
  | [], _ => .nil
  | (C, _) :: _, h => .cons C (h _ List.mem_cons_self)
      (of_map g fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **The image of the sites is the sites of the image.** -/
theorem imageSites (h : Moves ρ Θ Θ') : ρ.imageSites (placedSites Θ) = placedSites Θ' := by
  induction h with
  | nil =>
      funext ℓ
      exact propext ⟨fun ⟨_, ⟨c, hc, _⟩, _⟩ => absurd hc List.not_mem_nil,
        fun ⟨c, hc, _⟩ => absurd hc List.not_mem_nil⟩
  | cons C hw _ ih =>
      rw [placedSites_cons, placedSites_cons, SiteRelocation.imageSites_sitesUnion,
        SiteRelocation.imageSites_formulaSites C hw, ih]

/-- **The image of the tests is the tests of the image.** -/
theorem image_placedTests (h : Moves ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placedTests Θ) = placedTests Θ' := by
  induction h with
  | nil =>
      funext Φ
      apply propext
      constructor
      · rintro ⟨Ψ, hΨ, rfl⟩
        subst hΨ
        exact CutWiring.relocate_emptyConstellation
      · rintro rfl
        exact ⟨_, rfl, CutWiring.relocate_emptyConstellation⟩
  | cons C hw _ ih =>
      show PreBehaviour.image ρ.relocate ((tests C _).pretensor (placedTests _)) =
        (tests C _).pretensor (placedTests _)
      rw [PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
        CutWiring.image_tests_moves C hw, ih]

/-- **The congruence of `placed` under relocation**: if `ρ` moves `Θ` onto `Θ'`, it sends the
interpretation of `Θ` onto that of `Θ'`. -/
theorem image_placed (h : Moves ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placed Θ) = placed Θ' := by
  unfold placed
  rw [← image_neg (placedSites Θ) (fun Φ hΦ =>
      SitePrefixed.of_objective (placedTests_located Θ hΦ).objective), h.imageSites,
    h.image_placedTests]

/-- **Membership, relocated.** -/
theorem placed_iff (h : Moves ρ Θ Θ') {Φ : RawConstellation signature} :
    placed Θ' (ρ.relocate Φ) ↔ placed Θ Φ := by
  rw [← h.image_placed]
  exact ⟨fun ⟨Ψ, hΨ, e⟩ => ρ.relocate_injective e ▸ hΨ, fun hΦ => ⟨Φ, hΦ, rfl⟩⟩

/-- **The new addresses are apart when the old ones are.** -/
theorem apart {w w' v v' : SequentVertex} (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v')
    (h : Apart (Below w) (Below v)) : Apart (Below w') (Below v') := by
  rintro ℓ ⟨π, rfl⟩ ⟨π', e⟩
  rw [← hw π, ← hv π'] at e
  have e' := ρ.injective e
  exact h _ ⟨π, rfl⟩ ⟨π', e'⟩

theorem mem_right {d : Formula × SequentVertex} (h : Moves ρ Θ Θ') (hd : d ∈ Θ') :
    ∃ c ∈ Θ, ρ.MovesBelow c.2 d.2 := by
  induction h with
  | nil => exact absurd hd List.not_mem_nil
  | cons C hw _ ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_, List.mem_cons_self, hw⟩
      · obtain ⟨c, hc, hm⟩ := ih hd
        exact ⟨c, List.mem_cons_of_mem _ hc, hm⟩

/-- **A moved apart placement is apart.** -/
theorem placedApart (h : Moves ρ Θ Θ') (hΘ : PlacedApart Θ) : PlacedApart Θ' := by
  induction h with
  | nil => exact hΘ
  | cons C hw t ih =>
      refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih hΘ.tail⟩
      obtain ⟨c, hc, hm⟩ := t.mem_right hd
      exact apart hw hm (hΘ.head c hc)

/-- **Two relocations, one after the other, against one**, on the sites of a placement. -/
theorem map_eq {ρ' : SiteRelocation} (h : Moves ρ Θ Θ₁) (h₁ : Moves σ Θ₁ Θ')
    (h' : Moves ρ' Θ Θ') : ∀ ℓ, placedSites Θ ℓ → σ.map (ρ.map ℓ) = ρ'.map ℓ := by
  induction h generalizing Θ' with
  | nil => exact fun ℓ ⟨c, hc, _⟩ => absurd hc List.not_mem_nil
  | cons C hw t ih =>
      cases h₁ with
      | cons _ hσ t₁ =>
        cases h' with
        | cons _ hw' t' =>
          intro ℓ hℓ
          rw [placedSites_cons] at hℓ
          rcases hℓ with hℓ | hℓ
          · obtain ⟨π, rfl⟩ := formulaSites_below C _ hℓ
            rw [hw π, hσ π, hw' π]
          · exact ih t₁ t' ℓ hℓ

/-- **A placement moved onto itself keeps its sites.** -/
theorem map_fixed (h : Moves ρ Θ Θ) : ∀ ℓ, placedSites Θ ℓ → ρ.map ℓ = ℓ := by
  have key : ∀ {Θ Θ' : Placement}, Moves ρ Θ Θ' → Θ = Θ' →
      ∀ ℓ, placedSites Θ ℓ → ρ.map ℓ = ℓ := by
    intro Θ Θ' h
    induction h with
    | nil => exact fun _ ℓ ⟨c, hc, _⟩ => absurd hc List.not_mem_nil
    | cons C hw t ih =>
        intro e ℓ hℓ
        injection e with e₁ e₂
        injection e₁ with _ ew
        subst ew
        rw [placedSites_cons] at hℓ
        rcases hℓ with hℓ | hℓ
        · obtain ⟨π, rfl⟩ := formulaSites_below C _ hℓ
          exact hw π
        · exact ih e₂ ℓ hℓ
  exact key h rfl

end Moves

/-- **Located constellations are relocated alike by relocations that agree on their sites.** -/
theorem relocate_congr_located {ρ ρ' : SiteRelocation} {L : StableSite → Prop}
    {Φ : RawConstellation signature} (hΦ : Located L Φ) (h : ∀ ℓ, L ℓ → ρ.map ℓ = ρ'.map ℓ) :
    ρ.relocate Φ = ρ'.relocate Φ :=
  mapRays_congr_ref fun k p x hx => by
    rcases hΦ k p x hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · rw [relocate_siteRay, relocate_siteRay, h ℓ hℓ]
    · rw [ρ.ray_plain hp, ρ'.ray_plain hp]

/-- **A relocation that keeps the sites of a constellation keeps it.** -/
theorem relocate_fixed {ρ : SiteRelocation} {L : StableSite → Prop}
    {Φ : RawConstellation signature} (hΦ : Located L Φ) (h : ∀ ℓ, L ℓ → ρ.map ℓ = ℓ) :
    ρ.relocate Φ = Φ :=
  TreeExecution.mapRays_eq_self fun k p x hx => by
    rcases hΦ k p x hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · rw [relocate_siteRay, h ℓ hℓ]
    · exact ρ.ray_plain hp

end Placements

/-! ## The frozen cut of two members at a relocated address -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {A : Formula} {w w' v v' : SequentVertex} {Γ Γ' Δ Δ' : Placement}
  {Φ Ψ : RawConstellation signature}

/-- **The frozen cut at a relocated address, exactly**: for members `Φ` of `⊢ A, Γ` and `Ψ` of
`⊢ A^⊥, Δ`, with `w`, `Γ` and `Δ` moved by `ρ`, the cut of `ρΦ` and `ρΨ` at `w'` is the contraction
of the old cut, relocated, then frozen at the sites of `A` at `w'`. -/
theorem cut_relocate (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    (hw : ρ.MovesBelow w w') :
    (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ)).PresentationEquivalent
      (freeze (formulaSites A w') (ρ.relocate (contracted hMGU (Φ.disjointUnion Ψ)
        (siteColours (formulaSites A w))))) := by
  have h := frozenContraction_relocate hMGU (ρ := ρ) (L := formulaSites A w)
    (Located.disjointUnion hΦ.1.2 hΨ.1.2)
  rwa [SiteRelocation.imageSites_formulaSites A hw, SiteRelocation.relocate_disjointUnion] at h

/-- **R0 for the frozen cut of two members.** For `Φ` in `⊢ A, Γ` and `Ψ` in `⊢ A^⊥, Δ`, `A` and
`A^⊥` at one address `w`, with `w`, `Γ` and `Δ` moved by `ρ` onto `w'`, `Γ'` and `Δ'`: `ρΦ` and `ρΨ`
are members of the moved sequents, their frozen cut at `w'` is the relocated frozen cut at `w`, up
to the choice of presentation and the sites of plain rays, and the one is a member of `⊢ Γ', Δ'`
exactly when the other is one of `⊢ Γ, Δ`. No placement need be apart. -/
theorem cut_relocate_sites (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    (hw : ρ.MovesBelow w w') (hΓ : Moves ρ Γ Γ') (hΔ : Moves ρ Δ Δ') :
    placed ((A, w') :: Γ') (ρ.relocate Φ) ∧ placed ((A.dual, w') :: Δ') (ρ.relocate Ψ) ∧
      PlainSiteEquivalent
        (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ))
        (ρ.relocate (frozenCut hMGU (formulaSites A w) Φ Ψ)) ∧
      (placed (Γ' ++ Δ') (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ)) ↔
        placed (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) Φ Ψ)) := by
  have hs : PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ))
      (ρ.relocate (frozenCut hMGU (formulaSites A w) Φ Ψ)) := by
    have h := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w) hΦ.1.2 hΨ.1.2
    rwa [SiteRelocation.imageSites_formulaSites A hw] at h
  exact ⟨(Moves.cons A hw hΓ).placed_iff.mpr hΦ, (Moves.cons A.dual hw hΔ).placed_iff.mpr hΨ, hs,
    hs.placed_iff.trans (hΓ.append hΔ).placed_iff⟩

end Cut

/-! ## The wired cut, with its two interface addresses moved -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {A : Formula} {w w' v v' : SequentVertex} {Γ Γ' Δ Δ' : Placement}
  {Φ Ψ : RawConstellation signature}

/-- **The interface of the wired cut**: the sites of `A` at `w` and those of `A` at `v`. -/
abbrev wiredSites (A : Formula) (w v : SequentVertex) : StableSite → Prop :=
  siteOr (formulaSites A w) (formulaSites A v)

/-- **The wired cut** of `Φ`, with `A` at `w`, and `Ψ`, with `A^⊥` at `v`, through the cut wires of
`A` from `w` (with `A^⊥`) to `v` (with `A`): the frozen contraction, at the interface, of
`Φ ⊎ K ⊎ Ψ`. The two addresses are apart in the applications. -/
noncomputable abbrev wiredCut (A : Formula) (w v : SequentVertex)
    (Φ Ψ : RawConstellation signature) : RawConstellation signature :=
  frozenContraction hMGU (wiredSites A w v)
    (compose Φ (ofPairs (CutWiring.cutWirePairs A w v)) Ψ)

theorem cutWirePairs_relocate : ∀ (A : Formula) {w w' v v' : SequentVertex},
    ρ.MovesBelow w w' → ρ.MovesBelow v v' →
    (CutWiring.cutWirePairs A w v).map
        (fun e => ((e.1.1, ρ.map e.1.2), (e.2.1, ρ.map e.2.2))) =
      CutWiring.cutWirePairs A w' v'
  | .atom _, _, _, _, _, h, h' => by
      show [((false, ρ.map _), (true, ρ.map _))] = [((false, _), (true, _))]
      rw [h.root, h'.root]
  | .negAtom _, _, _, _, _, h, h' => by
      show [((true, ρ.map _), (false, ρ.map _))] = [((true, _), (false, _))]
      rw [h.root, h'.root]
  | .tensor a b, _, _, _, _, h, h' => by
      simp only [CutWiring.cutWirePairs, List.map_append]
      rw [cutWirePairs_relocate a (h.child .left) (h'.child .left),
        cutWirePairs_relocate b (h.child .right) (h'.child .right)]
  | .par a b, _, _, _, _, h, h' => by
      simp only [CutWiring.cutWirePairs, List.map_append]
      rw [cutWirePairs_relocate a (h.child .left) (h'.child .left),
        cutWirePairs_relocate b (h.child .right) (h'.child .right)]

/-- **The cut wires, relocated.** -/
theorem relocate_cutWires (A : Formula) (h : ρ.MovesBelow w w') (h' : ρ.MovesBelow v v') :
    ρ.relocate (ofPairs (CutWiring.cutWirePairs A w v)) =
      ofPairs (CutWiring.cutWirePairs A w' v') := by
  rw [relocate_ofPairs, cutWirePairs_relocate A h h']

theorem relocate_compose (P K Q : RawConstellation signature) :
    ρ.relocate (compose P K Q) = compose (ρ.relocate P) (ρ.relocate K) (ρ.relocate Q) := by
  unfold compose
  rw [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion]

theorem imageSites_wiredSites (A : Formula) (h : ρ.MovesBelow w w') (h' : ρ.MovesBelow v v') :
    ρ.imageSites (wiredSites A w v) = wiredSites A w' v' := by
  have e := SiteRelocation.imageSites_sitesUnion (L₁ := formulaSites A w) (L₂ := formulaSites A v) ρ
  rw [SiteRelocation.imageSites_formulaSites A h, SiteRelocation.imageSites_formulaSites A h'] at e
  exact e

/-- **The wires' rays are site rays**, at some site. -/
theorem located_ofPairs (l : List (SignedSite × SignedSite)) :
    Located (fun _ => True) (ofPairs l) := fun _ _ _ hx => by
  obtain ⟨-, y, -, rfl⟩ := rayRef_ofPairs_lt hx
  exact .inl ⟨y.1, y.2, X, trivial, plainTerm_X, rfl⟩

theorem located_compose {L₁ L₂ L₃ : StableSite → Prop} {P K Q : RawConstellation signature}
    (hP : Located L₁ P) (hK : Located L₂ K) (hQ : Located L₃ Q) :
    Located (fun ℓ => (L₁ ℓ ∨ L₂ ℓ) ∨ L₃ ℓ) (compose P K Q) :=
  Located.disjointUnion (Located.disjointUnion hP hK) hQ

/-- **The wired cut at relocated addresses, exactly**: the contraction of the old one, relocated,
then frozen at the new interface. -/
theorem wiredCut_relocate {M M' : StableSite → Prop} (hΦ : Located M Φ) (hΨ : Located M' Ψ)
    (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v') :
    (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ)).PresentationEquivalent
      (freeze (wiredSites A w' v') (ρ.relocate (contracted hMGU
        (compose Φ (ofPairs (CutWiring.cutWirePairs A w v)) Ψ)
        (siteColours (wiredSites A w v))))) := by
  have h := frozenContraction_relocate hMGU (ρ := ρ) (L := wiredSites A w v)
    (located_compose hΦ (located_ofPairs (CutWiring.cutWirePairs A w v)) hΨ)
  rwa [imageSites_wiredSites A hw hv, relocate_compose, relocate_cutWires A hw hv] at h

/-- **R0 for the wired cut**: with its two interface addresses moved by `ρ`, it is the relocated
wired cut, up to the choice of presentation and the sites of plain rays. -/
theorem wiredCut_relocate_sites {M M' : StableSite → Prop} (hΦ : Located M Φ) (hΨ : Located M' Ψ)
    (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v') :
    PlainSiteEquivalent (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ))
      (ρ.relocate (wiredCut hMGU A w v Φ Ψ)) := by
  have h := frozenContraction_relocate_sites hMGU (ρ := ρ) (L := wiredSites A w v)
    (located_compose hΦ (located_ofPairs (CutWiring.cutWirePairs A w v)) hΨ)
  rwa [imageSites_wiredSites A hw hv, relocate_compose, relocate_cutWires A hw hv] at h

/-- **R0 for the wired cut of two members.** For `Φ` in `⊢ A, Γ` with `A` at `w`, and `Ψ` in
`⊢ A^⊥, Δ` with `A^⊥` at `v`, all moved by `ρ`: the moved members are members of the moved sequents,
the wires of `A` go to its wires between the new addresses, which are a member of their identity
(W0's `placed_cutWires`, when `w'` and `v'` are apart), their wired cut is the relocated wired cut up
to the choice of presentation and the sites of plain rays, and the one is a member of `⊢ Γ', Δ'`
exactly when the other is one of `⊢ Γ, Δ`. -/
theorem wiredCut_relocate_members (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, v) :: Δ) Ψ)
    (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v') (hΓ : Moves ρ Γ Γ') (hΔ : Moves ρ Δ Δ') :
    placed ((A, w') :: Γ') (ρ.relocate Φ) ∧ placed ((A.dual, v') :: Δ') (ρ.relocate Ψ) ∧
      ρ.relocate (ofPairs (CutWiring.cutWirePairs A w v)) =
        ofPairs (CutWiring.cutWirePairs A w' v') ∧
      PlainSiteEquivalent (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ))
        (ρ.relocate (wiredCut hMGU A w v Φ Ψ)) ∧
      (placed (Γ' ++ Δ') (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ)) ↔
        placed (Γ ++ Δ) (wiredCut hMGU A w v Φ Ψ)) :=
  have hs := wiredCut_relocate_sites hMGU hΦ.1.2 hΨ.1.2 hw hv
  ⟨(Moves.cons A hw hΓ).placed_iff.mpr hΦ, (Moves.cons A.dual hv hΔ).placed_iff.mpr hΨ,
    relocate_cutWires A hw hv, hs, hs.placed_iff.trans (hΓ.append hΔ).placed_iff⟩

/-- **The library's cut wiring at roots, relocated**: `K_A(n, m)` goes to `K_A(n', m')`. -/
theorem relocate_oneCutWiring (A : Formula) {n m n' m' : Nat} (hnm : n ≠ m) (hnm' : n' ≠ m')
    (hn : ρ.MovesBelow (n, []) (n', [])) (hm : ρ.MovesBelow (m, []) (m', [])) :
    ρ.relocate (oneCutWiring A n m) = oneCutWiring A n' m' := by
  rw [CutWiring.oneCutWiring_eq_ofPairs A hnm, CutWiring.oneCutWiring_eq_ofPairs A hnm',
    relocate_cutWires A hn hm]

end Wired

/-! ## The choice of the interface addresses -/

section Choice

variable {w w' v v' w₀ v₀ : SequentVertex}

/-- **The exchange of two subtrees keeps a subtree apart from both.** -/
theorem swap_keeps {u p q : SequentVertex} (hp : Apart (Below u) (Below p))
    (hq : Apart (Below u) (Below q)) : (swapReloc p q).MovesBelow u u := fun π => by
  by_cases hpq : Apart (Below p) (Below q)
  · exact swapReloc_fix hpq (fun h => hp _ (BlockFacts.below_address π) h)
      (fun h => hq _ (BlockFacts.below_address π) h)
  · exact CutWiring.swapReloc_neg hpq _

theorem apart_comm {u p : SequentVertex} (h : Apart (Below u) (Below p)) :
    Apart (Below p) (Below u) := fun ℓ h₁ h₂ => h ℓ h₂ h₁

theorem apart_of_index {u p : SequentVertex} (h : u.1 ≠ p.1) : Apart (Below u) (Below p) :=
  fun _ h₁ h₂ => h ((index_of_below h₁).symm.trans (index_of_below h₂))

/-- **A relocation moving one address onto another, that keeps a placement apart from both**:
through a fresh address. -/
theorem exists_reloc_moving_one (Θ : Placement) (hw : ∀ c ∈ Θ, Apart (Below c.2) (Below w))
    (hw' : ∀ c ∈ Θ, Apart (Below c.2) (Below w')) :
    ∃ σ : SiteRelocation, σ.MovesBelow w w' ∧ ∀ c ∈ Θ, σ.MovesBelow c.2 c.2 := by
  let N := max (freshIndex Θ) (max (w.1 + 1) (w'.1 + 1))
  let s : SequentVertex := (N, [])
  have hs : ∀ c ∈ Θ, Apart (Below c.2) (Below s) := fun c hc => apart_of_index (by
    have := lt_freshIndex hc
    show c.2.1 ≠ N
    omega)
  have hws : Apart (Below w) (Below s) := apart_of_index (by show w.1 ≠ N; omega)
  have hsw' : Apart (Below s) (Below w') := apart_of_index (by show N ≠ w'.1; omega)
  exact ⟨relocTrans (swapReloc w s) (swapReloc s w'),
    movesBelow_comp (swapReloc_movesBelow hws) (swapReloc_movesBelow hsw'),
    fun c hc => movesBelow_comp (swap_keeps (hw c hc) (hs c hc))
      (swap_keeps (hs c hc) (hw' c hc))⟩

/-- **A relocation moving two apart addresses onto two apart addresses, that keeps a placement
apart from all four**: through two fresh addresses, whatever the overlap of the old pair with the
new one. -/
theorem exists_reloc_moving (Θ : Placement) (hwv : Apart (Below w) (Below v))
    (hwv' : Apart (Below w') (Below v')) (hw : ∀ c ∈ Θ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Θ, Apart (Below c.2) (Below v)) (hw' : ∀ c ∈ Θ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Θ, Apart (Below c.2) (Below v')) :
    ∃ σ : SiteRelocation, σ.MovesBelow w w' ∧ σ.MovesBelow v v' ∧
      ∀ c ∈ Θ, σ.MovesBelow c.2 c.2 := by
  let N := max (freshIndex Θ) (max (max (w.1 + 1) (v.1 + 1)) (max (w'.1 + 1) (v'.1 + 1)))
  let s : SequentVertex := (N, [])
  let s' : SequentVertex := (N + 1, [])
  have hs : ∀ c ∈ Θ, Apart (Below c.2) (Below s) := fun c hc => apart_of_index (by
    have := lt_freshIndex hc
    show c.2.1 ≠ N
    omega)
  have hs' : ∀ c ∈ Θ, Apart (Below c.2) (Below s') := fun c hc => apart_of_index (by
    have := lt_freshIndex hc
    show c.2.1 ≠ N + 1
    omega)
  have hss' : Apart (Below s) (Below s') := apart_of_index (by show N ≠ N + 1; omega)
  have hws : Apart (Below w) (Below s) := apart_of_index (by show w.1 ≠ N; omega)
  have hvs : Apart (Below v) (Below s) := apart_of_index (by show v.1 ≠ N; omega)
  have hvs' : Apart (Below v) (Below s') := apart_of_index (by show v.1 ≠ N + 1; omega)
  have hw's : Apart (Below w') (Below s) := apart_of_index (by show w'.1 ≠ N; omega)
  have hw's' : Apart (Below w') (Below s') := apart_of_index (by show w'.1 ≠ N + 1; omega)
  have hv's' : Apart (Below v') (Below s') := apart_of_index (by show v'.1 ≠ N + 1; omega)
  refine ⟨relocTrans (swapReloc w s) (relocTrans (swapReloc v s')
    (relocTrans (swapReloc s w') (swapReloc s' v'))), ?_, ?_, fun c hc => ?_⟩
  · -- `w` to `s`, then kept, then to `w'`, then kept
    exact movesBelow_comp (swapReloc_movesBelow hws) (movesBelow_comp
      (swap_keeps (apart_comm hvs) hss') (movesBelow_comp (swapReloc_movesBelow (apart_comm hw's))
        (swap_keeps hw's' hwv')))
  · -- `v` kept, then to `s'`, then kept, then to `v'`
    exact movesBelow_comp (swap_keeps (apart_comm hwv) hvs) (movesBelow_comp
      (swapReloc_movesBelow hvs') (movesBelow_comp (swap_keeps (apart_comm hss')
        (apart_comm hw's')) (swapReloc_movesBelow (apart_comm hv's'))))
  · exact movesBelow_comp (swap_keeps (hw c hc) (hs c hc)) (movesBelow_comp
      (swap_keeps (hv c hc) (hs' c hc)) (movesBelow_comp (swap_keeps (hs c hc) (hw' c hc))
        (swap_keeps (hs' c hc) (hv' c hc))))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ Δ Γ₀ Δ₀ : Placement} {Φ Ψ : RawConstellation signature}
  {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}

/-- **A frozen cut is located at the conclusion.** -/
theorem located_frozenCut (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    Located (placedSites (Γ ++ Δ)) (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  refine freeze_located (contracted_located hMGU ?_)
  refine (Located.disjointUnion hΦ.1.2 hΨ.1.2).mono fun ℓ h => ?_
  rw [placedSites_cons, placedSites_cons, formulaSites_dual] at h
  rw [placedSites_append]
  rcases h with (h | h) | (h | h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- **A wired cut is located at the conclusion.** -/
theorem located_wiredCut (hwv : Apart (Below w) (Below v)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, v) :: Δ) Ψ) :
    Located (placedSites (Γ ++ Δ)) (wiredCut hMGU A w v Φ Ψ) := by
  refine freeze_located (contracted_located hMGU ?_)
  refine (located_compose hΦ.1.2 (CutWiring.placed_cutWires A hwv).1.2 hΨ.1.2).mono fun ℓ h => ?_
  rw [placedSites_cons, placedSites_cons, placedSites_cons, placedSites_cons, formulaSites_dual,
    formulaSites_dual] at h
  rw [placedSites_append]
  rcases h with ((h | h) | (h | h | h)) | (h | h)
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · obtain ⟨c, hc, -⟩ := h
    exact absurd hc List.not_mem_nil
  · exact .inl (.inr h)
  · exact .inr (.inr h)

/-- **The choice of the interface address is immaterial, up to the sites of plain rays**: the same-
address form. Let `Φ` and `Ψ` be members with `A` at `w₀` and `A^⊥` at `v₀`. Relocate them in two
ways: `ρ₁` and `ρ₂` put both interfaces at `w`, `ρ₁'` and `ρ₂'` at `w'`, and the contexts go to the
same placements `Γ`, `Δ`, apart from `w` and `w'`. Then the two frozen cuts are equivalent up to the
choice of presentation and the sites of plain rays. -/
theorem cut_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ) (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : Moves ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : Moves ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, w) :: Δ))
    (h₁' : Moves ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : Moves ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, w') :: Δ))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w')) :
    PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A w) (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (frozenCut hMGU (formulaSites A w') (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) := by
  obtain ⟨σ, hσ, hσΘ⟩ := exists_reloc_moving_one (Γ ++ Δ) hw hw'
  have hΓ : Moves σ Γ Γ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_left _ hc)
  have hΔ : Moves σ Δ Δ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_right _ hc)
  have p₁ : placed ((A, w) :: Γ) (ρ₁.relocate Φ) := h₁.placed_iff.mpr hΦ
  have p₂ : placed ((A.dual, w) :: Δ) (ρ₂.relocate Ψ) := h₂.placed_iff.mpr hΨ
  have e₁ : σ.relocate (ρ₁.relocate Φ) = ρ₁'.relocate Φ := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hΦ.1.2 (h₁.map_eq (.cons A hσ hΓ) h₁')
  have e₂ : σ.relocate (ρ₂.relocate Ψ) = ρ₂'.relocate Ψ := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hΨ.1.2 (h₂.map_eq (.cons A.dual hσ hΔ) h₂')
  have r := (cut_relocate_sites hMGU p₁ p₂ hσ hΓ hΔ).2.2.1
  rw [e₁, e₂, relocate_fixed (located_frozenCut hMGU p₁ p₂) (hΓ.append hΔ).map_fixed] at r
  exact r.symm

/-- **The choice of the two interface addresses is immaterial, up to the sites of plain rays**: the
wired form. Let `Φ` and `Ψ` be members with `A` at `w₀` and `A^⊥` at `v₀`. Relocate them in two ways:
`ρ₁` and `ρ₂` put the interfaces at `w` and `v`, `ρ₁'` and `ρ₂'` at `w'` and `v'`, and the contexts go
to the same placements `Γ`, `Δ`, each pair of interface addresses apart, and apart from the contexts.
Then the two wired cuts, through the wires of `A` between the two addresses, are equivalent up to the
choice of presentation and the sites of plain rays. -/
theorem wiredCut_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ)
    (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : Moves ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : Moves ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : Moves ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : Moves ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) :
    PlainSiteEquivalent (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) := by
  obtain ⟨σ, hσ, hσ', hσΘ⟩ := exists_reloc_moving (Γ ++ Δ) hwv hwv' hw hv hw' hv'
  have hΓ : Moves σ Γ Γ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_left _ hc)
  have hΔ : Moves σ Δ Δ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_right _ hc)
  have p₁ : placed ((A, w) :: Γ) (ρ₁.relocate Φ) := h₁.placed_iff.mpr hΦ
  have p₂ : placed ((A.dual, v) :: Δ) (ρ₂.relocate Ψ) := h₂.placed_iff.mpr hΨ
  have e₁ : σ.relocate (ρ₁.relocate Φ) = ρ₁'.relocate Φ := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hΦ.1.2 (h₁.map_eq (.cons A hσ hΓ) h₁')
  have e₂ : σ.relocate (ρ₂.relocate Ψ) = ρ₂'.relocate Ψ := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hΨ.1.2 (h₂.map_eq (.cons A.dual hσ' hΔ) h₂')
  have r := wiredCut_relocate_sites hMGU (A := A) p₁.1.2 p₂.1.2 hσ hσ'
  rw [e₁, e₂, relocate_fixed (located_wiredCut hMGU hwv p₁ p₂) (hΓ.append hΔ).map_fixed] at r
  exact r.symm

/-- **In particular, membership of the conclusion does not depend on the choice.** -/
theorem wiredCut_mem_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ)
    (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : Moves ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : Moves ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : Moves ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : Moves ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) {Θ : Placement} :
    placed Θ (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ)) ↔
      placed Θ (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) :=
  (wiredCut_independent hMGU hΦ hΨ h₁ h₂ h₁' h₂' hwv hwv' hw hv hw' hv').placed_iff

end Choice

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation
