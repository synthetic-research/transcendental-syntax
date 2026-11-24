import Probe.FrozenCutCoherence
import Probe.CutWiringMembership
import Probe.PlacedPerm

/-!
# Probe (R0, #58 C3): the frozen cut and relocation

Research probe, never merged. Under `hMGU`. How track C's frozen contraction
(`FrozenCutCoherence.frozenContraction`: contract at the sites of `L`, then freeze there), the
frozen cut and the wired cut behave under the model's relocations `ρ.relocate`, and whether the
fresh addresses of a wired composition matter.

**Contraction commutes with relocation**, up to the choice of presentation, for located
constellations, with no hypothesis on links or partners (`contracted_relocate`; with every stable
site selected, `contracted_relocate_stable`, `execution_relocate`). From contraction along a
link-for-link correspondence (`contracted_across`): corresponding classes have one principal
solution, and the free rays correspond.

**The frozen contraction does not, up to the choice of presentation alone.** A relocation renames the
colour at the head of a site ray and moves no plain ray, and freezing keeps the site's symbol. So the
ray `±ℓ(t)` at a site of `L`, relocated then frozen, is the plain ray `(ρℓ)(t)`; frozen then
relocated, it is `ℓ(t)` (`freezeRay_ray_siteRay`, `ray_freezeRay_siteRay`). Every other ray is the
same in the two orders (`freezeRay_ray_of_not`).
- Minimal example (`not_frozenContraction_relocate`): `[±ℓ(X)]`, `L = {ℓ}`, `ρ` moving `ℓ`.
- With members (`cut_address_dependent`, `not_cut_relocate`, `wiredCut_address_dependent`): `∅` in
  `⊢ Xᵢ^⊥` against the axiom's vehicle in `⊢ Xᵢ, Xᵢ^⊥`, the axiom's other leaf at `u`. The frozen cut at
  the address `w` is `[w(X), −u(X)]`, with `w(X)` plain, and so is the wired cut through `w` and `v`.
  So the address `w` can be read in the result.

**What holds.**
- *Exactly*: the frozen contraction of `ρX` is the contraction of `X`, relocated, then frozen
  (`frozenContraction_relocate`). It is the relocated frozen contraction when no ray is left at a site
  of `L` that `ρ` moves (`frozenContraction_relocate_of_fixed`, `_of_noSelectedRay`, `_of_located`).
- *With plain sites moved too*: for the relocation that renames the heads of plain rays as well
  (`fullRelocate`), the frozen contraction commutes with it, up to the choice of presentation, for
  located constellations with no variable as a ray (`frozenContraction_fullRelocate`,
  `frozenContraction_relocate_full`).
- *Up to the sites of plain rays* (`PlainSiteEquivalent`): star by star a bijection of rays and one
  renaming of variables, corresponding rays being one ray, or `ℓ(u)` and `ℓ'(u)`, plain, for one
  payload `u` (`plainSiteEquivalent_iff`). The frozen contraction commutes with relocation up to it
  (`frozenContraction_relocate_sites`), and so do the frozen cut and the frozen execution. It is the
  equality of the presentations with the sites of plain rays forgotten, for which the commutation
  is exact (`forget_frozenContraction_relocate`). It keeps the stars, empty ones included, every site
  ray, the number of plain rays of a star, their payloads and the sharing of variables.

**The equivalence is a congruence and the model does not see it.** It is respected by unions,
relocation, freezing, contraction for every selection, the frozen contraction, the frozen cut and
the wired cut (`PlainSiteEquivalent.*`), and invisible to the universe, to counting classes, to
orthogonality, and to membership of negations, of placements and of formulas
(`PlainSiteEquivalent.orthogonal_iff`, `neg_iff`, `placed_iff`, `interp_iff`).

**Members.** A relocation moving a placement onto another (`Moves`) sends the interpretation of the
one onto that of the other (`Moves.image_placed`, `Moves.placed_iff`). The frozen cut of two members
at a relocated address, with its contexts moved (`cut_relocate_sites`), and the wired cut with its
two interface addresses moved (`wiredCut_relocate_members`, through W0's wires), are the relocated
ones up to the equivalence, and members of the conclusion together.

**The choice of the interface addresses is immaterial up to the equivalence** (`cut_independent`,
`wiredCut_independent`; at fresh roots, `comp_independent`): two members, relocated in two ways that
put their interfaces at fresh addresses and their contexts at the same placements, have equivalent
cuts, whatever the overlap of the two choices. Some relocation moves the one choice onto the other
and keeps the contexts (`exists_reloc_moving`), and a cut is located at its conclusion. Where the
contraction leaves no ray at the interface, they are equivalent presentations
(`wiredCut_independent_of_noSelectedRay`).

**What is not claimed.** That the cuts are members (track A's closure); that the equivalence is the
coarsest one with these properties; anything about constellations that are not located.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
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

/-- **The same with every stable site selected**, as the model's cut executes. -/
theorem contracted_relocate_stable {X : RawConstellation signature} (hX : Located M X) :
    (contracted hMGU (ρ.relocate X) selectStable).PresentationEquivalent
      (ρ.relocate (contracted hMGU X selectStable)) := by
  have h := contracted_across hMGU (SiteRelocation.linkCorrespondence (ρ := ρ) hX.objective)
    (f := ρ.ray) (g := id) (fun _ _ => rfl) fun r r' hr _ α hα => by
      show Term.subst α r'.value = _
      rw [RawConstellation.mapRays_value r' r hr.symm, subst_ray hα]
  rwa [mapRays_id] at h

/-- **The model's execution commutes with relocation**, up to the choice of presentation, for
located constellations: no ray need be linked, and a ray with no partner may be a variable. -/
theorem execution_relocate {X : RawConstellation signature} (hX : Located M X) :
    (rayInjectiveExecutionRaw hMGU (ρ.relocate X) selectStable).PresentationEquivalent
      (ρ.relocate (rayInjectiveExecutionRaw hMGU X selectStable)) := by
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := ρ.relocate X) (B := selectStable)
  obtain ⟨b⟩ := contracted_relocate_stable hMGU (ρ := ρ) hX
  obtain ⟨c⟩ := execution_presentationEquivalent hMGU (R := X) (B := selectStable)
  exact ⟨(a.trans b).trans
    (mapRays_equiv (g := ρ.ray) (fun π t => rename_ray π.forward t) c).symm⟩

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
(`not_frozenContraction_relocate`): the two differ at the frozen rays, where `±ℓ(t)` becomes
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

/-- **In particular when the contraction is located apart from `L`**, as the cut of two MIX-free
derivations is at its conclusion (`FrozenCutChecks.frozen_cut_conservative`). -/
theorem frozenContraction_relocate_of_located {K : StableSite → Prop}
    {X : RawConstellation signature} (hX : Located M X) (hap : Apart L K)
    (hloc : Located K (contracted hMGU X (siteColours L))) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU L X)) :=
  frozenContraction_relocate_of_noSelectedRay hMGU hX (noSelectedRay_of_apart hap hloc)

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

/-- **A ray that is not plain**, a site ray in a located constellation, **is the same ray.** -/
theorem SameRayUpToSite.eq_of_not_plain {t t' : Term signature} (h : SameRayUpToSite t t')
    (ht : ¬ PlainTerm t) : t = t' :=
  h.resolve_right fun ⟨_, _, _, hu, e, _⟩ => ht (e ▸ plainTerm_unaryApp hu)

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

omit hMGU in
/-- **Relocation keeps and reflects plainness.** -/
theorem plainTerm_ray_iff {t : Term signature} : PlainTerm (ρ.ray t) ↔ PlainTerm t := by
  cases t with
  | var x => exact Iff.rfl
  | app h args =>
    cases h with
    | plain f => exact Iff.rfl
    | colour b f hf => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

omit hMGU in
/-- **Forgetting the sites of plain rays commutes with relocation**, ray by ray. -/
theorem forgetSite_ray (t : Term signature) : forgetSite (ρ.ray t) = ρ.ray (forgetSite t) := by
  by_cases h : PlainTerm t
  · rw [ρ.ray_plain h, ρ.ray_plain (plainTerm_forgetSite_iff.mpr h)]
  · rw [forgetSite_of_not_plain fun h' => h (plainTerm_ray_iff.mp h'), forgetSite_of_not_plain h]

/-- **With the sites of plain rays forgotten, the commutation is exact**: were a ray frozen to the
plain ray of one fixed symbol, the frozen contraction would commute with relocation up to the choice
of presentation. -/
theorem forget_frozenContraction_relocate {X : RawConstellation signature} (hX : Located M X) :
    ((frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).mapRays
        forgetSite).PresentationEquivalent
      (ρ.relocate ((frozenContraction hMGU L X).mapRays forgetSite)) := by
  have h := frozenContraction_relocate_sites hMGU (ρ := ρ) (L := L) hX
  unfold PlainSiteEquivalent at h
  have e : (ρ.relocate (frozenContraction hMGU L X)).mapRays forgetSite =
      ρ.relocate ((frozenContraction hMGU L X).mapRays forgetSite) := by
    show (RawConstellation.mapRays ρ.ray _).mapRays forgetSite =
      (RawConstellation.mapRays forgetSite _).mapRays ρ.ray
    rw [mapRays_comp, mapRays_comp]
    exact mapRays_congr_ref fun _ _ x _ => forgetSite_ray x
  rwa [e] at h

/-- **The frozen execution**, the model's execution frozen at `L` (track C's `frozenExecution`),
commutes with relocation up to the sites of plain rays. -/
theorem frozenExecution_relocate_sites {X : RawConstellation signature} (hX : Located M X) :
    PlainSiteEquivalent
      (FrozenCutCoherence.frozenExecution hMGU (ρ.imageSites L) (ρ.relocate X))
      (ρ.relocate (FrozenCutCoherence.frozenExecution hMGU L X)) := by
  obtain ⟨e⟩ := execution_relocate hMGU (ρ := ρ) hX
  have hloc : Located M (rayInjectiveExecutionRaw hMGU X selectStable) := by
    obtain ⟨c⟩ := execution_presentationEquivalent hMGU (R := X) (B := selectStable)
    exact Located.of_presentationEquiv c.symm (contracted_located hMGU hX)
  refine (PlainSiteEquivalent.of_equivalent
    ⟨FrozenCutChecks.freeze_equiv (ρ.imageSites L) e⟩).trans ?_
  unfold PlainSiteEquivalent
  rw [freeze_relocate_forget hloc]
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

/-! ## The relocation that moves plain sites too -/

section Full

variable {ρ : SiteRelocation} {L M : StableSite → Prop} {t : Term signature}

/-- **The renaming of heads by a relocation, plain heads included**: each site symbol at the head of
a ray, plain or coloured, becomes its image's. The library's `SiteRelocation.heads` is the identity
on plain symbols; its full shift (`SiteRelocation.fullHeads`) renames the roots. -/
noncomputable def fullHeads (ρ : SiteRelocation) : FullHeadRenaming signature where
  plain := ⟨ρ.colourMap, ρ.arity_colourMap, fun h => ρ.colourMap_injective h⟩
  colour := ρ.colourMap
  colourable_colour h := ρ.colourMap_colourable h
  arity_colour := ρ.arity_colourMap
  colour_injective h := ρ.colourMap_injective h

/-- **A constellation, relocated with its plain sites**: every ray's head renamed, plain or
coloured. -/
noncomputable abbrev fullRelocate (ρ : SiteRelocation) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  Φ.mapRays (fullHeads ρ).term

theorem full_siteRay (b : Bool) (ℓ : StableSite) (u : Term signature) :
    (fullHeads ρ).term (siteRay b ℓ u) = siteRay b (ρ.map ℓ) u :=
  colouredBy_congr (ρ.colourMap_colour ℓ) b u

theorem full_unaryApp (ℓ : StableSite) (u : Term signature) :
    (fullHeads ρ).term (unaryApp ℓ.colour u) = unaryApp (ρ.map ℓ).colour u :=
  congrArg (fun f => unaryApp f u) (ρ.colourMap_colour ℓ)

theorem plainTerm_full (ht : PlainTerm t) : PlainTerm ((fullHeads ρ).term t) := by
  cases ht with
  | var x => exact .var x
  | app f args ha => exact PlainTerm.app _ _ fun _ => ha _

/-- **On site rays, it is the relocation.** -/
theorem full_eq_ray (ht : LocatedRay M t) (h : ¬ PlainTerm t) :
    (fullHeads ρ).term t = ρ.ray t := by
  rcases ht with ⟨b, ℓ, u, -, -, rfl⟩ | hp
  · rw [full_siteRay, relocate_siteRay]
  · exact absurd hp h

/-- **On plain rays, it moves the plain site rays and keeps the others.** -/
theorem full_plain (ht : PlainTerm t) : (fullHeads ρ).term t = t ∨
    ∃ (ℓ : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u := by
  cases ht with
  | var x => exact .inl rfl
  | app f args ha =>
    by_cases hf : ∃ ℓ : StableSite, ℓ.colour = f
    · obtain ⟨ℓ, rfl⟩ := hf
      refine .inr ⟨ℓ, args ⟨0, arity_site ℓ⟩, ha _, ?_⟩
      unfold unaryApp
      congr 1
      funext i
      congr 1
      apply Fin.ext
      have hi : i.val < signature.arity ℓ.colour := i.isLt
      have h1 : signature.arity ℓ.colour = 1 := arity_of_colourable ℓ.colour_colourable
      show i.val = 0
      omega
    · refine .inl ?_
      have key : ∀ {g : Nat} (e : g = f) (c : signature.arity g = signature.arity f),
          (Term.app (.plain g) (fun i => args (Fin.cast c i)) : Term signature) =
            Term.app (.plain f) args := by
        intro g e c
        subst e
        rfl
      exact key (ρ.colourMap_other hf) (ρ.arity_colourMap f)

theorem hasSelectedColour_full (ht : LocatedRay M t) :
    HasSelectedColour (siteColours (ρ.imageSites L)) ((fullHeads ρ).term t) ↔
      HasSelectedColour (siteColours L) t := by
  by_cases h : PlainTerm t
  · exact ⟨fun h' => absurd h' (PlainTerm.not_hasSelectedColour (plainTerm_full h)),
      fun h' => absurd h' (PlainTerm.not_hasSelectedColour h)⟩
  · rw [full_eq_ray ht h, hasSelectedColour_ray ht]

/-- **A located constellation corresponds link for link to its full relocation.** -/
theorem linkCorrespondence_full {X : RawConstellation signature} (hX : Located M X) :
    X.LinkCorrespondence (fullRelocate ρ X) (siteColours L) (siteColours (ρ.imageSites L)) where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    by_cases h : PlainTerm r.value
    · exact ⟨fun hd => absurd hd (not_dual_plain_left h),
        fun hd => absurd hd (not_dual_plain_left (plainTerm_full h))⟩
    · by_cases h' : PlainTerm s.value
      · exact ⟨fun hd => absurd hd (not_dual_plain_right h'),
          fun hd => absurd hd (not_dual_plain_right (plainTerm_full h'))⟩
      · rw [full_eq_ray (hX _ _ _ r.rayRef_eq) h, full_eq_ray (hX _ _ _ s.rayRef_eq) h']
        exact dual_ray (hX _ _ _ r.rayRef_eq) (hX _ _ _ s.rayRef_eq)
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm,
      full_eq_ray (hX _ _ _ r.rayRef_eq) fun h => not_dual_plain_left h hd,
      full_eq_ray (hX _ _ _ s.rayRef_eq) fun h => not_dual_plain_right h hd]
    exact ρ.solutions (objectiveRay_of_located (hX _ _ _ r.rayRef_eq))
      (objectiveRay_of_located (hX _ _ _ s.rayRef_eq)) (Dual.mono (siteColours_le _) hd)

/-- **Freezing commutes with the full relocation**, exactly. -/
theorem freeze_fullRelocate {Ψ : RawConstellation signature} (hΨ : Located M Ψ) :
    freeze (ρ.imageSites L) (fullRelocate ρ Ψ) = fullRelocate ρ (freeze L Ψ) := by
  show (Ψ.mapRays (fullHeads ρ).term).mapRays (freezeRay _) =
    (Ψ.mapRays (freezeRay L)).mapRays (fullHeads ρ).term
  rw [mapRays_comp, mapRays_comp]
  refine mapRays_congr_ref fun k p x hx => ?_
  rcases hΨ k p x hx with ⟨b, ℓ, u, -, hu, rfl⟩ | hp
  · by_cases h : L ℓ
    · rw [full_siteRay, freezeRay_siteRay hu (imageSites_map.mpr h), freezeRay_siteRay hu h,
        full_unaryApp]
    · rw [full_siteRay, freezeRay_siteRay_of_not hu (fun h' => h (imageSites_map.mp h')),
        freezeRay_siteRay_of_not hu h, full_siteRay]
  · rw [freezeRay_plain hp, freezeRay_plain (plainTerm_full hp)]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Contraction commutes with the full relocation**, up to the choice of presentation, for a
located constellation with no variable as a ray (the condition of the library's #215 on free rays: a
variable ray can be instantiated to a plain site ray). -/
theorem contracted_fullRelocate {X : RawConstellation signature} (hX : Located M X)
    (happ : NoVariableRay X) :
    (contracted hMGU (fullRelocate ρ X) (siteColours (ρ.imageSites L))).PresentationEquivalent
      (fullRelocate ρ (contracted hMGU X (siteColours L))) := by
  have h := contracted_across hMGU (linkCorrespondence_full (ρ := ρ) (L := L) hX)
    (f := (fullHeads ρ).term) (g := id) (fun _ _ => rfl) fun r r' hr _ α _ => by
      show Term.subst α r'.value = _
      rw [RawConstellation.mapRays_value r' r hr.symm]
      obtain ⟨head, args, e⟩ := happ r
      rw [e]
      rfl
  rwa [mapRays_id] at h

/-- **The exact form: the frozen contraction commutes with the full relocation**, up to the choice
of presentation, for a located constellation with no variable as a ray. The frozen rays' symbols
are moved too. -/
theorem frozenContraction_fullRelocate {X : RawConstellation signature} (hX : Located M X)
    (happ : NoVariableRay X) :
    (frozenContraction hMGU (ρ.imageSites L) (fullRelocate ρ X)).PresentationEquivalent
      (fullRelocate ρ (frozenContraction hMGU L X)) := by
  obtain ⟨e⟩ := contracted_fullRelocate hMGU (ρ := ρ) (L := L) hX happ
  have e' := FrozenCutChecks.freeze_equiv (ρ.imageSites L) e
  rw [freeze_fullRelocate (contracted_located hMGU hX)] at e'
  exact ⟨e'⟩

omit hMGU in
/-- **The full relocation and the relocation agree up to the sites of plain rays**, on located
constellations. -/
theorem fullRelocate_sites {Φ : RawConstellation signature} (hΦ : Located M Φ) :
    PlainSiteEquivalent (fullRelocate ρ Φ) (ρ.relocate Φ) := by
  have e : (fullRelocate ρ Φ).mapRays forgetSite = (ρ.relocate Φ).mapRays forgetSite := by
    show (Φ.mapRays (fullHeads ρ).term).mapRays forgetSite = (Φ.mapRays ρ.ray).mapRays forgetSite
    rw [mapRays_comp, mapRays_comp]
    refine mapRays_congr_ref fun k p x hx => ?_
    by_cases h : PlainTerm x
    · rw [ρ.ray_plain h]
      rcases full_plain (ρ := ρ) h with e | ⟨ℓ, u, hu, rfl⟩
      · rw [e]
      · rw [full_unaryApp, forgetSite_unaryApp _ hu, forgetSite_unaryApp _ hu]
    · rw [full_eq_ray (hΦ k p x hx) h]
  unfold PlainSiteEquivalent
  rw [e]
  exact ⟨RawConstellation.PresentationEquiv.refl _⟩

omit hMGU in
/-- **They are equal when no plain ray is at a site that moves.** -/
theorem fullRelocate_eq {Φ : RawConstellation signature} (hΦ : Located M Φ)
    (hpad : ∀ (k p : Nat) (ℓ : StableSite) (u : Term signature),
      Φ.rayRef k p = some (unaryApp ℓ.colour u) → ρ.map ℓ = ℓ) :
    fullRelocate ρ Φ = ρ.relocate Φ :=
  mapRays_congr_ref fun k p x hx => by
    by_cases h : PlainTerm x
    · rw [ρ.ray_plain h]
      rcases full_plain (ρ := ρ) h with e | ⟨ℓ, u, hu, rfl⟩
      · exact e
      · rw [full_unaryApp, hpad k p ℓ u hx]
    · exact full_eq_ray (hΦ k p x hx) h

/-- **So, with no plain ray at a moved site and no variable as a ray**, the frozen contraction of the
relocated constellation is the fully relocated frozen contraction, up to the choice of
presentation. -/
theorem frozenContraction_relocate_full {X : RawConstellation signature} (hX : Located M X)
    (happ : NoVariableRay X)
    (hpad : ∀ (k p : Nat) (ℓ : StableSite) (u : Term signature),
      X.rayRef k p = some (unaryApp ℓ.colour u) → ρ.map ℓ = ℓ) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (fullRelocate ρ (frozenContraction hMGU L X)) := by
  have h := frozenContraction_fullRelocate hMGU (ρ := ρ) (L := L) hX happ
  rwa [fullRelocate_eq hX hpad] at h

end Full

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

/-- **The wired cut respects the equivalence**, on both sides. -/
theorem PlainSiteEquivalent.wiredCut {Φ' Ψ' : RawConstellation signature}
    (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (wiredCut hMGU A w v Φ Ψ) (wiredCut hMGU A w v Φ' Ψ') :=
  ((h.disjointUnion (.refl _)).disjointUnion h').frozenContraction hMGU

/-- **The wired cut at two roots**, through the library's cut wiring. -/
theorem wiredCut_roots (A : Formula) {n m : Nat} (hnm : n ≠ m) (P Q : RawConstellation signature) :
    wiredCut hMGU A (n, []) (m, []) P Q =
      FrozenCutCoherence.frozenContraction hMGU (wiredSites A (n, []) (m, []))
        (compose P (oneCutWiring A n m) Q) := by
  rw [CutWiring.oneCutWiring_eq_ofPairs A hnm]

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

/-- **A member's interface can be put at any address apart from its context**, the context kept. -/
theorem exists_moves_head {C : Formula} {Γ : Placement} (h : PlacedApart ((C, w) :: Γ))
    (h' : PlacedApart ((C, w') :: Γ)) :
    ∃ ρ : SiteRelocation, Moves ρ ((C, w) :: Γ) ((C, w') :: Γ) :=
  let ⟨σ, hσ, hΓ⟩ := exists_reloc_moving_one Γ (fun c hc => apart_comm (h.head c hc))
    fun c hc => apart_comm (h'.head c hc)
  ⟨σ, .cons C hσ (Moves.of_fixed hΓ)⟩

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

/-- **Two relocations of a member that put its interface at two addresses and its context at one
placement** differ by any relocation that moves the one address onto the other and keeps the
context. -/
theorem relocate_relocate_eq {C : Formula} {Φ : RawConstellation signature}
    {ρ ρ' σ : SiteRelocation} (hΦ : placed ((C, w₀) :: Γ₀) Φ)
    (h : Moves ρ ((C, w₀) :: Γ₀) ((C, w) :: Γ)) (h' : Moves ρ' ((C, w₀) :: Γ₀) ((C, w') :: Γ))
    (hσ : σ.MovesBelow w w') (hΓ : Moves σ Γ Γ) :
    σ.relocate (ρ.relocate Φ) = ρ'.relocate Φ := by
  rw [SiteRelocation.relocate_comp]
  exact relocate_congr_located hΦ.1.2 (h.map_eq (.cons C hσ hΓ) h')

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
  have r := (cut_relocate_sites hMGU p₁ p₂ hσ hΓ hΔ).2.2.1
  rw [relocate_relocate_eq hΦ h₁ h₁' hσ hΓ, relocate_relocate_eq hΨ h₂ h₂' hσ hΔ,
    relocate_fixed (located_frozenCut hMGU p₁ p₂) (hΓ.append hΔ).map_fixed] at r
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
  have r := wiredCut_relocate_sites hMGU (A := A) p₁.1.2 p₂.1.2 hσ hσ'
  rw [relocate_relocate_eq hΦ h₁ h₁' hσ hΓ, relocate_relocate_eq hΨ h₂ h₂' hσ' hΔ,
    relocate_fixed (located_wiredCut hMGU hwv p₁ p₂) (hΓ.append hΔ).map_fixed] at r
  exact r.symm

/-- **Exactly immaterial, when nothing is frozen**: if the contraction of one of the two wired cuts
leaves no ray at its interface, the two are equivalent presentations. -/
theorem wiredCut_independent_of_noSelectedRay (hΦ : placed ((A, w₀) :: Γ₀) Φ)
    (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : Moves ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : Moves ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : Moves ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : Moves ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v'))
    (hno : (contracted hMGU (compose (ρ₁.relocate Φ) (ofPairs (CutWiring.cutWirePairs A w v))
      (ρ₂.relocate Ψ)) (siteColours (wiredSites A w v))).NoSelectedRay
        (siteColours (wiredSites A w v))) :
    (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ)).PresentationEquivalent
      (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) := by
  obtain ⟨σ, hσ, hσ', hσΘ⟩ := exists_reloc_moving (Γ ++ Δ) hwv hwv' hw hv hw' hv'
  have hΓ : Moves σ Γ Γ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_left _ hc)
  have hΔ : Moves σ Δ Δ := Moves.of_fixed fun c hc => hσΘ c (List.mem_append_right _ hc)
  have p₁ : placed ((A, w) :: Γ) (ρ₁.relocate Φ) := h₁.placed_iff.mpr hΦ
  have p₂ : placed ((A.dual, v) :: Δ) (ρ₂.relocate Ψ) := h₂.placed_iff.mpr hΨ
  obtain ⟨r⟩ := frozenContraction_relocate_of_noSelectedRay hMGU (ρ := σ)
    (L := wiredSites A w v) (located_compose p₁.1.2
      (located_ofPairs (CutWiring.cutWirePairs A w v)) p₂.1.2) hno
  rw [imageSites_wiredSites A hσ hσ', relocate_compose, relocate_cutWires A hσ hσ',
    relocate_relocate_eq hΦ h₁ h₁' hσ hΓ, relocate_relocate_eq hΨ h₂ h₂' hσ' hΔ,
    relocate_fixed (located_wiredCut hMGU hwv p₁ p₂) (hΓ.append hΔ).map_fixed] at r
  exact ⟨r.symm⟩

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

/-- **Composition through fresh roots does not depend on them**, up to the sites of plain rays. For
`f` in `⊢ A^⊥, B` and `g` in `⊢ B^⊥, C`, at the roots `0` and `1`, put `B` at a conclusion `n` past
them, `B^⊥` at another one `m`, and keep `A^⊥` and `C`; cut through the wires of `B` between `n` and
`m`. Two choices of `n`, `m` and of the relocations give equivalent compositions, up to the choice
of presentation and the sites of plain rays. -/
theorem comp_independent {A B C : Formula} {f g : RawConstellation signature}
    (hf : placed [(A.dual, (0, [])), (B, (1, []))] f)
    (hg : placed [(B.dual, (0, [])), (C, (1, []))] g) {n m n' m' : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hnm : n ≠ m) (hn' : 2 ≤ n') (hm' : 2 ≤ m') (hnm' : n' ≠ m')
    (a₁ : ρ₁.MovesBelow (0, []) (0, [])) (b₁ : ρ₁.MovesBelow (1, []) (n, []))
    (b₂ : ρ₂.MovesBelow (0, []) (m, [])) (c₂ : ρ₂.MovesBelow (1, []) (1, []))
    (a₁' : ρ₁'.MovesBelow (0, []) (0, [])) (b₁' : ρ₁'.MovesBelow (1, []) (n', []))
    (b₂' : ρ₂'.MovesBelow (0, []) (m', [])) (c₂' : ρ₂'.MovesBelow (1, []) (1, [])) :
    PlainSiteEquivalent (wiredCut hMGU B (n, []) (m, []) (ρ₁.relocate f) (ρ₂.relocate g))
      (wiredCut hMGU B (n', []) (m', []) (ρ₁'.relocate f) (ρ₂'.relocate g)) := by
  have hf' : placed [(B, (1, [])), (A.dual, (0, []))] f :=
    ProbeFrozenCut.placed_perm (List.Perm.swap _ _ _) hf
  have hctx : ∀ {k : Nat}, 2 ≤ k → ∀ c ∈ ([(A.dual, (0, []))] ++ [(C, (1, []))] : Placement),
      Apart (Below c.2) (Below (k, [])) := by
    intro k hk c hc
    refine apart_of_index ?_
    rcases List.mem_append.mp hc with hc | hc
    · rw [List.mem_singleton] at hc
      subst hc
      show 0 ≠ k
      omega
    · rw [List.mem_singleton] at hc
      subst hc
      show 1 ≠ k
      omega
  exact wiredCut_independent hMGU (Γ := [(A.dual, (0, []))]) (Δ := [(C, (1, []))]) hf' hg
    (.cons B b₁ (.cons A.dual a₁ .nil)) (.cons B.dual b₂ (.cons C c₂ .nil))
    (.cons B b₁' (.cons A.dual a₁' .nil)) (.cons B.dual b₂' (.cons C c₂' .nil))
    (apart_of_index hnm) (apart_of_index hnm') (hctx hn) (hctx hm) (hctx hn') (hctx hm')

end Choice

/-! ## Up to the choice of presentation alone, the commutation fails -/

section Fails

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A ray of a presentation is, renamed, a ray of every equivalent one.** -/
theorem exists_ray_of_equivalent {Φ Φ' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) :
    ∃ (k' p' : Nat) (π : Nat → Nat), Φ'.rayRef k' p' = some (Term.rename π x) := by
  obtain ⟨e⟩ := h
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  exact ⟨_, _, _, (e.ray r).rayRef_eq.trans (congrArg some (e.ray_value r))⟩

/-- **The rays of a one-star constellation are its star's.** -/
theorem rayRef_singleton {s : RawStar signature} {k p : Nat} {v : Term signature}
    (h : (RawConstellation.ofList [s]).rayRef k p = some v) : ∃ q : Fin s.1, v = s.2 q := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  obtain ⟨n, f, hf, q⟩ := r
  have hk : ([s] : List (RawStar signature))[k]? = some ⟨n, f⟩ := hf
  cases k with
  | zero =>
      have e := Option.some.inj hk
      subst e
      exact ⟨q, rfl⟩
  | succ k => simp at hk

/-- **The frozen contraction of a constellation with no link at `L`** only freezes. -/
theorem frozenContraction_of_unlinked {L : StableSite → Prop} {Y : RawConstellation signature}
    (h : DependencyEdge Y (siteColours L) → False) :
    (frozenContraction hMGU L Y).PresentationEquivalent (freeze L Y) := by
  obtain ⟨e⟩ := contracted_of_unlinked hMGU h
  exact ⟨FrozenCutChecks.freeze_equiv L e⟩

/-! ### One ray -/

theorem freeze_oneRay {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : L ℓ) :
    freeze L (oneRay b ℓ X) = RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)] := by
  unfold freeze
  show (RawConstellation.ofList _).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [unaryStar (freezeRay L (siteRay b ℓ X))] = _
  rw [freezeRay_siteRay plainTerm_X h]

theorem oneRay_unlinked {b : Bool} {ℓ : StableSite} {B : Bool → Nat → Prop}
    (hB : ∀ p f, B p f → selectStable p f) : DependencyEdge (oneRay b ℓ X) B → False := fun d => by
  have hl := (oneRay_rayRef d.left.rayRef_eq).2.2
  have hr := (oneRay_rayRef d.right.rayRef_eq).2.2
  have hd := Dual.mono hB d.dual
  rw [hl, hr] at hd
  simpa using ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1

/-- **R0 fails up to the choice of presentation alone: one ray.** For the one-star constellation
`[±ℓ(X)]`, and a relocation that moves `ℓ`: the frozen contraction at `ρℓ` of the relocated
constellation is `[(ρℓ)(X)]`, the relocated frozen contraction at `ℓ` is `[ℓ(X)]`, both plain, with
different symbols. -/
theorem not_frozenContraction_relocate {ρ : SiteRelocation} {ℓ : StableSite} (h : ρ.map ℓ ≠ ℓ)
    (b : Bool) :
    ¬ (frozenContraction hMGU (ρ.imageSites (· = ℓ))
        (ρ.relocate (oneRay b ℓ X))).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU (· = ℓ) (oneRay b ℓ X))) := by
  rintro ⟨e⟩
  rw [relocate_oneRay, SiteRelocation.imageSites_singleton] at e
  obtain ⟨e₁⟩ := frozenContraction_of_unlinked hMGU (L := (· = ρ.map ℓ))
    (oneRay_unlinked (b := b) (ℓ := ρ.map ℓ) (siteColours_le _))
  obtain ⟨e₂⟩ := frozenContraction_of_unlinked hMGU (L := (· = ℓ))
    (oneRay_unlinked (b := b) (ℓ := ℓ) (siteColours_le _))
  have e₃ := (e₁.symm.trans e).trans
    (mapRays_equiv (g := ρ.ray) (fun π t => rename_ray π.forward t) e₂)
  rw [freeze_oneRay (L := (· = ρ.map ℓ)) rfl, freeze_oneRay (L := (· = ℓ)) rfl,
    RawConstellation.mapRays_ofList] at e₃
  obtain ⟨k', p', π, hr⟩ := exists_ray_of_equivalent ⟨e₃⟩ (k := 0) (p := 0)
    (x := unaryApp (ρ.map ℓ).colour X) rfl
  obtain ⟨q, hq⟩ := rayRef_singleton hr
  have hq' : unaryApp (ρ.map ℓ).colour (Term.rename π X) = unaryApp ℓ.colour X :=
    hq.trans (ρ.ray_plain (plainTerm_unaryApp plainTerm_X))
  exact h (unaryApp_inj hq').1

/-! ### Two members, at one address and through a wiring -/

theorem freeze_wire {L : StableSite → Prop} {a b : StableSite} (ha : L a) (hb : ¬ L b) :
    freeze L (ofPairs [((true, a), (false, b))]) =
      RawConstellation.ofList [binaryStar (unaryApp a.colour X) (siteRay false b X)] := by
  unfold freeze ofPairs
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList
    [RawStar.mapRays _ (binaryStar (siteRay true a X) (siteRay false b X))] = _
  rw [mapRays_binaryStar, freezeRay_siteRay plainTerm_X ha,
    freezeRay_siteRay_of_not plainTerm_X hb]

/-- **The frozen wires at two sites are not equivalent presentations**: the plain ray `a(X)` of the
one has another symbol than the plain ray of the other. -/
theorem not_equivalent_frozen_wires {L L' : StableSite → Prop} {a b a' b' : StableSite} (ha : L a)
    (hb : ¬ L b) (ha' : L' a') (hb' : ¬ L' b') (hne : a ≠ a') :
    ¬ (freeze L (ofPairs [((true, a), (false, b))])).PresentationEquivalent
      (freeze L' (ofPairs [((true, a'), (false, b'))])) := by
  intro e
  rw [freeze_wire ha hb, freeze_wire ha' hb'] at e
  obtain ⟨k', p', π, hr⟩ := exists_ray_of_equivalent e (k := 0) (p := 0)
    (x := unaryApp a.colour X) rfl
  obtain ⟨q, hq⟩ := rayRef_singleton hr
  have hq' : unaryApp a.colour (Term.rename π X) = unaryApp a'.colour X ∨
      unaryApp a.colour (Term.rename π X) = siteRay false b' X := by
    have hcases : ∀ q : Fin (binaryStar (unaryApp a'.colour X) (siteRay false b' X)).1,
        (binaryStar (unaryApp a'.colour X) (siteRay false b' X)).2 q = unaryApp a'.colour X ∨
          (binaryStar (unaryApp a'.colour X) (siteRay false b' X)).2 q = siteRay false b' X := by
      intro q
      show (if q.val = 0 then _ else _) = _ ∨ (if q.val = 0 then _ else _) = _
      split
      · exact .inl rfl
      · exact .inr rfl
    exact (hcases q).imp hq.trans hq.trans
  rcases hq' with h | h
  · exact hne (unaryApp_inj h).1
  · exact siteRay_not_plain (h ▸ plainTerm_unaryApp (PlainTerm.rename π plainTerm_X))

theorem wire_eq_ofPairs (u v : SequentVertex) :
    wire u v = ofPairs [((true, .address u), (false, .address v))] :=
  oneLinkingVehicle_eq_ofPairs _

theorem wire_unlinked {L : StableSite → Prop} {a b : StableSite} (hb : ¬ L b) :
    DependencyEdge (ofPairs [((true, a), (false, b))]) (siteColours L) → False := fun d => by
  have key : ∀ {i : Nat} (r : IndexedRay (ofPairs [((true, a), (false, b))]) i),
      HasSelectedColour (siteColours L) r.value → r.value = siteRay true a X := by
    intro i r hr
    obtain ⟨q, hq⟩ := rayRef_singleton r.rayRef_eq
    have hcases : ∀ q : Fin (binaryStar (siteRay true a X) (siteRay false b X)).1,
        (binaryStar (siteRay true a X) (siteRay false b X)).2 q = siteRay true a X ∨
          (binaryStar (siteRay true a X) (siteRay false b X)).2 q = siteRay false b X := by
      intro q
      show (if q.val = 0 then _ else _) = _ ∨ (if q.val = 0 then _ else _) = _
      split
      · exact .inl rfl
      · exact .inr rfl
    rcases hcases q with h | h
    · exact hq.trans h
    · rw [hq.trans h] at hr
      exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hr) hb
  have hl := key d.left d.dual.1
  have hr := key d.right d.dual.2.1
  have hd := Dual.mono (siteColours_le _) d.dual
  rw [hl, hr] at hd
  simpa using ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1

/-- **The frozen cut of `∅` against an axiom's vehicle**, at the address `w` of `Xᵢ^⊥` and `Xᵢ`: the
star `[w(X), −u(X)]`, the axiom's ray at `w` frozen. -/
theorem frozenCut_wire (i : Nat) {w u : SequentVertex} (hwu : w ≠ u) :
    (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
        (wire w u)).PresentationEquivalent
      (freeze (formulaSites (.negAtom i) w) (ofPairs [((true, .address w), (false, .address u))])) := by
  rw [wire_eq_ofPairs]
  obtain ⟨e₁⟩ := frozenContraction_equivalent hMGU (L := formulaSites (.negAtom i) w)
    ⟨RawConstellation.disjointUnion_empty_left
      (ofPairs [((true, .address w), (false, .address u))])⟩
  obtain ⟨e₂⟩ := frozenContraction_of_unlinked hMGU (L := formulaSites (.negAtom i) w)
    (wire_unlinked (a := .address w) (b := .address u) fun h =>
      hwu (StableSite.address.inj h).symm)
  exact ⟨e₁.trans e₂⟩

/-- **The wired cut of `∅` against an axiom's vehicle**, through the wire of `Xᵢ^⊥` from `w` to `v`:
the star `[w(X), −u(X)]`, the wire's ray at `w` frozen. -/
theorem wiredCut_wire (i : Nat) {w v u : SequentVertex} (hwv : w ≠ v) (hwu : w ≠ u)
    (hvu : v ≠ u) :
    (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
        (wire v u)).PresentationEquivalent
      (freeze (wiredSites (.negAtom i) w v)
        (ofPairs [((true, .address w), (false, .address u))])) := by
  let a : SignedSite := (true, .address w)
  let x : SignedSite := (false, .address v)
  let z : SignedSite := (false, .address u)
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(a, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar a x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(a, x)] _).symm
  have hlink : ∀ {i' j' : Nat} (r : IndexedRay (ofPairs (twoStar a x z)) i')
      (s : IndexedRay (ofPairs (twoStar a x z)) j'), Dual selectStable r.value s.value →
        HasSelectedColour (siteColours (wiredSites (.negAtom i) w v)) r.value := by
    intro i' j' r s hd
    rcases twoStar_ray r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · rw [h]
      exact (hasSelectedColour_siteRay (b := true) plainTerm_X).mpr (.inl rfl)
    · rw [h]
      exact (hasSelectedColour_siteRay (b := false) plainTerm_X).mpr (.inr rfl)
    · rw [h]
      exact (hasSelectedColour_siteRay (b := true) plainTerm_X).mpr (.inr rfl)
    · rw [h] at hd
      rcases twoStar_ray s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
      · rw [h'] at hd
        obtain ⟨-, hs, -⟩ := (dual_siteRay_iff (b := false) (b' := true) (ℓ := .address u)
          (ℓ' := .address w) plainTerm_X plainTerm_X).mp hd
        exact absurd (StableSite.address.inj hs).symm hwu
      · rw [h'] at hd
        obtain ⟨-, hs, -⟩ := (dual_siteRay_iff (b := false) (b' := false) (ℓ := .address u)
          (ℓ' := .address v) plainTerm_X plainTerm_X).mp hd
        exact absurd (StableSite.address.inj hs).symm hvu
      · rw [h'] at hd
        obtain ⟨-, hs, -⟩ := (dual_siteRay_iff (b := false) (b' := true) (ℓ := .address u)
          (ℓ' := .address v) plainTerm_X plainTerm_X).mp hd
        exact absurd (StableSite.address.inj hs).symm hvu
      · rw [h'] at hd
        obtain ⟨hs, -, -⟩ := (dual_siteRay_iff (b := false) (b' := false) (ℓ := .address u)
          (ℓ' := .address u) plainTerm_X plainTerm_X).mp hd
        exact absurd hs (by decide)
  have hnd : (pairEnds (twoStar a x z)).Nodup := by
    simp [pairEnds_twoStar, a, x, z, siteOpposite, hwv, hvu]
  have hwz : a.2 ≠ z.2 := fun h => hwu (StableSite.address.inj h)
  have hΨ : wire v u = ofPairs [(siteOpposite x, z)] := wire_eq_ofPairs v u
  rw [hΨ]
  obtain ⟨c₁⟩ := contracted_equivalent hMGU (B := siteColours (wiredSites (.negAtom i) w v))
    ⟨e₀⟩
  obtain ⟨c₂⟩ := (FrozenCutSelection.execution_selectStable_equiv_contracted hMGU hlink).2
  obtain ⟨c₃⟩ := twoStar_execution hnd hwz hMGU
  exact ⟨FrozenCutChecks.freeze_equiv _ (c₁.trans (c₂.symm.trans c₃))⟩

/-- **The frozen cut of two members depends on the address**, up to the choice of presentation
alone. `∅` is a member of `⊢ Xᵢ^⊥` at `w` and at `w'`, the axiom's vehicle one of `⊢ Xᵢ, Xᵢ^⊥` with
`Xᵢ` at `w` and at `w'`, and the two frozen cuts, `[w(X), −u(X)]` and `[w'(X), −u(X)]`, are not
equivalent presentations. -/
theorem cut_address_dependent (i : Nat) {w w' u : SequentVertex} (hwu : w ≠ u) (hwu' : w' ≠ u)
    (hne : w ≠ w') :
    (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), w), (.negAtom i, u)] (wire w u)) ∧
      (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), w'), (.negAtom i, u)] (wire w' u)) ∧
      ¬ (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
          (wire w u)).PresentationEquivalent
        (frozenCut hMGU (formulaSites (.negAtom i) w') (emptyConstellation signature)
          (wire w' u)) := by
  refine ⟨⟨empty_placed_negAtom i w, wire_placed i hwu⟩,
    ⟨empty_placed_negAtom i w', wire_placed i hwu'⟩, ?_⟩
  rintro ⟨e⟩
  obtain ⟨e₁⟩ := frozenCut_wire hMGU i hwu
  obtain ⟨e₂⟩ := frozenCut_wire hMGU i hwu'
  exact not_equivalent_frozen_wires (L := formulaSites (.negAtom i) w)
    (L' := formulaSites (.negAtom i) w') rfl (fun h => hwu (StableSite.address.inj h).symm) rfl
    (fun h => hwu' (StableSite.address.inj h).symm) (fun h => hne (StableSite.address.inj h))
    ⟨(e₁.symm.trans e).trans e₂⟩

/-- **So R0 fails up to the choice of presentation alone, for the frozen cut of two members**: with a
relocation that moves `w` onto another address `w'` and keeps the context's `u`. -/
theorem not_cut_relocate (i : Nat) {w w' u : SequentVertex} (hwu : w ≠ u) (hwu' : w' ≠ u)
    (hne : w ≠ w') {ρ : SiteRelocation} (hw : ρ.MovesBelow w w') (hu : ρ.MovesBelow u u) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      placed [(Formula.dual (.negAtom i), w), (.negAtom i, u)] (wire w u) ∧
      ¬ (frozenCut hMGU (formulaSites (.negAtom i) w') (ρ.relocate (emptyConstellation signature))
          (ρ.relocate (wire w u))).PresentationEquivalent
        (ρ.relocate (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
          (wire w u))) := by
  obtain ⟨⟨h₁, h₂⟩, -, hnot⟩ := cut_address_dependent hMGU i hwu hwu' hne
  refine ⟨h₁, h₂, ?_⟩
  have hloc := located_frozenCut hMGU (A := .negAtom i) (Γ := []) (Δ := [(.negAtom i, u)]) h₁ h₂
  have hfix : Moves ρ ([] ++ [(Formula.negAtom i, u)]) ([] ++ [(Formula.negAtom i, u)]) :=
    .cons _ hu .nil
  have hwire : ρ.relocate (wire w u) = wire w' u := by
    rw [wire_eq_ofPairs, wire_eq_ofPairs, relocate_ofPairs]
    show ofPairs [((true, ρ.map (.address w)), (false, ρ.map (.address u)))] = _
    rw [hw.root, hu.root]
  rw [relocate_fixed hloc hfix.map_fixed, hwire, CutWiring.relocate_emptyConstellation]
  exact fun ⟨e⟩ => hnot ⟨e.symm⟩

/-- **The wired cut of two members depends on the interface addresses**, up to the choice of
presentation alone: with the same members, `[w(X), −u(X)]` and `[w'(X), −u(X)]`, whatever the second
addresses. -/
theorem wiredCut_address_dependent (i : Nat) {w v w' v' u : SequentVertex} (hwv : w ≠ v)
    (hwu : w ≠ u) (hvu : v ≠ u) (hwv' : w' ≠ v') (hwu' : w' ≠ u) (hvu' : v' ≠ u) (hne : w ≠ w') :
    (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v), (.negAtom i, u)] (wire v u)) ∧
      (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v'), (.negAtom i, u)] (wire v' u)) ∧
      ¬ (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
          (wire v u)).PresentationEquivalent
        (wiredCut hMGU (.negAtom i) w' v' (emptyConstellation signature) (wire v' u)) := by
  refine ⟨⟨empty_placed_negAtom i w, wire_placed i hvu⟩,
    ⟨empty_placed_negAtom i w', wire_placed i hvu'⟩, ?_⟩
  rintro ⟨e⟩
  obtain ⟨e₁⟩ := wiredCut_wire hMGU i hwv hwu hvu
  obtain ⟨e₂⟩ := wiredCut_wire hMGU i hwv' hwu' hvu'
  exact not_equivalent_frozen_wires (L := wiredSites (.negAtom i) w v)
    (L' := wiredSites (.negAtom i) w' v') (.inl rfl)
    (fun h => h.elim (fun h => hwu (StableSite.address.inj h).symm)
      (fun h => hvu (StableSite.address.inj h).symm)) (.inl rfl)
    (fun h => h.elim (fun h => hwu' (StableSite.address.inj h).symm)
      (fun h => hvu' (StableSite.address.inj h).symm)) (fun h => hne (StableSite.address.inj h))
    ⟨(e₁.symm.trans e).trans e₂⟩

end Fails

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation
