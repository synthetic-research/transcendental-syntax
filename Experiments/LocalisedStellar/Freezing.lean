import Experiments.LocalisedStellar.UnionContraction
import TranscendentalSyntax.CorrectionGraphsCuts

/-!
# The localised stellar model: freezing the rays at a set of sites

The freezing of a constellation at a set of sites erases the colours of the rays at those sites, in
the localised stellar model ((V0) in #58, C3). When these rays have no partner, as the rays that an
execution at those sites leaves over, freezing keeps every link, so the classes, and takes the sites
out of the constellation's location. Like the rest of the model, this is an experimental alternative
in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction
in the main library.

**What it proves.** `freezeRay L₁` sends a ray with a colour of `L₁` to its colour-erased term and
keeps the others, and `freeze L₁ Φ` applies it to every ray of `Φ`. The frozen rays are plain
padding, which the model's locations admit.
- *Laws.* Freezing keeps the colour-erased term of a ray (`underlying_freezeRay`), leaves a frozen
  ray no colour of any selection (`not_hasSelectedColour_freezeRay`), commutes with renaming
  (`rename_freezeRay`), so respects presentations (`freeze_presentationEquiv`), and does nothing to
  a constellation located apart from `L₁` (`freeze_eq_self`). Frozen at `L₁`, a constellation
  located at `L₁ ∪ L₂` is located at `L₂` (`freeze_located`).
- *The links.* If no ray with a colour of `L₁` has a partner, freezing is a link-for-link
  correspondence (`linkCorrespondence_mapRays_freezeRay`), for any selection. Beside a context `u`
  with no ray of `L₁`, so is freezing one side (`linkCorrespondence_freeze_disjointUnion`). At most
  one partner per ray, finitely many classes, exactly one class, acyclicity and connectivity then
  hold of `(freeze L₁ Ψ) ⊎ u` exactly when they hold of `Ψ ⊎ u` (`freeze_transfer`), as on the two
  sides of every link-for-link correspondence (`linkCorrespondence_transfer`).
- *The frozen contraction* (`freeze_contracted_transfer`). Let `R` be located at `L₁ ∪ L₂`, `L₁` and
  `L₂` apart, and `u` located at `L₂`. For `Ψ = contracted hMGU R (siteColours L₁)`, the five
  properties transfer between `(freeze L₁ Ψ) ⊎ u` and `Ψ ⊎ u`, and `freeze L₁ Ψ` is located at `L₂`.
  Nothing is asked of the links of `R`: the leftover rays of `L₁` never have a partner
  (`leftover_not_dual`).
- *No link.* Freezing adds no link (`freeze_noLink`), so a constellation with bounded support and no
  link is in the linear base when frozen (`freeze_linearConstellations`), and in `𝒰ᵒ_{L₂}` when it
  is located at `L₁ ∪ L₂` (`freeze_universe`).

**The proof** (#58 issuecomment-7124715434, §2, for the frozen execution; issuecomment-7127004433).
A frozen ray has no colour, so no partner, and by hypothesis had none; the other rays stay. Erasure
keeps the colour-erased terms, so the solutions of the links. The main library's link-for-link
correspondences (`RawConstellation.LinkCorrespondence`) carry the classes.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, counted, and the
  dependency graph, its acyclicity and its reach.
- Item 2 [H4]: located rays, plain padding included, and their links.
- Item 4 [H3, H4]: the universe, in `freeze_universe` only.
No orthogonality, behaviour or test enters. Most general unifiers (`hMGU`) are used in
`freeze_contracted_transfer` only, for `Ψ`.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`freezeRay_of_not_selected` and `freezeRay_of_selected` (the probe's `freezeRay_of_not` and
`freezeRay_of_sel`), `rename_freezeRay` (`freezeRay_rename`), `freeze_presentationEquiv`
(`freeze_equiv`), `linkCorrespondence_mapRays_freezeRay` (`linkCorrespondence_freeze`),
`linkCorrespondence_freeze_disjointUnion` (`freeze_linkCorrespondence`),
`linkCorrespondence_connected` and `linkCorrespondence_transfer` (`LinkCorrespondence.connected` and
`LinkCorrespondence.transfer`), `freeze_contracted_transfer` (`freeze_contracted`) and
`freeze_linearConstellations` (`freeze_linear`). The probes' `rayRef_mapRays`,
`mapRays_disjointUnion` and `mapRays_eq_self` are the main library's.

**Scope.** Constellations of `LocalisedStellar.Core`, under the library's ray-injective execution,
with one-class counting. Freezing is an operation of this model, not ES2022's. The closest precedent
is Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace residual
colours by uncoloured duplicates: there for the residues of all correct diagrams, with one duplicate
for each colour, here only for what the saturated classes leave, with the site kept and the sign
dropped. With them Girard states the Church–Rosser property for several cuts and anticipates the
compositionality of cut (§4.2). The freezing of partners of the main library's `LinearFreezing`,
that execution keeps a test's partners, is another notion. Not ES2022 as printed, and no equivalence
with ES2022's semantics is claimed. That the leftover rays should be frozen is a choice of the
model's composition, which the model does not derive: the results say what freezing keeps.

**Not here.** The freezing of an execution in place of its presentation `Ψ`: the probes'
`freeze_execution`, not promoted. Members and tests across a frozen contraction:
`LocalisedStellar.FrozenContraction`. Statements of the research probes
`Probe/TreeExecutionFreeze.lean` and, for renaming, presentations and `freeze_eq_self`,
`Probe/FrozenCut.lean` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Mapped rays -/

section MapRays

/-- A map of the rays keeps the stars. -/
theorem isSome_mapRays {σ : Signature} (f : Term σ → Term σ) (Φ : RawConstellation σ) (i : Nat) :
    ((Φ.mapRays f) i).isSome = (Φ i).isSome := by
  unfold RawConstellation.mapRays
  rw [Option.isSome_map]

/-- The star at an occurrence of a constellation with its rays mapped. -/
theorem starAt_mapRays (f : Term signature → Term signature) (Φ : RawConstellation signature)
    (o : (Φ.mapRays f).Occurrence) (h : (Φ o.val).isSome) :
    (Φ.mapRays f).starAt o = RawStar.mapRays f (Φ.starAt ⟨o.val, h⟩) :=
  Option.get_map

end MapRays

/-! ## The freezing -/

section Freezing

variable {L L₁ L₂ : StableSite → Prop}

open Classical in
/-- **Freezing a ray**: colour-erased if it has a colour of `L₁`, unchanged otherwise. -/
noncomputable def freezeRay (L₁ : StableSite → Prop) (t : Term signature) : Term signature :=
  if HasSelectedColour (siteColours L₁) t then Term.underlying t else t

/-- **The freezing of `Ψ` at `L₁`**: every ray with a colour of `L₁` colour-erased. -/
noncomputable def freeze (L₁ : StableSite → Prop) (Ψ : RawConstellation signature) :
    RawConstellation signature :=
  Ψ.mapRays (freezeRay L₁)

theorem freezeRay_of_not_selected {t : Term signature}
    (h : ¬ HasSelectedColour (siteColours L₁) t) : freezeRay L₁ t = t := by
  unfold freezeRay
  rw [ite_eq_right h]

theorem freezeRay_of_selected {t : Term signature} (h : HasSelectedColour (siteColours L₁) t) :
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
  rw [freezeRay_of_selected h]
  exact PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t)

/-- **Freezing commutes with renaming.** -/
theorem rename_freezeRay (L₁ : StableSite → Prop) (ρ : Nat → Nat) (t : Term signature) :
    Term.rename ρ (freezeRay L₁ t) = freezeRay L₁ (Term.rename ρ t) := by
  by_cases h : HasSelectedColour (siteColours L₁) t
  · rw [freezeRay_of_selected h,
      freezeRay_of_selected (by simpa [hasSelectedColour_rename] using h)]
    exact (Term.underlying_rename _ _).symm
  · rw [freezeRay_of_not_selected h,
      freezeRay_of_not_selected (by simpa [hasSelectedColour_rename] using h)]

/-- **Freezing respects presentations.** -/
noncomputable def freeze_presentationEquiv (L₁ : StableSite → Prop)
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') :
    (freeze L₁ Φ).PresentationEquiv (freeze L₁ Φ') where
  occurrence :=
    { forward := fun o =>
        ⟨(e.occurrence.forward ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩).val,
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
    have h1 := starAt_mapRays (freezeRay L₁) Φ o h
    have h2 := starAt_mapRays (freezeRay L₁) Φ'
      ⟨(e.occurrence.forward ⟨o.val, h⟩).val, (isSome_mapRays _ Φ' _).symm ▸
        (e.occurrence.forward ⟨o.val, h⟩).property⟩ (e.occurrence.forward ⟨o.val, h⟩).property
    refine (RawStar.VariantMap.ofEq h1).trans
      ((?_ : RawStar.VariantMap _ _).trans (RawStar.VariantMap.ofEq h2.symm))
    exact ⟨v.rays, v.permutation, fun i => by
      show Term.rename v.permutation.forward (freezeRay L₁ _) = freezeRay L₁ _
      rw [rename_freezeRay, v.maps i]⟩

/-- **Freezing does nothing to a constellation located apart from the frozen sites.** -/
theorem freeze_eq_self (hap : Apart L₁ L) {Φ : RawConstellation signature} (h : Located L Φ) :
    freeze L₁ Φ = Φ :=
  RawConstellation.mapRays_eq_self fun r =>
    freezeRay_of_not_selected (noSelectedRay_of_apart hap h r)

/-- **Frozen at `L₁`, a constellation located at `L₁ ∪ L₂` is located at `L₂`**: a ray at a site of
`L₁` has a colour of `L₁` and becomes plain padding, which `LocatedRay` admits; the other rays stay,
at sites of `L₂`, or as padding. -/
theorem freeze_located {Ψ : RawConstellation signature} (hΨ : Located (sitesUnion L₁ L₂) Ψ) :
    Located L₂ (freeze L₁ Ψ) := by
  intro k p y hy
  unfold freeze at hy
  rw [RawConstellation.rayRef_mapRays] at hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  rcases hΨ _ _ _ hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · by_cases h₁ : L₁ ℓ
    · rw [freezeRay_of_selected ((hasSelectedColour_siteRay_iff ht).mpr h₁)]
      exact .inr (PlainTerm.underlying_is_plain _)
    · rw [freezeRay_of_not_selected (fun h => h₁ ((hasSelectedColour_siteRay_iff ht).mp h))]
      exact .inl ⟨b, ℓ, t, hℓ.resolve_left h₁, ht, rfl⟩
  · rw [freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hp)]
    exact .inr hp

end Freezing

/-! ## The transfer, link for link -/

section Correspondence

variable {L₁ : StableSite → Prop}

/-- **Freezing is a link-for-link correspondence when the rays it erases have no partner**: an
erased ray has no colour, so no partner, and had none; the other rays stay; and erasure keeps the
colour-erased terms, so the link solutions. -/
theorem linkCorrespondence_mapRays_freezeRay {S : Bool → Nat → Prop}
    {Φ : RawConstellation signature}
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
      · rw [freezeRay_of_not_selected hrB, freezeRay_of_not_selected hsB]
  solutions r s r' s' hr hs _ := SameLinkSolutions.of_underlying
    (by rw [RawConstellation.mapRays_value r' r hr.symm, underlying_freezeRay])
    (by rw [RawConstellation.mapRays_value s' s hs.symm, underlying_freezeRay])

/-- **Freezing `Ψ` beside `u` is freezing `Ψ ⊎ u`**, when `u` has no ray of `L₁`. -/
theorem freeze_disjointUnion {Ψ u : RawConstellation signature}
    (hu₁ : u.NoSelectedRay (siteColours L₁)) :
    (Ψ.disjointUnion u).mapRays (freezeRay L₁) = (freeze L₁ Ψ).disjointUnion u := by
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_eq_self (Φ := u) fun r =>
    freezeRay_of_not_selected (hu₁ r)]
  rfl

/-- **`Ψ ⊎ u` and `(freeze L₁ Ψ) ⊎ u` correspond link for link**, when no ray of `Ψ ⊎ u` with a
colour of `L₁` has a partner there, and `u` has no such ray. Their correct saturated classes then
correspond one to one (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`). -/
theorem linkCorrespondence_freeze_disjointUnion {Ψ u : RawConstellation signature}
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hno : ∀ {i j : Nat} (r : IndexedRay (Ψ.disjointUnion u) i)
      (s : IndexedRay (Ψ.disjointUnion u) j),
      HasSelectedColour (siteColours L₁) r.value → ¬ Dual selectStable r.value s.value) :
    (Ψ.disjointUnion u).LinkCorrespondence ((freeze L₁ Ψ).disjointUnion u) selectStable
      selectStable := by
  have h := linkCorrespondence_mapRays_freezeRay (L₁ := L₁) hno
  rwa [freeze_disjointUnion hu₁] at h

/-- **Connectivity is carried by a link-for-link correspondence.** -/
theorem linkCorrespondence_connected {σ : Signature} {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' S S')
    (hc : ∀ o o' : R.Occurrence, R.LinkReach S o.val o'.val) :
    ∀ o o' : R'.Occurrence, R'.LinkReach S' o.val o'.val := fun o o' =>
  RawConstellation.LinkReach.of_linkPattern h.linkPattern
    (hc ⟨o.val, RawConstellation.occurs_of_shape h.symm.shape o.property⟩
      ⟨o'.val, RawConstellation.occurs_of_shape h.symm.shape o'.property⟩)

/-- **At most one partner, finitely many classes, exactly one class, acyclicity and connectivity
hold on both sides of a link-for-link correspondence**, or on neither. -/
theorem linkCorrespondence_transfer {σ : Signature} {R R' : RawConstellation σ}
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
    ⟨linkCorrespondence_connected h.symm, linkCorrespondence_connected h⟩⟩

/-- **The five properties transfer between `(freeze L₁ Ψ) ⊎ u` and `Ψ ⊎ u`**, when no ray of
`Ψ ⊎ u` with a colour of `L₁` has a partner there, and `u` has no such ray. -/
theorem freeze_transfer {Ψ u : RawConstellation signature}
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hno : ∀ {i j : Nat} (r : IndexedRay (Ψ.disjointUnion u) i)
      (s : IndexedRay (Ψ.disjointUnion u) j),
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
          (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val) :=
  linkCorrespondence_transfer (linkCorrespondence_freeze_disjointUnion hu₁ hno)

end Correspondence

/-! ## The frozen contraction -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature}

/-- **The transfer for the contracted constellation.** With `R` located at `L₁ ∪ L₂`, `L₁` and
`L₂` apart, and `u` located at `L₂`, the five properties transfer between `(freeze L₁ Ψ) ⊎ u` and
`Ψ ⊎ u`, for `Ψ = contracted hMGU R (siteColours L₁)`, and `freeze L₁ Ψ` is located at `L₂`.
Nothing is asked of the links of `R`: the leftover rays of `L₁` never have a partner
(`leftover_not_dual`). -/
theorem freeze_contracted_transfer (hap : Apart L₁ L₂) (hR : Located (sitesUnion L₁ L₂) R)
    (hu : Located L₂ u) :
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
      Located L₂ (freeze L₁ Ψ) := by
  intro Ψ
  have hu₁ : u.NoSelectedRay (siteColours L₁) := noSelectedRay_of_apart hap hu
  refine ⟨freeze_transfer hu₁ fun r s hr => ?_, freeze_located (contracted_located hMGU hR)⟩
  exact leftover_not_dual hMGU hR hu hu₁ (a := (_, r.index.val)) (b := (_, s.index.val))
    r.rayRef_eq s.rayRef_eq hr

end Contraction

/-! ## Freezing a constellation with no link -/

section NoLink

variable {L₁ L₂ : StableSite → Prop}

/-- **Freezing adds no link**: a link of the frozen constellation is between rays it keeps. -/
theorem freeze_noLink {Ψ : RawConstellation signature}
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    ∀ (a b : Nat × Nat) (v w : Term signature), (freeze L₁ Ψ).rayRef a.1 a.2 = some v →
      (freeze L₁ Ψ).rayRef b.1 b.2 = some w → ¬ Dual selectStable v w := by
  intro a b v w ha hb hd
  unfold freeze at ha hb
  rw [RawConstellation.rayRef_mapRays] at ha hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hxB : ¬ HasSelectedColour (siteColours L₁) x := fun h =>
    not_hasSelectedColour_freezeRay h hd.1
  have hyB : ¬ HasSelectedColour (siteColours L₁) y := fun h =>
    not_hasSelectedColour_freezeRay h hd.2.1
  rw [freezeRay_of_not_selected hxB, freezeRay_of_not_selected hyB] at hd
  exact hno a b x y hx hy hd

/-- **A frozen constellation is in the linear base** (bounded support, at most one partner,
finitely many classes), when the constellation has bounded support and no link of its own. -/
theorem freeze_linearConstellations {Ψ : RawConstellation signature} {N : Nat}
    (hN : Ψ.SupportBelow N)
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    LinearConstellations selectStable (freeze L₁ Ψ) :=
  RawConstellation.linearConstellations_of_noLink (freeze_noLink hno)
    (fun i hi => hN i (by rwa [freeze, isSome_mapRays] at hi))

/-- **So it is in `𝒰ᵒ_{L₂}`**, when the constellation is located at `L₁ ∪ L₂`. -/
theorem freeze_universe {Ψ : RawConstellation signature} {N : Nat} (hN : Ψ.SupportBelow N)
    (hno : ∀ (a b : Nat × Nat) (v w : Term signature), Ψ.rayRef a.1 a.2 = some v →
      Ψ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w)
    (hΨ : Located (sitesUnion L₁ L₂) Ψ) : Universe L₂ (freeze L₁ Ψ) :=
  ⟨freeze_linearConstellations hN hno, freeze_located hΨ⟩

end NoLink

end TranscendentalSyntax.MLL.LocalisedStellar
