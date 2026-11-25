import Experiments.LocalisedStellar.PlainSiteEquivalence

/-!
# The localised stellar model: the frozen cut and relocation

The frozen contraction, the frozen cut and the wired cut commute with relocation, up to the sites of
plain rays, in the localised stellar model ((V0) in #58, C3), under the library's assumption on
unification (`hMGU`). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it proves.** For a relocation `ρ` of the stable sites:
- *Freezing and relocating* commute on a located constellation, up to the sites of plain rays
  (`freeze_relocate_sites`), and are equal with these sites forgotten
  (`freeze_relocate_forgetSite`): they differ at the frozen rays only, where `±ℓ(t)` becomes
  `(ρℓ)(t)` one way and `ℓ(t)` the other.
- *The frozen forms.* So the frozen contraction commutes with relocation, up to the sites of plain
  rays, for a located constellation (`frozenContraction_relocate_sites`), and so do the frozen cut
  (`frozenCut_relocate_sites`), the frozen execution (`frozenExecution_relocate_sites`), and, for a
  relocation that moves the two addresses, the wired cut and the executed one
  (`wiredCut_relocate_sites`, `exWiredCut_relocate_sites`). A composite of three constellations
  relocates part by part (`relocate_compose`) and is located where its parts are
  (`located_compose`).
  ```lean
  theorem frozenContraction_relocate_sites
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hX : Located M X) :
      PlainSiteEquivalent (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X))
        (ρ.relocate (frozenContraction hMGU L X))
  ```
- *Members* (`cut_relocate_sites`, `wiredCut_relocate_members`). For two members, with the addresses
  of the cut formula and the contexts moved by `ρ`, the relocated constellations are members of the
  moved sequents, their cut is the relocated cut, up to the sites of plain rays, and the one is a
  member of the moved conclusion exactly when the other is one of the conclusion. No placement need
  be apart.
- *Location.* A frozen cut has no ray at its interface (`located_frozenCut`), so the frozen cut of
  two members, and the wired cut and the executed one at apart addresses, are located at the
  conclusion (`located_frozenCut_members`, `located_wiredCut_members`,
  `located_exWiredCut_members`).

**What it does not say.** Up to presentation alone the frozen forms do not commute with relocation
(`not_frozenContraction_relocate` and `not_cut_relocate`, in `LocalisedStellar.AddressDependence`).
Nothing is said of constellations that are not located.

**The proof** (#58 issuecomment-7130762144). The contraction commutes with relocation, up to
presentation (`contracted_relocate`, `execution_relocate`), so only the freezing matters, ray by
ray. The wired cut is two frozen cuts, the wires of a cut go to the wires at the moved addresses
(`relocate_wiring`), and the frozen cut respects the equivalence.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction.
- Item 2 [H4]: located rays, relocated and frozen.
- Items 6–8 [H1, H2] and item 9: the interpretation of placements, relocated.
- Item 10: the polarised cut wiring, relocated.
Item 3 (the selection) is the colours of the cut formula's sites, or every stable site. Items 4 and
5 enter only through membership.

**Changes from the research proofs.** The probe's wired cut is the frozen contraction of the two
members and the wiring; here it is the staged one of `LocalisedStellar.WiredCut`, and the executed
one, which is new. `freeze_relocate_forgetSite` is its `freeze_relocate_forget`, and
`wiredCut_relocate_members` leaves out its statement on the wires, which is
`relocate_wiring`. `located_frozenCut` is stated for two constellations located at the interface
and elsewhere, and gives that of two members.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The choice of the addresses, in `LocalisedStellar.AddressIndependence`. Statements of
the research probe `Probe/FrozenCutRelocation.lean` (its cuts under relocation), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Freezing and relocating -/

section Freeze

variable {ρ : SiteRelocation} {L M : StableSite → Prop}

/-- **A site ray at a frozen site, frozen**: the plain ray with the site's symbol at its head. -/
theorem freezeRay_siteRay {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (h : L ℓ) : freezeRay L (siteRay b ℓ t) = unaryApp ℓ.colour t := by
  rw [freezeRay_of_selected ((hasSelectedColour_siteRay_iff ht).mpr h)]
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]
  rfl

/-- **Freezing and relocating commute, with the sites of plain rays forgotten**, on a located
constellation: the ray `±ℓ(t)` at a frozen site becomes `(ρℓ)(t)` one way and `ℓ(t)` the other,
since a relocation moves no plain ray; every other ray is the same. -/
theorem freeze_relocate_forgetSite {Ψ : RawConstellation signature} (hΨ : Located M Ψ) :
    (freeze (ρ.imageSites L) (ρ.relocate Ψ)).mapRays forgetSite =
      (ρ.relocate (freeze L Ψ)).mapRays forgetSite := by
  unfold freeze
  rw [SiteRelocation.mapRays_mapRays, SiteRelocation.mapRays_mapRays,
    SiteRelocation.mapRays_mapRays, SiteRelocation.mapRays_mapRays]
  refine RawConstellation.mapRays_congr fun r => ?_
  have hc := (hasSelectedColour_relocateRay (ρ := ρ) (L := L) (hΨ _ _ _ r.rayRef_eq)).mp
  rcases hΨ _ _ _ r.rayRef_eq with ⟨b, ℓ, t, -, ht, hr⟩ | hp
  · rw [hr] at hc ⊢
    by_cases h : L ℓ
    · rw [relocate_siteRay, freezeRay_siteRay ht (imageSites_map_iff.mpr h),
        freezeRay_siteRay ht h, ρ.ray_plain (plainTerm_unaryApp ht), forgetSite_unaryApp _ ht,
        forgetSite_unaryApp _ ht]
    · have hn : ¬ HasSelectedColour (siteColours L) (siteRay b ℓ t) := fun h' =>
        h ((hasSelectedColour_siteRay_iff ht).mp h')
      rw [freezeRay_of_not_selected hn, freezeRay_of_not_selected fun h' => hn (hc h')]
  · have hn := PlainTerm.not_hasSelectedColour (A := siteColours L) hp
    rw [freezeRay_of_not_selected hn, freezeRay_of_not_selected fun h' => hn (hc h')]

/-- **So they commute up to the sites of plain rays.** -/
theorem freeze_relocate_sites {Ψ : RawConstellation signature} (hΨ : Located M Ψ) :
    PlainSiteEquivalent (freeze (ρ.imageSites L) (ρ.relocate Ψ)) (ρ.relocate (freeze L Ψ)) := by
  unfold PlainSiteEquivalent
  rw [freeze_relocate_forgetSite hΨ]
  exact ⟨RawConstellation.PresentationEquiv.refl _⟩

end Freeze

/-! ## The frozen contraction, the frozen execution and the frozen cut -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {L M M' : StableSite → Prop} {X Y : RawConstellation signature}

/-- **The frozen contraction commutes with relocation, up to the sites of plain rays**: for a
located `X`, the frozen contraction of `ρX` at the sites of `ρL` is the relocated frozen contraction
of `X` at those of `L`. -/
theorem frozenContraction_relocate_sites (hX : Located M X) :
    PlainSiteEquivalent (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X))
      (ρ.relocate (frozenContraction hMGU L X)) :=
  (PlainSiteEquivalent.of_equivalent (frozenContraction_relocate hMGU hX)).trans
    (freeze_relocate_sites (contracted_located hMGU hX))

/-- **So does the frozen execution.** -/
theorem frozenExecution_relocate_sites (hX : Located M X) :
    PlainSiteEquivalent (frozenExecution hMGU (ρ.imageSites L) (ρ.relocate X))
      (ρ.relocate (frozenExecution hMGU L X)) := by
  obtain ⟨e⟩ := execution_relocate hMGU (ρ := ρ) hX.objective
  obtain ⟨c⟩ := execution_equiv_contracted hMGU (R := X) (B := selectStable)
  exact (PlainSiteEquivalent.of_equivalent ⟨freeze_presentationEquiv (ρ.imageSites L) e⟩).trans
    (freeze_relocate_sites (Located.of_presentationEquiv c.symm (contracted_located hMGU hX)))

/-- **And the frozen cut** of two located constellations. -/
theorem frozenCut_relocate_sites (hX : Located M X) (hY : Located M' Y) :
    PlainSiteEquivalent (frozenCut hMGU (ρ.imageSites L) (ρ.relocate X) (ρ.relocate Y))
      (ρ.relocate (frozenCut hMGU L X Y)) := by
  have h := frozenContraction_relocate_sites hMGU (ρ := ρ) (L := L) (Located.disjointUnion hX hY)
  rwa [SiteRelocation.relocate_disjointUnion] at h

/-- **A frozen cut has no ray at its interface**: it is located at the other sites. -/
theorem located_frozenCut (hX : Located (sitesUnion L M) X) (hY : Located (sitesUnion L M') Y) :
    Located (sitesUnion M M') (frozenCut hMGU L X Y) := by
  refine freeze_located (contracted_located hMGU ((Located.disjointUnion hX hY).mono fun ℓ h => ?_))
  rcases h with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- **Nor has a frozen execution a ray at the frozen sites.** -/
theorem located_frozenExecution (hX : Located (sitesUnion L M) X) :
    Located M (frozenExecution hMGU L X) := by
  obtain ⟨c⟩ := execution_equiv_contracted hMGU (R := X) (B := selectStable)
  exact freeze_located (Located.of_presentationEquiv c.symm (contracted_located hMGU hX))

end Contraction

/-! ## The wired cut -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {A : Formula} {w w' v v' : SequentVertex} {M M' : StableSite → Prop}
  {X Y : RawConstellation signature}

/-- **The composite of three constellations relocates** part by part. -/
theorem relocate_compose (P K Q : RawConstellation signature) :
    ρ.relocate (compose P K Q) = compose (ρ.relocate P) (ρ.relocate K) (ρ.relocate Q) := by
  unfold compose
  rw [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion]

/-- **A composite is located** where its three parts are. -/
theorem located_compose {L₁ L₂ L₃ : StableSite → Prop} {P K Q : RawConstellation signature}
    (hP : Located L₁ P) (hK : Located L₂ K) (hQ : Located L₃ Q) :
    Located (fun ℓ => (L₁ ℓ ∨ L₂ ℓ) ∨ L₃ ℓ) (compose P K Q) :=
  Located.disjointUnion (Located.disjointUnion hP hK) hQ

/-- **The wiring, relocated**, is the wiring of the moved addresses. -/
theorem relocate_wiring (A : Formula) (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v') :
    ρ.relocate (wiring A w v) = wiring A w' v' := by
  rw [relocate_ofPairs, cutWirePairs_relocate A hw hv]

theorem located_wiring (A : Formula) (w v : SequentVertex) :
    Located (fun _ => True) (wiring A w v) := fun _ _ _ hx => by
  obtain ⟨-, y, -, rfl⟩ := rayRef_ofPairs_lt hx
  exact .inl ⟨y.1, y.2, X, trivial, plainTerm_X, rfl⟩

/-- **The wired cut commutes with a relocation that moves its two addresses**, up to the sites of
plain rays. -/
theorem wiredCut_relocate_sites (hX : Located M X) (hY : Located M' Y) (hw : ρ.MovesBelow w w')
    (hv : ρ.MovesBelow v v') :
    PlainSiteEquivalent (wiredCut hMGU A w' v' (ρ.relocate X) (ρ.relocate Y))
      (ρ.relocate (wiredCut hMGU A w v X Y)) := by
  have hK := located_wiring A w v
  have h₁ := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w) hX hK
  have hl := located_frozenCut hMGU (L := formulaSites A w) (hX.mono fun _ h => .inr h)
    (hK.mono fun _ h => .inr h)
  have h₂ := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A v) hl hY
  rw [SiteRelocation.imageSites_formulaSites A hw, relocate_wiring A hw hv] at h₁
  rw [SiteRelocation.imageSites_formulaSites A hv] at h₂
  exact (h₁.frozenCut hMGU (.refl _)).trans h₂

/-- **So does the executed wired cut.** -/
theorem exWiredCut_relocate_sites (hX : Located M X) (hY : Located M' Y) (hw : ρ.MovesBelow w w')
    (hv : ρ.MovesBelow v v') :
    PlainSiteEquivalent (exWiredCut hMGU A w' v' (ρ.relocate X) (ρ.relocate Y))
      (ρ.relocate (exWiredCut hMGU A w v X Y)) := by
  have h := frozenExecution_relocate_sites hMGU (ρ := ρ)
    (L := sitesUnion (formulaSites A w) (formulaSites A v))
    (Located.disjointUnion (Located.disjointUnion hX (located_wiring A w v)) hY)
  rwa [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion,
    relocate_wiring A hw hv, SiteRelocation.imageSites_sitesUnion,
    SiteRelocation.imageSites_formulaSites A hw, SiteRelocation.imageSites_formulaSites A hv] at h

end Wired

/-! ## The cuts of members -/

section Members

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {A : Formula} {w w' v v' : SequentVertex} {Γ Γ' Δ Δ' : Placement}
  {Φ Ψ : RawConstellation signature}

/-- **The frozen cut of two members, relocated.** For `Φ` in `⊢ A, Γ` and `Ψ` in `⊢ A^⊥, Δ`, with
`A` and `A^⊥` at `w`, and `w`, `Γ` and `Δ` moved by `ρ` onto `w'`, `Γ'` and `Δ'`: `ρΦ` and `ρΨ` are
members of the moved sequents, their frozen cut at `w'` is the relocated frozen cut at `w`, up to
the sites of plain rays, and it is a member of `⊢ Γ', Δ'` exactly when the cut at `w` is one of
`⊢ Γ, Δ`. No placement need be apart. -/
theorem cut_relocate_sites (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    (hw : ρ.MovesBelow w w') (hΓ : MovesPlacement ρ Γ Γ') (hΔ : MovesPlacement ρ Δ Δ') :
    placed ((A, w') :: Γ') (ρ.relocate Φ) ∧ placed ((A.dual, w') :: Δ') (ρ.relocate Ψ) ∧
      PlainSiteEquivalent
        (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ))
        (ρ.relocate (frozenCut hMGU (formulaSites A w) Φ Ψ)) ∧
      (placed (Γ' ++ Δ') (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) (ρ.relocate Ψ)) ↔
        placed (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) Φ Ψ)) := by
  have h := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w) hΦ.1.2 hΨ.1.2
  rw [SiteRelocation.imageSites_formulaSites A hw] at h
  exact ⟨(MovesPlacement.cons A hw hΓ).placed_iff.mpr hΦ,
    (MovesPlacement.cons A.dual hw hΔ).placed_iff.mpr hΨ, h,
    h.placed_iff.trans (hΓ.append hΔ).placed_iff⟩

/-- **The wired cut of two members, relocated.** For `Φ` in `⊢ A, Γ` with `A` at `w`, and `Ψ` in
`⊢ A^⊥, Δ` with `A^⊥` at `v`, all moved by `ρ`: `ρΦ` and `ρΨ` are members of the moved sequents,
their wired cut is the relocated wired cut, up to the sites of plain rays, and it is a member of
`⊢ Γ', Δ'` exactly when the other is one of `⊢ Γ, Δ`. No placement need be apart. -/
theorem wiredCut_relocate_members (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, v) :: Δ) Ψ)
    (hw : ρ.MovesBelow w w') (hv : ρ.MovesBelow v v') (hΓ : MovesPlacement ρ Γ Γ')
    (hΔ : MovesPlacement ρ Δ Δ') :
    placed ((A, w') :: Γ') (ρ.relocate Φ) ∧ placed ((A.dual, v') :: Δ') (ρ.relocate Ψ) ∧
      PlainSiteEquivalent (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ))
        (ρ.relocate (wiredCut hMGU A w v Φ Ψ)) ∧
      (placed (Γ' ++ Δ') (wiredCut hMGU A w' v' (ρ.relocate Φ) (ρ.relocate Ψ)) ↔
        placed (Γ ++ Δ) (wiredCut hMGU A w v Φ Ψ)) := by
  have h := wiredCut_relocate_sites hMGU (A := A) hΦ.1.2 hΨ.1.2 hw hv
  exact ⟨(MovesPlacement.cons A hw hΓ).placed_iff.mpr hΦ,
    (MovesPlacement.cons A.dual hv hΔ).placed_iff.mpr hΨ, h,
    h.placed_iff.trans (hΓ.append hΔ).placed_iff⟩

/-- **The frozen cut of two members is located at the conclusion.** -/
theorem located_frozenCut_members (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    Located (placedSites (Γ ++ Δ)) (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  have hΦ := hΦ.1.2
  have hΨ := hΨ.1.2
  rw [placedSites_cons] at hΦ hΨ
  rw [formulaSites_dual] at hΨ
  rw [placedSites_append]
  exact located_frozenCut hMGU hΦ hΨ

/-- **And so is the wired cut**, with the two addresses apart. -/
theorem located_wiredCut_members (hwv : Apart (Below w) (Below v)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, v) :: Δ) Ψ) :
    Located (placedSites (Γ ++ Δ)) (wiredCut hMGU A w v Φ Ψ) := by
  have h₁ := located_frozenCut_members hMGU hΦ (placed_cutWires A hwv)
  have hΨ := hΨ.1.2
  rw [placedSites_append, placedSites_singleton] at h₁
  rw [placedSites_cons, formulaSites_dual] at hΨ
  rw [placedSites_append]
  exact located_frozenCut hMGU (h₁.mono fun _ h => h.symm) hΨ

/-- **And the executed wired cut.** -/
theorem located_exWiredCut_members (hwv : Apart (Below w) (Below v)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, v) :: Δ) Ψ) :
    Located (placedSites (Γ ++ Δ)) (exWiredCut hMGU A w v Φ Ψ) := by
  have hΦ := hΦ.1.2
  have hK := (placed_cutWires A hwv).1.2
  have hΨ := hΨ.1.2
  rw [placedSites_cons] at hΦ hK hΨ
  rw [formulaSites_dual] at hK hΨ
  rw [placedSites_singleton] at hK
  rw [placedSites_append]
  refine located_frozenExecution hMGU ((Located.disjointUnion (Located.disjointUnion hΦ hK)
    hΨ).mono fun ℓ h => ?_)
  rcases h with ((h | h) | h | h) | h | h
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inl (.inr h)
  · exact .inr (.inr h)

end Members

end TranscendentalSyntax.MLL.LocalisedStellar
