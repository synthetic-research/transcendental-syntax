import Experiments.LocalisedStellar.Interpretation
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# The localised stellar model: vehicles, orientation and relocation

The representation conventions of the localised stellar model ((V0) in #58, C3): which
constellation a proof net is evaluated as (item 10), and how the model moves along a relocation
of sites (H2). Like the rest of the model, this is an experimental alternative in the blueprint's
sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the main
library.

**Its contract here.**
- Item 10. The vehicle of a linking `L` of `⊢ Γ` is `vehicle Γ L`, the polarised vehicle of its
  canonical orientation, `oneLinkingVehicle (orient Γ L)`: each pair with the leaf of `Xᵢ` first
  (the library's `orient`). The order of a pair's ends carries no meaning before orientation
  (#323's `LinkEquiv` identifies `(u, v)` with `(v, u)`), but the polarised vehicle depends on it
  (`oneLinkingVehicle_not_swap`), and without orientation a reversed axiom pair breaks cut (by
  hand). For pairs already in that order the orientation is the identity
  (`vehicle_of_oriented`), a derivation's linking is in it (`vehicle_linking`), a derivation's
  vehicle presents the vehicle of every linking equal to its own up to `LinkEquiv`
  (`oneVehicle_vehicle`), and for typed linkings the vehicle depends on the linking only up to
  `LinkEquiv` (`vehicle_signed`). The axiom's vehicle is `wire u v`, `[+s_u(X), −s_v(X)]`. This is
  a representation, not a source definition: ES2022's `Φ^ax_S` (Def 4.17) puts two address rays in
  each axiom star, unpolarised.
- H2, the relocation basis. A relocation of sites carries `(𝒰ᵒ_L, O_L)` onto `(𝒰ᵒ_{ρL}, O_{ρL})`
  in the sense of the library's `PreBehaviour.Transport` (`universeTransport`, on site-prefixed
  constellations), so it commutes with negation (`image_neg`) and the tensor (`image_tensor`). It
  sends the basis at `ℓ` onto the basis at its image (`image_basis`): the occurrences of one atom at
  different sites are relocations of each other, not the printed adapter of ES2022 Def 6.1. And
  the interpretation is natural (`interp_reloc`): a relocation that moves the subtree below `w`
  onto the one below `w'` (`SiteRelocation.MovesBelow`) sends `⟦C⟧_w` onto `⟦C⟧_{w'}`, so
  `⟦C^⊥⟧_{w'}` is the relocated `¬⟦C⟧_w` (`interp_dual_reloc`) and the tests of `C^⊥` at `w'` are
  the relocated members of `⟦C⟧_w` (`tests_dual_reloc`), equalities of pre-behaviours.

**The hypotheses and their support** (stated in full in `LocalisedStellar.Core`).
- H1, relative orthogonality per formula location: [98] Defs 20–26 (Seiller, *Interaction graphs:
  multiplicatives*, APAL 163(12), 2012), a precedent, not a correspondence.
- H2, a relocation basis, here: [98] Def 52's locative tradition; it replaces Def 6.1's adapter.
- H3, the linear base and one-class counting, a new restriction, and H4, the site-ray
  representation, an encoding choice: relocation keeps both.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed.

**Not here.** Cut, and its use of the canonical orientation: the execution theorems are the main
library's `PolarisedCutExecution` (`cut_execution`, and `cut_execution_nets` on the canonically
oriented linkings), and `LocalisedStellar.Cut` carries their semantic corollaries
(`cut_mem_sequent`, `cut_mem_sequent_nets`), the model's boundary of cut and the axiom–cut step as
two wire fusions. The rest of the metatheory of the model, of which `LocalisedStellar.Atoms` carries
the axiom's typing: `wire u v` realises the typed axiom and not a mistyped one. Statements of the
research probes `Probe/V0Ident.lean` (sections A–C) and `Probe/V0CutProofNets.lean` (branch
`research/c3-v0-completeness`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure

/-! ## The vehicles of proof nets (item 10) -/

section Vehicles

/-- **The vehicle of a linking `L` of `⊢ Γ`**: the polarised vehicle of its canonical orientation,
each pair with the leaf of `Xᵢ` first. -/
def vehicle (Γ : List Formula) (L : Links) : RawConstellation signature :=
  oneLinkingVehicle (orient Γ L)

/-- **The axiom's vehicle** `W_{u,v} = [+s_u(X), −s_v(X)]`: the polarised vehicle of `[(u, v)]`. -/
abbrev wire (u v : SequentVertex) : RawConstellation signature :=
  oneLinkingVehicle [(u, v)]

/-- **For pairs already oriented, the vehicle is the polarised vehicle of the linking.** -/
theorem vehicle_of_oriented {Γ : List Formula} {L : Links}
    (h : ∀ e ∈ L, ∃ i, IsVertex Γ e.1 (.atom i)) : vehicle Γ L = oneLinkingVehicle L := by
  unfold vehicle
  rw [orient_eq_self h]

/-- **A derivation's linking is oriented**: its vehicle is the derivation's polarised vehicle. -/
theorem vehicle_linking {Γ : List Formula} (d : Derivation Γ) :
    vehicle Γ d.linking = d.oneVehicle := by
  unfold vehicle Derivation.oneVehicle
  rw [d.orient_linking]

/-- **A derivation's vehicle presents the vehicle of every linking equal to its own up to
`LinkEquiv`.** -/
theorem oneVehicle_vehicle {Γ : List Formula} (d : Derivation Γ) {L : Links}
    (h : LinkEquiv d.linking L) : d.oneVehicle.PresentationEquivalent (vehicle Γ L) :=
  d.oneVehicle_orient h

/-- **For typed linkings, the vehicle depends on the linking only up to `LinkEquiv`.** -/
theorem vehicle_signed {Γ : List Formula} {L L' : Links} (h : LinkEquiv L L')
    (hd : JoinsDual Γ L) : (vehicle Γ L).PresentationEquivalent (vehicle Γ L') :=
  oneLinkingVehicle_presentationEquivalent (orient_signed h hd)

end Vehicles

/-! ## The universe, relocated (H2) -/

section Transport

variable (ρ : SiteRelocation)

theorem relocate_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ρ.ray (siteRay b ℓ t) = siteRay b (ρ.map ℓ) t :=
  colouredBy_congr (ρ.colourMap_colour ℓ) b t

theorem unterm_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ρ.unterm (siteRay b (ρ.map ℓ) t) = siteRay b ℓ t :=
  colouredBy_congr (ρ.colourUnmap_image ℓ) b t

theorem unterm_plain {t : Term signature} (ht : PlainTerm t) : ρ.unterm t = t := by
  cases ht <;> rfl

variable {ρ}

theorem Located.relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Located L Φ) : Located (ρ.imageSites L) (ρ.relocate Φ) := by
  intro k p x hx
  rw [RawConstellation.rayRef_mapRays] at hx
  cases h0 : Φ.rayRef k p with
  | none => rw [h0] at hx; cases hx
  | some y =>
    rw [h0] at hx
    cases hx
    rcases h k p y h0 with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · exact .inl ⟨b, ρ.map ℓ, t, ⟨ℓ, hℓ, rfl⟩, ht, relocate_siteRay ρ b ℓ t⟩
    · refine .inr ?_
      show PlainTerm (ρ.ray y)
      rw [ρ.ray_plain hp]
      exact hp

theorem Located.unterm {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : Located (ρ.imageSites L) Φ') : Located L (Φ'.mapRays ρ.unterm) := by
  intro k p x hx
  rw [RawConstellation.rayRef_mapRays] at hx
  cases h0 : Φ'.rayRef k p with
  | none => rw [h0] at hx; cases hx
  | some y =>
    rw [h0] at hx
    cases hx
    rcases h k p y h0 with ⟨b, _, t, ⟨ℓ, hℓ, rfl⟩, ht, rfl⟩ | hp
    · exact .inl ⟨b, ℓ, t, hℓ, ht, unterm_siteRay ρ b ℓ t⟩
    · refine .inr ?_
      show PlainTerm (ρ.unterm y)
      rw [unterm_plain ρ hp]
      exact hp

theorem Located.relocate_unterm {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : Located (ρ.imageSites L) Φ') : ρ.relocate (Φ'.mapRays ρ.unterm) = Φ' := by
  show (Φ'.mapRays ρ.unterm).mapRays ρ.ray = Φ'
  rw [SiteRelocation.mapRays_mapRays]
  exact RawConstellation.mapRays_eq_self fun r => by
    rcases h _ _ _ r.rayRef_eq with ⟨b, _, t, ⟨ℓ, -, rfl⟩, -, he⟩ | hp
    · rw [he, unterm_siteRay, relocate_siteRay]
    · rw [unterm_plain ρ hp, ρ.ray_plain hp]

/-- **The members of the universe are site-prefixed**, the domain of the library's transport. -/
theorem Universe.sitePrefixed {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Universe L Φ) : SitePrefixed Φ :=
  SitePrefixed.of_objective h.objective

theorem Universe.relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Universe L Φ) : Universe (ρ.imageSites L) (ρ.relocate Φ) :=
  ⟨(SiteRelocation.linearConstellations_relocate_iff (ρ := ρ) h.sitePrefixed).mpr h.1,
    h.2.relocate⟩

theorem Universe.unterm {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : Universe (ρ.imageSites L) Φ') :
    Universe L (Φ'.mapRays ρ.unterm) ∧ ρ.relocate (Φ'.mapRays ρ.unterm) = Φ' := by
  have hloc : Located L (Φ'.mapRays ρ.unterm) := h.2.unterm
  have he := h.2.relocate_unterm
  refine ⟨⟨(SiteRelocation.linearConstellations_relocate_iff (ρ := ρ)
    (SitePrefixed.of_objective hloc.objective)).mp ?_, hloc⟩, he⟩
  rw [he]
  exact h.1

/-- **A constellation lies in `𝒰ᵒ_L` exactly when its relocation lies in `𝒰ᵒ_{ρL}`.** -/
theorem universe_relocate_iff {L : StableSite → Prop} {Φ : RawConstellation signature} :
    Universe (ρ.imageSites L) (ρ.relocate Φ) ↔ Universe L Φ :=
  ⟨fun h => by
    obtain ⟨h1, he⟩ := h.unterm
    rwa [SiteRelocation.relocate_injective (ρ := ρ) he] at h1, fun h => h.relocate⟩

/-- **`(𝒰ᵒ_L, O_L)` is transported onto `(𝒰ᵒ_{ρL}, O_{ρL})`** along `ρ`, in the sense of the
library's `PreBehaviour.Transport`, on site-prefixed constellations. The single-class part is
`SiteRelocation.orthogonalOneClasses_relocate_natural`. -/
theorem universeTransport (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed (Universe L) (Orthogonal L)
      (Universe (ρ.imageSites L)) (Orthogonal (ρ.imageSites L)) where
  domain _ h := h.sitePrefixed
  maps _ h := h.relocate
  onto _ h := ⟨_, h.unterm.1, h.unterm.2⟩
  rel_iff Φ Ψ hΦ hΨ := by
    unfold Orthogonal
    refine and_congr ?_ (ρ.orthogonalOneClasses_relocate_natural (hΦ.disjointUnion hΨ))
    rw [← SiteRelocation.relocate_disjointUnion, universe_relocate_iff]

/-- **Relocation commutes with negation**, on pre-behaviours of site-prefixed constellations. -/
theorem image_neg (L : StableSite → Prop) {A : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → SitePrefixed Φ) :
    neg (ρ.imageSites L) (PreBehaviour.image ρ.relocate A) =
      PreBehaviour.image ρ.relocate (neg L A) :=
  (universeTransport L).orthogonalIn_image hA

end Transport

/-! ## The basis and the interpretation, relocated (H2) -/

section Naturality

variable {ρ : SiteRelocation}

theorem relocate_oneRay (b : Bool) (ℓ : StableSite) (s : Term signature) :
    ρ.relocate (oneRay b ℓ s) = oneRay b (ρ.map ℓ) s := by
  show (RawConstellation.ofList _).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [unaryStar (ρ.ray (siteRay b ℓ s))] = _
  rw [relocate_siteRay]

theorem image_generators (i : Nat) (ℓ : StableSite) :
    PreBehaviour.image ρ.relocate (generators i ℓ) = generators i (ρ.map ℓ) :=
  funext fun _ => propext
    ⟨fun ⟨_, h, e⟩ => by
      rcases h with rfl | rfl
      · exact .inl (e.symm.trans (relocate_oneRay (ρ := ρ) true ℓ _))
      · exact .inr (e.symm.trans (relocate_oneRay (ρ := ρ) true ℓ _)),
    fun h => by
      rcases h with rfl | rfl
      · exact ⟨_, .inl rfl, relocate_oneRay true ℓ _⟩
      · exact ⟨_, .inr rfl, relocate_oneRay true ℓ _⟩⟩

private theorem sitePrefixed_of_sub {L : StableSite → Prop} {A : PreBehaviour signature}
    (h : ∀ Φ, A Φ → Universe L Φ) : ∀ Φ, A Φ → SitePrefixed Φ :=
  fun Φ hΦ => (h Φ hΦ).sitePrefixed

/-- **H2: the basis at `ℓ` is relocated onto the basis at the image of `ℓ`.** -/
theorem image_basis (i : Nat) (ℓ : StableSite) :
    PreBehaviour.image ρ.relocate (basis i ℓ) = basis i (ρ.map ℓ) := by
  unfold basis
  rw [← SiteRelocation.imageSites_singleton, ← image_generators,
    image_neg _ (sitePrefixed_of_sub (generators_universe (i := i))),
    image_neg _ (sitePrefixed_of_sub fun _ h => h.1)]

/-- **Relocation commutes with the tensor.** -/
theorem image_tensor (L₁ L₂ : StableSite → Prop) {A B : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → Universe L₁ Φ) (hB : ∀ Φ, B Φ → Universe L₂ Φ) :
    tensor (ρ.imageSites L₁) (ρ.imageSites L₂) (PreBehaviour.image ρ.relocate A)
        (PreBehaviour.image ρ.relocate B) =
      PreBehaviour.image ρ.relocate (tensor L₁ L₂ A B) := by
  unfold tensor
  rw [← SiteRelocation.imageSites_sitesUnion,
    ← PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
    image_neg _ fun _ ⟨Φ₁, Φ₂, h₁, h₂, e⟩ =>
      e ▸ SitePrefixed.disjointUnion (hA Φ₁ h₁).sitePrefixed (hB Φ₂ h₂).sitePrefixed,
    image_neg _ fun _ h => h.1.sitePrefixed]

/-- **The interpretation is natural**: `⟦C⟧_{w'} = ρ(⟦C⟧_w)` when `ρ` moves the subtree below `w`
onto the one below `w'`, an equality of pre-behaviours, `ρ` acting by
`SiteRelocation.relocate`. -/
theorem interp_reloc : ∀ (C : Formula) {w w' : SequentVertex}, ρ.MovesBelow w w' →
    interp C w' = PreBehaviour.image ρ.relocate (interp C w)
  | .atom i, w, w', h => by
      show basis i (.address w') = PreBehaviour.image ρ.relocate (basis i (.address w))
      rw [image_basis, h.root]
  | .negAtom i, w, w', h => by
      show neg (· = _) (basis i (.address w')) =
        PreBehaviour.image ρ.relocate (neg (· = _) (basis i (.address w)))
      rw [← image_neg _ (sitePrefixed_of_sub fun _ h => h.1), image_basis,
        SiteRelocation.imageSites_singleton, h.root]
  | .tensor a b, w, w', h => by
      show tensor (formulaSites a _) (formulaSites b _) (interp a _) (interp b _) =
        PreBehaviour.image ρ.relocate (tensor _ _ (interp a _) (interp b _))
      rw [← image_tensor _ _ (interp_sub a _) (interp_sub b _),
        SiteRelocation.imageSites_formulaSites a (h.child _),
        SiteRelocation.imageSites_formulaSites b (h.child _),
        ← interp_reloc a (h.child _), ← interp_reloc b (h.child _)]
  | .par a b, w, w', h => by
      show neg (sitesUnion (formulaSites a _) (formulaSites b _))
          (tensor (formulaSites a _) (formulaSites b _) (neg (formulaSites a _) (interp a _))
            (neg (formulaSites b _) (interp b _))) =
        PreBehaviour.image ρ.relocate (neg (sitesUnion _ _) (tensor _ _
          (neg (formulaSites a _) (interp a _)) (neg (formulaSites b _) (interp b _))))
      rw [← image_neg _ fun _ h => h.1.sitePrefixed,
        ← image_tensor _ _ (fun _ h => h.1) (fun _ h => h.1),
        ← image_neg _ (sitePrefixed_of_sub (interp_sub a _)),
        ← image_neg _ (sitePrefixed_of_sub (interp_sub b _)),
        SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites a (h.child _),
        SiteRelocation.imageSites_formulaSites b (h.child _),
        ← interp_reloc a (h.child _), ← interp_reloc b (h.child _)]

/-- **`⟦C^⊥⟧_{w'}` is the relocated `¬⟦C⟧_w`**, an equality of pre-behaviours of `𝒰ᵒ`. -/
theorem interp_dual_reloc (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') :
    interp C.dual w' = PreBehaviour.image ρ.relocate (tests C w) := by
  rw [interp_reloc C.dual h, interp_dual]

/-- **The tests of `C^⊥` at `w'` are the relocated members of `⟦C⟧_w`.** -/
theorem tests_dual_reloc (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') :
    tests C.dual w' = PreBehaviour.image ρ.relocate (interp C w) := by
  unfold tests
  rw [interp_dual_reloc C h, formulaSites_dual, ← SiteRelocation.imageSites_formulaSites C h]
  unfold tests
  rw [image_neg _ fun _ h => h.1.sitePrefixed, neg_neg_interp]

end Naturality

end TranscendentalSyntax.MLL.LocalisedStellar
