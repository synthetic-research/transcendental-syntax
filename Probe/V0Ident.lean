import Probe.V0Transport

/-!
# Probe (experiment only, #58 C3): identity vehicles in `𝒰ᵒ`, the member-based route

- **Step 1, relocation invariance.** Duality at one address (`ointerp_dual`:
  `⟦C^⊥⟧_w = oitests C w`, by the triple orthogonal), and naturality of `ointerp` under a relocation
  of sites (`ointerp_reloc`), built on the library's `PreBehaviour.Transport`
  (`RelocationNaturality`) and `SiteRelocation` (`StableRelocation`): `otransport` transports
  `(OU L, OOneAt L)` onto `(OU (ρL), OOneAt (ρL))`. Together: `⟦C^⊥⟧_{w'} = ρ(oitests C w)`
  (`ointerp_dual_reloc`) and `oitests C^⊥ w' = ρ(⟦C⟧_w)` (`oitests_dual_reloc`), equalities of
  pre-behaviours.
- **Step 2, coverage.** Covering a leaf by every test of `C^⊥` at `w'` is covering it by every
  member of `⟦C⟧_w` (`cover_dual_iff`); for `Γn` both sides are covered (`gammaN_coverage`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), narrower than
ES2022's objective fragment after Def 2.2; counting classes, the library's ray-injective
execution, #292's linear base, stable sites. A reconstruction, not ES2022 Def 6.1, Def 6.13 or
Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Ident

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. Duality at one address -/

section Duality

theorem oOne_symm (L : StableSite → Prop) :
    ∀ Φ Ψ : RawConstellation signature, OOneAt L Φ Ψ → OOneAt L Ψ Φ :=
  fun _ _ h => h.symm

theorem oneg3 (L : StableSite → Prop) (A : PreBehaviour signature) (hA : ∀ Φ, A Φ → OU L Φ) :
    oneg L (oneg L (oneg L A)) = oneg L A := by
  unfold oneg
  exact PreBehaviour.triorthogonalIn (oOne_symm L) hA

/-- **Every interpretation is an orthogonal** in its own universe. -/
theorem ointerp_eq_oneg : ∀ (C : Formula) (w : SequentVertex), ∃ Z : PreBehaviour signature,
    (∀ Φ, Z Φ → OU (formulaSites C w) Φ) ∧ ointerp C w = oneg (formulaSites C w) Z
  | .atom _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .negAtom _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .tensor _ _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .par _ _, _ => ⟨_, fun _ h => h.1, rfl⟩

theorem ointerp_sub (C : Formula) (w : SequentVertex) :
    ∀ Φ, ointerp C w Φ → OU (formulaSites C w) Φ := by
  obtain ⟨Z, -, e⟩ := ointerp_eq_oneg C w
  rw [e]
  exact fun _ h => h.1

/-- **`⟦C⟧^⊥⊥ = ⟦C⟧`.** -/
theorem oneg_oneg_ointerp (C : Formula) (w : SequentVertex) :
    oneg (formulaSites C w) (oneg (formulaSites C w) (ointerp C w)) = ointerp C w := by
  obtain ⟨Z, hZ, e⟩ := ointerp_eq_oneg C w
  rw [e]
  exact oneg3 _ _ hZ

theorem formulaSites_dual : ∀ (C : Formula) (w : SequentVertex),
    formulaSites C.dual w = formulaSites C w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [formulaSites_dual a, formulaSites_dual b]
  | .par a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [formulaSites_dual a, formulaSites_dual b]

/-- **Step 1a, duality at one address: `⟦C^⊥⟧_w = oitests C w`** (equality of pre-behaviours of
`𝒰ᵒ`). By induction on `C`, with `A^⊥⊥⊥ = A^⊥` (`PreBehaviour.triorthogonalIn`). -/
theorem ointerp_dual : ∀ (C : Formula) (w : SequentVertex), ointerp C.dual w = oitests C w
  | .atom _, _ => rfl
  | .negAtom i, w => (oneg_oneg_ointerp (.atom i) w).symm
  | .tensor a b, w => by
      have ha := ointerp_dual a (child w .left)
      have hb := ointerp_dual b (child w .right)
      unfold oitests at ha hb
      show oneg (sitesUnion (formulaSites a.dual _) (formulaSites b.dual _))
          (oitensor (formulaSites a.dual _) (formulaSites b.dual _)
            (oneg (formulaSites a.dual _) (ointerp a.dual _))
            (oneg (formulaSites b.dual _) (ointerp b.dual _))) =
        oneg (sitesUnion _ _) (oitensor _ _ (ointerp a _) (ointerp b _))
      rw [ha, hb, formulaSites_dual, formulaSites_dual, oneg_oneg_ointerp, oneg_oneg_ointerp]
  | .par a b, w => by
      have ha := ointerp_dual a (child w .left)
      have hb := ointerp_dual b (child w .right)
      unfold oitests at ha hb
      show oitensor (formulaSites a.dual _) (formulaSites b.dual _) (ointerp a.dual _)
          (ointerp b.dual _) =
        oneg (sitesUnion _ _) (oneg (sitesUnion _ _) (oitensor _ _ _ _))
      rw [ha, hb, formulaSites_dual, formulaSites_dual]
      unfold oitensor
      rw [oneg3 _ _ fun _ h => h.1]

end Duality

/-! ## B. `𝒰ᵒ` transported along a relocation of sites -/

section Transport

variable (ρ : SiteRelocation)

theorem rayRef_mapRays (f : Term signature → Term signature) (Φ : RawConstellation signature)
    (k p : Nat) : (Φ.mapRays f).rayRef k p = (Φ.rayRef k p).map f := by
  unfold RawConstellation.rayRef RawConstellation.mapRays
  cases Φ k with
  | none => rfl
  | some s =>
    show (if h : p < s.1 then some (f (s.2 ⟨p, h⟩)) else none) = _
    split <;> simp_all

theorem reloc_ray (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ρ.ray (ray b ℓ t) = ray b (ρ.map ℓ) t :=
  colouredBy_congr (ρ.colourMap_colour ℓ) b t

theorem unterm_ray (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ρ.unterm (ray b (ρ.map ℓ) t) = ray b ℓ t :=
  colouredBy_congr (ρ.colourUnmap_image ℓ) b t

theorem unterm_plain {t : Term signature} (ht : PlainTerm t) : ρ.unterm t = t := by
  cases ht <;> rfl

variable {ρ}

theorem oloc_objective {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : OLocated L Φ) : Φ.Objective := fun r => by
  rcases h _ _ _ r.rayRef_eq with ⟨b, ℓ, t, -, ht, he⟩ | hp
  · exact .inr ⟨b, ℓ.colour, ℓ.colour_colourable, fun _ => t, he, fun _ => ht⟩
  · exact .inl hp

theorem oloc_relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : OLocated L Φ) : OLocated (ρ.imageSites L) (ρ.relocate Φ) := by
  intro k p x hx
  rw [rayRef_mapRays] at hx
  cases h0 : Φ.rayRef k p with
  | none => rw [h0] at hx; cases hx
  | some y =>
    rw [h0] at hx
    cases hx
    rcases h k p y h0 with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · exact .inl ⟨b, ρ.map ℓ, t, ⟨ℓ, hℓ, rfl⟩, ht, reloc_ray ρ b ℓ t⟩
    · refine .inr ?_
      show PlainTerm (ρ.ray y)
      rw [ρ.ray_plain hp]
      exact hp

theorem oloc_unterm {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : OLocated (ρ.imageSites L) Φ') : OLocated L (Φ'.mapRays ρ.unterm) := by
  intro k p x hx
  rw [rayRef_mapRays] at hx
  cases h0 : Φ'.rayRef k p with
  | none => rw [h0] at hx; cases hx
  | some y =>
    rw [h0] at hx
    cases hx
    rcases h k p y h0 with ⟨b, _, t, ⟨ℓ, hℓ, rfl⟩, ht, rfl⟩ | hp
    · exact .inl ⟨b, ℓ, t, hℓ, ht, unterm_ray ρ b ℓ t⟩
    · refine .inr ?_
      show PlainTerm (ρ.unterm y)
      rw [unterm_plain ρ hp]
      exact hp

theorem relocate_unterm' {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : OLocated (ρ.imageSites L) Φ') : ρ.relocate (Φ'.mapRays ρ.unterm) = Φ' := by
  show (Φ'.mapRays ρ.unterm).mapRays ρ.ray = Φ'
  rw [SiteRelocation.mapRays_mapRays]
  exact RawConstellation.mapRays_eq_self fun r => by
    rcases h _ _ _ r.rayRef_eq with ⟨b, _, t, ⟨ℓ, -, rfl⟩, -, he⟩ | hp
    · rw [he, unterm_ray, reloc_ray]
    · rw [unterm_plain ρ hp, ρ.ray_plain hp]

theorem ou_sp {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OU L Φ) :
    SitePrefixed Φ :=
  SitePrefixed.of_objective (oloc_objective h.2)

theorem ou_relocate {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OU L Φ) :
    OU (ρ.imageSites L) (ρ.relocate Φ) :=
  ⟨(SiteRelocation.linearConstellations_relocate_iff (ρ := ρ) (ou_sp h)).mpr h.1,
    oloc_relocate h.2⟩

theorem ou_unterm {L : StableSite → Prop} {Φ' : RawConstellation signature}
    (h : OU (ρ.imageSites L) Φ') :
    OU L (Φ'.mapRays ρ.unterm) ∧ ρ.relocate (Φ'.mapRays ρ.unterm) = Φ' := by
  have hloc : OLocated L (Φ'.mapRays ρ.unterm) := oloc_unterm h.2
  have he := relocate_unterm' h.2
  refine ⟨⟨(SiteRelocation.linearConstellations_relocate_iff (ρ := ρ)
    (SitePrefixed.of_objective (oloc_objective hloc))).mp ?_, hloc⟩, he⟩
  rw [he]
  exact h.1

/-- **A constellation lies in `𝒰ᵒ_L` exactly when its relocation lies in `𝒰ᵒ_{ρL}`.** -/
theorem OU_relocate_iff {L : StableSite → Prop} {Φ : RawConstellation signature} :
    OU (ρ.imageSites L) (ρ.relocate Φ) ↔ OU L Φ :=
  ⟨fun h => by
    obtain ⟨h1, he⟩ := ou_unterm h
    rwa [SiteRelocation.relocate_injective (ρ := ρ) he] at h1, fun h => ou_relocate h⟩

/-- **`(𝒰ᵒ_L, O¹_L)` is transported onto `(𝒰ᵒ_{ρL}, O¹_{ρL})`** along `ρ`, in the sense of the
library's `PreBehaviour.Transport` (`RelocationNaturality`), on site-prefixed constellations.
The single-class part is `SiteRelocation.orthogonalOneClasses_relocate_natural`. -/
theorem otransport (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed (OU L) (OOneAt L) (OU (ρ.imageSites L))
      (OOneAt (ρ.imageSites L)) where
  domain _ h := ou_sp h
  maps _ h := ou_relocate h
  onto _ h := ⟨_, (ou_unterm h).1, (ou_unterm h).2⟩
  rel_iff Φ Ψ hΦ hΨ := by
    unfold OOneAt
    refine and_congr ?_ (ρ.orthogonalOneClasses_relocate_natural (hΦ.disjointUnion hΨ))
    rw [← SiteRelocation.relocate_disjointUnion, OU_relocate_iff]

theorem image_oneg (L : StableSite → Prop) {A : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → SitePrefixed Φ) :
    oneg (ρ.imageSites L) (PreBehaviour.image ρ.relocate A) =
      PreBehaviour.image ρ.relocate (oneg L A) :=
  (otransport L).orthogonalIn_image hA

end Transport

/-! ## C. Naturality of `ointerp` -/

section Naturality

variable {ρ : SiteRelocation}

/-- **`ρ` moves the subtree at `w` to the one at `w'`**, address by address. -/
def Moves (ρ : SiteRelocation) (w w' : SequentVertex) : Prop :=
  ∀ p : List Branch, ρ.map (.address (w.1, w.2 ++ p)) = .address (w'.1, w'.2 ++ p)

theorem Moves.self {w w' : SequentVertex} (h : Moves ρ w w') :
    ρ.map (.address w) = .address w' := by
  have := h []
  simpa using this

theorem Moves.child {w w' : SequentVertex} (h : Moves ρ w w') (b : Branch) :
    Moves ρ (child w b) (child w' b) := fun p => by
  have := h (b :: p)
  simp only [MLL.child, List.append_assoc, List.singleton_append]
  exact this

theorem imageSites_union (L₁ L₂ : StableSite → Prop) :
    ρ.imageSites (sitesUnion L₁ L₂) = sitesUnion (ρ.imageSites L₁) (ρ.imageSites L₂) :=
  funext fun _ => propext
    ⟨fun ⟨ℓ, h, e⟩ => h.elim (fun h => .inl ⟨ℓ, h, e⟩) fun h => .inr ⟨ℓ, h, e⟩,
      fun h => h.elim (fun ⟨ℓ, h, e⟩ => ⟨ℓ, .inl h, e⟩) fun ⟨ℓ, h, e⟩ => ⟨ℓ, .inr h, e⟩⟩

theorem imageSites_eq (ℓ : StableSite) : ρ.imageSites (· = ℓ) = (· = ρ.map ℓ) :=
  funext fun _ => propext ⟨fun ⟨_, h, e⟩ => h ▸ e.symm, fun h => ⟨ℓ, rfl, h.symm⟩⟩

theorem imageSites_formulaSites : ∀ (C : Formula) {w w' : SequentVertex}, Moves ρ w w' →
    ρ.imageSites (formulaSites C w) = formulaSites C w'
  | .atom _, _, _, h => by
      show ρ.imageSites (· = _) = (· = _)
      rw [imageSites_eq, h.self]
  | .negAtom _, _, _, h => by
      show ρ.imageSites (· = _) = (· = _)
      rw [imageSites_eq, h.self]
  | .tensor a b, _, _, h => by
      show ρ.imageSites (sitesUnion _ _) = sitesUnion _ _
      rw [imageSites_union, imageSites_formulaSites a (h.child _),
        imageSites_formulaSites b (h.child _)]
  | .par a b, _, _, h => by
      show ρ.imageSites (sitesUnion _ _) = sitesUnion _ _
      rw [imageSites_union, imageSites_formulaSites a (h.child _),
        imageSites_formulaSites b (h.child _)]

theorem relocate_posS (ℓ : StableSite) (s : Term signature) :
    ρ.relocate (posS ℓ s) = posS (ρ.map ℓ) s := by
  show (RawConstellation.ofList _).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [unaryStar (ρ.ray (ray true ℓ s))] = _
  rw [reloc_ray]
  rfl

theorem image_gens (i : Nat) (ℓ : StableSite) :
    PreBehaviour.image ρ.relocate (gens i ℓ) = gens i (ρ.map ℓ) :=
  funext fun _ => propext
    ⟨fun ⟨_, h, e⟩ => by
      rcases h with rfl | rfl
      · exact .inl (e.symm.trans (relocate_posS (ρ := ρ) ℓ _))
      · exact .inr (e.symm.trans (relocate_posS (ρ := ρ) ℓ _)),
    fun h => by
      rcases h with rfl | rfl
      · exact ⟨_, .inl rfl, relocate_posS ℓ _⟩
      · exact ⟨_, .inr rfl, relocate_posS ℓ _⟩⟩

theorem sp_of_sub {L : StableSite → Prop} {A : PreBehaviour signature}
    (h : ∀ Φ, A Φ → OU L Φ) : ∀ Φ, A Φ → SitePrefixed Φ :=
  fun Φ hΦ => ou_sp (h Φ hΦ)

theorem image_OΩ (i : Nat) (ℓ : StableSite) :
    PreBehaviour.image ρ.relocate (OΩ i ℓ) = OΩ i (ρ.map ℓ) := by
  unfold OΩ
  rw [← imageSites_eq, ← image_gens, image_oneg _ (sp_of_sub (gens_OU (i := i))),
    image_oneg _ (sp_of_sub fun _ h => h.1)]

theorem image_oitensor (L₁ L₂ : StableSite → Prop) {A B : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → OU L₁ Φ) (hB : ∀ Φ, B Φ → OU L₂ Φ) :
    oitensor (ρ.imageSites L₁) (ρ.imageSites L₂) (PreBehaviour.image ρ.relocate A)
        (PreBehaviour.image ρ.relocate B) =
      PreBehaviour.image ρ.relocate (oitensor L₁ L₂ A B) := by
  unfold oitensor
  rw [← imageSites_union, ← PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
    image_oneg _ fun _ ⟨Φ₁, Φ₂, h₁, h₂, e⟩ =>
      e ▸ SitePrefixed.disjointUnion (ou_sp (hA Φ₁ h₁)) (ou_sp (hB Φ₂ h₂)),
    image_oneg _ fun _ h => ou_sp h.1]

/-- **Step 1b, naturality: `⟦C⟧_{w'} = ρ(⟦C⟧_w)`** when `ρ` moves the subtree at `w` to the one
at `w'` (equality of pre-behaviours, `ρ` acting by `SiteRelocation.relocate`). -/
theorem ointerp_reloc : ∀ (C : Formula) {w w' : SequentVertex}, Moves ρ w w' →
    ointerp C w' = PreBehaviour.image ρ.relocate (ointerp C w)
  | .atom i, w, w', h => by
      show OΩ i (.address w') = PreBehaviour.image ρ.relocate (OΩ i (.address w))
      rw [image_OΩ, h.self]
  | .negAtom i, w, w', h => by
      show oneg (· = _) (OΩ i (.address w')) =
        PreBehaviour.image ρ.relocate (oneg (· = _) (OΩ i (.address w)))
      rw [← image_oneg _ (sp_of_sub fun _ h => h.1), image_OΩ, imageSites_eq, h.self]
  | .tensor a b, w, w', h => by
      show oitensor (formulaSites a _) (formulaSites b _) (ointerp a _) (ointerp b _) =
        PreBehaviour.image ρ.relocate (oitensor _ _ (ointerp a _) (ointerp b _))
      rw [← image_oitensor _ _ (ointerp_sub a _) (ointerp_sub b _),
        imageSites_formulaSites a (h.child _), imageSites_formulaSites b (h.child _),
        ← ointerp_reloc a (h.child _), ← ointerp_reloc b (h.child _)]
  | .par a b, w, w', h => by
      show oneg (sitesUnion (formulaSites a _) (formulaSites b _))
          (oitensor (formulaSites a _) (formulaSites b _) (oneg (formulaSites a _) (ointerp a _))
            (oneg (formulaSites b _) (ointerp b _))) =
        PreBehaviour.image ρ.relocate (oneg (sitesUnion _ _) (oitensor _ _
          (oneg (formulaSites a _) (ointerp a _)) (oneg (formulaSites b _) (ointerp b _))))
      rw [← image_oneg _ fun _ h => ou_sp h.1,
        ← image_oitensor _ _ (fun _ h => h.1) (fun _ h => h.1),
        ← image_oneg _ (sp_of_sub (ointerp_sub a _)), ← image_oneg _ (sp_of_sub (ointerp_sub b _)),
        imageSites_union, imageSites_formulaSites a (h.child _),
        imageSites_formulaSites b (h.child _),
        ← ointerp_reloc a (h.child _), ← ointerp_reloc b (h.child _)]

/-- **Step 1, relocation invariance: `⟦C^⊥⟧_{w'} = ρ(oitests C w)`**, an equality of
pre-behaviours of `𝒰ᵒ`, not an inclusion. -/
theorem ointerp_dual_reloc (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w') :
    ointerp C.dual w' = PreBehaviour.image ρ.relocate (oitests C w) := by
  rw [ointerp_reloc C.dual h, ointerp_dual]

/-- **And on tests: `oitests C^⊥ w' = ρ(⟦C⟧_w)`.** The tests of the dual are the relocated
members. -/
theorem oitests_dual_reloc (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w') :
    oitests C.dual w' = PreBehaviour.image ρ.relocate (ointerp C w) := by
  unfold oitests
  rw [ointerp_dual_reloc C h, formulaSites_dual, ← imageSites_formulaSites C h]
  unfold oitests
  rw [image_oneg _ fun _ h => ou_sp h.1, oneg_oneg_ointerp]

end Naturality

/-! ## D. A relocation of conclusions, and `Γn` -/

section Swap

/-- Exchange the conclusion indices `i` and `j`. -/
def swapIdx (i j n : Nat) : Nat := if n = i then j else if n = j then i else n

theorem swapIdx_invol (i j n : Nat) : swapIdx i j (swapIdx i j n) = n := by
  unfold swapIdx
  split <;> split <;> (try split) <;> omega

def swapMap (i j : Nat) : StableSite → StableSite
  | .address w => .address (swapIdx i j w.1, w.2)
  | .position w => .position (swapIdx i j w.1, w.2)

theorem swapMap_invol (i j : Nat) (ℓ : StableSite) : swapMap i j (swapMap i j ℓ) = ℓ := by
  cases ℓ with
  | address w => simp only [swapMap, swapIdx_invol]
  | position w => simp only [swapMap, swapIdx_invol]

/-- **The relocation exchanging two conclusions**, a `SiteRelocation` (`StableRelocation`). -/
def swapRel (i j : Nat) : SiteRelocation where
  map := swapMap i j
  injective {ℓ ℓ'} h := by
    rw [← swapMap_invol i j ℓ, h, swapMap_invol]

theorem moves_swap : Moves (swapRel 0 1) r₀ r₁ := fun _ => rfl

theorem FL_dual : FL.dual = FR := rfl

/-- **For `Γn`, by step 1: the tests of `FR` at `r₁` are the members of `FL` at `r₀`, relocated**,
and the members of `FR` are the relocated tests of `FL`. -/
theorem gammaN_reloc :
    oitests FR r₁ = PreBehaviour.image (swapRel 0 1).relocate (ointerp FL r₀) ∧
      ointerp FR r₁ = PreBehaviour.image (swapRel 0 1).relocate (oitests FL r₀) :=
  ⟨oitests_dual_reloc FL moves_swap, ointerp_dual_reloc FL moves_swap⟩

end Swap

/-! ## E. Coverage -/

section Coverage

variable {ρ : SiteRelocation}

/-- **`Φ` has a ray at `ℓ`**, of either sign. -/
def HasRayAt (Φ : RawConstellation signature) (ℓ : StableSite) : Prop :=
  ∃ k p b t, Φ.rayRef k p = some (ray b ℓ t)

theorem hasRayAt_relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hΦ : OLocated L Φ) (ℓ : StableSite) :
    HasRayAt (ρ.relocate Φ) (ρ.map ℓ) ↔ HasRayAt Φ ℓ := by
  constructor
  · rintro ⟨k, p, b, t, h⟩
    rw [rayRef_mapRays] at h
    cases h0 : Φ.rayRef k p with
    | none => rw [h0] at h; cases h
    | some y =>
      rw [h0] at h
      have h' : ρ.ray y = ray b (ρ.map ℓ) t := Option.some.inj h
      rcases hΦ k p y h0 with ⟨b', ℓ', t', -, -, rfl⟩ | hp
      · rw [reloc_ray] at h'
        obtain ⟨rfl, e, rfl⟩ := ray_inj h'
        exact ⟨k, p, b', t', by rw [h0, ρ.injective e]⟩
      · rw [ρ.ray_plain hp] at h'
        exact absurd (h' ▸ hp) ray_not_plain
  · rintro ⟨k, p, b, t, h⟩
    refine ⟨k, p, b, t, ?_⟩
    rw [rayRef_mapRays, h]
    exact congrArg some (reloc_ray ρ b ℓ t)

/-- **Covering a leaf by every test of `C^⊥` at `w'` is covering it by every member of `⟦C⟧_w`**
(from `oitests_dual_reloc`). -/
theorem cover_dual_iff (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w') (ℓ : StableSite) :
    (∀ B, oitests C.dual w' B → HasRayAt B (ρ.map ℓ)) ↔
      (∀ M, ointerp C w M → HasRayAt M ℓ) := by
  rw [oitests_dual_reloc C h]
  constructor
  · intro H M hM
    exact (hasRayAt_relocate (ointerp_sub C w M hM).2 ℓ).mp (H _ ⟨M, hM, rfl⟩)
  · rintro H _ ⟨M, hM, rfl⟩
    exact (hasRayAt_relocate (ointerp_sub C w M hM).2 ℓ).mpr (H M hM)

/-- **Step 2, reduced to `C` alone.** The wire `[±ℓ(X), ∓ρℓ(X)]` of the identity vehicle meets
every pair (test `T` of `C` at `w`, test `B` of `C^⊥` at `w'`) at one of its ends exactly when no
test and no member of `⟦C⟧_w` both miss `ℓ`. Tests and members of one formula, no vehicle. -/
theorem coverage_iff (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w') (ℓ : StableSite) :
    (∀ T B, oitests C w T → oitests C.dual w' B → HasRayAt T ℓ ∨ HasRayAt B (ρ.map ℓ)) ↔
      (∀ T M, oitests C w T → ointerp C w M → HasRayAt T ℓ ∨ HasRayAt M ℓ) := by
  rw [oitests_dual_reloc C h]
  constructor
  · intro H T M hT hM
    exact (H T _ hT ⟨M, hM, rfl⟩).imp id
      (hasRayAt_relocate (ointerp_sub C w M hM).2 ℓ).mp
  · rintro H T _ hT ⟨M, hM, rfl⟩
    exact (H T M hT hM).imp id (hasRayAt_relocate (ointerp_sub C w M hM).2 ℓ).mpr

/-- **Coverage from one side**: if every test of `C` covers `ℓ`, or every member does. -/
theorem coverage_of_side (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w') (ℓ : StableSite)
    (hside : (∀ T, oitests C w T → HasRayAt T ℓ) ∨ (∀ M, ointerp C w M → HasRayAt M ℓ)) :
    ∀ T B, oitests C w T → oitests C.dual w' B → HasRayAt T ℓ ∨ HasRayAt B (ρ.map ℓ) :=
  (coverage_iff C h ℓ).mpr fun T M hT hM =>
    hside.elim (fun H => .inl (H T hT)) fun H => .inr (H M hM)

/-- **Coverage for `Γn`, every wire of `typedN`**: every test `A` of `FL` at `r₀` has rays at
`u₀` and `u₁` (`left_shape`, `X₀ ⊗ X₁` side), and every test `B` of `FR` at `r₁` has a ray at
`v₂ = ρ u₂` (`right_shape`). So each of the three wires meets `A` or `B`. -/
theorem gammaN_coverage {A B : RawConstellation signature} (hA : oitests FL r₀ A)
    (hB : oitests FR r₁ B) :
    HasRayAt A u0 ∧ HasRayAt A u1 ∧ HasRayAt B ((swapRel 0 1).map u2) := by
  obtain ⟨-, ka, q0, q1, t₀, t₁, h0, h1, -⟩ := left_shape hA
  obtain ⟨-, ⟨kb, q2, S2, h2⟩, -⟩ := right_shape hB
  exact ⟨⟨ka, q0, false, t₀, h0⟩, ⟨ka, q1, false, t₁, h1⟩, ⟨kb, q2, true, S2, h2⟩⟩

/-- **The same through the reduction**: members of `⟦FL⟧_{r₀}` cover `u₂`. -/
theorem gammaN_members_cover_u2 {M : RawConstellation signature} (hM : ointerp FL r₀ M) :
    HasRayAt M u2 :=
  (cover_dual_iff FL moves_swap u2).mp (fun _ hB => by
    obtain ⟨-, ⟨kb, q2, S2, h2⟩, -⟩ := right_shape hB
    exact ⟨kb, q2, true, S2, h2⟩) M hM

end Coverage

end TranscendentalSyntax.MLL.ProbeV0Ident
