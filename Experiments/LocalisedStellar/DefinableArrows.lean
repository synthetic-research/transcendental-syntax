import Experiments.LocalisedStellar.CutDerivationImage
import Experiments.LocalisedStellar.ArrowTensor

/-!
# The localised stellar model: the definable arrows

A *definable arrow* (`IsDefinableArrow`) over an apart placement `Θ` is an admissible arrow whose
constellation is wire-shaped. In the localised stellar model ((V0) in #58, C3), it is the
interpretation of a derivation of the sequent at `Θ` (`definable_placed_iff`, up to the sites of
plain rays, and `definable_placed_iff_equivalent`, up to presentation, under `hMGU`). Like the rest
of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**Closed under the structure.** The equality (`IsDefinableArrow.congr`), exchange
(`IsDefinableArrow.perm`), relocation (`IsDefinableArrow.relocate`) and the composition
(`IsDefinableArrow.comp`, with `hMGU`) respect definability, and the canonical identities are
definable (`etaWires_isDefinableArrow`); the interpretation of a derivation is
(`interp_isDefinableArrow`). So the definable arrows satisfy the laws of the coloured cyclic operad,
with identities (`isDefinableArrow_closed`, `definable_arrow_laws`, a record `CyclicOperadUnitLaws`
of `LocalisedStellar.CyclicOperadLaws`), and `C ⊗ D` is a tensor and `C ⅋ D` a cotensor of them
(`tensorArrow_isTensor_definable`, `tensorArrow_isCotensor_definable`), **up to
`PlainSiteEquivalent`**: at any apart addresses: an arrow admissible at `(C ⊗ D)^⊥` is wire-shaped
exactly when its composite with the tensor's wires is (`tensorWires_comp_wireShaped_iff`).

**Fewer than the admissible ones** (`exists_admissible_not_definable`). Over every nonempty apart
placement there is an admissible arrow that is not definable, the generic member of
`LocalisedStellar.CutDerivationExamples` (`exists_admissible_not_interp`).

**What it does not say.** No freeness; the definable arrows are not all the admissible arrows;
nothing on the category of the morphisms. The composition is the wired cut. The cut is interpreted
by the wired cut, whose cuts freeze what the saturated classes leave; freezing is the model's
operation, not ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I,
revised 2016, §2.4), which replace residual colours by uncoloured duplicates: there for the residues
of all correct diagrams, with one duplicate for each colour, here only for what the saturated
classes leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser
property for several cuts and anticipates the compositionality of cut (§4.2). The model realises
that programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it
is not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of
conducts and vehicles, ES2020, p. 17).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CutDerivationImage`, `LocalisedStellar.ArrowOperad` and
`LocalisedStellar.ArrowTensor`, through their theorems.

**Changes from the research proofs.** The statements of the probe
`Probe/PolycategoryDefinable.lean`, of branch `research/c3-v0-multiplicative` (the files are the
same at b24fe55 and d2c0d6b), unchanged but for library forms (`exists_movesPlacement`,
`MovesPlacement.relocate_self` with `SiteRelocation.relocate_comp` for `relocate_back`,
`interp_moves_equivalent` for `interp_moves`). Not ported, as nothing uses them: that definable
arrows are those of a par (`isDefinableArrow_par_iff`), and the union of wire-shaped ones
(`wireShaped_disjointUnion`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure

/-! ## Wire-shaped constellations -/

section Wires

variable {Φ Ψ : RawConstellation signature} {ρ : SiteRelocation}

/-- **A variant of a wire is a wire.** -/
theorem wire_of_variantMap {s : RawStar signature} {b : Bool} {ℓ ℓ' : StableSite} {x : Nat}
    (m : s.VariantMap (binaryStar (siteRay b ℓ (.var x)) (siteRay (!b) ℓ' (.var x)))) :
    ∃ (c : Bool) (k k' : StableSite) (y : Nat),
      s = binaryStar (siteRay c k (.var y)) (siteRay (!c) k' (.var y)) := by
  have m' := m.symm
  obtain ⟨n, f⟩ := s
  obtain rfl : n = 2 := (IndexBijection.eq_of_fin m'.rays).symm
  have h₀ : f (m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩) =
      siteRay b ℓ (.var (m'.permutation.forward x)) :=
    (m'.maps ⟨0, Nat.zero_lt_succ 1⟩).symm
  have h₁ : f (m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩) =
      siteRay (!b) ℓ' (.var (m'.permutation.forward x)) :=
    (m'.maps ⟨1, Nat.lt_succ_self 1⟩).symm
  have hne : m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ ≠
      m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩ := fun h => by
    have := congrArg m'.rays.backward h
    rw [m'.rays.leftInv, m'.rays.leftInv] at this
    exact absurd (congrArg Fin.val this) (Nat.zero_ne_one)
  generalize m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ = p₀ at h₀ hne
  generalize m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩ = p₁ at h₁ hne
  have hf : ∀ a b : Term signature, f ⟨0, Nat.zero_lt_succ 1⟩ = a → f ⟨1, Nat.lt_succ_self 1⟩ = b →
      (⟨2, f⟩ : RawStar signature) = binaryStar a b := by
    rintro _ _ rfl rfl
    show (⟨2, f⟩ : RawStar signature) = ⟨2, _⟩
    congr 1
    funext q
    match q with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  match p₀, p₁, h₀, h₁, hne with
  | ⟨0, _⟩, ⟨1, _⟩, h₀, h₁, _ => exact ⟨b, _, _, _, hf _ _ h₀ h₁⟩
  | ⟨1, _⟩, ⟨0, _⟩, h₀, h₁, _ => exact ⟨!b, _, _, _, hf _ _ h₁ (by rw [Bool.not_not]; exact h₀)⟩
  | ⟨0, _⟩, ⟨0, _⟩, _, _, hne => exact absurd rfl hne
  | ⟨1, _⟩, ⟨1, _⟩, _, _, hne => exact absurd rfl hne

/-- **Being wire-shaped respects the equivalence of presentations.** -/
theorem wireShaped_of_equivalent (h : Φ.PresentationEquivalent Ψ) (hΨ : WireShaped Ψ) :
    WireShaped Φ := by
  obtain ⟨e⟩ := h
  intro k s hs
  let o : Φ.Occurrence := ⟨k, by rw [hs]; rfl⟩
  have ho : Φ.starAt o = s := Option.some.inj ((Option.some_get o.property).trans hs)
  have m := e.star o
  obtain ⟨b, ℓ, ℓ', x, hx⟩ := hΨ _ _ (Option.some_get (e.occurrence.forward o).property).symm
  have m₁ : s.VariantMap (binaryStar (siteRay b ℓ (.var x)) (siteRay (!b) ℓ' (.var x))) := by
    rw [← ho, ← hx]
    exact m
  exact wire_of_variantMap m₁

/-- **A wire-shaped constellation has no plain ray.** -/
theorem wireShaped_not_plain (h : WireShaped Φ) (k p : Nat) (x : Term signature)
    (hx : Φ.rayRef k p = some x) : ¬ PlainTerm x := by
  unfold RawConstellation.rayRef at hx
  cases hk : Φ k with
  | none => simp [hk] at hx
  | some s =>
      rw [hk] at hx
      obtain ⟨b, ℓ, ℓ', y, rfl⟩ := h k s hk
      have hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
      rcases hp with rfl | rfl | hp
      · have e : siteRay b ℓ (.var y) = x := Option.some.inj hx
        rw [← e]
        exact siteRay_not_plain
      · have e : siteRay (!b) ℓ' (.var y) = x := Option.some.inj hx
        rw [← e]
        exact siteRay_not_plain
      · have hn : ¬ p < (binaryStar (siteRay b ℓ (.var y)) (siteRay (!b) ℓ' (.var y))).1 :=
          Nat.not_lt.mpr hp
        simp only [hn, dite_false, reduceCtorEq] at hx

/-- **A constellation equal to a wire-shaped one presents it**, for the equality up to the sites of
plain rays: it has no plain ray either. -/
theorem plainSiteEquivalent_iff_of_wireShaped (hΨ : WireShaped Ψ) :
    PlainSiteEquivalent Φ Ψ ↔ Φ.PresentationEquivalent Ψ :=
  ⟨fun h => (plainSiteEquivalent_iff_of_not_plain
      (not_plain_of_plainSiteEquivalent h (wireShaped_not_plain hΨ))
      (wireShaped_not_plain hΨ)).mp h,
    PlainSiteEquivalent.of_equivalent⟩

/-- **Being wire-shaped respects the equality.** -/
theorem wireShaped_plainSite (h : PlainSiteEquivalent Φ Ψ) : WireShaped Φ ↔ WireShaped Ψ :=
  ⟨fun hΦ => wireShaped_of_equivalent
      ((plainSiteEquivalent_iff_of_wireShaped hΦ).mp h.symm) hΦ,
    fun hΨ => wireShaped_of_equivalent ((plainSiteEquivalent_iff_of_wireShaped hΨ).mp h) hΨ⟩

/-- **And relocations.** -/
theorem wireShaped_relocate (h : WireShaped Φ) : WireShaped (ρ.relocate Φ) := by
  intro k s hs
  have hs' : (Φ k).map (RawStar.mapRays ρ.ray) = some s := hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨b, ℓ, ℓ', x, rfl⟩ := h k t ht
  refine ⟨b, ρ.map ℓ, ρ.map ℓ', x, ?_⟩
  show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext q
  match q with
  | ⟨0, _⟩ => exact relocate_siteRay ρ b ℓ (.var x)
  | ⟨1, _⟩ => exact relocate_siteRay ρ (!b) ℓ' (.var x)

/-- **The wires of a formula are wire-shaped**, hence the canonical identities. -/
theorem wireShaped_etaWires (C : Formula) (x y : SequentVertex) : WireShaped (etaWires C x y) :=
  wireShaped_of_vehicle (L := wires C x y) ⟨RawConstellation.PresentationEquiv.refl _⟩

end Wires

/-! ## Definable arrows -/

section Definable

variable {Θ Θ' : Placement} {Φ Φ' : RawConstellation signature} {ρ : SiteRelocation}

/-- **A definable arrow**: an admissible arrow that is wire-shaped. -/
structure IsDefinableArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  admissible : IsAdmissibleArrow Θ Φ
  wires : WireShaped Φ

theorem IsDefinableArrow.congr (h : PlainSiteEquivalent Φ Φ') :
    IsDefinableArrow Θ Φ ↔ IsDefinableArrow Θ Φ' :=
  ⟨fun hf => ⟨(IsAdmissibleArrow.congr h).mp hf.admissible, (wireShaped_plainSite h).mp hf.wires⟩,
    fun hf => ⟨(IsAdmissibleArrow.congr h).mpr hf.admissible,
      (wireShaped_plainSite h).mpr hf.wires⟩⟩

theorem IsDefinableArrow.perm (p : Θ.Perm Θ') (h : IsDefinableArrow Θ Φ) :
    IsDefinableArrow Θ' Φ := ⟨h.admissible.perm p, h.wires⟩

theorem IsDefinableArrow.relocate (h : MovesPlacement ρ Θ Θ') (hf : IsDefinableArrow Θ Φ) :
    IsDefinableArrow Θ' (ρ.relocate Φ) := ⟨hf.admissible.relocate h, wireShaped_relocate hf.wires⟩

/-- **The canonical identity is a definable arrow.** -/
theorem etaWires_isDefinableArrow (A : Formula) {x y : SequentVertex}
    (hap : Apart (Below x) (Below y)) :
    IsDefinableArrow [(A.dual, x), (A, y)] (etaWires A.dual x y) :=
  ⟨etaWires_isAdmissibleArrow A hap, wireShaped_etaWires _ _ _⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The interpretation of a derivation with cut is a definable arrow**, at every apart placement.
-/
theorem interp_isDefinableArrow {Γ : List Formula} (d : CutDerivation Γ) (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) : IsDefinableArrow Θ (d.interp hMGU Θ) := by
  obtain ⟨d₀, -, -, hv⟩ := d.exists_interp_vehicle hMGU
  have hs := d.interp_sound hMGU Θ hΘ hap
  exact ⟨⟨⟨hap, hs.1⟩, hs.2⟩, wireShaped_of_vehicle (hv Θ hΘ hap)⟩

/-- **Definability at an apart placement**: a constellation is the interpretation of a derivation
with cut of the formulas of the placement, there, up to the sites of plain rays, exactly when it is
a definable arrow. The root placement is track A's `definable_iff_wireShaped`; the two placements
are relocated onto each other. -/
theorem definable_placed_iff (hap : PlacedApart Θ) :
    (∃ d : CutDerivation (Θ.map Prod.fst), PlainSiteEquivalent Φ (d.interp hMGU Θ)) ↔
      IsDefinableArrow Θ Φ := by
  constructor
  · rintro ⟨d, e⟩
    exact (IsDefinableArrow.congr e).mpr (interp_isDefinableArrow hMGU d rfl hap)
  · intro h
    obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := Θ) (Θ' := rootPlacement (Θ.map Prod.fst) 0)
      (map_fst_rootPlacement _ _).symm hap (rootPlacement_apart _ _) [] fun _ _ _ hc =>
        absurd hc List.not_mem_nil
    obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := rootPlacement (Θ.map Prod.fst) 0) (Θ' := Θ)
      (map_fst_rootPlacement _ _) (rootPlacement_apart _ _) hap [] fun _ _ _ hc =>
        absurd hc List.not_mem_nil
    have h' := h.relocate hρ
    obtain ⟨d, e⟩ := (definable_iff_wireShaped hMGU (ρ.relocate Φ)).mpr
      ⟨h'.admissible.arrow.mem, h'.admissible.admissible, h'.wires⟩
    refine ⟨d, ?_⟩
    have e' := e.relocate σ
    rw [SiteRelocation.relocate_comp, (hρ.comp hσ).relocate_self h.admissible.arrow.mem.1.2] at e'
    exact e'.trans (PlainSiteEquivalent.of_equivalent (d.interp_moves_equivalent hMGU
      (map_fst_rootPlacement _ _) (rootPlacement_apart _ _) hσ)).symm

/-- **The same up to presentation**: for definable arrows the two equalities are one. -/
theorem definable_placed_iff_equivalent (hap : PlacedApart Θ) :
    (∃ d : CutDerivation (Θ.map Prod.fst), Φ.PresentationEquivalent (d.interp hMGU Θ)) ↔
      IsDefinableArrow Θ Φ := by
  rw [← definable_placed_iff hMGU hap]
  exact ⟨fun ⟨d, e⟩ => ⟨d, PlainSiteEquivalent.of_equivalent e⟩, fun ⟨d, e⟩ =>
    ⟨d, (plainSiteEquivalent_iff_of_wireShaped
      (interp_isDefinableArrow hMGU d rfl hap).wires).mp e⟩⟩

include hMGU in
/-- **The definable arrows are fewer than the admissible ones**, over every nonempty apart
placement. -/
theorem exists_admissible_not_definable (hne : Θ ≠ []) (hap : PlacedApart Θ) :
    ∃ Φ, IsAdmissibleArrow Θ Φ ∧ ¬ IsDefinableArrow Θ Φ := by
  obtain ⟨Φ, hm, ha, hn⟩ := exists_admissible_not_interp hMGU hne hap
  refine ⟨Φ, ⟨⟨hap, hm⟩, ha⟩, fun h => ?_⟩
  obtain ⟨d, e⟩ := (definable_placed_iff hMGU hap).mpr h
  exact hn d e

/-! ### Composition -/

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **The wired cut of two interpretations is the interpretation of the cut**, up to presentation,
at any apart addresses and contexts. Track A's `interp_cut_equivalent`, with the operands up to
presentation. -/
theorem wiredCut_interp_equivalent (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (d : CutDerivation (A :: Γ.map Prod.fst)) (e : CutDerivation (A.dual :: Δ.map Prod.fst))
    (hf : f.PresentationEquivalent (d.interp hMGU ((A, w) :: Γ)))
    (hg : g.PresentationEquivalent (e.interp hMGU ((A.dual, v) :: Δ))) :
    (wiredCut hMGU A w v f g).PresentationEquivalent
      ((CutDerivation.cut d e).interp hMGU (Γ ++ Δ)) := by
  have hap' : PlacedApart ((A, w) :: (A.dual, v) :: (Γ ++ Δ)) := by
    refine placedApart_of_snd_sublist ?_ hap
    exact List.Sublist.refl _
  have hl : (Γ.map Prod.fst).length = Γ.length := List.length_map _
  have e₁ := CutDerivation.interp_cut_equivalent hMGU d e (Θ := Γ ++ Δ) List.map_append hap'
  rw [hl, List.take_left' rfl, List.drop_left' rfl] at e₁
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := w) (b' := v) hf hg
  exact ⟨e₂.trans e₁⟩

/-- **Definable arrows compose**: the wired cut of two is a definable arrow, the interpretation of
the cut of derivations that they are interpretations of, up to presentation. -/
theorem IsDefinableArrow.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsDefinableArrow ((A, w) :: Γ) f) (hg : IsDefinableArrow ((A.dual, v) :: Δ) g) :
    IsDefinableArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) := by
  obtain ⟨d, hd⟩ := (definable_placed_iff_equivalent hMGU hf.admissible.arrow.apart).mpr hf
  obtain ⟨e, he⟩ := (definable_placed_iff_equivalent hMGU hg.admissible.arrow.apart).mpr hg
  have h := wiredCut_interp_equivalent hMGU hap d e hd he
  have hd' : IsDefinableArrow (Γ ++ Δ) ((CutDerivation.cut d e).interp hMGU (Γ ++ Δ)) :=
    interp_isDefinableArrow hMGU _ List.map_append hap.tail.tail
  exact (IsDefinableArrow.congr (PlainSiteEquivalent.of_equivalent h)).mpr hd'

end Definable

/-! ## The laws -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The definable arrows are a class that equality, exchange, relocation and composition
respect.** -/
theorem isDefinableArrow_closed : ClosedClass hMGU IsDefinableArrow where
  arrow h := h.admissible.arrow
  congr h hf := (IsDefinableArrow.congr h).mp hf
  perm p h := h.perm p
  relocate h hf := hf.relocate h
  comp hap hf hg := hf.comp hMGU hap hg

/-- **The definable arrows satisfy the laws, with the canonical identities as units.** -/
theorem definable_arrow_laws : CyclicOperadUnitLaws (arrowData hMGU IsDefinableArrow)
    (fun A x y => etaWires A.dual x y) where
  toCyclicOperadLaws := (isDefinableArrow_closed hMGU).laws
  ident_over h := etaWires_isDefinableArrow _ h
  ident_symm A x y := (admissible_arrow_laws hMGU).ident_symm A x y
  rename_ident h := (admissible_arrow_laws hMGU).rename_ident
    ((arrowData_moves hMGU).mpr ((arrowData_moves hMGU).mp h))
  unit hap hf hρ := (admissible_arrow_laws hMGU).unit hap hf.admissible
    ((arrowData_moves hMGU).mpr ((arrowData_moves hMGU).mp hρ))

end Laws

/-! ## The tensor and the cotensor of the definable arrows -/

section Tensor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {x t v : SequentVertex} {Λ : Placement} {h k : RawConstellation signature}

/-- **The bijection of the tensor restricts to the definable arrows**: an arrow over `(C ⊗ D)^⊥, Λ`
that is admissible at `(C ⊗ D)^⊥` is wire-shaped exactly when its composite with the tensor's wires
is. The composite is the arrow relocated. -/
theorem tensorWires_comp_wireShaped_iff (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hA : AdmissibleAt (Formula.tensor C D).dual v h) :
    WireShaped (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) ↔ WireShaped h := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := tensorWires_moves hap (Formula.tensor C D).dual
  have e := PlainSiteEquivalent.of_equivalent (tensorWires_comp hMGU hap hh hA hρ)
  rw [wireShaped_plainSite e]
  refine ⟨fun hw => ?_, wireShaped_relocate⟩
  have := wireShaped_relocate (ρ := σ) hw
  rwa [SiteRelocation.relocate_comp, (hρ.comp hσ).relocate_self hh.mem.1.2] at this

/-- **`C ⊗ D` is a tensor of `C` and `D` for the definable arrows**: the tensor's wires, at the
children of `x`. Injectivity is that for the admissible arrows; for surjectivity the arrow of which
a definable arrow is the composite is definable (`tensorWires_comp_wireShaped_iff`). -/
theorem tensorWires_isTensor_definable (hxt : Apart (Below x) (Below t)) :
    IsTensor (arrowData hMGU IsDefinableArrow) C D (.tensor C D) (child x .left) (child x .right) t
      (tensorWires C D x t) where
  over := ⟨tensorWires_isAdmissibleArrow hMGU hxt, wireShaped_etaWires _ _ _⟩
  injective hap hh hh' e :=
    (tensorWires_isTensor (C := C) (D := D) hMGU hxt).injective hap hh.admissible hh'.admissible e
  surjective := by
    intro v Λ k hap hk
    obtain ⟨h, hh, e⟩ :=
      (tensorWires_isTensor (C := C) (D := D) hMGU hxt).surjective hap hk.admissible
    refine ⟨h, ⟨hh, ?_⟩, e⟩
    have hap' : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) :: (.tensor C D, x) :: Λ) :=
      placedApart_of_addresses (placedApart_of_children (E := .tensor C D)
        (placedApart_of_addresses hap : PlacedApart ((C.dual, child x .left) ::
          (D.dual, child x .right) :: (Formula.tensor C D, t) :: (Formula.tensor C D, v) :: Λ)))
    exact (tensorWires_comp_wireShaped_iff hMGU hap' hh.arrow
      (hh.admissible _ List.mem_cons_self)).mp ((wireShaped_plainSite e).mpr hk.wires)

/-- **The tensor's wires, relocated**, are the arrow of the tensor at the new addresses. -/
theorem relocate_tensorWires {a b p : SequentVertex} {ρ : SiteRelocation}
    (hρ : MovesPlacement ρ [(.tensor C D, p), (C.dual, child x .left), (D.dual, child x .right)]
      [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    PlainSiteEquivalent (ρ.relocate (tensorWires C D x p)) (tensorArrow C D a b p) := by
  cases hρ with
  | cons _ hp t =>
    cases t with
    | cons _ ha t =>
      cases t with
      | cons _ hb _ =>
        have e := (PlainSiteEquivalent.of_equivalent (tensorWires_equivalent C D x p)).relocate ρ
        rw [SiteRelocation.relocate_disjointUnion,
          relocate_etaWires C.dual ha (hp.child .left),
          relocate_etaWires D.dual hb (hp.child .right)] at e
        exact e

/-- **`C ⊗ D` is a tensor of `C` and `D` for the definable arrows**, at any apart addresses. -/
theorem tensorArrow_isTensor_definable {a b p : SequentVertex}
    (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    IsTensor (arrowData hMGU IsDefinableArrow) C D (.tensor C D) a b p (tensorArrow C D a b p) := by
  have hxp : Apart (Below ((p.1 + 1, []) : SequentVertex)) (Below p) :=
    apart_of_index (Nat.succ_ne_self p.1)
  have T := tensorWires_isTensor_definable (C := C) (D := D) hMGU hxp
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := [(.tensor C D, p),
    (C.dual, child (p.1 + 1, []) .left), (D.dual, child (p.1 + 1, []) .right)])
    (Θ' := [(.tensor C D, p), (C.dual, a), (D.dual, b)]) rfl T.over.admissible.arrow.apart hap []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  exact IsTensor.congr (isDefinableArrow_closed hMGU).laws (relocate_tensorWires hρ)
    (IsTensor.rename (isDefinableArrow_closed hMGU).laws T ((arrowData_moves hMGU).mpr hρ))

/-- **`C ⅋ D` is a cotensor of `C` and `D` for the definable arrows**, at any apart addresses. -/
theorem tensorArrow_isCotensor_definable {a b p : SequentVertex}
    (hap : PlacedApart [((Formula.par C D).dual, p), (C, a), (D, b)]) :
    IsCotensor (arrowData hMGU IsDefinableArrow) C D (.par C D) a b p
      (tensorArrow C.dual D.dual a b p) := by
  refine (isCotensor_iff (isDefinableArrow_closed hMGU).laws).mpr ?_
  refine tensorArrow_isTensor_definable (C := C.dual) (D := D.dual) hMGU ?_
  refine placedApart_of_snd_sublist ?_ hap
  exact List.Sublist.refl _

end Tensor

end TranscendentalSyntax.MLL.LocalisedStellar
