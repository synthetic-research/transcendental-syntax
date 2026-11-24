import Probe.CutDerivationExamples
import Experiments.LocalisedStellar.BalancedCompleteness

/-!
# Probe (research only, #58 C3): the image of the interpretation of derivations (E6)

For the interpretation of `Probe/CutDerivations.lean`, at the root placement of a sequent.

**The image, on a balanced sequent** (`interp_image_iff_of_balanced`). For a member `Φ` of a
balanced `⊢ Γ`: `Φ` is the interpretation of a derivation with cut, up to the sites of plain rays
(`PlainSiteEquivalent`), exactly when it presents the polarised vehicle of a linking of `⊢ Γ`
(`IsLinking`: a pairing of the leaves, with no condition on types or correctness). What each
direction asks for:
- `⇒` (`linking_of_interp`): nothing, neither balance, nor nonemptiness, nor membership. The linking
  obtained joins dual atoms and its structure is `CorrectMLL`. By E3, and since a constellation that
  is `PlainSiteEquivalent` to one without plain rays has none (`not_plain_of_plainSiteEquivalent`),
  so that one `PlainSiteEquivalent` to a vehicle presents it (`plainSiteEquivalent_vehicle_iff`).
- `⇐` (`interp_of_linking`): balance and membership, and not nonemptiness. By the model's
  completeness for linking vehicles on balanced sequents (`completeness_balanced`) and E2. The
  derivation obtained has no cut, and the equality is up to presentation.

With membership in the condition (`interp_iff_of_balanced`): the constellations that are the
interpretation of a derivation of a balanced `⊢ Γ` are the members of `⊢ Γ` that present the vehicle
of a linking of it. So on a balanced sequent the definable members are exactly the linking vehicles
in the interpretation.

**Balance.** It is needed in `⇐` (`interp_image_needs_balance`): the model's counterexample, the
unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥`, has a member that presents the vehicle of a linking, and no derivation.
It need not be asked:
- on a sequent with a derivation (`interp_image_iff_of_derivable`), which is balanced
  (`CutDerivation.balanced`);
- on any sequent, for the linkings that join dual atoms (`interp_image_iff_of_joinsDual`): a sequent
  with one is balanced (the model's `balanced_of_joinsDual`).

**What this is not.** It characterises the image of the interpretation by a syntactic shape, that of
a linking vehicle. It is not a statement that members come from derivations: at every nonempty
sequent there are admissible members that are the interpretation of no derivation
(`exists_admissible_not_interp`).

`hMGU` is an argument of the interpretation. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units; sequents at their root placement.
-/

namespace TranscendentalSyntax.MLL.ProbeDerivations

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent forgetSite plainTerm_forgetSite_iff
  exists_ray_of_equivalent)
open ProbeFrozenCut

/-! ## Equality up to the sites of plain rays, with a vehicle -/

section Plain

variable {Φ Ψ : RawConstellation signature}

/-- **A constellation equal, up to the sites of plain rays, to one without plain rays has none.** -/
theorem not_plain_of_plainSiteEquivalent (h : PlainSiteEquivalent Φ Ψ)
    (hΨ : ∀ (k p : Nat) (x : Term signature), Ψ.rayRef k p = some x → ¬ PlainTerm x)
    (k p : Nat) (x : Term signature) (hx : Φ.rayRef k p = some x) : ¬ PlainTerm x := fun hp => by
  have h₁ : (Φ.mapRays forgetSite).rayRef k p = some (forgetSite x) := by
    rw [TreeExecution.rayRef_mapRays, hx]
    rfl
  obtain ⟨k', p', π, h₂⟩ := exists_ray_of_equivalent h h₁
  rw [TreeExecution.rayRef_mapRays] at h₂
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h₂
  exact hΨ k' p' y hy (plainTerm_forgetSite_iff.mp
    (he ▸ (plainTerm_forgetSite_iff.mpr hp).rename π))

/-- **A constellation equal to a vehicle, up to the sites of plain rays, presents it.** -/
theorem plainSiteEquivalent_vehicle_iff (Φ : RawConstellation signature) (L : Links) :
    PlainSiteEquivalent Φ (oneLinkingVehicle L) ↔ Φ.PresentationEquivalent (oneLinkingVehicle L) :=
  ⟨fun h => (plainSiteEquivalent_iff_of_not_plain
      (not_plain_of_plainSiteEquivalent h (vehicle_not_plain L)) (vehicle_not_plain L)).mp h,
    PlainSiteEquivalent.of_equivalent⟩

end Plain

/-! ## The image of the interpretation (E6) -/

section Image

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ : List Formula} {Φ : RawConstellation signature}

/-- **E6, `⇒`: a constellation equal to the interpretation of a derivation, up to the sites of plain
rays, presents the vehicle of a linking** of the sequent, which joins dual atoms and whose structure
is `CorrectMLL`. No balance, no nonemptiness, and no membership is asked. -/
theorem linking_of_interp (d : CutDerivation Γ)
    (h : PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) :
    ∃ L, IsLinking Γ L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  obtain ⟨d₀, -, hm, hv⟩ := d.exists_interp_vehicle hMGU
  have hv' : (d.interp hMGU (rootPlacement Γ 0)).PresentationEquivalent
      (oneLinkingVehicle d₀.linking) := hv _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)
  exact ⟨d₀.linking, d₀.isLinking, d₀.joinsDual,
    d₀.correctMLL_of_linkEquiv hm d₀.isLinking d₀.joinsDual (LinkEquiv.refl _),
    (plainSiteEquivalent_vehicle_iff Φ _).mp (h.trans (.of_equivalent hv'))⟩

/-- **E6, `⇐`: a member of a balanced sequent that presents the vehicle of a linking is the
interpretation of a derivation** without cut, up to presentation. By the model's completeness for
linking vehicles on balanced sequents (`completeness_balanced`), which asks for balance and
membership, and not for nonemptiness. -/
theorem interp_of_linking (hb : Balanced Γ) (h : sequent Γ Φ) {L : Links} (hL : IsLinking Γ L)
    (hΦ : Φ.PresentationEquivalent (oneLinkingVehicle L)) :
    ∃ d : CutDerivation Γ, d.CutFree ∧
      Φ.PresentationEquivalent (d.interp hMGU (rootPlacement Γ 0)) := by
  obtain ⟨-, -, -, d₀, hm, -, ⟨e⟩⟩ := completeness_balanced hL hb hΦ h
  obtain ⟨b⟩ := CutDerivation.interp_of_cutFree hMGU (CutDerivation.ofDerivation d₀ hm)
    (CutDerivation.ofDerivation_cutFree d₀ hm) (rootPlacement Γ 0)
  rw [CutDerivation.toDerivation_ofDerivation] at b
  exact ⟨_, CutDerivation.ofDerivation_cutFree d₀ hm, ⟨e.trans b.symm⟩⟩

/-- **E6: the image of the interpretation, on a balanced sequent.** For a member `Φ` of a balanced
`⊢ Γ`: `Φ` is the interpretation of a derivation with cut, up to the sites of plain rays, exactly
when it presents the vehicle of a linking of `⊢ Γ`. -/
theorem interp_image_iff_of_balanced (hb : Balanced Γ) (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨L, hL, -, -, hΦ⟩ := linking_of_interp hMGU d hd
    exact ⟨L, hL, hΦ⟩
  · rintro ⟨L, hL, hΦ⟩
    obtain ⟨d, -, hd⟩ := interp_of_linking hMGU hb h hL hΦ
    exact ⟨d, PlainSiteEquivalent.of_equivalent hd⟩

/-- **The interpretation of a derivation at the root placement is a member** of the sequent. -/
theorem sequent_of_interp (d : CutDerivation Γ)
    (h : PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) : sequent Γ Φ :=
  h.placed_iff.mpr (d.interp_sound hMGU _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)).1

/-- **The same, with membership in the condition**: the constellations that are the interpretation
of a derivation of a balanced `⊢ Γ`, up to the sites of plain rays, are the members of `⊢ Γ` that
present the vehicle of a linking of it. -/
theorem interp_iff_of_balanced (hb : Balanced Γ) (Φ : RawConstellation signature) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      sequent Γ Φ ∧ ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) :=
  ⟨fun ⟨d, hd⟩ => ⟨sequent_of_interp hMGU d hd,
      (interp_image_iff_of_balanced hMGU hb (sequent_of_interp hMGU d hd)).mp ⟨d, hd⟩⟩,
    fun ⟨h, hL⟩ => (interp_image_iff_of_balanced hMGU hb h).mpr hL⟩

include hMGU in
/-- **A sequent with a derivation is balanced**, through the linking of a cut-free form. -/
theorem CutDerivation.balanced (d : CutDerivation Γ) : Balanced Γ := by
  obtain ⟨d₀, -⟩ := d.exists_cutFreeForm hMGU
  exact balanced_of_joinsDual d₀.isLinking d₀.joinsDual

/-- **E6, on a derivable sequent**, without asking for balance. -/
theorem interp_image_iff_of_derivable (hd : Nonempty (CutDerivation Γ)) (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  obtain ⟨d⟩ := hd
  exact interp_image_iff_of_balanced hMGU (d.balanced hMGU) h

/-- **E6, on every sequent, with typed linkings**, without asking for balance: for a member `Φ` of
`⊢ Γ`, `Φ` is the interpretation of a derivation with cut, up to the sites of plain rays, exactly
when it presents the vehicle of a linking of `⊢ Γ` that joins dual atoms. -/
theorem interp_image_iff_of_joinsDual (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ L, IsLinking Γ L ∧ JoinsDual Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨L, hL, hj, -, hΦ⟩ := linking_of_interp hMGU d hd
    exact ⟨L, hL, hj, hΦ⟩
  · rintro ⟨L, hL, hj, hΦ⟩
    obtain ⟨d, -, hd⟩ := interp_of_linking hMGU (balanced_of_joinsDual hL hj) h hL hΦ
    exact ⟨d, PlainSiteEquivalent.of_equivalent hd⟩

end Image

/-! ## Balance is needed -/

section Unbalanced

/-- **The unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` has no derivation**, with cut or without. -/
theorem no_cutDerivation_negAtomTensor (d : CutDerivation [negAtomTensor]) : False := by
  have h : (-1 + -1 : Int) + 0 = 0 := d.sequentBalance_eq_zero
  omega

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`⇐` needs balance**: the unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` has a member that presents the vehicle of
a linking of it (the model's `negLeavesLinking_mem_sequent`), and no derivation. -/
theorem interp_image_needs_balance :
    ∃ Φ, sequent [negAtomTensor] Φ ∧
      (∃ L, IsLinking [negAtomTensor] L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L)) ∧
        ¬ ∃ d : CutDerivation [negAtomTensor],
          PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement [negAtomTensor] 0)) :=
  ⟨_, negLeavesLinking_mem_sequent, ⟨_, isLinking_negLeavesLinking,
    ⟨RawConstellation.PresentationEquiv.refl _⟩⟩, fun ⟨d, _⟩ => no_cutDerivation_negAtomTensor d⟩

end Unbalanced

end TranscendentalSyntax.MLL.ProbeDerivations
