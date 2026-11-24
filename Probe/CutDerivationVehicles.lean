import Probe.CutDerivations

/-!
# Probe (research only, #58 C3): the interpretations of derivations with cut are vehicles (E2)

For the interpretation of `Probe/CutDerivations.lean`.

**Without cut** (E2, `CutDerivation.interp_of_cutFree`). The derivations without cut
(`CutDerivation.CutFree`) are the library's derivations without MIX (`toDerivation`, `ofDerivation`,
inverse to each other). The interpretation of one, at any placement, is the polarised vehicle of the
links of the library's derivation there, up to presentation: the unions of the tensor rule are the
appended lists of links.

`hMGU` is an argument of the interpretation. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeDerivations

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.CutWiring (etaWires oneCutWiring_eq_ofPairs)
open LocalisedStellar.TreeExecution (freeze rayRef_mapRays)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves relocate_cutWires
  relocate_compose execution_relocate mapRays_equiv rename_ray forgetSite forgetSite_of_not_plain
  located_compose located_ofPairs)
open LocalisedStellar.BlockFacts (freshIndex)
open ProbeFrozenCut

/-! ## Cut-free derivations (E2) -/

namespace CutDerivation

/-- **A derivation without cut.** -/
def CutFree : {Γ : List Formula} → CutDerivation Γ → Prop
  | _, .ax _ => True
  | _, .par d => CutFree d
  | _, .tensor d e => CutFree d ∧ CutFree e
  | _, .exch _ d => CutFree d
  | _, .cut _ _ => False

/-- **The library's derivation** of a derivation without cut. -/
def toDerivation : {Γ : List Formula} → (d : CutDerivation Γ) → CutFree d → Derivation Γ
  | _, .ax i, _ => .ax i
  | _, .par d, h => .par (toDerivation d h)
  | _, .tensor d e, h => .tensor (toDerivation d h.1) (toDerivation e h.2)
  | _, .exch Γ d, h => .exch Γ (toDerivation d h)
  | _, .cut _ _, h => h.elim

/-- **It has no MIX.** -/
theorem toDerivation_mixFree : ∀ {Γ : List Formula} (d : CutDerivation Γ) (h : CutFree d),
    (toDerivation d h).MixFree
  | _, .ax _, _ => trivial
  | _, .par d, h => toDerivation_mixFree d h
  | _, .tensor d e, h => ⟨toDerivation_mixFree d h.1, toDerivation_mixFree e h.2⟩
  | _, .exch _ d, h => toDerivation_mixFree d h
  | _, .cut _ _, h => h.elim

/-- **The derivation without cut of a library's derivation without MIX.** -/
def ofDerivation : {Γ : List Formula} → (d : Derivation Γ) → d.MixFree → CutDerivation Γ
  | _, .ax i, _ => .ax i
  | _, .par d, h => .par (ofDerivation d h)
  | _, .tensor d e, h => .tensor (ofDerivation d h.1) (ofDerivation e h.2)
  | _, .mix _ _, h => h.elim
  | _, .exch Γ d, h => .exch Γ (ofDerivation d h)

theorem ofDerivation_cutFree : ∀ {Γ : List Formula} (d : Derivation Γ) (h : d.MixFree),
    CutFree (ofDerivation d h)
  | _, .ax _, _ => trivial
  | _, .par d, h => ofDerivation_cutFree d h
  | _, .tensor d e, h => ⟨ofDerivation_cutFree d h.1, ofDerivation_cutFree e h.2⟩
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => ofDerivation_cutFree d h

/-- **The two are inverse**: the derivations without cut are the library's derivations without
MIX. -/
theorem toDerivation_ofDerivation : ∀ {Γ : List Formula} (d : Derivation Γ) (h : d.MixFree),
    toDerivation (ofDerivation d h) (ofDerivation_cutFree d h) = d
  | _, .ax _, _ => rfl
  | _, .par d, h => congrArg Derivation.par (toDerivation_ofDerivation d h)
  | _, .tensor d e, h => by
      show Derivation.tensor _ _ = _
      rw [toDerivation_ofDerivation d h.1, toDerivation_ofDerivation e h.2]
  | _, .mix _ _, h => h.elim
  | _, .exch Γ d, h => congrArg (Derivation.exch Γ) (toDerivation_ofDerivation d h)

theorem ofDerivation_toDerivation : ∀ {Γ : List Formula} (d : CutDerivation Γ) (h : CutFree d),
    ofDerivation (toDerivation d h) (toDerivation_mixFree d h) = d
  | _, .ax _, _ => rfl
  | _, .par d, h => congrArg CutDerivation.par (ofDerivation_toDerivation d h)
  | _, .tensor d e, h => by
      show CutDerivation.tensor _ _ = _
      rw [ofDerivation_toDerivation d h.1, ofDerivation_toDerivation e h.2]
  | _, .exch Γ d, h => congrArg (CutDerivation.exch Γ) (ofDerivation_toDerivation d h)
  | _, .cut _ _, h => h.elim

end CutDerivation

/-- **The polarised vehicle of no link is the empty constellation.** -/
theorem oneLinkingVehicle_nil : oneLinkingVehicle [] = emptyConstellation signature := by
  funext i
  simp [oneLinkingVehicle, RawConstellation.ofList, emptyConstellation]

section CutFree

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **E2: the interpretation of a derivation without cut** is the polarised vehicle of the links of
the library's derivation, at every placement, as a presentation. -/
theorem CutDerivation.interp_of_cutFree : ∀ {Γ : List Formula} (d : CutDerivation Γ)
    (h : d.CutFree) (Θ : Placement),
    (d.interp hMGU Θ).PresentationEquivalent (oneLinkingVehicle ((d.toDerivation h).links Θ))
  | _, .ax _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, [_] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, [(_, _), (_, _)] => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, _ :: _ :: _ :: _ => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .par d, h, (_, w) :: Θ => interp_of_cutFree d h (_ :: _ :: Θ)
  | _, .par _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .tensor (Γ := Γ) d e, h, (_, w) :: Θ => by
      obtain ⟨e₁⟩ := interp_of_cutFree d h.1 ((_, child w .left) :: Θ.take Γ.length)
      obtain ⟨e₂⟩ := interp_of_cutFree e h.2 ((_, child w .right) :: Θ.drop Γ.length)
      exact ⟨(e₁.disjointUnion e₂).trans (oneLinkingVehicle_append _ _).symm⟩
  | _, .tensor _ _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .exch Γ d, h, Θ => interp_of_cutFree d h (swapAt Γ.length Θ)
  | _, .cut _ _, h, _ => h.elim

end CutFree

end TranscendentalSyntax.MLL.ProbeDerivations
