import Calibration.ProofLikeTypingExamples
import TranscendentalSyntax.FixedLabelCertification

/-!
# Certification with fixed labels separates typing in place

A calibration of `FixedLabelCertification` (#58, C3, item (T3) of the proof-like completeness
study). A fixed-labelling refinement of ES2022 Def 4.24 (which itself chooses the labelling existentially), for #321's cut-free calculus (atomic
axioms, list sequents), with the conclusions free up to order; the located examples are #339's,
a reconstruction (#58's evidence label 6) in #292's linear base at the stable sites (counting
classes), with membership over #310's `oneRayBasis` only. Not ES2022 Thms 6.11 and 6.14 as
printed.

- **The permuted counterexample.** #339's crossed linking `Lc` of `⊢ X₀, X₀^⊥, X₁, X₁^⊥` is
  MLL+MIX-certifiable with that sequent for some labelling (`permuted_certifiable`), but not
  certified as its own labels `seqLabel Γmix` (`Lc_not_mixCertifiedAs`): fixing the labels
  removes the counterexample to (T3) (`permuted_separation`).
- **The η linking.** `structureOf Γx Lη` is MLL+MIX- and MLL-certified as `seqLabel Γx` with
  `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` (`Lη_mixCertifiedAs`, `Lη_mllCertifiedAs`).
- **The crossed linking.** `structureOf Γx Lx` is not certified as `seqLabel Γx` with `⊢ Γx`,
  MLL+MIX or MLL (`Lx_not_mixCertifiedAs`, `Lx_not_mllCertifiedAs`), though its vehicle is in
  `⟦⊢ Γx⟧` over `oneRayBasis` and in `StrictOne Γx`, and it is certified as the labels of
  `typedSequent Γx Lx` (`Lx_mixCertifiedAs_typed`). This lifts #339's `typed_candidate_false` to
  certification (`certified_candidate_false`).
- **The crossed vehicle.** For any `Φ` presenting `linkingVehicle Lx` (vehicles up to
  presentation), no linking of `⊢ Γx` whose vehicle presents `Φ` has its structure certified as
  `seqLabel Γx` with `⊢ Γx`, MLL+MIX or MLL (`Lx_vehicle_not_mixCertifiedAs`,
  `Lx_vehicle_not_mllCertifiedAs`): by #348 the linking is `Lx` up to `LinkEquiv`, and
  certification is `LinkEquiv`-invariant (`LocatedProofLike.mixCertifiedAs_iff`). So the certified
  candidate stated for proof-like vehicles is false over `oneRayBasis`
  (`certified_candidate_vehicle_false`).

**Not claimed.** The refutation over other bases; the printed theorems.
-/

namespace TranscendentalSyntax.MLL.FixedLabelCertificationExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  DerivationConnectednessExamples ProofLikeTypingExamples

/-! ## The permuted counterexample -/

/-- **The crossed linking of `⊢ X₀, X₀^⊥, X₁, X₁^⊥` is not certified as its own labels.** -/
theorem Lc_not_mixCertifiedAs : ¬ MIXCertifiedAs (structureOf Γmix Lc) (seqLabel Γmix) Γmix :=
  fun h => Lc_untyped ⟨Lc, LinkEquiv.refl _, joinsDual_of_mixCertifiedAs Lc_linking rfl h⟩

/-- **Certifiable for some labelling, not for the fixed one.** -/
theorem permuted_separation :
    MIXCertifiableWith (structureOf Γmix Lc) Γmix ∧
      ¬ MIXCertifiedAs (structureOf Γmix Lc) (seqLabel Γmix) Γmix :=
  ⟨permuted_certifiable, Lc_not_mixCertifiedAs⟩

/-! ## The η linking -/

/-- **The η linking is MLL+MIX-certified as `seqLabel Γx` with `⊢ Γx`.** -/
theorem Lη_mixCertifiedAs : MIXCertifiedAs (structureOf Γx Lη) (seqLabel Γx) Γx :=
  oneRayBasis.mixCertifiedAs_of_proofLike_joinsDual oneRayBasis_condition (by simp [Γx])
    Lη_linking Lη_joinsDual ⟨.refl _⟩ Lη_mem

/-- **The η linking is MLL-certified as `seqLabel Γx` with `⊢ Γx`.** -/
theorem Lη_mllCertifiedAs : MLLCertifiedAs (structureOf Γx Lη) (seqLabel Γx) Γx :=
  mllCertifiedAs_of_strictOne_joinsDual Lη_linking Lη_joinsDual ⟨.refl _⟩ Lη_strictOne

/-! ## The crossed linking -/

/-- **The crossed linking of `Γx` is not MLL+MIX-certified as `seqLabel Γx` with `⊢ Γx`.** -/
theorem Lx_not_mixCertifiedAs : ¬ MIXCertifiedAs (structureOf Γx Lx) (seqLabel Γx) Γx :=
  fun h => Lx_untyped (LinkEquiv.refl _) (joinsDual_of_mixCertifiedAs Lx_linking rfl h)

/-- **Nor MLL-certified.** -/
theorem Lx_not_mllCertifiedAs : ¬ MLLCertifiedAs (structureOf Γx Lx) (seqLabel Γx) Γx :=
  fun h => Lx_not_mixCertifiedAs h.mixCertifiedAs

/-- **It is certified as the labels of `⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`**, its typed sequent. -/
theorem Lx_mixCertifiedAs_typed :
    MIXCertifiedAs (structureOf Γx Lx) (seqLabel (typedSequent Γx Lx)) (typedSequent Γx Lx) :=
  oneRayBasis.mixCertifiedAs_typedSequent_of_proofLike oneRayBasis_condition (by simp [Γx])
    Lx_linking ⟨.refl _⟩ Lx_mem

/-- **The certified candidate is false over `oneRayBasis`**: an MLL-provable sequent and a
linking whose vehicle is in `⟦⊢ Γ⟧` and in `StrictOne Γ`, whose structure is not certified as
`seqLabel Γ` with `⊢ Γ`. At the level of linkings; `certified_candidate_vehicle_false` is the form
for vehicles. -/
theorem certified_candidate_false :
    ¬ ∀ (Γ : List Formula) (L : Links) (Φ : RawConstellation signature),
        (∃ dv : Derivation Γ, dv.MixFree) → IsLinking Γ L →
        Φ.PresentationEquivalent (linkingVehicle L) →
        (oneRayBasis.sequent Γ).carrier Φ → StrictOne Γ Φ →
        MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ := fun h =>
  Lx_not_mixCertifiedAs (h Γx Lx _ (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩) Lx_linking
    ⟨.refl _⟩ Lx_mem Lx_strictOne)

/-! ## The crossed vehicle -/

/-- **No linking presenting the crossed vehicle is certified**: if `Φ` presents
`linkingVehicle Lx` (up to presentation, counting occurrences, at the stable sites), then for every
linking `L` of `⊢ Γx` whose vehicle presents `Φ`, `structureOf Γx L` is not MLL+MIX-certified as
`seqLabel Γx` with `⊢ Γx`. By #348's `LocatedProofLike.linkEquiv` (`L` is `Lx` up to
`LinkEquiv`) and the `LinkEquiv`-invariance of certification
(`LocatedProofLike.mixCertifiedAs_iff`). -/
theorem Lx_vehicle_not_mixCertifiedAs {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle Lx)) {L : Links} (hL : IsLinking Γx L)
    (hΦL : Φ.PresentationEquivalent (linkingVehicle L)) :
    ¬ MIXCertifiedAs (structureOf Γx L) (seqLabel Γx) Γx := fun h =>
  Lx_not_mixCertifiedAs ((LocatedProofLike.mixCertifiedAs_iff Lx_linking hL hΦ hΦL).mpr h)

/-- **Nor MLL-certified.** -/
theorem Lx_vehicle_not_mllCertifiedAs {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle Lx)) {L : Links} (hL : IsLinking Γx L)
    (hΦL : Φ.PresentationEquivalent (linkingVehicle L)) :
    ¬ MLLCertifiedAs (structureOf Γx L) (seqLabel Γx) Γx := fun h =>
  Lx_vehicle_not_mixCertifiedAs hΦ hL hΦL h.mixCertifiedAs

/-- **The certified candidate is false for vehicles, over `oneRayBasis`**: an MLL-provable
sequent and a proof-like `Φ` (#315's `LocatedProofLike`, vehicles up to presentation) in `⟦⊢ Γ⟧`
and in `StrictOne Γ`, such that the structure of a linking whose vehicle presents `Φ` is not
MLL+MIX-certified as `seqLabel Γ` with `⊢ Γ`. The linking is determined by `Φ` up to `LinkEquiv`
(#348), and certification is `LinkEquiv`-invariant, so no witnessing linking is certified
(`Lx_vehicle_not_mixCertifiedAs`); the MLL form follows (`Lx_vehicle_not_mllCertifiedAs`). Over
`oneRayBasis` only. -/
theorem certified_candidate_vehicle_false :
    ¬ ∀ (Γ : List Formula) (Φ : RawConstellation signature),
        (∃ dv : Derivation Γ, dv.MixFree) → LocatedProofLike Γ Φ →
        (oneRayBasis.sequent Γ).carrier Φ → StrictOne Γ Φ →
        ∀ L : Links, IsLinking Γ L → Φ.PresentationEquivalent (linkingVehicle L) →
          MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ := fun h =>
  Lx_not_mixCertifiedAs (h Γx (linkingVehicle Lx) (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩)
    ⟨Lx, Lx_linking, ⟨.refl _⟩⟩ Lx_mem Lx_strictOne Lx Lx_linking ⟨.refl _⟩)

/-- **The vehicle-level counterexample, as an existential**: a MIX-free provable sequent and a
proof-like `Φ` in `⟦⊢ Γ⟧` (over `oneRayBasis`) and in `StrictOne Γ` such that *no* linking whose
vehicle presents `Φ` has its structure MLL+MIX-certified as `seqLabel Γ` with `⊢ Γ`. This is the
self-standing form of `certified_candidate_vehicle_false`: its content is the all-witness negation
`Lx_vehicle_not_mixCertifiedAs`, which uses #348's injectivity. -/
theorem exists_certified_vehicle_counterexample :
    ∃ (Γ : List Formula) (Φ : RawConstellation signature),
      (∃ dv : Derivation Γ, dv.MixFree) ∧ LocatedProofLike Γ Φ ∧
        (oneRayBasis.sequent Γ).carrier Φ ∧ StrictOne Γ Φ ∧
        ∀ L : Links, IsLinking Γ L → Φ.PresentationEquivalent (linkingVehicle L) →
          ¬ MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ :=
  ⟨Γx, linkingVehicle Lx, (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩),
    ⟨Lx, Lx_linking, ⟨.refl _⟩⟩, Lx_mem, Lx_strictOne,
    fun _ hL hΦL => Lx_vehicle_not_mixCertifiedAs ⟨.refl _⟩ hL hΦL⟩

end TranscendentalSyntax.MLL.FixedLabelCertificationExamples
