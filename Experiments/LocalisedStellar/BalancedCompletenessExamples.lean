import Experiments.LocalisedStellar.BalancedCompleteness

/-!
# The localised stellar model: an example of balanced completeness

The research probe's calibration of `LocalisedStellar.BalancedCompleteness` ((V0) in #58, C3), at
the polarity sequent `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀` (`polaritySequent`), with no metatheory of its own.
Like the model's other examples, it lives in `Experiments` beside the model (role X):
`Calibration` calibrates the published sources, and does not import experimental modules.

- **The sequent is balanced** (`balanced_polaritySequent`): two leaves of `X₀` and two of
  `X₀^⊥`, by `decide`.
- **The model rejects every linking that pairs its two leaves `X₀`** (`polaritySequent_rejected`):
  for every linking `L` of `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀` with the pair `((0, l), (1, r))` of its two
  leaves `X₀`, in either orientation, the polarised vehicle of `L` is not a member of the sequent's
  interpretation. A member would join dual atoms (`completeness_balanced`, the sequent being
  balanced), and such a pair joins `X₀` to `X₀`. This needs no polarity hypothesis on `L`: that
  is what balanced completeness adds to `LocalisedStellar.Completeness`.
- **The comparison.** The main library's switching criterion does not see this. In `Calibration`,
  the crossed linking of this sequent, which joins `X₀` to `X₀` and `X₀^⊥` to `X₀^⊥`, has its
  vehicle in #337's `StrictOne` (`ProofLikeTypingExamples.Lx_strictOne_p`), though it is untyped:
  no linking equal to it up to orientation and order joins dual atoms
  (`ProofLikeTypingExamples.Lx_untyped_p`). The model rejects the polarised vehicle of that
  linking, and of every linking with its pair of the two leaves `X₀`, in either orientation.

**A copy of `Calibration`'s fixture.** `polaritySequent` is `ProofLikeTypingExamples.Γp`, as a
value (an `abbrev` here, as in the probe, and a `def` there). It is defined again here because the
model's modules do not import `Calibration`.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed. Statements of the research
probe `Probe/V0Completeness.lean` (`Γp`, `Γp_balanced`, `Γp_rejected`; branch
`research/c3-v0-completeness`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-- **The polarity sequent** `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, the earlier study's polarity case,
balanced. -/
abbrev polaritySequent : List Formula :=
  [.tensor (.atom 0) (.negAtom 0), .par (.negAtom 0) (.atom 0)]

/-- **It is balanced**: two leaves of `X₀` and two of `X₀^⊥`. -/
theorem balanced_polaritySequent : Balanced polaritySequent := by unfold Balanced; decide

/-- **The model rejects every linking of `polaritySequent` that pairs its two leaves `X₀`**, in
either orientation, though #337's `StrictOne` accepts the crossed one (`Calibration`'s
`ProofLikeTypingExamples.Lx_strictOne_p` and `Lx_untyped_p`): a member would join dual atoms
(`completeness_balanced`). -/
theorem polaritySequent_rejected {L : Links} (hL : IsLinking polaritySequent L)
    (he : ((0, [.left]), (1, [.right])) ∈ L ∨ ((1, [.right]), (0, [.left])) ∈ L) :
    ¬ sequent polaritySequent (oneLinkingVehicle L) := fun h => by
  obtain ⟨-, hd, -⟩ := completeness_balanced hL balanced_polaritySequent ⟨.refl _⟩ h
  rcases he with he | he <;>
    obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ := hd _ he <;>
    cases hB <;> cases hB' <;> cases hC <;> cases hC'

end TranscendentalSyntax.MLL.LocalisedStellarExamples
