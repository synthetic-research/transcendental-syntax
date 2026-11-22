import Calibration.ProofLikeTypingExamples
import Calibration.LocatedOneClassCompletenessExamples
import TranscendentalSyntax.LocatedOneClassCertification

/-!
# One-class certification on the atom basis: certified with the typed sequent, typed exactly under `JoinsDual`

A calibration of `LocatedOneClassCertification` (#58, C3, the PR proposed by the atom-index
study). Everything here is a reconstruction (#58's evidence label 6), counting classes, on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, in
#292's linear universe `𝒰_L`, with #342's `O¹_L` (`OneAt`), over #350's `atomBasis` only, which
has #357's `AtomicTests`. Certification is #344's fixed-labelling refinement of ES2022 Def 4.24,
for #321's cut-free calculus. It illustrates the study's reading (c): typing is syntactic
(`JoinsDual`), and `⟦⊢ Γ⟧¹` is a skeleton-and-polarity semantics.

- **`⊢ X₀, X₁^⊥`** (#318's `Γm`, `Lm`). The polarised vehicle of its one linking lies in
  `⟦⊢ X₀, X₁^⊥⟧¹` (#357's `mistyped_sequent`), and the linking is polarity-oriented
  (`Lm_oriented`). So its structure is MLL-certified as the labels of its typed sequent
  `⊢ X₀, X₀^⊥` (`Lm_mllCertifiedAs_typed`), and not as its own labels (`Lm_not_mllCertifiedAs`),
  since it does not join dual atoms.
- **`Γx = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` with #339's crossed `Lx`.** The polarised vehicle of `Lx` lies
  in `⟦⊢ Γx⟧¹` (`Lx_mem`): soundness (#357's `mem_of_correctMLL`) for its typed sequent
  `⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`, whose one-class interpretation over `atomBasis` is `⟦⊢ Γx⟧¹`, as the
  basis ignores atom indices (`sequent_typedSequent_Lx`, by `rfl` after unfolding the sites). It is
  polarity-oriented (`Lx_oriented`) and `CorrectMLL`, certified as the labels of
  `typedSequent Γx Lx` (`Lx_mllCertifiedAs_typed`), and not as `seqLabel Γx`
  (`Lx_not_mllCertifiedAs_of_mem`, through `mllCertifiedAs_iff_joinsDual_of_mem`).
- **The η linking of `Γx`** is in `⟦⊢ Γx⟧¹` (`Lη_mem`) and certified as `seqLabel Γx` with `⊢ Γx`
  (`Lη_mllCertifiedAs_of_mem`).
- **So membership does not give typing in place** (`certified_candidate_false`): with an
  MLL-provable sequent, a polarity-oriented linking and membership of its polarised vehicle in
  `⟦⊢ Γ⟧¹` over `atomBasis`, certification as `seqLabel Γ` fails.

**Not claimed.** The refutations over any basis other than `atomBasis` (whether a basis with
`AtomicTests` and different atom behaviours rejects `Lx` is open, the study's §5, item 5);
ES2022 Thm 6.14 or Def 6.1 as printed; typing from interaction; index-sensitive sites or payloads;
cut, units, sets of entries.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassCertificationExamples

open SourceStellar ProofLikeStructure LocatedOneClassSoundnessExamples
  LocatedOneClassCompletenessExamples ProofLikeTypingExamples MismatchedLiteralExamples

/-! ## `⊢ X₀, X₁^⊥` -/

/-- **The linking of `⊢ X₀, X₁^⊥` is polarity-oriented**: `X₀` first, `X₁^⊥` second. -/
theorem Lm_oriented : PolarityOriented Γm Lm := by
  intro e he
  simp only [Lm, List.mem_singleton] at he
  subst he
  exact ⟨⟨0, _, rfl, rfl⟩, ⟨1, _, rfl, rfl⟩⟩

/-- **Certified as the labels of its typed sequent `⊢ X₀, X₀^⊥`.** -/
theorem Lm_mllCertifiedAs_typed :
    MLLCertifiedAs (structureOf Γm Lm) (seqLabel [.atom 0, .negAtom 0]) [.atom 0, .negAtom 0] := by
  rw [← typedSequent_eq]
  exact OneClassBasis.mllCertifiedAs_typedSequent_of_mem atomBasis_atomicTests Lm_linking
    Lm_oriented mistyped_sequent

/-- **Not certified as its own labels**: it does not join dual atoms of `⊢ X₀, X₁^⊥`. -/
theorem Lm_not_mllCertifiedAs : ¬ MLLCertifiedAs (structureOf Γm Lm) (seqLabel Γm) Γm := fun h =>
  not_joinsDual.1 ((OneClassBasis.mllCertifiedAs_iff_joinsDual_of_mem atomBasis_atomicTests
    Lm_linking Lm_oriented mistyped_sequent).mp h)

/-! ## `Γx` with the crossed linking -/

/-- **The crossed linking is polarity-oriented**: `X₀–X₁^⊥` and `X₁–X₀^⊥`. -/
theorem Lx_oriented : PolarityOriented Γx Lx := by
  intro e he
  simp only [Lx, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨⟨0, _, rfl, rfl⟩, ⟨1, _, rfl, rfl⟩⟩
  · exact ⟨⟨1, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩⟩

/-- **Over `atomBasis`, `⟦⊢ Γx⟧¹` is the interpretation of the typed sequent of `Lx`**: the
basis ignores atom indices, and the sites of a formula depend only on its skeleton. -/
theorem sequent_typedSequent_Lx :
    atomBasis.sequent (typedSequent Γx Lx) = atomBasis.sequent Γx := by
  rw [typedSequent_Lx]
  unfold OneClassBasis.sequent OneClassBasis.placed
  simp only [Γx, rootPlacement, placedSites_cons]
  rfl

/-- **The crossed polarised vehicle is in `⟦⊢ Γx⟧¹`**: soundness for the typed sequent, then
`sequent_typedSequent_Lx`. -/
theorem Lx_mem : atomBasis.sequent Γx (oneLinkingVehicle Lx) := by
  have hL : IsLinking (typedSequent Γx Lx) Lx := by rw [typedSequent_Lx]; unfold IsLinking; decide
  have hc : (structureOf (typedSequent Γx Lx) Lx).CorrectMLL = true := by
    rw [typedSequent_Lx]; decide
  have ho : orient (typedSequent Γx Lx) Lx = Lx := by rw [typedSequent_Lx]; decide
  have h := OneClassBasis.mem_of_correctMLL atomBasis_axiomRealised
    (by rw [typedSequent_Lx]; simp) hL (joinsDual_typedSequent Lx_linking) hc
  rw [ho, sequent_typedSequent_Lx] at h
  exact h

/-- **Certified as the labels of `typedSequent Γx Lx = ⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`.** -/
theorem Lx_mllCertifiedAs_typed :
    MLLCertifiedAs (structureOf Γx Lx) (seqLabel (typedSequent Γx Lx)) (typedSequent Γx Lx) :=
  OneClassBasis.mllCertifiedAs_typedSequent_of_mem atomBasis_atomicTests Lx_linking Lx_oriented
    Lx_mem

/-- **Not certified as `seqLabel Γx`**, through `mllCertifiedAs_iff_joinsDual_of_mem` and #339's
`Lx_untyped`. -/
theorem Lx_not_mllCertifiedAs_of_mem : ¬ MLLCertifiedAs (structureOf Γx Lx) (seqLabel Γx) Γx :=
  fun h => Lx_untyped (LinkEquiv.refl _)
    ((OneClassBasis.mllCertifiedAs_iff_joinsDual_of_mem atomBasis_atomicTests Lx_linking
      Lx_oriented Lx_mem).mp h)

/-! ## The η linking of `Γx` -/

/-- **The η linking is polarity-oriented.** -/
theorem Lη_oriented : PolarityOriented Γx Lη := by
  intro e he
  simp only [Lη, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨⟨0, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩⟩
  · exact ⟨⟨1, _, rfl, rfl⟩, ⟨1, _, rfl, rfl⟩⟩

/-- **The η polarised vehicle is in `⟦⊢ Γx⟧¹`** (#357's completeness and soundness). -/
theorem Lη_mem : atomBasis.sequent Γx (oneLinkingVehicle Lη) := by
  have h := (atomBasis_mem_iff (by simp [Γx]) Lη_linking Lη_joinsDual).mpr Lη_correctMLL
  rwa [Lη_oriented.orient_eq] at h

/-- **Certified as `seqLabel Γx` with `⊢ Γx`.** -/
theorem Lη_mllCertifiedAs_of_mem : MLLCertifiedAs (structureOf Γx Lη) (seqLabel Γx) Γx :=
  (OneClassBasis.mllCertifiedAs_iff_joinsDual_of_mem atomBasis_atomicTests Lη_linking Lη_oriented
    Lη_mem).mpr Lη_joinsDual

/-! ## Membership does not give typing in place -/

/-- **The one-class certified candidate is false over `atomBasis`**: an MLL-provable sequent, a
polarity-oriented linking whose polarised vehicle lies in `⟦⊢ Γ⟧¹`, and a structure not
MLL-certified as `seqLabel Γ` with `⊢ Γ`. Over `atomBasis` only. -/
theorem certified_candidate_false :
    ¬ ∀ (Γ : List Formula) (L : Links), (∃ dv : Derivation Γ, dv.MixFree) → IsLinking Γ L →
        PolarityOriented Γ L → atomBasis.sequent Γ (oneLinkingVehicle L) →
        MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ := fun h =>
  Lx_not_mllCertifiedAs_of_mem (h Γx Lx (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩) Lx_linking
    Lx_oriented Lx_mem)

end TranscendentalSyntax.MLL.LocatedOneClassCertificationExamples
