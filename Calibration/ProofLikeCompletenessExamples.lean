import Calibration.LocatedStructuralCompletenessExamples
import TranscendentalSyntax.LocatedProofLikeCompleteness

/-!
# ES2022 Example 6.10's two linkings, built as structures from their proof-like vehicles

A calibration of `LocatedProofLikeCompleteness` and `ProofLikeStructure` (#58, C3). A
reconstruction (#58's evidence label 6), in #292's linear base at the stable sites (counting
classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, over
#310's one-ray basis `R = {∅, [+s(X)], [−s(X)]}^⊥⊥` (`oneRayBasis`), which has #307's atomic test
condition. Not ES2022 Thm 6.11, which is typed and rests on Lemma 6.8.

**The sequent** (`Γ₆`, read in a render of page 56): `⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂`. Its leaves are
`(0, l)`, `(0, r)`, `(1, l)` and `(1, r)`.

- **The wrong linking** (`wrongL`: the par's two leaves together, the tensor's two together) is a
  linking, so its vehicle, #310's `wrongVehicle`, is proof-like (`wrong_proofLike`), as Example 6.10
  says. Its structure `structureOf Γ₆ wrongL` is computed to be well formed and not `CorrectMIX`
  (`wrongStructure_facts`, by `decide`: the tensor and its two linked leaves make a cycle), so its
  vehicle lies in no `⟦⊢ Γ₆⟧` over a basis with the atomic test condition
  (`LocatedBasis.not_mem_of_proofLike`, `wrong_not_mem_of_condition`), in particular over `R`
  (`wrong_rejected`). This agrees with #310's direct `wrong_not_mem`, now through the structure.
  The rejection is structural. Typing is a separate matter: `Γ₆`'s own labels do not type the
  wrong structure (`wrongStructure_facts`), and the typed sequent that types it,
  `typedSequent Γ₆ wrongL = ⊢ X₀ ⅋ X₀^⊥, X₁ ⊗ X₁^⊥`, is not `Γ₆` (`wrong_typedSequent`): the
  relabelling does not give an atom-blind linking matching labels for `Γ₆`.
- **The right linking** (`rightL`: `X₁` with `X₁^⊥`, `X₂` with `X₂^⊥`, the positive atom first) has
  the vehicle of #310's `right_mem_oneRayBasis`, as one list (`right_proofLike`), which lies in
  `⟦⊢ Γ₆⟧` over `R` (`right_mem`). So the located Thm 6.11, structural form, applies
  (`right_accepted`): `structureOf Γ₆ rightL` is well formed, cut-free and `CorrectMIX`, with that
  vehicle exactly. Its pairs join dual atoms of `Γ₆` (`right_joinsDual`, by hand), so choice (b)
  also applies (`right_typed`): it is well typed by `Γ₆`'s labels, with the conclusions `Γ₆`.

**Not claimed.** That `R` accepts every correct linking (the converse); MLL (connectedness);
Thm 6.11 as printed.
-/

namespace TranscendentalSyntax.MLL.ProofLikeCompletenessExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples

/-- **The wrong linking** of Example 6.10: the par's leaves together, and the tensor's. -/
def wrongL : List (SequentVertex × SequentVertex) :=
  [((0, [.left]), (0, [.right])), ((1, [.left]), (1, [.right]))]

/-- **The right linking**: `X₁` (at `(1, l)`) with `X₁^⊥` (at `(0, l)`), and `X₂` with `X₂^⊥`. -/
def rightL : List (SequentVertex × SequentVertex) :=
  [((1, [.left]), (0, [.left])), ((1, [.right]), (0, [.right]))]

theorem wrongL_linking : IsLinking Γ₆ wrongL := by
  unfold IsLinking
  decide

theorem rightL_linking : IsLinking Γ₆ rightL := by
  unfold IsLinking
  decide

/-! ## The wrong linking -/

/-- **The wrong vehicle is proof-like** (Example 6.10: "even the wrong linking … is proof-like"). -/
theorem wrong_proofLike : LocatedProofLike Γ₆ wrongVehicle :=
  ⟨wrongL, wrongL_linking, ⟨.refl _⟩⟩

/-- **Its structure is well formed, not `CorrectMIX`, and not typed by `Γ₆`'s labels.** -/
theorem wrongStructure_facts :
    (structureOf Γ₆ wrongL).WellFormed = true ∧ (structureOf Γ₆ wrongL).CorrectMIX = false ∧
      (structureOf Γ₆ wrongL).WellTyped (seqLabel Γ₆) = false := by
  decide

/-- **The sequent that types it is not `Γ₆`**: `⊢ X₀ ⅋ X₀^⊥, X₁ ⊗ X₁^⊥`. -/
theorem wrong_typedSequent :
    typedSequent Γ₆ wrongL =
      [.par (.atom 0) (.negAtom 0), .tensor (.atom 1) (.negAtom 1)] := by
  decide

/-- **So no presentation of the wrong vehicle lies in `⟦⊢ Γ₆⟧`**, over any basis with the atomic
test condition. -/
theorem wrong_not_mem_of_condition (Ω : LocatedBasis linearBase) (hΩ : Ω.AtomicTestCondition)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle wrongL)) :
    ¬ (Ω.sequent Γ₆).carrier Φ :=
  Ω.not_mem_of_proofLike hΩ wrongL_linking wrongStructure_facts.2.1 hΦ

/-- **Rejected over the one-ray basis.** -/
theorem wrong_rejected : ¬ (oneRayBasis.sequent Γ₆).carrier wrongVehicle :=
  wrong_not_mem_of_condition oneRayBasis oneRayBasis_condition ⟨.refl _⟩

/-! ## The right linking -/

/-- **The right vehicle is proof-like.** -/
theorem right_proofLike : LocatedProofLike Γ₆ (linkingVehicle rightL) :=
  ⟨rightL, rightL_linking, ⟨.refl _⟩⟩

/-- **It lies in `⟦⊢ Γ₆⟧` over the one-ray basis**: #310's `right_mem_oneRayBasis`, as one list. -/
theorem right_mem : (oneRayBasis.sequent Γ₆).carrier (linkingVehicle rightL) :=
  (EtaStructure.carrier_congr baseUniverse_linearBase _
    (RawConstellation.ofListAppend [linkStar (1, [.left]) (0, [.left])]
      [linkStar (1, [.right]) (0, [.right])])).mpr right_mem_oneRayBasis

/-- **Accepted, and the structure built from it is correct**: well formed, cut-free, `CorrectMIX`,
with the vehicle up to presentation. -/
theorem right_accepted :
    (structureOf Γ₆ rightL).WellFormed = true ∧ (structureOf Γ₆ rightL).cuts = [] ∧
      (structureOf Γ₆ rightL).CorrectMIX = true ∧
      ∃ V, (structureOf Γ₆ rightL).stableVehicle? = some V ∧
        V.PresentationEquivalent (linkingVehicle rightL) :=
  oneRayBasis.correctMIX_of_proofLike oneRayBasis_condition rightL_linking ⟨.refl _⟩ right_mem

/-- **The right linking joins dual atoms of `Γ₆`**: `X₁` with `X₁^⊥`, `X₂` with `X₂^⊥`. -/
theorem right_joinsDual : JoinsDual Γ₆ rightL := by
  intro e he
  simp only [rightL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 2, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

/-- **Choice (b) applies to it**: well typed by `Γ₆`'s labels, with the conclusions `Γ₆`. -/
theorem right_typed :
    (structureOf Γ₆ rightL).WellTyped (seqLabel Γ₆) = true ∧
      (structureOf Γ₆ rightL).conclusions.map (seqLabel Γ₆) = Γ₆ ∧
      (structureOf Γ₆ rightL).CorrectMIX = true :=
  oneRayBasis.typed_of_proofLike oneRayBasis_condition rightL_linking right_joinsDual ⟨.refl _⟩
    right_mem

end TranscendentalSyntax.MLL.ProofLikeCompletenessExamples
