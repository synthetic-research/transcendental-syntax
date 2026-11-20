import Calibration.LocatedStructuralCompletenessExamples
import TranscendentalSyntax.AtomSeparation
import TranscendentalSyntax.LocatedProofLikeCompleteness

/-!
# An accepted mismatched literal: membership does not give typing

A calibration of `LocatedProofLikeCompleteness` (#58, C3), asked for by #315's review, section 2.
A reconstruction (#58's evidence label 6), in #292's linear base at the stable sites (`linearBase`,
the counting-classes reading), on the library's ray-injective execution, which ES2022 Def 2.16 does
not ask for, over #310's one-ray basis `R = {∅, [+s(X)], [−s(X)]}^⊥⊥` (`oneRayBasis`), which has
#307's atomic test condition. A statement about this model, not about the sources' semantics.

**The witness.** `Γ = ⊢ X₀, X₁^⊥` (`Γm`), two literals with distinct atom indices, and its one
linking `L` (`Lm`), the edge joining the leaf `(0, ε)` to the leaf `(1, ε)`.

- `L` is a linking of `Γ` (`Lm_linking`), so its vehicle, which is #303's axiom vehicle
  `ξ = [+s₀(X), +s₁(X)]` exactly (`linkingVehicle_Lm`, by `rfl`), is located-proof-like for `Γ`
  (`proofLike`; #315's `LocatedProofLike`, a reading of ES2022 Def 6.9, not that definition).
- **It lies in `⟦⊢ X₀, X₁^⊥⟧` over `R`** (`mem`): `R` realises the atomic axioms of `X₀` and of
  `X₁` (#310's `oneRayBasis_axiom`), so #304's `LocatedBasis.axiomVehicle_mem_mismatched` puts `ξ`
  in the mismatched sequent.
- **So #315's structural theorem applies** (`accepted`): `structureOf Γ L` is well formed,
  cut-free and `CorrectMIX`, with stable vehicle `ξ` up to presentation. The typing it carries is
  #315's device `typedSequent Γ L = ⊢ X₀, X₀^⊥` (`typedSequent_eq`, `typed_by_typedSequent`), not
  `Γ`.
- **But not typed by `Γ`** (`not_joinsDual`, `structure_facts`, by `decide`): `L` does not join
  dual atoms of `Γ`, and `structureOf Γ L` is not `WellTyped (seqLabel Γ)`, though its conclusions
  are labelled `Γ`. The same holds for the other orientation of the edge, and those two are the
  only linkings of `Γ` (`linking_cases`, `untyped_of_linking`): no linking of `Γ` gives a structure
  typed by `Γ`, while the interpretation of `Γ` over `R` contains a located-proof-like vehicle.
  (That `⊢ X₀, X₁^⊥` has no proof-net in general is not stated here: only the structures
  `structureOf Γ L` of its linkings are examined.)

**The packaged statement** (`mismatched_mem_untyped`, `not_typed_of_mem`). Over a located basis of
the linear base with the atomic test condition, membership of a located-proof-like vehicle in
`⟦⊢ Γ⟧` does not imply that the structure of its linking is typed by `Γ`; with this `Γ`, no linking
gives a structure typed by `Γ` at all. This is an explicit obstruction, in this model, to reading
the located Thm 6.11 (`LocatedBasis.correctMIX_of_proofLike`) as typed: its conclusion `CorrectMIX`
is structural, and #315's choice (b) (`LocatedBasis.typed_of_proofLike`) needs `JoinsDual` as a
hypothesis, which membership does not supply.

**What this is, and is not.** It is consistent with #58's decision that atom matching belongs to
the typing layer, not the semantics (#304, #306): membership of the fixed positive connector
cannot certify atom matching, and accepted located-proof-like linking vehicles do not, by
membership alone, certify the labels of their paired leaves. That is not a claim that the model is
insensitive to atom indices in every observation: #304 allows `Ω i w` and `Ω j w` to differ. So a
typed reading of #315's completeness cannot come from membership alone. Only the structures
`structureOf Γ L` are examined; that `⊢ X₀, X₁^⊥` has no MLL+MIX proof-net at all is not stated. It is not a
refutation of the printed ES2022 Thm 6.11 ("If a constellation `Φ ∈ ⟦⊢ Γ⟧_Ω` is proof-like w.r.t.
`⊢ Γ`, then there exists an MLL+MIX proof-net `⊢ S : Γ` such that `Φ = Φ^ax_S`", rendered page 56):
that statement uses ES2022's terms and addresses, Def 6.9 as printed, `⊥^fin` with no restriction
on the basis, and Def 6.1's bases, none of which is the model here, and whether the source's
interpretation separates atoms is not decided by this example. Not claimed either: anything about
MLL (connectedness), `⊥^1`, `⊥^R`, the normalising bases, sets of entries, or cut.
-/

namespace TranscendentalSyntax.MLL.MismatchedLiteralExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples

/-- **The sequent `⊢ X₀, X₁^⊥`**: two literals with distinct atom indices. -/
def Γm : List Formula := [.atom 0, .negAtom 1]

/-- **Its linking**: the one edge from the leaf `X₀` at `(0, ε)` to the leaf `X₁^⊥` at `(1, ε)`. -/
def Lm : List (SequentVertex × SequentVertex) := [((0, []), (1, []))]

/-- **The other orientation** of the same edge. -/
def Lm' : List (SequentVertex × SequentVertex) := [((1, []), (0, []))]

theorem Lm_linking : IsLinking Γm Lm := by
  unfold IsLinking
  decide

theorem Lm'_linking : IsLinking Γm Lm' := by
  unfold IsLinking
  decide

/-- **The linking's vehicle is #303's axiom vehicle** `ξ = [+s₀(X), +s₁(X)]`, by `rfl`. -/
theorem linkingVehicle_Lm : linkingVehicle Lm = axiomVehicle := rfl

/-- **The vehicle is located-proof-like for `⊢ X₀, X₁^⊥`** (#315's reading of ES2022 Def 6.9). -/
theorem proofLike : LocatedProofLike Γm axiomVehicle :=
  ⟨Lm, Lm_linking, ⟨.refl _⟩⟩

/-- **And it lies in `⟦⊢ X₀, X₁^⊥⟧` over the one-ray basis**: #304's mismatch theorem, from the
basis's axioms for `X₀` and `X₁` (#310). -/
theorem mem : (oneRayBasis.sequent Γm).carrier axiomVehicle :=
  oneRayBasis.axiomVehicle_mem_mismatched (oneRayBasis_axiom 0) (oneRayBasis_axiom 1)

/-- **So #315's structural theorem applies**: `structureOf Γm Lm` is well formed, cut-free and
`CorrectMIX`, with stable vehicle `ξ` up to presentation. -/
theorem accepted :
    (structureOf Γm Lm).WellFormed = true ∧ (structureOf Γm Lm).cuts = [] ∧
      (structureOf Γm Lm).CorrectMIX = true ∧
      ∃ V, (structureOf Γm Lm).stableVehicle? = some V ∧ V.PresentationEquivalent axiomVehicle :=
  oneRayBasis.correctMIX_of_proofLike oneRayBasis_condition Lm_linking ⟨.refl _⟩ mem

/-- **The sequent that types it is `⊢ X₀, X₀^⊥`**, not `Γm`. -/
theorem typedSequent_eq : typedSequent Γm Lm = [.atom 0, .negAtom 0] := by
  decide

/-- **Typed by `⊢ X₀, X₀^⊥`**: well typed by its labels, with those conclusions, and `CorrectMIX`. -/
theorem typed_by_typedSequent :
    (structureOf Γm Lm).WellTyped (seqLabel [.atom 0, .negAtom 0]) = true ∧
      (structureOf Γm Lm).conclusions.map (seqLabel [.atom 0, .negAtom 0]) =
        [.atom 0, .negAtom 0] ∧
      (structureOf Γm Lm).CorrectMIX = true := by
  rw [← typedSequent_eq]
  exact ⟨(wellTyped_typedSequent Lm_linking).1, (wellTyped_typedSequent Lm_linking).2,
    accepted.2.2.1⟩

/-- **Neither orientation joins dual atoms of `Γm`**: `X₀` and `X₁^⊥` are not dual. -/
theorem not_joinsDual : ¬ JoinsDual Γm Lm ∧ ¬ JoinsDual Γm Lm' := by
  constructor
  · intro h
    obtain ⟨C, ⟨B, hB, hC⟩, _, ⟨B', hB', hC'⟩⟩ := h _ (List.mem_singleton_self _)
    cases hB
    cases hB'
    cases hC
    cases hC'
  · intro h
    obtain ⟨C, ⟨B, hB, hC⟩, _, ⟨B', hB', hC'⟩⟩ := h _ (List.mem_singleton_self _)
    cases hB
    cases hB'
    cases hC
    cases hC'

/-- **The structures are correct but not typed by `Γm`**: well formed and `CorrectMIX`, their
conclusions labelled `Γm`, and not `WellTyped (seqLabel Γm)`, for either orientation. -/
theorem structure_facts :
    (structureOf Γm Lm).WellFormed = true ∧ (structureOf Γm Lm).CorrectMIX = true ∧
      (structureOf Γm Lm).conclusions.map (seqLabel Γm) = Γm ∧
      (structureOf Γm Lm).WellTyped (seqLabel Γm) = false ∧
      (structureOf Γm Lm').WellTyped (seqLabel Γm) = false := by
  decide

/-- **`Lm` and `Lm'` are the only linkings of `Γm`.** -/
theorem linking_cases {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γm L) :
    L = Lm ∨ L = Lm' := by
  have hleaves : leafVertices Γm 0 = [(0, []), (1, [])] := by decide
  unfold IsLinking at hL
  rw [hleaves] at hL
  match L, hL with
  | [], h => exact absurd h.length_eq (by simp)
  | [e], h =>
      have h1 : e.1 ∈ [((0 : Nat), ([] : List Branch)), (1, [])] := h.subset (by simp)
      have h2 : e.2 ∈ [((0 : Nat), ([] : List Branch)), (1, [])] := h.subset (by simp)
      have hne : e.1 ≠ e.2 := by
        have hd := h.symm.nodup_iff.mp (by decide)
        simpa using hd
      obtain ⟨a, b⟩ := e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd rfl hne
  | _ :: _ :: _, h => exact absurd h.length_eq (by simp)

/-- **No linking of `Γm` gives a structure typed by `Γm`.** -/
theorem untyped_of_linking {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γm L) :
    ¬ JoinsDual Γm L ∧ (structureOf Γm L).WellTyped (seqLabel Γm) = false := by
  rcases linking_cases hL with rfl | rfl
  · exact ⟨not_joinsDual.1, structure_facts.2.2.2.1⟩
  · exact ⟨not_joinsDual.2, structure_facts.2.2.2.2⟩

/-- **Membership does not give typing, in this model**: over the one-ray basis, which has the
atomic test condition, `ξ` is located-proof-like for `⊢ X₀, X₁^⊥` and lies in its interpretation,
the structure of `Lm` is `CorrectMIX`, yet no linking of `Γm` gives a structure typed by `Γm`. -/
theorem mismatched_mem_untyped :
    oneRayBasis.AtomicTestCondition ∧ LocatedProofLike Γm axiomVehicle ∧
      (oneRayBasis.sequent Γm).carrier axiomVehicle ∧ (structureOf Γm Lm).CorrectMIX = true ∧
      ∀ L, IsLinking Γm L → ¬ JoinsDual Γm L ∧ (structureOf Γm L).WellTyped (seqLabel Γm) = false :=
  ⟨oneRayBasis_condition, proofLike, mem, accepted.2.2.1, fun _ hL => untyped_of_linking hL⟩

/-- **The typed reading of the located Thm 6.11 fails in this model**: it is not the case that,
over every located basis of the linear base with the atomic test condition, a presentation of a
linking's vehicle in `⟦⊢ Γ⟧` makes the linking's structure typed by `Γ`. Not a refutation of the
printed ES2022 Thm 6.11. -/
theorem not_typed_of_mem :
    ¬ ∀ (Ω : LocatedBasis linearBase), Ω.AtomicTestCondition →
      ∀ (Γ : List Formula) (L : List (SequentVertex × SequentVertex))
        (Φ : RawConstellation signature), IsLinking Γ L →
        Φ.PresentationEquivalent (linkingVehicle L) → (Ω.sequent Γ).carrier Φ →
          (structureOf Γ L).WellTyped (seqLabel Γ) = true := by
  intro h
  have := h oneRayBasis oneRayBasis_condition Γm Lm axiomVehicle Lm_linking ⟨.refl _⟩ mem
  rw [structure_facts.2.2.2.1] at this
  cases this

end TranscendentalSyntax.MLL.MismatchedLiteralExamples
