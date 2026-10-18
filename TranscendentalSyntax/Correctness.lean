import TranscendentalSyntax.UnderlyingEquations
import TranscendentalSyntax.FreeRays

/-!
# Correctness is source-version relative

Eng–Seiller (2020), Definition 25: a correct diagram has a
*nonempty free-ray set* AND a solvable underlying unification problem.

Eng–Seiller (2022), Definition 2.23: a correct diagram is one
whose underlying problem is solvable. No additional nonempty
free-ray hypothesis occurs in that definition.

These are different mathematical predicates. Do not silently
transport 2020 theorems to 2022 execution, or infer that the
difference is editorial. Both predicates refer to the independent
source-style equation family defined in the preceding module.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- 2020 Definition 25: nonempty residual interface is required. -/
def DiagramOver.correct2020 (δ : DiagramOver Ψ A) : Prop :=
  HasFreePort δ ∧ δ.equationsSolvable

/-- 2022 Definition 2.23: existence of a solution is sufficient. -/
def DiagramOver.correct2022 (δ : DiagramOver Ψ A) : Prop :=
  δ.equationsSolvable

theorem correct2020_implies_correct2022
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2020) : δ.correct2022 :=
  hc.2

/-- Any closed diagram is rejected by the 2020 correctness
    criterion, regardless of whether its equations can be unified. -/
theorem closed_not_correct2020
    (δ : DiagramOver Ψ A)
    (hc : DiagramClosed δ) : ¬ δ.correct2020 := by
  intro h
  exact hc h.1

/-- A closed diagram with a solved equation problem is 2022-correct
    but not 2020-correct. Existence of such a diagram is established
    by a separate concrete fixture, not claimed by this implication. -/
theorem closed_solvable_separates_correctness
    (δ : DiagramOver Ψ A)
    (hc : DiagramClosed δ)
    (hs : δ.equationsSolvable) :
    δ.correct2022 ∧ ¬ δ.correct2020 :=
  ⟨hs, closed_not_correct2020 δ hc⟩

end TranscendentalSyntax.SourceStellar
