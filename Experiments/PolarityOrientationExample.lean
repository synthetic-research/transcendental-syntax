import Experiments.SelectiveColourErasure
import Experiments.ActiveColourErasure

/-!
# Oriented opposite equations can yield different coloured witnesses

These are concrete terms of the existing source-inspired, fully
polarity-sensitive stellar syntax. The negative-f ray contains a
positive-g subterm, as in Eng's 2026 thesis §49.50.

This is a one-edge *equation-orientation* calculation, not a claimed
source definition of the actual operational fusion relation.
-/

namespace TranscendentalSyntax.SourceStellar.PolarityOrientationExample

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def positiveG : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)

private def neutralG : Term σ :=
  .app (.plain 1) (fun _ => .var 0)

private def negativeG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => .var 0)

private def negativeF : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => positiveG)

private def positiveF : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 1)

private def θErased : Nat → Term σ
  | 1 => neutralG
  | x => .var x

/-- Erased underlying equations have a neutral principal witness
    on the selected variable, unlike coloured oriented witnesses. -/
theorem erased_selected_equation :
    Term.subst θErased (Term.underlying negativeF) =
      Term.subst θErased (Term.underlying positiveF) := by
  rfl

private def θRight : Nat → Term σ
  | 1 => positiveG
  | x => .var x

/-- At this stage, only ±f are active. The internal ±g are
    retained as ordinary, distinguishing constructors. -/
private def activeF : Nat → Bool
  | 0 => true
  | _ => false

/-- Two otherwise different candidate erasures happen to coincide
    *on this particular input*. They are not extensionally equal. -/
theorem stage_agrees_outer_on_selected_left :
    ActiveColourErasure.Term.eraseActive activeF negativeF =
      SelectiveColourErasure.Term.eraseOuter negativeF := by
  rfl

theorem stage_agrees_outer_on_selected_right :
    ActiveColourErasure.Term.eraseActive activeF positiveF =
      SelectiveColourErasure.Term.eraseOuter positiveF := by
  rfl

/-- An active-±f first stage admits an ordinary equation solution
    which preserves the +g subterm. This matches thesis §49.50's
    *example*, but is not the thesis's published §49.27 operation. -/
theorem active_f_stage_unifies :
    Term.subst θRight (ActiveColourErasure.Term.eraseActive activeF negativeF) =
      Term.subst θRight (ActiveColourErasure.Term.eraseActive activeF positiveF) := by
  rfl

/-- A source-opposite dual pair can carry *opposite* inactive internal
    colours. The published 2022 opposite-ray equation accepts it. -/
private def positiveFOfNegativeG : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => negativeG)

/-- The selected rays match exactly by the published opposite-ray
    duality equation, before any stage projection. -/
theorem opposite_duality_of_internally_opposite_pair :
    negativeF = Term.opposite positiveFOfNegativeG := by
  rfl

/-- The proposed active-f-only *ordinary equality* test rejects
    this source-dual pair for EVERY substitution, because it leaves
    the incompatible +g / -g constructor heads distinct.
    Hence active-f projection cannot replace source link admission
    without an additional matching rule. -/
theorem active_f_stage_rejects_source_dual
    (θ : Nat → Term σ) :
    Term.subst θ (ActiveColourErasure.Term.eraseActive activeF negativeF) ≠
      Term.subst θ (ActiveColourErasure.Term.eraseActive activeF positiveFOfNegativeG) := by
  intro h
  simp [Term.subst, ActiveColourErasure.Term.eraseActive,
    ActiveColourErasure.Head.eraseActive, activeF,
    negativeF, positiveFOfNegativeG, positiveG, negativeG] at h
  have hh := congrFun h (0 : Fin 1)
  simp at hh
  cases hh.1

/-- The converse mismatch: an f-stage equation can identify two
    rays whose *full* opposite-ray equation is impossible, because
    their inactive internal +g heads have the same polarity. -/
private def positiveFOfPositiveG : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => positiveG)

/-- Stage-projected syntactic equality succeeds on these terms. -/
theorem active_f_stage_accepts_source_nondual :
    ActiveColourErasure.Term.eraseActive activeF negativeF =
      ActiveColourErasure.Term.eraseActive activeF positiveFOfPositiveG := by
  rfl

/-- The published 2022 opposite-normalised equation has no solution
    on this pair under any substitution (before alpha-scoping). -/
theorem opposite_equation_rejects_stage_accepted_pair
    (θ : Nat → Term σ) :
    Term.subst θ negativeF ≠
      Term.subst θ (Term.opposite positiveFOfPositiveG) := by
  intro h
  simp [Term.subst, Term.opposite, Head.opposite, negativeF,
    positiveFOfPositiveG, positiveG] at h
  have hh := congrFun h (0 : Fin 1)
  simp at hh
  cases hh.1

/-- A second pass could activate ±g after ±f. This records
    *symbol-projection* behaviour only, not execution confluence. -/
private def activeG : Nat → Bool
  | 1 => true
  | _ => false

/-- On this fixed subjective ray, both staged *projections* end in
    full colour erasure, irrespective of projection order. No result
    about unification-driven interaction order follows. -/
theorem active_f_then_g_fully_erased :
    ActiveColourErasure.Term.eraseActive activeG
      (ActiveColourErasure.Term.eraseActive activeF negativeF) =
      Term.underlying negativeF := by
  rfl

theorem active_g_then_f_fully_erased :
    ActiveColourErasure.Term.eraseActive activeF
      (ActiveColourErasure.Term.eraseActive activeG negativeF) =
      Term.underlying negativeF := by
  rfl

/-- Erasing only the pair of *outer selected* f-polarities gives
    ordinary equality with positive g still present in the argument.
    This deliberately differs from the thesis §49.27 full erasure. -/
theorem selective_erasure_unifies :
    Term.subst θRight (SelectiveColourErasure.Term.eraseOuter negativeF) =
      Term.subst θRight (SelectiveColourErasure.Term.eraseOuter positiveF) := by
  rfl

/-- The free neutral ray becomes the positive internally coloured
    ray under the selective-erasure unifier, exactly as described
    in thesis §49.50. This is a *candidate reconstruction*, not a
    published replacement definition for §49.27. -/
theorem selective_residual_positive :
    Term.subst θRight (.var 1) = positiveG := by
  rfl

private def θLeft : Nat → Term σ
  | 1 => negativeG
  | x => .var x

/-- This orientation reproduces the positive-g image of the thesis's
    worked interaction. It does not establish post-substitution
    recursive compatibility of both original rays. -/
theorem oriented_right :
    Term.subst θRight negativeF =
      Term.subst θRight (Term.opposite positiveF) := by
  rfl

/-- The opposite orientation is equally solvable but its chosen image
    of the right-hand variable has the opposite *internal* polarity. -/
theorem oriented_left :
    Term.subst θLeft positiveF =
      Term.subst θLeft (Term.opposite negativeF) := by
  rfl

/-- Opposite equation orientation does not give the same substitution. -/
theorem witnesses_differ : θRight 1 ≠ θLeft 1 := by
  intro h
  simp [θRight, θLeft, positiveG, negativeG] at h
  cases h.1

/-- Merely renaming variables cannot reverse the output colour. -/
theorem outcomes_not_alpha_related (ρ : Nat → Nat) :
    Term.rename ρ (θRight 1) ≠ θLeft 1 := by
  intro h
  simp [θRight, θLeft, Term.rename, positiveG, negativeG] at h
  cases h.1

/-- The thesis's coloured one-edge exposure and erased one-edge
    actualisation are not equal, even up to variable renaming. -/
theorem coloured_vs_erased_not_alpha_related (ρ : Nat → Nat) :
    Term.rename ρ (θRight 1) ≠ θErased 1 := by
  intro h
  simp [θRight, θErased, Term.rename, positiveG, neutralG] at h

end TranscendentalSyntax.SourceStellar.PolarityOrientationExample
