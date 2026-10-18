import TranscendentalSyntax.PolaritySubstitution
import TranscendentalSyntax.SelectiveColourErasure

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

/-- Erasing only the pair of *outer selected* f-polarities gives
    ordinary equality with positive g still present in the argument.
    This deliberately differs from the thesis §49.27 full erasure. -/
theorem selective_erasure_unifies :
    Term.subst θRight (Term.eraseOuter negativeF) =
      Term.subst θRight (Term.eraseOuter positiveF) := by
  rfl

/-- The free neutral ray becomes the positive internally coloured
    ray under the selective-erasure unifier, exactly as described
    in thesis §49.50. This is a *candidate reconstruction*, not a
    published replacement definition for §49.27. -/
theorem selective_residual_positive :
    Term.subst θRight (.var 1) = positiveG := by
  rfl

/-- The two erasures genuinely differ on the selected *subjective* ray,
    before any interaction or variable renaming. -/
theorem selective_not_recursive_on_subjective :
    Term.eraseOuter negativeF ≠ Term.underlying negativeF := by
  intro h
  simp [Term.eraseOuter, Term.underlying, negativeF, positiveG] at h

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

/-- Merely renaming variables cannot reverse the output colour. -/
theorem outcomes_not_alpha_related (ρ : Nat → Nat) :
    Term.rename ρ (θRight 1) ≠ θLeft 1 := by
  intro h
  simp [θRight, θLeft, Term.rename, positiveG, negativeG] at h

/-- The thesis's coloured one-edge exposure and erased one-edge
    actualisation are not equal, even up to variable renaming. -/
theorem coloured_vs_erased_not_alpha_related (ρ : Nat → Nat) :
    Term.rename ρ (θRight 1) ≠ θErased 1 := by
  intro h
  simp [θRight, θErased, Term.rename, positiveG, neutralG] at h

end TranscendentalSyntax.SourceStellar.PolarityOrientationExample
