import TranscendentalSyntax.Syntax

/-!
# Polarity reversal and substitution: source-level identity

This module formalises elementary term algebra for the full internally
coloured syntax already used by the 2022 source-inspired foundation.

Polarity reversal is structural on term constructors, whereas substitution
can introduce colours at variable positions. Their interaction is not
ordinary commutation.

This is not a theorem that coloured fusion or diagram contraction is sound.
-/

namespace TranscendentalSyntax.SourceStellar

namespace Term

/-- Reverse each image of a substitution, without changing its variables. -/
def oppositeSubstitution {σ : Signature}
    (θ : Nat → Term σ) : Nat → Term σ :=
  fun x => opposite (θ x)

/-- Reverse after substitution by reversing the variable images as well. -/
theorem opposite_subst {σ : Signature}
    (t : Term σ) (θ : Nat → Term σ) :
    opposite (subst θ t) =
      subst (oppositeSubstitution θ) (opposite t) := by
  induction t with
  | var x =>
      rfl
  | app head args ih =>
      change
        Term.app head.opposite
          (fun i => opposite (subst θ
            (args (Fin.cast (Head.arity_opposite head) i)))) =
        Term.app head.opposite
          (fun i => subst (oppositeSubstitution θ)
            (opposite (args (Fin.cast (Head.arity_opposite head) i))))
      apply congrArg (Term.app head.opposite)
      funext i
      exact ih _

/-- Images fixed by opposite, such as neutral terms, eliminate the twist. -/
theorem opposite_subst_of_fixed_images {σ : Signature}
    (t : Term σ) (θ : Nat → Term σ)
    (hθ : ∀ x, opposite (θ x) = θ x) :
    opposite (subst θ t) = subst θ (opposite t) := by
  rw [opposite_subst]
  have heq : oppositeSubstitution θ = θ := by
    funext x
    exact hθ x
  rw [heq]

end Term

end TranscendentalSyntax.SourceStellar
