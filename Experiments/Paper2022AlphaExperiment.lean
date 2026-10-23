import Experiments.Paper2022AlphaDescent

/-!
# Identity-scoping test for template-level alpha coherence

This is a source-term experiment, NOT a correct objective diagram
or a counterexample to Eng--Seiller's 2022 fusion theorem.

Two occurrences of the same one-variable raw source star are reified
through the collision-free identity scoped substitution. Their
variable *values* are then distinct Nat names, each alpha-equivalent
to the original source star independently, but no SINGLE permutation
of the repeated source-template label realizes both at once.
-/

namespace TranscendentalSyntax.SourceStellar.Paper2022AlphaExperiment

private def σ : Signature where
  arity := fun _ => 0
  colourable := fun _ => False

private def swap01 : Nat → Nat
  | 0 => 1
  | Nat.succ 0 => 0
  | Nat.succ (Nat.succ n) => Nat.succ (Nat.succ n)

private theorem swap01_involutive (n : Nat) :
    swap01 (swap01 n) = n := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

private def swapPermutation : VariablePermutation where
  forward := swap01
  backward := swap01
  leftInv := swap01_involutive
  rightInv := swap01_involutive

private def template : RawStar σ :=
  ⟨1, fun _ => Term.var 0⟩

private def identityScopedSubst (v : Fin 2) (x : Nat) :
    ScopedTerm σ (Fin 2) := .var v x

/-- One copy of the identical source star, assigned an occurrence
scope and reified using a collision-free Nat variable encoding. -/
private def reified (v : Fin 2) : RawStar σ :=
  ⟨1, fun _ =>
    (ScopedTerm.subst identityScopedSubst
      (ScopedTerm.fromTerm v (Term.var 0))).toSource
        (ScopeCode.forFin 2)⟩

/-- The scoped identity maps local X to distinct Nat variable names,
which are NOT ground substitutions or changes of term constructors. -/
theorem identity_reification_first :
    reified (0 : Fin 2) = template := by
  rfl

theorem identity_reification_second :
    reified (1 : Fin 2) =
      renameRawStar swapPermutation template := by
  rfl

/-- The two occurrence stars individually remain genuine alpha
representatives of ONE source star template. -/
theorem each_occurrence_is_alpha :
    (∃ ρ : VariablePermutation,
      reified (0 : Fin 2) = renameRawStar ρ template) ∧
    (∃ ρ : VariablePermutation,
      reified (1 : Fin 2) = renameRawStar ρ template) := by
  constructor
  · exact ⟨VariablePermutation.identity, by
      rw [identity_reification_first, Paper2022AlphaDescent.renameRawStar_identity]⟩
  · exact ⟨swapPermutation, identity_reification_second⟩

/-- Inspect the first ray of a nonempty raw star, with a dummy
value for the empty star. Used only to discriminate our two examples. -/
private def firstRay (s : RawStar σ) : Term σ :=
  match s with
  | ⟨0, _⟩ => Term.var 99
  | ⟨Nat.succ n, rays⟩ => rays ⟨0, Nat.zero_lt_succ n⟩

theorem identity_reifications_distinct :
    reified (0 : Fin 2) ≠ reified (1 : Fin 2) := by
  intro h
  have hvalue := congrArg firstRay h
  change (Term.var 0 : Term σ) = Term.var 1 at hvalue
  cases hvalue

/-- Even the IDENTITY scoped substitution can produce two distinct
raw representatives of a common alpha-class at different occurrence
scopes. No template-indexed single alpha-renaming represents both.
This shows that pointwise alpha-equivalence is genuinely weaker than
the coherent descent condition, not merely syntactic bookkeeping. -/
theorem no_shared_template_permutation :
    ¬ ∃ ρ : VariablePermutation,
      reified (0 : Fin 2) = renameRawStar ρ template ∧
      reified (1 : Fin 2) = renameRawStar ρ template := by
  rintro ⟨ρ, hfirst, hsecond⟩
  exact identity_reifications_distinct (hfirst.trans hsecond.symm)

end TranscendentalSyntax.SourceStellar.Paper2022AlphaExperiment
