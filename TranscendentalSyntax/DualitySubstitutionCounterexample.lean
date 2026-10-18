import TranscendentalSyntax.Duality

/-!
# A source-syntax counterexample: duality is not substitution-stable

The source-inspired `Dual A r s` judgment asserts the *existence* of
a unifier after independent variable refreshing and a colour flip.
It is not a universal property under all subsequent substitutions.

This tiny concrete signature demonstrates the precise failure: two
oppositely coloured rays with independent variables are dual, while an
arbitrary substitution replacing the two variables by different
ground constants makes them non-dual. Thus a residual dependency-edge
map needs a mathematical proof of duality after fusion; it cannot be
manufactured by copying the old `dual` field.

This does NOT refute Eng's theorem restricted to correct diagrams and
principal unifiers. The arbitrary substitution here is not asserted
to be part of any correct diagram contraction.
-/

namespace TranscendentalSyntax.SourceStellar.DualitySubstitutionCounterexample

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def A : Bool → Nat → Prop := fun _ f => f = 0

private def plus : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def minus : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 1)

private def c1 : Term σ := .app (.plain 1) Fin.elim0
private def c2 : Term σ := .app (.plain 2) Fin.elim0

private def θ : Nat → Term σ
  | 0 => c1
  | _ => c2

/-- The original pair is selected-colour dual: the independent source
variables can both unify with one common variable. -/
theorem dual_before : Dual A plus minus := by
  refine ⟨?_, ?_, (fun _ => Term.var 3), ?_⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rfl

/-- The arbitrarily instantiated two terms still retain their signed
colour heads, but now disagree on their *ground inner constructors*. -/
theorem not_dual_after : ¬ Dual A (Term.subst θ plus) (Term.subst θ minus) := by
  rintro ⟨_, _, η, heq⟩
  have hg :
      Term.app (.colour true 0 rfl) (fun _ : Fin 1 => c1) =
      Term.app (.colour true 0 rfl) (fun _ : Fin 1 => c2) := by
    simpa [plus, minus, θ, c1, c2, Term.rename,
      Term.opposite, Term.subst] using heq
  have hargs :
      (fun _ : Fin 1 => c1) = (fun _ : Fin 1 => c2) := by
    injection hg with h
  have hc : c1 = c2 := congrFun hargs (0 : Fin 1)
  cases hc

end TranscendentalSyntax.SourceStellar.DualitySubstitutionCounterexample
