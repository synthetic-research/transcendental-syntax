import TranscendentalSyntax.ColouredResidualCompatibility

/-! Source-used prefix-only language: plain arguments and substitutions. -/
namespace TranscendentalSyntax.SourceStellar

inductive PlainTerm {σ : Signature} : Term σ → Prop where
  | var (x : Nat) : PlainTerm (.var x)
  | app (f : Nat) (args : Fin (σ.arity f) → Term σ)
      (h : ∀ i, PlainTerm (args i)) :
      PlainTerm (.app (.plain f) args)

theorem PlainTerm.underlying_eq {σ : Signature}
    {t : Term σ} (h : PlainTerm t) : Term.underlying t = t := by
  induction h with
  | var x => rfl
  | app f args h ih =>
      change Term.app (.plain f) (fun i => Term.underlying (args i)) =
        Term.app (.plain f) args
      apply congrArg (Term.app (.plain f))
      funext i
      exact ih i

theorem PlainTerm.opposite_eq {σ : Signature}
    {t : Term σ} (h : PlainTerm t) : Term.opposite t = t := by
  induction h with
  | var x => rfl
  | app f args h ih =>
      change Term.app (.plain f) (fun i => Term.opposite (args i)) =
        Term.app (.plain f) args
      apply congrArg (Term.app (.plain f))
      funext i
      exact ih i

theorem PlainTerm.subst_closed {σ : Signature}
    {t : Term σ} (h : PlainTerm t)
    (θ : Nat → Term σ) (hθ : ∀ x, PlainTerm (θ x)) :
    PlainTerm (Term.subst θ t) := by
  induction h with
  | var x => exact hθ x
  | app f args h ih =>
      exact PlainTerm.app f (fun i => Term.subst θ (args i))
        (fun i => ih i)

end TranscendentalSyntax.SourceStellar
