import TranscendentalSyntax.Syntax

/-!
# Selective outer-colour erasure: a source-comparison diagnostic

Eng's revised 2026 thesis, §48.7 and §49.27, defines recursive
*underlying* erasure, removing all polarities even inside terms.
§49.50 nevertheless illustrates a first interaction which exposes
an internal polarity +g. Girard I and II work with complementary
prefix colours, so these two erasures agree in their objective
(prefix-coloured, neutral-argument) fragment.

This module defines *another explicit mathematical operation* which
erases only the outermost colour. This is a candidate source-reading
diagnostic, NOT a claim that Girard or Eng used this definition and
NOT an implementation of stellar fusion.
-/

namespace TranscendentalSyntax.SourceStellar.Term

/-- Erase only the selected term's outermost constructor polarity.
    The internal subterms are not recursively changed. -/
def eraseOuter {σ : Signature} : Term σ → Term σ
  | .var x => .var x
  | .app head args => .app (.plain head.underlying) args

/-- The source's recursively erased term contains precisely the
    extra erasure of internal subterms beyond outer erasure. -/
theorem eraseOuter_eq_underlying_of_neutral_args
    {σ : Signature} (head : Head σ)
    (args : Fin head.arity → Term σ)
    (hargs : ∀ i, underlying (args i) = args i) :
    eraseOuter (.app head args) =
      underlying (.app head args) := by
  change
    Term.app (.plain head.underlying) args =
      Term.app (.plain head.underlying)
        (fun i => underlying (args i))
  apply congrArg (Term.app (.plain head.underlying))
  funext i
  exact (hargs i).symm

/-- A completely neutral term agrees with both its two erasures. -/
theorem eraseOuter_eq_underlying_of_neutral
    {σ : Signature} (t : Term σ)
    (h : underlying t = t) :
    eraseOuter t = underlying t := by
  cases t with
  | var x => rfl
  | app head args =>
      apply eraseOuter_eq_underlying_of_neutral_args
      intro i
      have hargs := congrArg (fun t : Term σ => t) h
      simp only [underlying] at hargs
      have heq := hargs
      cases head with
      | plain f =>
          have he := heq.2
          exact eq_of_heq (congrFun he i)
      | colour pol f hc =>
          cases heq

end TranscendentalSyntax.SourceStellar.Term
