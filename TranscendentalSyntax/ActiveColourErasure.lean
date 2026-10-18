import TranscendentalSyntax.Syntax

/-!
# Erasure by an active colour family (candidate operation)

Girard's Transcendental Syntax II, §§2.3–2.4, explicitly allows
one pair of colours to be active while other pairs are treated as
ordinary symbols for that stage. His source works with *prefix-only*
colours, not Eng's general internally coloured grammar.

The operation here extends that distinction to source-level term
syntax with nested polarities. It is an explicitly proposed,
mathematical *diagnostic*, NOT a claim that this is the definition
of underlying erasure or fusion in Eng's thesis §§49.27/49.30.
-/

namespace TranscendentalSyntax.SourceStellar

namespace Head

/-- Erase the polarity of a symbol exactly when its neutral base
    is currently active. A plain symbol is never changed. -/
def eraseActive {σ : Signature}
    (active : Nat → Bool) : Head σ → Head σ
  | .plain f => .plain f
  | .colour p f h =>
      match active f with
      | true => .plain f
      | false => .colour p f h

/-- Erasing a selected polarity does not change constructor arity. -/
theorem arity_eraseActive {σ : Signature}
    (active : Nat → Bool) (head : Head σ) :
    (eraseActive active head).arity = head.arity := by
  cases head with
  | plain f => rfl
  | colour p f h =>
      cases hv : active f <;> simp [eraseActive, hv, arity, underlying]

end Head

namespace Term

/-- Recursively erase only the *active* signed constructors. Unlike
    eraseOuter, this decision is by colour base, not by term depth. -/
def eraseActive {σ : Signature}
    (active : Nat → Bool) : Term σ → Term σ
  | .var x => .var x
  | .app head args =>
      .app (Head.eraseActive active head)
        (fun i => eraseActive active
          (args (Fin.cast (Head.arity_eraseActive active head) i)))

/-- When every colour is active this is exactly the full recursive
    erasure *published* by Eng's thesis §48.7. -/
theorem eraseActive_all {σ : Signature}
    (t : Term σ) :
    eraseActive (fun _ => true) t = underlying t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f =>
          change Term.app (.plain f)
              (fun i => eraseActive (fun _ => true) (args i)) =
            Term.app (.plain f)
              (fun i => underlying (args i))
          apply congrArg (Term.app (.plain f))
          funext i
          exact ih i
      | colour p f h =>
          change Term.app (.plain f)
              (fun i => eraseActive (fun _ => true) (args i)) =
            Term.app (.plain f)
              (fun i => underlying (args i))
          apply congrArg (Term.app (.plain f))
          funext i
          exact ih i

/-- When no colour is active, the stage leaves all nested polarities
    intact: it is the identity projection. -/
theorem eraseActive_none {σ : Signature}
    (t : Term σ) :
    eraseActive (fun _ => false) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f =>
          change Term.app (.plain f)
              (fun i => eraseActive (fun _ => false) (args i)) =
            Term.app (.plain f) args
          apply congrArg (Term.app (.plain f))
          funext i
          exact ih i
      | colour p f h =>
          change Term.app (.colour p f h)
              (fun i => eraseActive (fun _ => false) (args i)) =
            Term.app (.colour p f h) args
          apply congrArg (Term.app (.colour p f h))
          funext i
          exact ih i


/-- Stage projection is a term homomorphism with respect to
    *projected substitution images*. This law is valid with arbitrary
    nested internal polarities, not just prefix-only objective rays. -/
theorem eraseActive_subst {σ : Signature}
    (active : Nat → Bool) (θ : Nat → Term σ) (t : Term σ) :
    eraseActive active (subst θ t) =
      subst (fun x => eraseActive active (θ x)) (eraseActive active t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f =>
          change
            Term.app (.plain f)
              (fun i => eraseActive active (subst θ (args i))) =
            Term.app (.plain f)
              (fun i => subst (fun x => eraseActive active (θ x))
                (eraseActive active (args i)))
          apply congrArg (Term.app (.plain f))
          funext i
          exact ih i
      | colour p f h =>
          cases ha : active f with
          | false =>
              simp only [Term.eraseActive, Head.eraseActive, ha, Term.subst]
              change
                Term.app (.colour p f h)
                  (fun i => eraseActive active (subst θ (args i))) =
                Term.app (.colour p f h)
                  (fun i => subst (fun x => eraseActive active (θ x))
                    (eraseActive active (args i)))
              apply congrArg (Term.app (.colour p f h))
              funext i
              exact ih i
          | true =>
              simp only [Term.eraseActive, Head.eraseActive, ha, Term.subst]
              change
                Term.app (.plain f)
                  (fun i => eraseActive active (subst θ (args i))) =
                Term.app (.plain f)
                  (fun i => subst (fun x => eraseActive active (θ x))
                    (eraseActive active (args i)))
              apply congrArg (Term.app (.plain f))
              funext i
              exact ih i

/-- A stage projection is idempotent even when it leaves inactive
    internal colours intact. -/
theorem eraseActive_idempotent {σ : Signature}
    (active : Nat → Bool) (t : Term σ) :
    eraseActive active (eraseActive active t) = eraseActive active t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f =>
          change
            Term.app (.plain f)
              (fun i => eraseActive active (eraseActive active (args i))) =
            Term.app (.plain f)
              (fun i => eraseActive active (args i))
          apply congrArg (Term.app (.plain f))
          funext i
          exact ih i
      | colour p f h =>
          cases ha : active f with
          | false =>
              simp only [Term.eraseActive, Head.eraseActive, ha, Term.subst]
              change
                Term.app (.colour p f h)
                  (fun i => eraseActive active (eraseActive active (args i))) =
                Term.app (.colour p f h)
                  (fun i => eraseActive active (args i))
              apply congrArg (Term.app (.colour p f h))
              funext i
              exact ih i
          | true =>
              simp only [Term.eraseActive, Head.eraseActive, ha, Term.subst]
              change
                Term.app (.plain f)
                  (fun i => eraseActive active (eraseActive active (args i))) =
                Term.app (.plain f)
                  (fun i => eraseActive active (args i))
              apply congrArg (Term.app (.plain f))
              funext i
              exact ih i

/-- Every substitution with already stage-normal images commutes with
    stage projection. This is an exact condition on the *images*, not
    on whether the source term happens to be objective. -/
theorem eraseActive_subst_of_fixed_images {σ : Signature}
    (active : Nat → Bool) (θ : Nat → Term σ) (t : Term σ)
    (hθ : ∀ x, eraseActive active (θ x) = θ x) :
    eraseActive active (subst θ t) =
      subst θ (eraseActive active t) := by
  rw [eraseActive_subst]
  have heq : (fun x => eraseActive active (θ x)) = θ := by
    funext x
    exact hθ x
  rw [heq]

end Term
end TranscendentalSyntax.SourceStellar
