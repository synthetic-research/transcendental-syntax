import TranscendentalSyntax.PrefixOnlyDuality
import TranscendentalSyntax.Fusion

/-!
# Principal solutions of colour-erased equation families are plain-valued

Source: Eng–Seiller 2022 Definitions 2.21–2.23 use first-order
underlying equations, whose terms have only plain heads.

The theorem below does NOT assert existence of a principal unifier
without a unification procedure. It proves that ANY principal solution
to a *plain* indexed equation family is necessarily plain-valued,
even if it was specified in the ambient language that permits
internal signed colour constructors. This closes the distinct
"chosen MGU might introduce coloured substitutions" loophole.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Erase every signed head, including internal signed heads. -/
def ScopedTerm.eraseColours {σ : Signature} {ι : Type} :
    ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v x
  | .app head args =>
      .app (.plain head.underlying)
        (fun i => eraseColours (args i))

/-- Scoped first-order term with no signed head at ANY depth. -/
inductive PlainScopedTerm {σ : Signature} {ι : Type} :
    ScopedTerm σ ι → Prop where
  | var (v : ι) (x : Nat) :
      PlainScopedTerm (.var v x)
  | app (f : Nat) (args : Fin (σ.arity f) → ScopedTerm σ ι)
      (h : ∀ i, PlainScopedTerm (args i)) :
      PlainScopedTerm (.app (.plain f) args)

theorem ScopedTerm.eraseColours_plain {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    PlainScopedTerm (ScopedTerm.eraseColours t) := by
  induction t with
  | var v x => exact .var v x
  | app head args ih =>
      exact .app head.underlying
        (fun i => eraseColours (args i)) (fun i => ih i)

theorem PlainScopedTerm.eraseColours_eq {σ : Signature} {ι : Type}
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t) :
    ScopedTerm.eraseColours t = t := by
  induction h with
  | var v x => rfl
  | app f args h ih =>
      change ScopedTerm.app (.plain f)
          (fun i => ScopedTerm.eraseColours (args i)) =
        ScopedTerm.app (.plain f) args
      apply congrArg (ScopedTerm.app (.plain f))
      funext i
      exact ih i

/-- Substitution cannot remove an existing signed head constructor,
even if the substituted variables themselves contain signed heads. -/
theorem PlainScopedTerm.of_subst
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι)
    (h : PlainScopedTerm (ScopedTerm.subst θ t)) :
    PlainScopedTerm t := by
  induction t with
  | var v x => exact .var v x
  | app head args ih =>
      cases head with
      | plain f =>
          have hh : ∀ i, PlainScopedTerm
              (ScopedTerm.subst θ (args i)) := by
            cases h with
            | app _ _ hx => exact hx
          exact .app f args (fun i => ih i (hh i))
      | colour pol f hc =>
          cases h

/-- Erasure commutes with any substitution, when BOTH input terms and
substituted variable values are erased. -/
theorem ScopedTerm.eraseColours_subst
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.eraseColours (ScopedTerm.subst θ t) =
    ScopedTerm.subst
      (fun v x => ScopedTerm.eraseColours (θ v x))
      (ScopedTerm.eraseColours t) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.eraseColours
            (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst
            (fun v x => ScopedTerm.eraseColours (θ v x))
            (ScopedTerm.eraseColours (args i)))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- Every solution of an entirely plain equation family can be
erased to a PLAIN solution; no additional unification hypothesis. -/
theorem ScopedEquation.erase_solution_plain
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι)
    (hP : ∀ e, PlainScopedTerm (P e).lhs ∧
      PlainScopedTerm (P e).rhs)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ e, ScopedEquation.Satisfied θ (P e)) :
    ∀ e, ScopedEquation.Satisfied
      (fun v x => ScopedTerm.eraseColours (θ v x))
      (P e) := by
  intro e
  have eq := congrArg ScopedTerm.eraseColours (hθ e)
  change ScopedTerm.eraseColours
      (ScopedTerm.subst θ (P e).lhs) =
    ScopedTerm.eraseColours
      (ScopedTerm.subst θ (P e).rhs) at eq
  rw [ScopedTerm.eraseColours_subst,
      ScopedTerm.eraseColours_subst,
      (hP e).1.eraseColours_eq,
      (hP e).2.eraseColours_eq] at eq
  exact eq

/-- Core new result: an MGU for a plain equation FAMILY cannot
introduce signed colours, including into otherwise unconstrained
variable images. Proof uses its universal factorization property. -/
theorem ScopedEquation.PrincipalFamilySolution.plain_substitution
    {σ : Signature} {ι κ : Type}
    {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P)
    (hP : ∀ e, PlainScopedTerm (P e).lhs ∧
      PlainScopedTerm (P e).rhs) :
    ∀ v x, PlainScopedTerm (u.substitution v x) := by
  let η : ι → Nat → ScopedTerm σ ι :=
    fun v x => ScopedTerm.eraseColours (u.substitution v x)
  have hη : ∀ e, ScopedEquation.Satisfied η (P e) :=
    ScopedEquation.erase_solution_plain P hP u.substitution u.solves
  obtain ⟨μ, hfactor⟩ := u.principal η hη
  intro v x
  have hp : PlainScopedTerm (η v x) :=
    ScopedTerm.eraseColours_plain (u.substitution v x)
  rw [hfactor v x] at hp
  exact PlainScopedTerm.of_subst μ (u.substitution v x) hp

end TranscendentalSyntax.SourceStellar
