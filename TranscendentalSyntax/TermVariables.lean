import TranscendentalSyntax.Syntax

/-!
# Variables and groundness of a term

Two predicates on the library's terms, for any signature, and three lemmas on the first:
- **Occurrence** (`Term.HasVar`): the variable `x` occurs in a term, at any depth, below plain
  and coloured heads alike.
- **Renaming** (`Term.HasVar.rename`): if `x` occurs in `t`, then `ρ x` occurs in
  `Term.rename ρ t`.
- **Colour erasure** (`Term.HasVar.of_underlying`): a variable of `Term.underlying t` occurs
  in `t`.
- **Agreement** (`Term.subst_congr_hasVar`): two substitutions that agree on every variable
  occurring in `t` give the same instance of `t`.
- **Groundness** (`Term.Ground`): no variable occurs anywhere in the term, including below
  coloured heads; colours and polarities are kept, not erased.

These five are the module's public interface; it has no other declarations.

**Hypotheses.** None beyond the signature `σ`: each statement holds for all terms, renamings
and substitutions. Equality is syntactic equality of terms.

**Sources.** The terms are ES2022's rays as `Syntax` defines them (Defs 2.1–2.2, colours as
heads), with `Syntax`'s `Term.rename`, `Term.underlying` and `Term.subst`. The two predicates
are the library's own: this module states no source result.

**Its place.** A supporting module (role S), with one import, `Syntax`. Its declarations were
moved here unchanged, with their names, statements and proofs: `Term.HasVar` and its three
lemmas from `PartialExecutionFragment` (#184), and `Term.Ground` from
`ContractionGroundValues` (#73). Both modules import this one. Later #58 (C3) promotion PRs,
Lemma U and R00's term category among them, use these names without either module's
imports. The move is PR G1 of the promotion package of review 32, planned in #58
(issuecomment-7236523004) and approved by review 33 (issuecomment-7236752909).

**Not claimed.** `Term.HasVar` is occurrence in one term: nothing here concerns variables
shared between rays or stars. `Term.Ground` is the structural notion. That a ground term is
fixed by every substitution is not stated here: `ScopedTerm.subst_ground`
(`ScopedGroundUnification`) states it for scoped terms, and on the localised stellar model's
signature `LocalisedStellar.ground_iff_forall_subst_eq` (`Experiments`) shows the two
notions agree.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- The variable `x` occurs in a term. -/
def Term.HasVar (x : Nat) : Term σ → Prop
  | .var y => y = x
  | .app _ args => ∃ i, Term.HasVar x (args i)

theorem Term.HasVar.rename (ρ : Nat → Nat) {x : Nat} {t : Term σ} (h : t.HasVar x) :
    (Term.rename ρ t).HasVar (ρ x) := by
  induction t with
  | var y =>
      change y = x at h
      subst h
      rfl
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩

/-- Colour erasure keeps the variables. -/
theorem Term.HasVar.of_underlying {x : Nat} {t : Term σ} (h : (Term.underlying t).HasVar x) :
    t.HasVar x := by
  induction t with
  | var y => exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩

/-- Substitutions that agree on the variables of a term agree on it. -/
theorem Term.subst_congr_hasVar (θ η : Nat → Term σ) {t : Term σ}
    (h : ∀ x, t.HasVar x → θ x = η x) : Term.subst θ t = Term.subst η t := by
  induction t with
  | var y => exact h y rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (args i)) =
        Term.app head (fun i => Term.subst η (args i))
      exact congrArg (Term.app head) (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

/-- A fully coloured source term has no variables anywhere, including
inside arguments under coloured constructors. -/
def Term.Ground {σ : Signature} : Term σ → Prop
  | .var _ => False
  | .app head args => ∀ i : Fin head.arity, Ground (args i)

end TranscendentalSyntax.SourceStellar
