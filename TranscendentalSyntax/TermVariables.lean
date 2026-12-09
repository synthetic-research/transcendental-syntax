import TranscendentalSyntax.Syntax

/-!
# Variables and groundness of a term

Two predicates on the library's terms, for any signature, with three lemmas on the first and
four on the second:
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
- **Groundness by occurrence** (`Term.ground_iff_forall_not_hasVar`): `t` is ground exactly
  when no variable occurs in it.
- **Ground terms are fixed** (`Term.subst_of_ground`): no substitution moves a ground term.
- **Ground substitutions** (`Term.ground_subst`): if every value of `α` is ground, then so is
  `Term.subst α t`, for every term `t`.
- **Ground before renaming** (`Term.Ground.of_rename`): if `Term.rename ρ t` is ground, then so
  is `t`, as renaming keeps every variable occurrence.

These nine are the module's public interface; it has no other declarations.

**Hypotheses.** None beyond the signature `σ` and those each statement names, for all terms,
renamings and substitutions: `t.HasVar x` in `Term.HasVar.rename`,
`(Term.underlying t).HasVar x` in `Term.HasVar.of_underlying`, agreement on the variables of `t`
(`∀ x, t.HasVar x → θ x = η x`) in `Term.subst_congr_hasVar`, `Term.Ground t` in
`Term.subst_of_ground`, `∀ x, Term.Ground (α x)` in `Term.ground_subst`, and
`Term.Ground (Term.rename ρ t)` in `Term.Ground.of_rename`. Equality is
syntactic equality of terms.

**Sources.** The terms are ES2022's rays as `Syntax` defines them (Defs 2.1–2.2, colours as
heads), with `Syntax`'s `Term.rename`, `Term.underlying` and `Term.subst`. The two predicates
are the library's own: this module states no source result.

**Its place.** A supporting module (role S), with one import, `Syntax`. Its first five
declarations were moved here unchanged, with their names, statements and proofs: `Term.HasVar`
and its three lemmas from `PartialExecutionFragment` (#184), and `Term.Ground` from
`ContractionGroundValues` (#73). Both modules import this one. Later #58 (C3) promotion PRs,
Lemma U and R00's term category among them, use these names without either module's
imports. The move is PR G1 of the promotion package of review 32, planned in #58
(issuecomment-7236523004) and approved by review 33 (issuecomment-7236752909).
`Term.Ground.of_rename` was moved here, unchanged, from `StagedExecution` by #58 record 7540818610.

Three of them are properties of syntax that came with Lemma U (`FreeTermLifts`, PR G2 of the
same package), proved from `Syntax` and this module alone:
- `Term.ground_iff_forall_not_hasVar` is new. It gives `Term.Ground` in the form that the
  research probes defined groundness, `∀ x, ¬ t.HasVar x`.
- `Term.subst_of_ground` is the Lemma U probe's (`Probe/FreeTermLifts.lean`), stated with
  `Term.Ground`. `Term.ground_subst` is the D2 probe's (`Probe/SeparationTerms.lean`),
  unchanged but for its namespace. Both probes are on `research/c3-r00-products` at 408998d.
- `Term.ground_subst` is kept beside the localised stellar model's `ground_subst`
  (`Experiments`), which states it for that model's signature only.

**Not claimed.** `Term.HasVar` is occurrence in one term: nothing here concerns variables
shared between rays or stars. `Term.Ground` is the structural notion. The converse of
`Term.subst_of_ground`, that a term fixed by every substitution is ground, is not stated here:
on the localised stellar model's signature, `LocalisedStellar.ground_iff_forall_subst_eq`
(`Experiments`) states both directions. For scoped terms, `ScopedTerm.subst_ground`
(`ScopedGroundUnification`) states that a ground term is fixed by every substitution.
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

/-- A source term is ground if it contains no variables anywhere, including
below coloured constructors. Groundness does not depend on the colouring: the definition
looks only at the variables, and treats plain and coloured heads alike. -/
def Term.Ground {σ : Signature} : Term σ → Prop
  | .var _ => False
  | .app head args => ∀ i : Fin head.arity, Ground (args i)

/-- A term is ground exactly when no variable occurs in it. -/
theorem Term.ground_iff_forall_not_hasVar {t : Term σ} :
    Term.Ground t ↔ ∀ x, ¬ t.HasVar x := by
  induction t with
  | var y =>
      constructor
      · intro h
        exact h.elim
      · intro h
        exact h y rfl
  | app head args ih =>
      constructor
      · rintro h x ⟨i, hx⟩
        exact (ih i).mp (h i) x hx
      · intro h i
        exact (ih i).mpr fun x hx => h x ⟨i, hx⟩

/-- A ground term is fixed by every substitution. -/
theorem Term.subst_of_ground {t : Term σ} (h : Term.Ground t) (θ : Nat → Term σ) :
    Term.subst θ t = t := by
  rw [Term.subst_congr_hasVar θ (fun x => .var x)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp h x))]
  exact Term.subst_var t

/-- A ground substitution grounds a term. -/
theorem Term.ground_subst {α : Nat → Term σ} (hα : ∀ x, Term.Ground (α x)) :
    ∀ t : Term σ, Term.Ground (Term.subst α t)
  | .var x => hα x
  | .app _ args => fun i => Term.ground_subst hα (args i)

/-- **A term whose renaming is ground is ground**: renaming keeps every variable occurrence. -/
theorem Term.Ground.of_rename {ρ : Nat → Nat} {t : Term σ} (h : Term.Ground (Term.rename ρ t)) :
    Term.Ground t :=
  Term.ground_iff_forall_not_hasVar.mpr fun x hx =>
    Term.ground_iff_forall_not_hasVar.mp h (ρ x) (hx.rename ρ)

end TranscendentalSyntax.SourceStellar
