import TranscendentalSyntax.UnderlyingEquations

/-!
# Reify occurrence-scoped terms into genuine source syntax

Stellar source `Term σ` has Nat variables. The verified unification
theory deliberately uses `ScopedTerm σ ι`, whose variables are tagged
by the actual diagram occurrence. We may only project back to a
source term without silently identifying occurrences if the variable
names are injected into Nat.

The witness is kept explicit. In particular, this module does not
mistake a source-template index for the diagram occurrence index.
Reification preserves *all* constructors, including nested colours.
-/

namespace TranscendentalSyntax.SourceStellar

/-- An injective encoding of diagram-occurrence/local-name pairs into
the source's countable Nat variable supply. -/
structure ScopeCode (ι : Type) where
  encode : ι → Nat → Nat
  injective : ∀ {v w : ι} {x y : Nat},
    encode v x = encode w y → v = w ∧ x = y

/-- A completely source-local arithmetic injection for finite
diagram occurrences: occurrence `v : Fin n` and local variable
`x : Nat` are encoded as `n * x + v.val`.
No Mathlib or external countability assumptions are required. -/
def ScopeCode.forFin (n : Nat) : ScopeCode (Fin n) where
  encode := fun v x => n * x + v.val
  injective := by
    intro v w x y h
    have hh := congrArg (fun z : Nat => z % n) h
    have hv : v.val = w.val := by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt,
        Nat.mod_eq_of_lt w.isLt] using hh
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
    have hm : n * x = n * y := by
      rw [hv] at h
      exact Nat.add_right_cancel h
    exact ⟨Fin.ext hv, Nat.mul_left_cancel hn hm⟩

/-- Decoding for `ScopeCode.forFin n`, when there is an occurrence: the
code `k` names local variable `k / n` of occurrence `k % n`. -/
def ScopeCode.forFinDecode (n : Nat) (hn : 0 < n) (k : Nat) : Fin n × Nat :=
  (⟨k % n, Nat.mod_lt k hn⟩, k / n)

theorem ScopeCode.forFinDecode_encode (n : Nat) (hn : 0 < n) (v : Fin n)
    (x : Nat) :
    ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x) = (v, x) := by
  have hmod : (n * x + v.val) % n = v.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hdiv : (n * x + v.val) / n = x := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  exact Prod.ext (Fin.ext hmod) hdiv

/-- Genuine source term obtained by recoding each scoped variable
using the supplied injective name allocation. -/
def ScopedTerm.toSource {σ : Signature} {ι : Type}
    (code : ScopeCode ι) : ScopedTerm σ ι → Term σ
  | .var v x => .var (code.encode v x)
  | .app head args => .app head (fun i => toSource code (args i))

/-- Reification preserves the variable constructor and the exact
identity of both occurrence and original local variable name. -/
theorem ScopedTerm.toSource_var_injective
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    {v w : ι} {x y : Nat}
    (h : (ScopedTerm.var v x : ScopedTerm σ ι).toSource code =
      (ScopedTerm.var w y : ScopedTerm σ ι).toSource code) :
    v = w ∧ x = y := by
  have heq : code.encode v x = code.encode w y := by
    injection h with hh
  exact code.injective heq

/-- Reifying an original ray with an occurrence tag is simply
renaming all its Nat variables by that occurrence's injection.
In particular, colours and function symbols remain unchanged. -/
theorem ScopedTerm.toSource_fromTerm {σ : Signature} {ι : Type}
    (code : ScopeCode ι) (v : ι) (t : Term σ) :
    (ScopedTerm.fromTerm v t).toSource code =
      Term.rename (code.encode v) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head
        (fun i => (ScopedTerm.fromTerm v (args i)).toSource code) =
        Term.app head (fun i => Term.rename (code.encode v) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- Erase every colour, internal ones included, but retain all original
function symbols and every occurrence-scoped variable: the scoped form of
`Term.underlying`. -/
def ScopedTerm.underlying {σ : Signature} {ι : Type} :
    ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v x
  | .app head args =>
      .app (.plain head.underlying) (fun i => underlying (args i))

/-- Reification and colour erasure commute exactly, even for nested
colour symbols; thus source unification equations can be compared
with reified source syntax without a hidden colour convention. -/
theorem ScopedTerm.toSource_underlying {σ : Signature} {ι : Type}
    (code : ScopeCode ι) (t : ScopedTerm σ ι) :
    Term.underlying (t.toSource code) =
      (t.underlying).toSource code := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change Term.app (.plain head.underlying)
          (fun i => Term.underlying ((args i).toSource code)) =
        Term.app (.plain head.underlying)
          (fun i => ((args i).underlying).toSource code)
      apply congrArg (Term.app (.plain head.underlying))
      funext i
      exact ih i

/-- A substitution-composition equality proved in the scoped calculus
remains literally equal as Nat-variable source terms after recoding.
This does not by itself prove the substituted result is dual to a
different ray under the new source dependency graph. -/
theorem ScopedTerm.toSource_congr {σ : Signature} {ι : Type}
    (code : ScopeCode ι) {t u : ScopedTerm σ ι}
    (h : t = u) : t.toSource code = u.toSource code :=
  congrArg (ScopedTerm.toSource code) h

namespace SourceDualDescent

variable {σ : Signature}

/-- Re-encoding a substituted scoped copy is a plain substitution
instance of the original source term. -/
theorem toSource_subst_fromTerm {ι : Type} (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι) (v : ι) (u : Term σ) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm v u)).toSource code =
      Term.subst (fun x => (θ v x).toSource code) u := by
  induction u with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))).toSource code) =
        Term.app head (fun i => Term.subst (fun x => (θ v x).toSource code) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

end SourceDualDescent

end TranscendentalSyntax.SourceStellar
