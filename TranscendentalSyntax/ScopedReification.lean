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

/-- Countable occurrence-index types admit a collision-free source
variable assignment using the standard constructive Encodable pair
codec. This is not an arbitrary additional mathematical hypothesis. -/
def ScopeCode.ofEncodable (ι : Type) [Encodable ι] : ScopeCode ι where
  encode := fun v x => Encodable.encode (v, x)
  injective := by
    intro v w x y h
    have heq : (v, x) = (w, y) :=
      Encodable.encode_injective h
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Every finite vertex set has a concrete, provably injective
occurrence/local-variable coding into Nat. -/
def ScopeCode.forFin (n : Nat) : ScopeCode (Fin n) :=
  ScopeCode.ofEncodable (Fin n)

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

/-- Erase the selected colours but retain all original function
symbols and every occurrence-scoped variable. -/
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

end TranscendentalSyntax.SourceStellar
