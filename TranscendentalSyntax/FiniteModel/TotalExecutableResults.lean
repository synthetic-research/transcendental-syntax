import TranscendentalSyntax.FiniteModel.TotalExecutableUnifier

/-!
# Study 21 — Certified total unification results and runtime samples

This module provides an executable status and makes the principal
substitution's first few entries visible for regression testing.
-/

namespace TranscendentalSyntax
namespace TotalExecutableResults

universe u
variable {Symbol : Type u}

open FiniteUnification TotalExecutableUnifier

theorem solve_sound [DecidableEq Symbol]
    (eqs : List (Equation Symbol)) :
    match solve eqs with
    | .solved μ _ => Principal eqs μ
    | .impossible _ => UnificationObstructions.Unsatisfiable eqs := by
  cases h : solve eqs with
  | solved μ cert => exact Derivation.principal cert
  | impossible refutation => exact refutation

inductive Status where
  | solved
  | impossible
  deriving DecidableEq, Repr

def status [DecidableEq Symbol] (eqs : List (Equation Symbol)) : Status :=
  match solve eqs with
  | .solved _ _ => .solved
  | .impossible _ => .impossible

def sample [DecidableEq Symbol]
    (eqs : List (Equation Symbol)) (count : Nat) :
    Option (List (Term Symbol)) :=
  match solve eqs with
  | .solved μ _ => some ((List.range count).map μ)
  | .impossible _ => none

end TotalExecutableResults
end TranscendentalSyntax
