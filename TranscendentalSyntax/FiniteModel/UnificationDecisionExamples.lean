import TranscendentalSyntax.FiniteModel.StellarUnificationDecision

/-!
# Study 21 — Executable decision regression tests

Examples cover success, genuine contradiction, and exhaustion distinctly.
These are executable tests of the decision status; mathematical evidence
for each decided status is provided by the dependent Outcome constructors.
-/

namespace TranscendentalSyntax
namespace UnificationDecisionExamples

open UnificationDecision
open FiniteUnification

private def simple : List (Equation Nat) :=
  [(.var 0, .atom 4)]

private def mismatch : List (Equation Nat) :=
  [(.atom 4, .atom 5)]

private def recursive : List (Equation Nat) :=
  [(.var 0, .pair (.var 0) (.atom 5))]

private def pairSystem : List (Equation Nat) :=
  [(.pair (.var 0) (.atom 7),
    .pair (.atom 4) (.atom 7))]

private def twoConstraints : List (Equation Nat) :=
  [(.var 0, .atom 4), (.var 0, .atom 5)]

theorem empty_is_solved :
    check 1 ([] : List (Equation Nat)) = .success := by decide

theorem zero_fuel_is_inconclusive :
    check 0 ([] : List (Equation Nat)) = .outOfFuel := by decide

theorem simple_needs_more_fuel :
    check 1 simple = .outOfFuel := by decide

theorem simple_succeeds :
    check 2 simple = .success := by decide

theorem mismatch_is_refuted :
    check 1 mismatch = .unsatisfiable := by decide

theorem recursive_occurs_check_is_refuted :
    check 1 recursive = .unsatisfiable := by decide

theorem pair_decomposition_succeeds :
    check 5 pairSystem = .success := by decide

theorem two_equations_for_same_variable_are_refuted :
    check 3 twoConstraints = .unsatisfiable := by decide

end UnificationDecisionExamples
end TranscendentalSyntax
