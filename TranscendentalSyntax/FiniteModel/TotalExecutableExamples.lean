import TranscendentalSyntax.FiniteModel.TotalExecutableResults

/-!
# Study 21 — Executable fuel-free unification regression tests

These examples are deliberately evaluated, not merely elaborated: CI
must run the actual no-fuel implementation on representative inputs.
-/

namespace TranscendentalSyntax
namespace TotalExecutableExamples

open FiniteUnification TotalExecutableResults

private def empty : List (Equation Nat) := []
private def simple : List (Equation Nat) :=
  [(.var 0,.atom 4)]
private def clash : List (Equation Nat) :=
  [(.atom 4,.atom 5)]
private def recursive : List (Equation Nat) :=
  [(.var 0,.pair (.var 0) (.atom 7))]
private def pairSystem : List (Equation Nat) :=
  [(.pair (.var 0) (.atom 7),.pair (.atom 4) (.atom 7))]
private def inconsistent : List (Equation Nat) :=
  [(.var 0,.atom 4),(.var 0,.atom 5)]

#eval status empty
#eval status simple
#eval status clash
#eval status recursive
#eval status pairSystem
#eval status inconsistent
#eval sample simple 3
#eval sample pairSystem 3

end TotalExecutableExamples
end TranscendentalSyntax
