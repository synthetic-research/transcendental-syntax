import TranscendentalSyntax.FiniteModel.Residual

/-! The surviving ray positions retain occurrence identities. -/

namespace TranscendentalSyntax
namespace ResidualExamples

private def plus : Ray Nat :=
  { color := 0, positive := true, address := Term.var 0 }

private def minus : Ray Nat :=
  { color := 0, positive := false, address := Term.atom 2 }

private def catalog : List (Star Nat) := [[plus], [minus]]

private def root : OccurrenceDiagram :=
  { instances := [0], wiring := [] }

private def cut : OccurrenceDiagram :=
  { instances := [0, 1],
    wiring := [{ left := ⟨0, 0⟩, right := ⟨1, 0⟩ }] }

theorem root_residual :
    OccurrenceResidual.residualWith catalog root (fun _ => Term.var) =
      [(⟨0, 0⟩, plus)] := by decide

theorem cut_no_residual :
    OccurrenceResidual.residualWith catalog cut
      (fun _ _ => Term.atom 2) = [] := by decide

end ResidualExamples
end TranscendentalSyntax
