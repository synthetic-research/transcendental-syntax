import TranscendentalSyntax.FiniteModel.Occurrence

/-!
# Regression: a correct but unsaturated recursive relay

Study 20's one-template relay already has a potential fresh
interaction. Empty joint constraints are correct, but structural
saturation is absent. This tests the distinction in the Lean model;
it does not claim to formalise the entire nontermination example.
-/

namespace TranscendentalSyntax
namespace OccurrenceExamples

private def negRay : Ray Nat :=
  { color := 0, positive := false, address := Term.var 0 }

private def posRay : Ray Nat :=
  { color := 0, positive := true,
    address := Term.pair (Term.atom 1) (Term.var 0) }

private def relay : Star Nat := [negRay, posRay]
private def catalog : List (Star Nat) := [relay]

private def root : OccurrenceDiagram :=
  { instances := [0], wiring := [] }

/-- There is a potential partner in the reusable source template.
    The two template instances have independent variable substitutions. -/
theorem relay_has_frontier : HasFrontier catalog root := by
  refine ⟨{ occurrence := 0, ray := 0 },
    { occurrence := 0, ray := 1 }, 0, ?_, ?_, ?_⟩
  · rfl
  · simp [OccurrenceDiagram.Free, OccurrenceDiagram.Used, root]
  · refine ⟨negRay, posRay,
      (fun _ => Term.pair (Term.atom 1) (Term.atom 0)),
      (fun _ => Term.atom 0), ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · decide
    · rfl

theorem relay_root_correct : JointlyCorrect catalog root := by
  apply empty_wiring_correct catalog root
  rfl

theorem relay_root_not_saturated :
    ¬ StructurallySaturated catalog root := by
  intro hsat
  exact ((saturated_iff_no_frontier catalog root).mp hsat) relay_has_frontier

end OccurrenceExamples
end TranscendentalSyntax
