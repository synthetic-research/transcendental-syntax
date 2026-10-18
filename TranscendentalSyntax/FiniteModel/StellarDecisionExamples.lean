import TranscendentalSyntax.FiniteModel.UnificationDecisionExamples

/-!
# Study 21 — An inconsistent but structurally well-formed stellar diagram

Two different rays in the SAME star occurrence share its local variable
zero. Linking them independently to distinct atoms forces that one
occurrence-local variable to equal both atoms. Unlike two different
occurrences, these two uses MUST share a global scoped variable.

The finite solver reports a certified refutation. The independent
semantic theorem proves that joint stellar correctness is impossible,
without treating the structural diagram itself as invalid.
-/

namespace TranscendentalSyntax
namespace StellarDecisionExamples

private def plus : Ray Nat :=
  { color := 0, positive := true, address := .var 0 }

private def minusFour : Ray Nat :=
  { color := 0, positive := false, address := .atom 4 }

private def minusFive : Ray Nat :=
  { color := 0, positive := false, address := .atom 5 }

private def catalog : List (Star Nat) :=
  [[plus,plus],[minusFour],[minusFive]]

private def diagram : OccurrenceDiagram :=
  { instances := [0,1,2],
    wiring := [
      { left := ⟨0,0⟩, right := ⟨1,0⟩ },
      { left := ⟨0,1⟩, right := ⟨2,0⟩ }
    ] }

theorem wellformed :
    ScopedUnification.WellFormedLinks catalog diagram := by
  intro edge he
  simp [diagram] at he
  rcases he with h | h
  · subst edge
    exact ⟨plus,minusFour,rfl,rfl,rfl,by decide⟩
  · subst edge
    exact ⟨plus,minusFive,rfl,rfl,rfl,by decide⟩

theorem compiled_constraints :
    ScopedUnification.constraints catalog diagram =
      [((Term.var 0 : Term Nat),Term.atom 4),
       (Term.var 0,Term.atom 5)] := by
  decide

theorem decision_refutes :
    UnificationDecision.check 3
      (ScopedUnification.constraints catalog diagram) =
        .unsatisfiable := by
  decide

/-- The two constraints refer to the SAME encoded local variable.
    Consequently there is no joint solution, despite valid opposite
    polarities and distinct endpoint ports. -/
theorem not_jointly_correct :
    ¬ JointlyCorrect catalog diagram := by
  intro hjc
  obtain ⟨ρ,hρ⟩ :=
    (ScopedUnification.jointlyCorrect_iff_finite_solvable
      catalog diagram wellformed).mp hjc
  have hconstraints :
      FiniteUnification.Solves
        [((Term.var 0 : Term Nat),Term.atom 4),
         (Term.var 0,Term.atom 5)] ρ := by
    simpa only [compiled_constraints] using hρ
  obtain ⟨hfirst, htail⟩ :=
    (FiniteUnification.solves_cons_iff
      (Term.var 0) (Term.atom 4) _ ρ).mp hconstraints
  have hsecond :=
    ((FiniteUnification.solves_cons_iff
      (Term.var 0) (Term.atom 5) [] ρ).mp htail).1
  have hclash : (Term.atom 4 : Term Nat) = Term.atom 5 := by
    simpa only [Term.subst_var,Term.subst_atom] using
      hfirst.symm.trans hsecond
  cases hclash

end StellarDecisionExamples
end TranscendentalSyntax
