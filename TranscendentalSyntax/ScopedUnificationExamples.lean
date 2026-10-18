import TranscendentalSyntax.PrincipalResidual

/-!
# Study 21 — Two independent copies of one local variable

A concrete fixture with two occurrences that both own a local variable
numbered zero. One occurrence must match atom 4; the other must match
atom 5. The equation compilation gives them different global variables,
and a finite elimination derivation constructs a principal solution.

Without occurrence-indexed freshness these would be the inconsistent
equations `X_0 = 4` and `X_0 = 5`.
-/

namespace TranscendentalSyntax
namespace ScopedUnificationExamples

private def plus : Ray Nat :=
  { color := 0, positive := true, address := .var 0 }

private def minusFour : Ray Nat :=
  { color := 0, positive := false, address := .atom 4 }

private def minusFive : Ray Nat :=
  { color := 0, positive := false, address := .atom 5 }

private def catalog : List (Star Nat) :=
  [[plus], [minusFour], [plus], [minusFive]]

private def diagram : OccurrenceDiagram :=
  { instances := [0,1,2,3]
    wiring := [
      { left := ⟨0,0⟩, right := ⟨1,0⟩ },
      { left := ⟨2,0⟩, right := ⟨3,0⟩ }
    ] }

/-- Distinct occurrences of local variable zero have different
    global first-order variable identities. -/
theorem distinct_local_variables :
    ScopedUnification.encode 0 0 ≠ ScopedUnification.encode 2 0 := by
  decide

/-- The constraints really preserve both variables, rather than
    collapsing the two links onto the same unification variable. -/
theorem compiled_constraints :
    ScopedUnification.constraints catalog diagram =
      [((Term.var 0 : Term Nat), Term.atom 4),
       (Term.var 3, Term.atom 5)] := by
  decide

theorem wellformed :
    ScopedUnification.WellFormedLinks catalog diagram := by
  intro e he
  simp only [diagram, List.mem_cons, List.mem_singleton] at he
  rcases he with h | h
  · subst e
    exact ⟨plus, minusFour, rfl, rfl, rfl, by decide⟩
  · subst e
    exact ⟨plus, minusFive, rfl, rfl, rfl, by decide⟩

private def principal : Nat → Term Nat :=
  FiniteUnification.compose (Term.single 0 (.atom 4))
    (FiniteUnification.compose (Term.single 3 (.atom 5)) Term.var)

/-- This actual finite derivation solves both constraints by distinct
    assignments and is covered by the general principality theorem. -/
theorem principal_derivation :
    FiniteUnification.Derivation
      (ScopedUnification.constraints catalog diagram) principal := by
  have hsecond : FiniteUnification.Derivation
      [((Term.var 3 : Term Nat), .atom 5)]
      (FiniteUnification.compose (Term.single 3 (.atom 5)) Term.var) := by
    apply FiniteUnification.Derivation.eliminate 3 (.atom 5)
      (by trivial)
    change FiniteUnification.Derivation [] Term.var
    exact FiniteUnification.Derivation.empty
  have hfirst : FiniteUnification.Derivation
      [((Term.var 0 : Term Nat), .atom 4),(.var 3,.atom 5)]
      (FiniteUnification.compose (Term.single 0 (.atom 4))
        (FiniteUnification.compose (Term.single 3 (.atom 5)) Term.var)) := by
    apply FiniteUnification.Derivation.eliminate 0 (.atom 4)
      (by trivial)
    change FiniteUnification.Derivation
      [((Term.var 3 : Term Nat),.atom 5)]
      (FiniteUnification.compose (Term.single 3 (.atom 5)) Term.var)
    exact hsecond
  simpa [compiled_constraints,principal] using hfirst

theorem jointly_correct : JointlyCorrect catalog diagram := by
  obtain ⟨hsolves, _⟩ :=
    ScopedUnification.finite_diagram_principal_of_derivation
      catalog diagram wellformed principal principal_derivation
  exact (ResidualCorrespondence.jointlyCorrect_iff_exists_solves
    catalog diagram).mpr
      ⟨(fun occ x => principal (ScopedUnification.encode occ x)),hsolves⟩

end ScopedUnificationExamples
end TranscendentalSyntax
