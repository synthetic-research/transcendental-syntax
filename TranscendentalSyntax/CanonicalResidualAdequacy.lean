import TranscendentalSyntax.CanonicalFiniteResidual

/-!
# Study 21 — Adequacy of the finite canonical residual class

For a well-formed finite stellar link diagram, the executable
principal residual class is present exactly when the diagram is
jointly correct. The absent outcome is therefore a genuine semantic
refutation, not a timeout or an arbitrary choice of MGU.

This theorem concerns the restricted free first-order equation
semantics and the quotient by mutual instantiation. It is not full
Eng–Seiller stellar actualisation or execution-witness adequacy.
-/

namespace TranscendentalSyntax
namespace CanonicalResidualAdequacy

open ScopedUnification
open ResidualInstanceQuotient CanonicalFiniteResidual

variable {Symbol : Type}

/-- For valid finite link equations, producing the principal residual
    class is logically equivalent to joint stellar correctness. -/
theorem actualise_some_iff_jointlyCorrect [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    (∃ output : ResidualClass Symbol,
      actualise catalog d = some output) ↔
        JointlyCorrect catalog d := by
  constructor
  · rintro ⟨output, houtput⟩
    unfold actualise at houtput
    cases hrun : TotalExecutableUnifier.solve
        (constraints catalog d) with
    | solved mu cert =>
        have hs := (finite_diagram_principal_of_derivation
          catalog d hwell mu cert).1
        exact (ResidualCorrespondence.jointlyCorrect_iff_exists_solves
          catalog d).mpr ⟨_, hs⟩
    | impossible refutation =>
        simp [hrun] at houtput
  · intro hj
    obtain ⟨sigma, hsigma⟩ :=
      (jointlyCorrect_iff_finite_solvable catalog d hwell).mp hj
    unfold actualise
    cases hrun : TotalExecutableUnifier.solve
        (constraints catalog d) with
    | solved mu cert =>
        exact ⟨_, rfl⟩
    | impossible refutation =>
        exact False.elim (refutation sigma hsigma)

/-- The absence of an actualised residual class is precisely
    the failure of joint correctness for well-formed links. -/
theorem actualise_none_iff_not_jointlyCorrect [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    actualise catalog d = none ↔ ¬ JointlyCorrect catalog d := by
  constructor
  · intro hn hj
    obtain ⟨output, hs⟩ :=
      (actualise_some_iff_jointlyCorrect catalog d hwell).mpr hj
    rw [hn] at hs
    cases hs
  · intro hnot
    cases hresult : actualise catalog d with
    | none => rfl
    | some output =>
        exact False.elim (hnot
          ((actualise_some_iff_jointlyCorrect catalog d hwell).mp
            ⟨output, hresult⟩))

end CanonicalResidualAdequacy
end TranscendentalSyntax
