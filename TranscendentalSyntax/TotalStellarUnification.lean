import TranscendentalSyntax.TotalExecutableResults
import TranscendentalSyntax.PrincipalResidual
import TranscendentalSyntax.StellarValidation

/-!
# Study 21 — Fuel-free decisions for stellar equations

The finite total unifier is applied to the occurrence-scoped equations
of a stellar diagram. Semantics require well-formed links.
-/

namespace TranscendentalSyntax
namespace TotalStellarUnification

open ScopedUnification ResidualCorrespondence

/-! The raw finite equation solver is intentionally separate from
stellar validation. An invalid link is never reported as solved. -/
inductive CheckedStatus where
  | invalid
  | solved
  | impossible
  deriving DecidableEq, Repr

def check {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    CheckedStatus :=
  match StellarValidation.decideValid catalog d with
  | .isFalse _ => .invalid
  | .isTrue _ =>
      match TotalExecutableUnifier.solve (constraints catalog d) with
      | .solved _ _ => .solved
      | .impossible _ => .impossible

/-- Soundness of every *reported* semantic outcome. Invalid input is
    deliberately not confused with unsatisfiability. -/
theorem check_sound {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    match check catalog d with
    | .invalid => True
    | .solved => JointlyCorrect catalog d
    | .impossible => ¬ JointlyCorrect catalog d := by
  unfold check
  cases hv : StellarValidation.decideValid catalog d with
  | isFalse _ =>
      simp [hv]
  | isTrue cert =>
      cases hs : TotalExecutableUnifier.solve (constraints catalog d) with
      | solved μ deriv =>
          have hsolves : FiniteUnification.Solves
              (constraints catalog d) μ :=
            (FiniteUnification.Derivation.principal deriv).1
          simpa [hv, hs] using
            (ScopedUnification.jointlyCorrect_iff_finite_solvable
              catalog d (StellarValidation.valid_wellFormed catalog d cert)).mpr ⟨μ, hsolves⟩
      | impossible refutation =>
          have hnot : ¬ JointlyCorrect catalog d := by
            intro hj
            obtain ⟨σ, hσ⟩ :=
              (ScopedUnification.jointlyCorrect_iff_finite_solvable
                catalog d (StellarValidation.valid_wellFormed catalog d cert)).mp hj
            exact refutation σ hσ
          simpa [hv, hs] using hnot

theorem sound {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    match TotalExecutableUnifier.solve (constraints catalog d) with
    | .solved μ _ =>
        Solves catalog d (fun occ x => μ (encode occ x)) ∧
        (∀ ρ : Nat → Nat → Term Symbol,
          Solves catalog d ρ →
          ∃ θ : Nat → Term Symbol,
            (∀ occ x, ρ occ x =
              Term.subst θ (μ (encode occ x))) ∧
            (∀ p r, FreeRayAt catalog d ρ p r →
              ∃ principalRay,
                FreeRayAt catalog d
                  (fun occ x => μ (encode occ x)) p principalRay ∧
                r = {principalRay with
                  address := Term.subst θ principalRay.address}))
    | .impossible _ => ¬ JointlyCorrect catalog d := by
  cases h : TotalExecutableUnifier.solve (constraints catalog d) with
  | solved μ cert =>
      exact PrincipalResidual.finite_diagram_principal_residual_profile
        catalog d hwell μ cert
  | impossible refutation =>
      intro hj
      obtain ⟨σ, hs⟩ :=
        (jointlyCorrect_iff_finite_solvable catalog d hwell).mp hj
      exact refutation σ hs

end TotalStellarUnification
end TranscendentalSyntax
