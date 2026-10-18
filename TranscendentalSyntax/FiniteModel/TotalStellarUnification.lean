import TranscendentalSyntax.FiniteModel.TotalExecutableResults
import TranscendentalSyntax.FiniteModel.PrincipalResidual

/-!
# Study 21 — Fuel-free decisions for stellar equations

The finite total unifier is applied to the occurrence-scoped equations
of a stellar diagram. Semantics require well-formed links.
-/

namespace TranscendentalSyntax
namespace TotalStellarUnification

open ScopedUnification ResidualCorrespondence

def check {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    TotalExecutableResults.Status :=
  TotalExecutableResults.status (constraints catalog d)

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
