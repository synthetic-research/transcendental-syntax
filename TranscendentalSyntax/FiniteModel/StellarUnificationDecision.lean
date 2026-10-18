import TranscendentalSyntax.FiniteModel.UnificationDecision
import TranscendentalSyntax.FiniteModel.PrincipalResidual

/-!
# Study 21 — Executable unification outcomes for stellar links

Success yields a principal scoped solution and universal residual factorisation.
Certified impossibility refutes joint correctness. Fuel exhaustion leaves
correctness undecided. All statements assume well-formed links.
-/

namespace TranscendentalSyntax
namespace StellarUnificationDecision

open ScopedUnification ResidualCorrespondence
open UnificationDecision

theorem decide_stellar_sound {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) (fuel : Nat) :
    match decideFuel fuel (constraints catalog d) with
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
                  (fun occ x => μ (encode occ x))
                  p principalRay ∧
                r = {principalRay with
                  address := Term.subst θ principalRay.address}))
    | .impossible _ => ¬ JointlyCorrect catalog d
    | .exhausted => True := by
  cases hrun : decideFuel fuel (constraints catalog d) with
  | solved μ cert =>
      exact PrincipalResidual.finite_diagram_principal_residual_profile
        catalog d hwell μ cert
  | impossible refutation =>
      intro hjc
      obtain ⟨σ,hs⟩ :=
        (jointlyCorrect_iff_finite_solvable catalog d hwell).mp hjc
      exact refutation σ hs
  | exhausted =>
      trivial

end StellarUnificationDecision
end TranscendentalSyntax
