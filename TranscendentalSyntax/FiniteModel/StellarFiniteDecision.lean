import TranscendentalSyntax.FiniteModel.UnificationFuel
import TranscendentalSyntax.FiniteModel.StellarUnificationDecision

/-!
# Study 21 — Eventual certified decisions for finite stellar diagrams

Finite occurrence-scoped stellar link equations have a total
mathematical classification, provided the links are well-formed.

The executable, fuelled unifier is shown to reach a decisive status
at *some* finite fuel. If it succeeds, its substitution is principal
and universally generates the indexed residual profile; if it fails,
the diagram is not jointly correct.

A closed-form executable fuel bound and full stellar execution
adequacy are not claimed.
-/

namespace TranscendentalSyntax
namespace StellarFiniteDecision

open FiniteUnification UnificationDecision
open ScopedUnification ResidualCorrespondence

/-- At some finite fuel the executable decision is no longer
    inconclusive, for the compiled constraints of ANY finite diagram. -/
theorem eventually_decisive {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    ∃ fuel : Nat,
      check fuel (constraints catalog d) ≠ Status.outOfFuel :=
  UnificationFuel.exists_decisive (constraints catalog d)

/-- Every well-formed finite stellar diagram has either a principal
    occurrence-scoped unifier explaining all of its residual observations,
    or a proof that it is not jointly correct. No distinction between
    different star occurrences is lost in the variable encoding. -/
theorem principal_residual_or_incorrect {Symbol : Type}
    [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    (∃ μ : Nat → Term Symbol,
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
                address := Term.subst θ principalRay.address}))) ∨
    ¬ JointlyCorrect catalog d := by
  obtain ⟨fuel,hfuel⟩ :=
    UnificationFuel.exists_decisive (constraints catalog d)
  unfold UnificationFuelLifting.Decisive
    UnificationDecision.check at hfuel
  cases hrun : decideFuel fuel (constraints catalog d) with
  | solved μ cert =>
      exact Or.inl ⟨μ,
        PrincipalResidual.finite_diagram_principal_residual_profile
          catalog d hwell μ cert⟩
  | impossible refutation =>
      exact Or.inr (by
        intro hj
        obtain ⟨σ,hσ⟩ :=
          (jointlyCorrect_iff_finite_solvable
            catalog d hwell).mp hj
        exact refutation σ hσ)
  | exhausted =>
      simp [status,hrun] at hfuel

end StellarFiniteDecision
end TranscendentalSyntax
