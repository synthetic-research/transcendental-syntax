import TranscendentalSyntax.FiniteModel.TotalStellarUnification

/-!
# Study 21 — Mutual-instance invariance of principal stellar residuals

Two principal unifiers of the same finite link-equation system factor
through one another. Therefore their indexed residual observations
mutually instantiate, using one shared substitution in each direction.

This theorem does NOT assert literal equality, alpha-equivalence by a
permutation, or equality of the order and multiplicity of execution
witnesses. All port identities remain explicit in both directions.
-/

namespace TranscendentalSyntax
namespace PrincipalActualisation

open FiniteUnification ScopedUnification ResidualCorrespondence

variable {Symbol : Type}

/-- Each principal solution factors through the other. -/
theorem principal_mutual_factors
    (eqs : List (Equation Symbol))
    (μ ν : Nat → Term Symbol)
    (hμ : Principal eqs μ) (hν : Principal eqs ν) :
    ∃ θ ψ : Nat → Term Symbol,
      (∀ x, ν x = Term.subst θ (μ x)) ∧
      (∀ x, μ x = Term.subst ψ (ν x)) := by
  obtain ⟨θ, hθ⟩ := hμ.2 ν hν.1
  obtain ⟨ψ, hψ⟩ := hν.2 μ hμ.1
  exact ⟨θ, ψ, hθ, hψ⟩

/-- At all free ports, principal residuals are mutual instances.
    Both factors are chosen once for the entire diagram. -/
theorem principal_residual_mutual_instances
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    ∃ θ ψ : Nat → Term Symbol,
      (∀ p r,
        FreeRayAt catalog d (fun occ x => ν (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => μ (encode occ x)) p q ∧
          r = {q with address := Term.subst θ q.address}) ∧
      (∀ p r,
        FreeRayAt catalog d (fun occ x => μ (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => ν (encode occ x)) p q ∧
          r = {q with address := Term.subst ψ q.address}) := by
  obtain ⟨θ, ψ, hθ, hψ⟩ :=
    principal_mutual_factors (constraints catalog d) μ ν hμ hν
  refine ⟨θ, ψ, ?_, ?_⟩
  · intro p r hr
    exact PrincipalResidual.free_ray_factor_at
      catalog d μ (fun occ x => ν (encode occ x)) θ
      (fun occ x => hθ (encode occ x)) p r hr
  · intro p r hr
    exact PrincipalResidual.free_ray_factor_at
      catalog d ν (fun occ x => μ (encode occ x)) ψ
      (fun occ x => hψ (encode occ x)) p r hr

/-- Two independent proof-certified successful derivations have
    mutually instantiable residual observations at the same ports. -/
theorem derivations_residual_mutual_instances
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Derivation (constraints catalog d) μ)
    (hν : Derivation (constraints catalog d) ν) :
    ∃ θ ψ : Nat → Term Symbol,
      (∀ p r,
        FreeRayAt catalog d (fun occ x => ν (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => μ (encode occ x)) p q ∧
          r = {q with address := Term.subst θ q.address}) ∧
      (∀ p r,
        FreeRayAt catalog d (fun occ x => μ (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => ν (encode occ x)) p q ∧
          r = {q with address := Term.subst ψ q.address}) := by
  exact principal_residual_mutual_instances catalog d μ ν
    (Derivation.principal hμ) (Derivation.principal hν)

/-- The fuel-free solver's principal output agrees, in the mutual-
    instance sense, with any independently certified principal output.
    The impossible branch is contradictory when a derivation exists. -/
theorem executable_residual_mutual_instances
    [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ν : Nat → Term Symbol)
    (hν : Derivation (constraints catalog d) ν) :
    match TotalExecutableUnifier.solve (constraints catalog d) with
    | .solved μ _ =>
        ∃ θ ψ : Nat → Term Symbol,
          (∀ p r,
            FreeRayAt catalog d
              (fun occ x => ν (encode occ x)) p r →
            ∃ q,
              FreeRayAt catalog d
                (fun occ x => μ (encode occ x)) p q ∧
              r = {q with address := Term.subst θ q.address}) ∧
          (∀ p r,
            FreeRayAt catalog d
              (fun occ x => μ (encode occ x)) p r →
            ∃ q,
              FreeRayAt catalog d
                (fun occ x => ν (encode occ x)) p q ∧
              r = {q with address := Term.subst ψ q.address})
    | .impossible _ => False := by
  cases hrun : TotalExecutableUnifier.solve (constraints catalog d) with
  | solved μ cert =>
      exact derivations_residual_mutual_instances
        catalog d μ ν cert hν
  | impossible refutation =>
      exact refutation ν (Derivation.principal hν).1

end PrincipalActualisation
end TranscendentalSyntax
