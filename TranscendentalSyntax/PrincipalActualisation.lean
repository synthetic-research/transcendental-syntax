import TranscendentalSyntax.TotalStellarUnification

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
    (mu nu : Nat → Term Symbol)
    (hmu : Principal eqs mu) (hnu : Principal eqs nu) :
    ∃ theta psi : Nat → Term Symbol,
      (∀ x, nu x = Term.subst theta (mu x)) ∧
      (∀ x, mu x = Term.subst psi (nu x)) := by
  obtain ⟨theta, htheta⟩ := hmu.2 nu hnu.1
  obtain ⟨psi, hpsi⟩ := hnu.2 mu hmu.1
  exact ⟨theta, psi, htheta, hpsi⟩

/-- At all free ports, principal residuals are mutual instances.
    Both factors are chosen once for the entire diagram. -/
theorem principal_residual_mutual_instances
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (mu nu : Nat → Term Symbol)
    (hmu : Principal (constraints catalog d) mu)
    (hnu : Principal (constraints catalog d) nu) :
    ∃ theta psi : Nat → Term Symbol,
      (∀ p r,
        FreeRayAt catalog d (fun occ x => nu (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => mu (encode occ x)) p q ∧
          r = {q with address := Term.subst theta q.address}) ∧
      (∀ p r,
        FreeRayAt catalog d (fun occ x => mu (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => nu (encode occ x)) p q ∧
          r = {q with address := Term.subst psi q.address}) := by
  obtain ⟨theta, psi, htheta, hpsi⟩ :=
    principal_mutual_factors (constraints catalog d) mu nu hmu hnu
  refine ⟨theta, psi, ?_, ?_⟩
  · intro p r hr
    exact PrincipalResidual.free_ray_factor_at
      catalog d mu (fun occ x => nu (encode occ x)) theta
      (fun occ x => htheta (encode occ x)) p r hr
  · intro p r hr
    exact PrincipalResidual.free_ray_factor_at
      catalog d nu (fun occ x => mu (encode occ x)) psi
      (fun occ x => hpsi (encode occ x)) p r hr

/-- Two independent proof-certified successful derivations have
    mutually instantiable residual observations at the same ports. -/
theorem derivations_residual_mutual_instances
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (mu nu : Nat → Term Symbol)
    (hmu : Derivation (constraints catalog d) mu)
    (hnu : Derivation (constraints catalog d) nu) :
    ∃ theta psi : Nat → Term Symbol,
      (∀ p r,
        FreeRayAt catalog d (fun occ x => nu (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => mu (encode occ x)) p q ∧
          r = {q with address := Term.subst theta q.address}) ∧
      (∀ p r,
        FreeRayAt catalog d (fun occ x => mu (encode occ x)) p r →
        ∃ q,
          FreeRayAt catalog d
            (fun occ x => nu (encode occ x)) p q ∧
          r = {q with address := Term.subst psi q.address}) := by
  exact principal_residual_mutual_instances catalog d mu nu
    (Derivation.principal hmu) (Derivation.principal hnu)

/-- The fuel-free solver's principal output agrees, in the mutual-
    instance sense, with any independently certified principal output.
    The impossible branch is contradictory when a derivation exists. -/
theorem executable_residual_mutual_instances
    [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (nu : Nat → Term Symbol)
    (hnu : Derivation (constraints catalog d) nu) :
    match TotalExecutableUnifier.solve (constraints catalog d) with
    | .solved mu _ =>
        ∃ theta psi : Nat → Term Symbol,
          (∀ p r,
            FreeRayAt catalog d
              (fun occ x => nu (encode occ x)) p r →
            ∃ q,
              FreeRayAt catalog d
                (fun occ x => mu (encode occ x)) p q ∧
              r = {q with address := Term.subst theta q.address}) ∧
          (∀ p r,
            FreeRayAt catalog d
              (fun occ x => mu (encode occ x)) p r →
            ∃ q,
              FreeRayAt catalog d
                (fun occ x => nu (encode occ x)) p q ∧
              r = {q with address := Term.subst psi q.address})
    | .impossible _ => False := by
  cases hrun : TotalExecutableUnifier.solve (constraints catalog d) with
  | solved mu cert =>
      exact derivations_residual_mutual_instances
        catalog d mu nu cert hnu
  | impossible refutation =>
      exact refutation nu (Derivation.principal hnu).1

end PrincipalActualisation
end TranscendentalSyntax
