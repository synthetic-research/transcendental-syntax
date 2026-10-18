import TranscendentalSyntax.FiniteModel.ScopedUnification

/-!
# Study 21 — Principal residuals are universal by one common factor

Given a successful finite occurrence-scoped unification derivation, every
other link-satisfying occurrence-local substitution factors through the
principal one. This file applies *that same factor* to every surviving ray.

The resulting theorem is about indexed, instantiated residual observations
(`FreeRayAt`), not an MGU search algorithm, output-list canonicalisation,
an alpha-equivalence quotient, or execution-witness multiplicities.
-/

namespace TranscendentalSyntax
namespace PrincipalResidual

open ScopedUnification ResidualCorrespondence

/-- Under a common factorization of occurrence-local environments, an
    instantiated surviving ray is the corresponding principal residual ray
    further instantiated by the same global factor. -/
theorem free_ray_factor_at {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ : Nat → Term Symbol)
    (ρ : Nat → Nat → Term Symbol)
    (θ : Nat → Term Symbol)
    (hfactor : ∀ occ x,
      ρ occ x = Term.subst θ (μ (encode occ x)))
    (p : Port) (r : Ray Symbol)
    (hfree : FreeRayAt catalog d ρ p r) :
    ∃ principalRay : Ray Symbol,
      FreeRayAt catalog d (fun occ x => μ (encode occ x))
        p principalRay ∧
      r = {principalRay with
        address := Term.subst θ principalRay.address} := by
  obtain ⟨hfreePort, raw, hraw, hr⟩ := hfree
  let principalRay : Ray Symbol :=
    {raw with address :=
      Term.subst (fun x => μ (encode p.occurrence x)) raw.address}
  refine ⟨principalRay, ⟨hfreePort, raw, hraw, rfl⟩, ?_⟩
  have hlocal : ρ p.occurrence =
      fun x => Term.subst θ (μ (encode p.occurrence x)) :=
    funext (hfactor p.occurrence)
  have hterm :
      Term.subst (ρ p.occurrence) raw.address =
        Term.subst θ
          (Term.subst (fun x => μ (encode p.occurrence x))
            raw.address) := by
    calc
      Term.subst (ρ p.occurrence) raw.address =
          Term.subst (fun x =>
            Term.subst θ (μ (encode p.occurrence x))) raw.address := by
              rw [hlocal]
      _ = Term.subst θ
            (Term.subst (fun x => μ (encode p.occurrence x))
              raw.address) :=
        (Term.subst_comp (fun x => μ (encode p.occurrence x))
          θ raw.address).symm
  calc
    r = {raw with address :=
          Term.subst (ρ p.occurrence) raw.address} := hr
    _ = {principalRay with
          address := Term.subst θ principalRay.address} := by
      cases raw with
      | mk color positive address =>
          simpa [principalRay] using
            congrArg (fun t => Ray.mk color positive t) hterm

/-- A certified principal unifier provides a *single shared* factor
    substitution for the entire indexed residual profile of every other
    global solution. All free ports are retained as distinct observations,
    even if their resulting rays happen to have identical address terms. -/
theorem finite_diagram_principal_residual_profile {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d)
    (μ : Nat → Term Symbol)
    (h : FiniteUnification.Derivation (constraints catalog d) μ) :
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
              address := Term.subst θ principalRay.address})) := by
  obtain ⟨hsolves, hprincipal⟩ :=
    finite_diagram_principal_of_derivation catalog d hwell μ h
  refine ⟨hsolves, ?_⟩
  intro ρ hρ
  obtain ⟨θ, hθ⟩ := hprincipal ρ hρ
  refine ⟨θ,hθ,?_⟩
  intro p r hfree
  exact free_ray_factor_at catalog d μ ρ θ hθ p r hfree

end PrincipalResidual
end TranscendentalSyntax
