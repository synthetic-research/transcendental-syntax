import TranscendentalSyntax.FiniteModel.ResidualListTransport

/-!
# Study 21 — MGU invariance of complete indexed residual lists

Any two principal unifiers of the same finite link equations produce
ordered residual lists which instantiate one another by one common
global substitution in each direction. This is stronger than
correspondence at an individual free port.

The ordered port sequence and its occurrence multiplicities are
literally unchanged. This does not establish variable-permutation
alpha-equivalence or multiplicity of distinct execution witnesses.
-/

namespace TranscendentalSyntax
namespace PrincipalResidualLists

open FiniteUnification ScopedUnification PrincipalActualisation
open ResidualListTransport

variable {Symbol : Type}

/-- Mutual principality yields mutual instantiation of the *whole*
    concrete ordered list by a common factor in each direction. -/
theorem principal_lists_mutual_instances
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    ∃ θ ψ : Nat → Term Symbol,
      OccurrenceResidual.residualWith catalog d
          (fun occ x => ν (encode occ x)) =
        instantiateList θ
          (OccurrenceResidual.residualWith catalog d
            (fun occ x => μ (encode occ x))) ∧
      OccurrenceResidual.residualWith catalog d
          (fun occ x => μ (encode occ x)) =
        instantiateList ψ
          (OccurrenceResidual.residualWith catalog d
            (fun occ x => ν (encode occ x))) := by
  obtain ⟨θ, ψ, hθ, hψ⟩ :=
    principal_mutual_factors (constraints catalog d) μ ν hμ hν
  refine ⟨θ, ψ, ?_, ?_⟩
  · have henv :
        (fun occ x => ν (encode occ x)) =
          (fun occ x => Term.subst θ (μ (encode occ x))) := by
      funext occ x
      exact hθ (encode occ x)
    rw [henv]
    exact residualWith_postcompose catalog d
      (fun occ x => μ (encode occ x)) θ
  · have henv :
        (fun occ x => μ (encode occ x)) =
          (fun occ x => Term.subst ψ (ν (encode occ x))) := by
      funext occ x
      exact hψ (encode occ x)
    rw [henv]
    exact residualWith_postcompose catalog d
      (fun occ x => ν (encode occ x)) ψ

/-- Even when instantiated ray values differ, the order and number
    of surviving indexed ports are exactly the same. -/
theorem principal_ports_equal
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => ν (encode occ x))).map Prod.fst =
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => μ (encode occ x))).map Prod.fst := by
  obtain ⟨θ, _, hθ, _⟩ :=
    principal_lists_mutual_instances catalog d μ ν hμ hν
  rw [hθ]
  exact instantiateList_ports θ _

theorem principal_lengths_equal
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => ν (encode occ x))).length =
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => μ (encode occ x))).length := by
  obtain ⟨θ, _, hθ, _⟩ :=
    principal_lists_mutual_instances catalog d μ ν hμ hν
  rw [hθ]
  exact instantiateList_length θ _

end PrincipalResidualLists
end TranscendentalSyntax
