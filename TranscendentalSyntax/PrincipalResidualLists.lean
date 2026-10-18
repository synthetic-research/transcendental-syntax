import TranscendentalSyntax.ResidualListTransport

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
    (mu nu : Nat → Term Symbol)
    (hmu : Principal (constraints catalog d) mu)
    (hnu : Principal (constraints catalog d) nu) :
    ∃ theta psi : Nat → Term Symbol,
      OccurrenceResidual.residualWith catalog d
          (fun occ x => nu (encode occ x)) =
        instantiateList theta
          (OccurrenceResidual.residualWith catalog d
            (fun occ x => mu (encode occ x))) ∧
      OccurrenceResidual.residualWith catalog d
          (fun occ x => mu (encode occ x)) =
        instantiateList psi
          (OccurrenceResidual.residualWith catalog d
            (fun occ x => nu (encode occ x))) := by
  obtain ⟨theta, psi, htheta, hpsi⟩ :=
    principal_mutual_factors (constraints catalog d) mu nu hmu hnu
  refine ⟨theta, psi, ?_, ?_⟩
  · have henv :
        (fun occ x => nu (encode occ x)) =
          (fun occ x => Term.subst theta (mu (encode occ x))) := by
      funext occ x
      exact htheta (encode occ x)
    rw [henv]
    exact residualWith_postcompose catalog d
      (fun occ x => mu (encode occ x)) theta
  · have henv :
        (fun occ x => mu (encode occ x)) =
          (fun occ x => Term.subst psi (nu (encode occ x))) := by
      funext occ x
      exact hpsi (encode occ x)
    rw [henv]
    exact residualWith_postcompose catalog d
      (fun occ x => nu (encode occ x)) psi

/-- Even when instantiated ray values differ, the order and number
    of surviving indexed ports are exactly the same. -/
theorem principal_ports_equal
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (mu nu : Nat → Term Symbol)
    (hmu : Principal (constraints catalog d) mu)
    (hnu : Principal (constraints catalog d) nu) :
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => nu (encode occ x))).map Prod.fst =
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => mu (encode occ x))).map Prod.fst := by
  obtain ⟨theta, _, htheta, _⟩ :=
    principal_lists_mutual_instances catalog d mu nu hmu hnu
  rw [htheta]
  exact instantiateList_ports theta _

theorem principal_lengths_equal
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (mu nu : Nat → Term Symbol)
    (hmu : Principal (constraints catalog d) mu)
    (hnu : Principal (constraints catalog d) nu) :
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => nu (encode occ x))).length =
    (OccurrenceResidual.residualWith catalog d
      (fun occ x => mu (encode occ x))).length := by
  obtain ⟨theta, _, htheta, _⟩ :=
    principal_lists_mutual_instances catalog d mu nu hmu hnu
  rw [htheta]
  exact instantiateList_length theta _

end PrincipalResidualLists
end TranscendentalSyntax
