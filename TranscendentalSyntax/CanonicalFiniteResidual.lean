import TranscendentalSyntax.ResidualInstanceQuotient

/-!
# Study 21 — Executable principal residual class

The total first-order unifier chooses a representative MGU, actualises
the ordered indexed residual list, and returns its mutual-instance
equivalence class. For well-formed stellar links a negative result is
a certified failure of joint correctness.

This is an abstract first-order residual class, NOT yet canonical
stellar actualisation under alpha-renaming or execution witnesses.
-/

namespace TranscendentalSyntax
namespace CanonicalFiniteResidual

open FiniteUnification ScopedUnification
open ResidualInstanceQuotient

variable {Symbol : Type}

/-- Total finite computation of an MGU-independent residual class.
    The only non-output result is a certified unification failure. -/
def actualise [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Option (ResidualClass Symbol) :=
  match TotalExecutableUnifier.solve (constraints catalog d) with
  | .solved mu _ =>
      some (classOf (OccurrenceResidual.residualWith catalog d
        (fun occ x => mu (encode occ x))))
  | .impossible _ => none

/-- Every independently certified principal solution produces exactly
    the class returned by the executable algorithm. -/
theorem actualise_eq_of_principal [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (nu : Nat → Term Symbol)
    (hnu : Principal (constraints catalog d) nu) :
    actualise catalog d =
      some (classOf (OccurrenceResidual.residualWith catalog d
        (fun occ x => nu (encode occ x)))) := by
  unfold actualise
  cases hresult : TotalExecutableUnifier.solve
      (constraints catalog d) with
  | solved mu cert =>
      have hc := principal_class_invariant
        catalog d mu nu (Derivation.principal cert) hnu
      simpa only [hc]
  | impossible refutation =>
      exact False.elim (refutation nu hnu.1)

/-- A concrete successful derivation determines the abstract output
    independently of any choices made by the runtime unifier. -/
theorem actualise_eq_of_derivation [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (nu : Nat → Term Symbol)
    (hnu : Derivation (constraints catalog d) nu) :
    actualise catalog d =
      some (classOf (OccurrenceResidual.residualWith catalog d
        (fun occ x => nu (encode occ x)))) :=
  actualise_eq_of_principal catalog d nu (Derivation.principal hnu)

/-- A quotiented residual still exposes its precise ordered port list,
    including repeated observations at distinct indices. -/
def portProfile (r : ResidualClass Symbol) : List Port :=
  Quotient.lift (fun rs : List (Port × Ray Symbol) => rs.map Prod.fst)
    (by
      intro a b hab
      obtain ⟨theta, _, h, _⟩ := hab
      rw [h]
      exact (ResidualListTransport.instantiateList_ports theta a).symm) r

end CanonicalFiniteResidual
end TranscendentalSyntax
