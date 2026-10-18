import TranscendentalSyntax.DecisiveSearch

/-!
# Study 21 — Total proof-producing first-order unification

The previous modules prove that an executable fuelled search eventually
becomes decisive for every finite equation system. We can therefore
use decidable minimal-number search to select the first sufficient fuel
budget, rather than making callers supply one.

This entry point is total and returns no inconclusive case. It either
provides a certified principal unifier or a proof of unsatisfiability.

The search is an intentionally simple executable reference algorithm;
minimal-fuel linear search is not presented as an efficient production
unifier. A closed-form complexity bound remains separate.
-/

namespace TranscendentalSyntax
namespace TotalUnification

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationDecision
open UnificationFuelLifting

/-- Compute the least fuel budget at which the existing executable
    proof-producing unifier reports a decisive status. -/
noncomputable def sufficientFuel (eqs : List (Equation Symbol)) : Nat := by
  letI : DecidablePred (fun n => Decisive n eqs) := fun _ => inferInstance
  exact (DecisiveSearch.find (fun n => Decisive n eqs) (UnificationFuel.exists_decisive eqs)).val

/-- The automatically chosen fuel budget never expires. -/
theorem sufficientFuel_spec (eqs : List (Equation Symbol)) :
    Decisive (sufficientFuel eqs) eqs := by
  exact (DecisiveSearch.find (fun n => Decisive n eqs) (UnificationFuel.exists_decisive eqs)).property

/-- A total, proof-carrying first-order unification result. -/
inductive Result (eqs : List (Equation Symbol)) where
  | solved (μ : Nat → Term Symbol)
      (certificate : Derivation eqs μ)
  | impossible (refutation : UnificationObstructions.Unsatisfiable eqs)

/-- Decide finite first-order unification with no fuel parameter and
    no inconclusive branch. Each result carries a proof certificate. -/
noncomputable def decide (eqs : List (Equation Symbol)) : Result eqs := by
  let fuel := sufficientFuel eqs
  have h : Decisive fuel eqs := sufficientFuel_spec eqs
  cases hresult : decideFuel fuel eqs with
  | solved μ cert =>
      exact .solved μ cert
  | impossible refutation =>
      exact .impossible refutation
  | exhausted =>
      have hf : False := by
        unfold Decisive UnificationDecision.check at h
        simp [hresult, status] at h
      exact False.elim hf

/-- A solved result comes with a principal unifier. A negative result
    is a proof that no first-order substitution can solve the input. -/
theorem result_sound (eqs : List (Equation Symbol)) :
    match decide eqs with
    | .solved μ _ => Principal eqs μ
    | .impossible _ => UnificationObstructions.Unsatisfiable eqs := by
  cases h : decide eqs with
  | solved μ cert => exact Derivation.principal cert
  | impossible proof => exact proof

/-- A simplified interface for clients that need only the decision. -/
inductive Status where
  | solved
  | impossible
  deriving DecidableEq, Repr

noncomputable def status (eqs : List (Equation Symbol)) : Status :=
  match decide eqs with
  | .solved _ _ => .solved
  | .impossible _ => .impossible

end TotalUnification
end TranscendentalSyntax
