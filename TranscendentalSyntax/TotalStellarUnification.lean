import TranscendentalSyntax.TotalExecutableResults
import TranscendentalSyntax.PrincipalResidual
import TranscendentalSyntax.StellarValidation

/-!
# Certified finite stellar link-system unification

The proof-bearing \`run\` is the primary interface. It distinguishes
invalid *finite-fragment inputs* from well-formed unsatisfiable link
systems and preserves the certified principal derivation on success.

A link system need not be a connected/source-saturated diagram; those
are independent judgments, not consequences of this decision procedure.
-/

namespace TranscendentalSyntax
namespace TotalStellarUnification

open ScopedUnification ResidualCorrespondence

/-- Mathematical outcomes retain both the input-formation certificate
    and the existing proof of a principal unifier or unsatisfiability. -/
inductive Result {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) where
  | invalid (rejected : ¬ StellarValidation.FiniteInput catalog d)
  | solved (accepted : StellarValidation.FiniteInput catalog d)
      (μ : Nat → Term Symbol)
      (certificate : FiniteUnification.Derivation (constraints catalog d) μ)
  | impossible (accepted : StellarValidation.FiniteInput catalog d)
      (refutation : UnificationObstructions.Unsatisfiable (constraints catalog d))

def run {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Result catalog d :=
  match StellarValidation.decideFiniteInput catalog d with
  | .isFalse rejected => .invalid rejected
  | .isTrue accepted =>
      match TotalExecutableUnifier.solve (constraints catalog d) with
      | .solved μ cert => .solved accepted μ cert
      | .impossible refutation => .impossible accepted refutation

/-- The public convenience status erases proof data only at its boundary. -/
inductive CheckedStatus where
  | invalid
  | solved
  | impossible
  deriving DecidableEq, Repr

def Result.status {Symbol : Type}
    {catalog : List (Star Symbol)} {d : OccurrenceDiagram} :
    Result catalog d → CheckedStatus
  | .invalid _ => .invalid
  | .solved _ _ _ => .solved
  | .impossible _ _ => .impossible

def check {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    CheckedStatus :=
  (run catalog d).status

theorem run_sound {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    match run catalog d with
    | .invalid h => ¬ StellarValidation.FiniteInput catalog d
    | .solved _ _ _ => JointlyCorrect catalog d
    | .impossible _ _ => ¬ JointlyCorrect catalog d := by
  unfold run
  cases hv : StellarValidation.decideFiniteInput catalog d with
  | isFalse rejected => exact rejected
  | isTrue accepted =>
      cases hs : TotalExecutableUnifier.solve (constraints catalog d) with
      | solved μ cert =>
          have hsolves : FiniteUnification.Solves
              (constraints catalog d) μ :=
            (FiniteUnification.Derivation.principal cert).1
          exact (ScopedUnification.jointlyCorrect_iff_finite_solvable
            catalog d
            (StellarValidation.finiteInput_wellFormed catalog d accepted)).mpr
              ⟨μ, hsolves⟩
      | impossible refutation =>
          intro hj
          obtain ⟨σ, hσ⟩ :=
            (ScopedUnification.jointlyCorrect_iff_finite_solvable
              catalog d
              (StellarValidation.finiteInput_wellFormed catalog d accepted)).mp hj
          exact refutation σ hσ

/-- Direct use of the existing principal-unification residual theorem,
    without erasing and subsequently reconstructing its derivation. -/
theorem certified_principal {Symbol : Type} [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (accepted : StellarValidation.FiniteInput catalog d)
    (μ : Nat → Term Symbol)
    (cert : FiniteUnification.Derivation (constraints catalog d) μ) :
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
              address := Term.subst θ principalRay.address})) :=
  PrincipalResidual.finite_diagram_principal_residual_profile
    catalog d (StellarValidation.finiteInput_wellFormed catalog d accepted) μ cert

/-- Original lower-level soundness theorem, retained for code which
    works directly with the finite equation solver. -/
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
