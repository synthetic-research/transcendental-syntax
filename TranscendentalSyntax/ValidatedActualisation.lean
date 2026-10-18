import TranscendentalSyntax.AlphaClass
import TranscendentalSyntax.TotalStellarUnification

/-!
# Certified finite stellar alpha-actualisation

The alpha-output is computed *from the very principal derivation* returned
by the checked execution solver. Re-running a raw Option API is unnecessary.

No claim about unrestricted Eng–Seiller actualisation is made.
-/

namespace TranscendentalSyntax
namespace ValidatedActualisation

variable {Symbol : Type}

inductive Result (Symbol : Type) where
  | invalid
  | impossible
  | solved (value : AlphaClass.ResidualAlphaClass Symbol)

inductive Status where
  | invalid
  | impossible
  | solved
  deriving DecidableEq, Repr

/-- The public alpha result is a projection from the same principal
    unifier and derivation used by the checked link-system decision. -/
def actualise [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Result Symbol :=
  match TotalStellarUnification.run catalog d with
  | .invalid _ => .invalid
  | .impossible _ _ => .impossible
  | .solved _ μ _ =>
      .solved (AlphaClass.alphaClassOf
        (OccurrenceResidual.residualWith catalog d
          (fun occ x => μ (ScopedUnification.encode occ x))))

def status [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) : Status :=
  match actualise catalog d with
  | .invalid => .invalid
  | .impossible => .impossible
  | .solved _ => .solved

theorem solved_sound [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (α : AlphaClass.ResidualAlphaClass Symbol)
    (h : actualise catalog d = .solved α) :
    JointlyCorrect catalog d := by
  unfold actualise at h
  cases hr : TotalStellarUnification.run catalog d with
  | invalid _ => simp [hr] at h
  | impossible _ _ => simp [hr] at h
  | solved accepted μ cert =>
      obtain ⟨hs, _⟩ :=
        TotalStellarUnification.certified_principal
          catalog d accepted μ cert
      exact (ResidualCorrespondence.jointlyCorrect_iff_exists_solves
        catalog d).mpr ⟨_, hs⟩

theorem impossible_sound [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : actualise catalog d = .impossible) :
    ¬ JointlyCorrect catalog d := by
  unfold actualise at h
  cases hr : TotalStellarUnification.run catalog d with
  | invalid _ => simp [hr] at h
  | solved _ _ _ => simp [hr] at h
  | impossible accepted refutation =>
      intro hj
      obtain ⟨σ, hσ⟩ :=
        (ScopedUnification.jointlyCorrect_iff_finite_solvable
          catalog d
          (StellarValidation.finiteInput_wellFormed catalog d accepted)).mp hj
      exact refutation σ hσ

end ValidatedActualisation
end TranscendentalSyntax
