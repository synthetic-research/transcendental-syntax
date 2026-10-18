import TranscendentalSyntax.AlphaClass
import TranscendentalSyntax.StellarValidation

/-!
# Checked finite stellar actualisation

This is the public validity-aware facade for the existing MGU-independent
alpha-class calculation. The lower-level \`AlphaClass.actualiseAlpha\`
compiles raw link equations and requires a well-formedness premise for
semantic interpretation; it intentionally remains available to proofs
about the compiler.

The checked result separates invalid raw inputs from a *valid*
globally inconsistent diagram, and from a successful alpha-output.
No claim about unrestricted stellar execution is made.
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

def actualise [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Result Symbol :=
  match StellarValidation.decideValid catalog d with
  | .isFalse _ => .invalid
  | .isTrue _ =>
      match AlphaClass.actualiseAlpha catalog d with
      | none => .impossible
      | some α => .solved α

def status [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) : Status :=
  match actualise catalog d with
  | .invalid => .invalid
  | .impossible => .impossible
  | .solved _ => .solved

/-- Every successful *validated* output is jointly correct in the
    restricted first-order stellar semantics. -/
theorem solved_sound [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (α : AlphaClass.ResidualAlphaClass Symbol)
    (h : actualise catalog d = .solved α) :
    JointlyCorrect catalog d := by
  unfold actualise at h
  cases hv : StellarValidation.decideValid catalog d with
  | isFalse _ =>
      simp [hv] at h
  | isTrue valid =>
      cases ho : AlphaClass.actualiseAlpha catalog d with
      | none =>
          simp [hv, ho] at h
      | some β =>
          exact
            (AlphaClass.actualiseAlpha_some_iff_jointlyCorrect
              catalog d valid.2.1).mp ⟨β, ho⟩

/-- An impossible result is an actual unification obstruction,
    not a failed lookup disguised as an impossible equation system. -/
theorem impossible_sound [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : actualise catalog d = .impossible) :
    ¬ JointlyCorrect catalog d := by
  unfold actualise at h
  cases hv : StellarValidation.decideValid catalog d with
  | isFalse _ =>
      simp [hv] at h
  | isTrue valid =>
      intro hj
      obtain ⟨α, ha⟩ :=
        (AlphaClass.actualiseAlpha_some_iff_jointlyCorrect
          catalog d valid.2.1).mpr hj
      cases ho : AlphaClass.actualiseAlpha catalog d with
      | none =>
          simp [ho] at ha
      | some β =>
          simp [hv, ho] at h

end ValidatedActualisation
end TranscendentalSyntax
