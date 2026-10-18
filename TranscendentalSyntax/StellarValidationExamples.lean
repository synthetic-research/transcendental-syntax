import TranscendentalSyntax.TotalStellarUnification
import TranscendentalSyntax.ValidatedActualisation

/-!
# Regression cases for checked finite stellar execution

These checks are about the current structural grammar, not unrestricted
stellar validity or adequacy. Invalid input and unsatisfiable links must
give visibly different outcomes.
-/

namespace TranscendentalSyntax
namespace StellarValidationExamples

private def plus (t : Term Nat) : Ray Nat :=
  { color := 0, positive := true, address := t }

private def minus (t : Term Nat) : Ray Nat :=
  { color := 0, positive := false, address := t }

private def catalog : List (Star Nat) :=
  [[plus (.var 0), plus (.var 0)],
   [minus (.atom 4)], [minus (.atom 5)],
   [plus (.atom 4), minus (.atom 4)]]

/-- Two isolated valid occurrences: a solvable *link system* but not a
    connected source diagram. -/
private def disconnected : OccurrenceDiagram :=
  { instances := [0,1], wiring := [] }

private def isolated : OccurrenceDiagram :=
  { instances := [0], wiring := [] }

private def good : OccurrenceDiagram :=
  { instances := [0,1]
    wiring := [⟨⟨0,0⟩,⟨1,0⟩⟩] }

private def contradictory : OccurrenceDiagram :=
  { instances := [0,1,2]
    wiring := [⟨⟨0,0⟩,⟨1,0⟩⟩, ⟨⟨0,1⟩,⟨2,0⟩⟩] }

private def missingTemplate : OccurrenceDiagram :=
  { instances := [99], wiring := [] }

private def danglingPort : OccurrenceDiagram :=
  { instances := [0,1]
    wiring := [⟨⟨0,7⟩,⟨1,0⟩⟩] }

private def samePolarity : OccurrenceDiagram :=
  { instances := [0,0]
    wiring := [⟨⟨0,0⟩,⟨1,1⟩⟩] }

private def reusedPort : OccurrenceDiagram :=
  { instances := [0,1,2]
    wiring := [⟨⟨0,0⟩,⟨1,0⟩⟩, ⟨⟨0,0⟩,⟨2,0⟩⟩] }

private def sameOccurrence : OccurrenceDiagram :=
  { instances := [3]
    wiring := [⟨⟨0,0⟩,⟨0,1⟩⟩] }

theorem disconnected_is_finite_input :
    StellarValidation.FiniteInput catalog disconnected := by
  letI : Decidable (StellarValidation.FiniteInput catalog disconnected) :=
    StellarValidation.decideFiniteInput catalog disconnected
  native_decide

theorem disconnected_not_connected :
    ¬ OccurrenceGraph.Connected disconnected := by
  intro hc
  have hwalk := hc.2 1 (by decide)
  have hsame : ∀ {i j : Nat},
      OccurrenceGraph.Walk disconnected i j → i = j := by
    intro i j walk
    induction walk with
    | refl _ => rfl
    | cons _ _ _ adjacent _ _ =>
        obtain ⟨edge, he, _⟩ := adjacent
        simp [disconnected] at he
  have hzero : (0 : Nat) = 1 := hsame hwalk
  omega

theorem disconnected_not_connected_formation :
    ¬ StellarValidation.ConnectedFormation catalog disconnected := by
  intro hc
  exact disconnected_not_connected hc.2

theorem disconnected_system_solved :
    TotalStellarUnification.check catalog disconnected = .solved := by native_decide

theorem valid_empty_wiring :
    TotalStellarUnification.check catalog isolated = .solved := by native_decide

theorem good_solved :
    TotalStellarUnification.check catalog good = .solved := by native_decide

theorem valid_but_inconsistent :
    TotalStellarUnification.check catalog contradictory = .impossible := by native_decide

theorem missing_template_invalid :
    TotalStellarUnification.check catalog missingTemplate = .invalid := by decide

theorem missing_ray_invalid :
    TotalStellarUnification.check catalog danglingPort = .invalid := by decide

theorem wrong_polarity_invalid :
    TotalStellarUnification.check catalog samePolarity = .invalid := by decide

theorem reused_port_invalid :
    TotalStellarUnification.check catalog reusedPort = .invalid := by decide

theorem same_occurrence_outside_fragment :
    TotalStellarUnification.check catalog sameOccurrence = .invalid := by decide

#eval TotalStellarUnification.check catalog good
#eval TotalStellarUnification.check catalog contradictory
#eval TotalStellarUnification.check catalog missingTemplate

theorem safe_actualise_good :
    ValidatedActualisation.status catalog good = .solved := by native_decide

theorem safe_actualise_inconsistent :
    ValidatedActualisation.status catalog contradictory = .impossible := by native_decide

theorem safe_actualise_invalid :
    ValidatedActualisation.status catalog missingTemplate = .invalid := by decide

end StellarValidationExamples
end TranscendentalSyntax
