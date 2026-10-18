import TranscendentalSyntax.FiniteModel.AlphaOutputPermutation

/-!
# Study 21 — Actualisation descends to certified schedule classes

A certified tree-plus-chord witness remains distinguishable from a
different root or tree. But merely reordering independent chord steps
cannot change the witness's completed link multiset or its computed
alpha-equivalence class.

We quotient only that verified scheduling symmetry. This is not yet
an equivalence of all spanning-tree presentations of the same
unoriented graph or a full stellar execution-witness quotient.
-/

namespace TranscendentalSyntax
namespace WitnessScheduleOutput

open IndexedExecutionWitnesses

variable {Symbol : Type} {catalog : List (Star Symbol)}

/-- Equivalent certified histories give the same complete multiset
    of links, not just the same link-membership relation. -/
theorem equivalent_wiring_perm
    (a b : Candidate Symbol catalog)
    (h : WitnessSchedule.Equivalent a b) :
    a.certificate.diagram.wiring.Perm b.certificate.diagram.wiring := by
  have hbase :
      TreeGeneration.realize a.certificate.root a.certificate.tree =
      TreeGeneration.realize b.certificate.root b.certificate.tree := by
    rw [h.1,h.2.1]
  change (TreeGeneration.installChords
      (TreeGeneration.realize a.certificate.root a.certificate.tree)
      a.certificate.chords).wiring.Perm
    (TreeGeneration.installChords
      (TreeGeneration.realize b.certificate.root b.certificate.tree)
      b.certificate.chords).wiring
  rw [hbase]
  exact ChordOrderInvariance.permuted_chords_same_wiring
    _ _ _ h.2.2

/-- Schedule-equivalent certified candidates have identical executable
    alpha outputs, even if the chosen solver traces differ. -/
theorem equivalent_output [DecidableEq Symbol]
    (a b : Candidate Symbol catalog)
    (h : WitnessSchedule.Equivalent a b) :
    output a = output b := by
  exact AlphaOutputPermutation.actualiseAlpha_eq_of_perm
    catalog a.certificate.diagram b.certificate.diagram
    (WitnessSchedule.equivalent_same_links a b h).sameInstances
    (equivalent_wiring_perm a b h)

/-- A certified execution, quotiented only by independent chord
    scheduling. No root or tree identifications are imposed. -/
def ScheduleClass (Symbol : Type) (catalog : List (Star Symbol)) : Type :=
  Quotient (WitnessSchedule.setoid Symbol catalog)

def scheduleClassOf (w : Candidate Symbol catalog) :
    ScheduleClass Symbol catalog :=
  Quotient.mk (WitnessSchedule.setoid Symbol catalog) w

/-- Fuel-free actualisation is well-defined on the schedule quotient. -/
def scheduleOutput [DecidableEq Symbol] :
    ScheduleClass Symbol catalog →
      Option (AlphaClass.ResidualAlphaClass Symbol) :=
  Quotient.lift (fun w : Candidate Symbol catalog => output w)
    (fun a b h => equivalent_output a b h)

@[simp] theorem scheduleOutput_class [DecidableEq Symbol]
    (w : Candidate Symbol catalog) :
    scheduleOutput (scheduleClassOf w) = output w := rfl

/-- The quotient does not discard the semantic success/failure result
    of any of its certified representatives. -/
theorem scheduleOutput_some_iff_correct [DecidableEq Symbol]
    (w : Candidate Symbol catalog) :
    (∃ α, scheduleOutput (scheduleClassOf w) = some α) ↔
      JointlyCorrect catalog w.certificate.diagram := by
  simpa only [scheduleOutput_class] using
    (output_some_iff_correct w)

theorem schedule_class_eq_iff
    (a b : Candidate Symbol catalog) :
    scheduleClassOf a = scheduleClassOf b ↔
      WitnessSchedule.Equivalent a b := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem different_roots_distinct_classes
    (a b : Candidate Symbol catalog)
    (hroots : a.certificate.root ≠ b.certificate.root) :
    scheduleClassOf a ≠ scheduleClassOf b := by
  intro heq
  exact hroots ((schedule_class_eq_iff a b).mp heq).1

end WitnessScheduleOutput
end TranscendentalSyntax
