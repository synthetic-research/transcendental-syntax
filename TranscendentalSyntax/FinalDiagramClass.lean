import TranscendentalSyntax.WitnessScheduleOutput

/-!
# Study 21 — Actualisation on completed labelled-diagram classes

The chord-schedule quotient keeps the root and ordered spanning-tree
history fixed. Here we define a separate, strictly extensional
observation: the completed occurrence inventory and the **multiset**
of oriented links. A change of construction history cannot change
actualisation when these data coincide.

This quotient is intentionally *not* asserted to be the identity
of stellar execution witnesses. In particular, it neither handles
occurrence reindexing nor proves that different roots or spanning-tree
histories should always be identified.
-/

namespace TranscendentalSyntax
namespace FinalDiagramClass

open IndexedExecutionWitnesses

variable {Symbol : Type} {catalog : List (Star Symbol)}

/-- Two completed labelled diagrams have the same occurrence inventory
and the same oriented link multiset, regardless of the order of links. -/
def Equivalent (a b : Candidate Symbol catalog) : Prop :=
  a.certificate.diagram.instances = b.certificate.diagram.instances ∧
  a.certificate.diagram.wiring.Perm b.certificate.diagram.wiring

theorem equivalent_refl (a : Candidate Symbol catalog) :
    Equivalent a a :=
  ⟨rfl, List.Perm.refl _⟩

theorem equivalent_symm (a b : Candidate Symbol catalog)
    (h : Equivalent a b) : Equivalent b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem equivalent_trans (a b c : Candidate Symbol catalog)
    (hab : Equivalent a b) (hbc : Equivalent b c) :
    Equivalent a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

def setoid (Symbol : Type) (catalog : List (Star Symbol)) :
    Setoid (Candidate Symbol catalog) where
  r := Equivalent
  iseqv := ⟨
    (fun a => equivalent_refl a),
    (fun {a b} h => equivalent_symm a b h),
    (fun {a b c} hab hbc => equivalent_trans a b c hab hbc)⟩

/-- Already-proved link-permutation invariance makes the extensional
quotient sound for executable alpha-actualisation. -/
theorem equivalent_output [DecidableEq Symbol]
    (a b : Candidate Symbol catalog) (h : Equivalent a b) :
    output a = output b :=
  AlphaOutputPermutation.actualiseAlpha_eq_of_perm
    catalog a.certificate.diagram b.certificate.diagram h.1 h.2

/-- Unlike a set-of-edges comparison, this equivalence retains
multiplicity of identical oriented links in raw presentations. -/
def DiagramClass (Symbol : Type) (catalog : List (Star Symbol)) : Type :=
  Quotient (setoid Symbol catalog)

def classOf (w : Candidate Symbol catalog) :
    DiagramClass Symbol catalog :=
  Quotient.mk (setoid Symbol catalog) w

def actualise [DecidableEq Symbol] :
    DiagramClass Symbol catalog →
      Option (AlphaClass.ResidualAlphaClass Symbol) :=
  Quotient.lift (fun w : Candidate Symbol catalog => output w)
    (fun a b h => equivalent_output a b h)

@[simp] theorem actualise_class [DecidableEq Symbol]
    (w : Candidate Symbol catalog) :
    actualise (classOf w) = output w := rfl

theorem class_eq_iff (a b : Candidate Symbol catalog) :
    classOf a = classOf b ↔ Equivalent a b := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- This more extensional comparison receives every equivalence already
proved by the conservative certified chord-schedule quotient. -/
theorem schedule_equivalent (a b : Candidate Symbol catalog)
    (h : WitnessSchedule.Equivalent a b) : Equivalent a b :=
  ⟨(WitnessSchedule.equivalent_same_links a b h).sameInstances,
    WitnessScheduleOutput.equivalent_wiring_perm a b h⟩

/-- Forget the ordering and provenance of construction steps only as far
as the currently verified final labelled-diagram comparison allows. -/
def fromSchedule :
    WitnessScheduleOutput.ScheduleClass Symbol catalog →
      DiagramClass Symbol catalog :=
  Quotient.lift (fun w : Candidate Symbol catalog => classOf w)
    (fun a b h => Quotient.sound (schedule_equivalent a b h))

@[simp] theorem fromSchedule_class (w : Candidate Symbol catalog) :
    fromSchedule (WitnessScheduleOutput.scheduleClassOf w) =
      classOf w := rfl

/-- Executing and then forgetting the chord-schedule presentation
agrees with forgetting it first and executing the final diagram. -/
theorem actualise_fromSchedule [DecidableEq Symbol]
    (w : WitnessScheduleOutput.ScheduleClass Symbol catalog) :
    actualise (fromSchedule w) =
      WitnessScheduleOutput.scheduleOutput w := by
  refine Quotient.inductionOn w ?_
  intro a
  rfl

/-- Correctness remains a property of every representative of this
completed labelled-diagram quotient. -/
theorem actualise_some_iff_correct [DecidableEq Symbol]
    (w : Candidate Symbol catalog) :
    (∃ α, actualise (classOf w) = some α) ↔
      JointlyCorrect catalog w.certificate.diagram := by
  simpa only [actualise_class] using (output_some_iff_correct w)

end FinalDiagramClass
end TranscendentalSyntax
