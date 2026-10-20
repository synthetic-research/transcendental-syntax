import TranscendentalSyntax.ContractionTerminalActualisation
import Calibration.Paper2022TwoStepRepeatedFixture

/-!
# A3 independent occurrence-identity regression on a real source diagram

The two-edge connected diagram from RepeatedOccurrenceFreeRays has
two leaf occurrences with the SAME template label and the SAME
printed (template,ray-position) free-ray coordinate. The two
occurrence-scoped free ports are nevertheless different.

This fixture embeds its separately verified principal solution and
objective source admissibility into the A3 state interface. It then
proves that NO finite A3 contraction trace can identify those two
actual free-ray occurrences: every trace carries a composite bijection.
This is a calibration of the occurrence repair, not an assertion
about equal cardinalities of source execution witnesses.
-/

namespace TranscendentalSyntax.SourceStellar.TrackA3RepeatedFixture

private def makeStage
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (ready : δ.ContractionReady)
    (principal : δ.PrincipalProblemSolution) : SourceStage σ A where
  constellation := Ψ
  diagram := δ
  ready := ready
  principal := principal

/-- The original repeated-template diagram with its nontrivial
already checked 2-equation principal solution, not a hypothetical
diagram or an assumed principal witness. -/
noncomputable def sourceStage :=
  makeStage RepeatedOccurrenceFreeRays.δ
    TwoStepRepeatedFixture.source_ready
    RepeatedOccurrenceFreeRays.principal

theorem sourceStage_two_edges : sourceStage.edgeCount = 2 := by
  rfl

private def left : sourceStage.FreePorts :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩

private def right : sourceStage.FreePorts :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

theorem distinct_original_occurrences : left ≠ right := by
  intro h
  exact RepeatedOccurrenceFreeRays.distinct_free_occurrences
    (congrArg Subtype.val h)

/-- Even after arbitrarily many checked source contractions, the
distinct repeated-template free rays cannot merge into one output
occurrence. The claim concerns the actual occurrence identities,
not substitution equality of their displayed terms. -/
theorem distinct_after_any_trace
    {t : SourceStage _ _}
    {i : IndexIso sourceStage.FreePorts t.FreePorts}
    (_path : SourceStage.Reaches sourceStage t i) :
    i.forward left ≠ i.forward right := by
  intro h
  have hh := congrArg i.backward h
  have hl := i.leftInv left
  have hr := i.leftInv right
  rw [hl, hr] at hh
  exact distinct_original_occurrences hh

end TranscendentalSyntax.SourceStellar.TrackA3RepeatedFixture
