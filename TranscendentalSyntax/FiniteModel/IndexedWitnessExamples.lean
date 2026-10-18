import TranscendentalSyntax.FiniteModel.WitnessScheduleOutput

/-!
# Study 21 — Different certified source choices, identical alpha-output

Two distinct source-template choices give separate, structurally
certified input candidates, although the indexed residual rays agree.
The census must retain *both* witness indices instead of collapsing
equal alpha-classes. This fixture does not purport to enumerate every
possible execution of the catalogue.
-/

namespace TranscendentalSyntax
namespace IndexedWitnessExamples

open IndexedExecutionWitnesses

private def ray : Ray Nat :=
  { color := 0, positive := true, address := .atom 9 }

private def catalog : List (Star Nat) := [[ray], [ray]]

private def certificate (root : Nat) :
    TreeGeneration.SpanningCertificate Nat :=
  { templates := catalog
    root := root
    tree := []
    treeValid := TreeGeneration.CertifiedTree.empty
    chords := []
    chordsValid := TreeGeneration.CertifiedChords.empty }

/-- One certificate per source root; both are valid zero-step
    spanning-tree/chord histories. -/
private def candidate (root : Nat) : Candidate Nat catalog :=
  { certificate := certificate root
    catalogue := rfl
    wellFormed := by
      intro e he
      have hnil :
          (certificate root).diagram.wiring = [] := rfl
      rw [hnil] at he
      cases he }

private def witnesses : List (Candidate Nat catalog) :=
  [candidate 0, candidate 1]

theorem distinct_roots :
    (candidate 0).certificate.root ≠ (candidate 1).certificate.root := by
  decide

theorem both_jointly_correct :
    JointlyCorrect catalog (candidate 0).certificate.diagram ∧
    JointlyCorrect catalog (candidate 1).certificate.diagram := by
  constructor
  · apply empty_wiring_correct catalog
    rfl
  · apply empty_wiring_correct catalog
    rfl

/-- The finite list contains two separate candidate positions. -/
theorem counts_both : multiplicity witnesses = 2 := by
  obtain ⟨α, hα⟩ :=
    (output_some_iff_correct (candidate 0)).mpr both_jointly_correct.1
  obtain ⟨β, hβ⟩ :=
    (output_some_iff_correct (candidate 1)).mpr both_jointly_correct.2
  simp [multiplicity, census, censusFrom, witnesses, hα, hβ]

/-- Both results can have the same alpha-class without identifying
    the *witnesses* that produced that class. -/
theorem equal_alpha_outputs :
    output (candidate 0) = output (candidate 1) := by
  let d₀ := (candidate 0).certificate.diagram
  let d₁ := (candidate 1).certificate.diagram
  have h₀ : FiniteUnification.Principal
      (ScopedUnification.constraints catalog d₀)
      (Term.var : Nat → Term Nat) := by
    simpa [d₀, candidate, certificate, ScopedUnification.constraints,
      TreeGeneration.SpanningCertificate.diagram,
      TreeGeneration.installChords, TreeGeneration.realize,
      Generation.seed] using
      (FiniteUnification.principal_empty (Symbol := Nat))
  have h₁ : FiniteUnification.Principal
      (ScopedUnification.constraints catalog d₁)
      (Term.var : Nat → Term Nat) := by
    simpa [d₁, candidate, certificate, ScopedUnification.constraints,
      TreeGeneration.SpanningCertificate.diagram,
      TreeGeneration.installChords, TreeGeneration.realize,
      Generation.seed] using
      (FiniteUnification.principal_empty (Symbol := Nat))
  have hres :
      OccurrenceResidual.residualWith catalog d₀
        (fun occ x => Term.var (ScopedUnification.encode occ x)) =
      OccurrenceResidual.residualWith catalog d₁
        (fun occ x => Term.var (ScopedUnification.encode occ x)) := by
    decide
  have hs₀ := AlphaClass.actualiseAlpha_eq_of_principal
    catalog d₀ Term.var h₀
  have hs₁ := AlphaClass.actualiseAlpha_eq_of_principal
    catalog d₁ Term.var h₁
  change AlphaClass.actualiseAlpha catalog d₀ =
    AlphaClass.actualiseAlpha catalog d₁
  rw [hs₀, hs₁, hres]


/-- Both *distinct* structural roots produce the same canonical
    alpha-class, yet the output retains separate indices 0 and 1. -/
theorem two_indices_one_alpha_class :
    ∃ α : AlphaClass.ResidualAlphaClass Nat,
      census witnesses = [(0, α), (1, α)] := by
  obtain ⟨α,hα⟩ :=
    (output_some_iff_correct (candidate 0)).mpr both_jointly_correct.1
  have hβ : output (candidate 1) = some α := by
    rw [← equal_alpha_outputs]
    exact hα
  refine ⟨α,?_⟩
  simp [census,censusFrom,witnesses,hα,hβ]

/- Execute the actual fuel-free census rather than merely prove a count. -/
#eval multiplicity witnesses

/-- The alpha-quotient identifies these outputs, but the new
    conservative structural witness quotient keeps their roots apart. -/
theorem distinct_schedule_classes :
    WitnessScheduleOutput.scheduleClassOf (candidate 0) ≠
      WitnessScheduleOutput.scheduleClassOf (candidate 1) :=
  WitnessScheduleOutput.different_roots_distinct_classes
    (candidate 0) (candidate 1) distinct_roots

end IndexedWitnessExamples
end TranscendentalSyntax
