import TranscendentalSyntax.TrackBZeroEdgeSaturation
import TranscendentalSyntax.TrackBGroundObservation
import TranscendentalSyntax.TrackBRayInjectiveSaturation
import TranscendentalSyntax.TrackBExactCensus

/-!
# Track B1.0 — complete qualified ground-fibre census

In the explicitly chosen ES2020/thesis-inspired ray-injective
source-domain, there are precisely two distinct relatively saturated
source diagram classes over the ground constellation
  [a,+c] + [-c] + [-c].

This conclusion is now derived from *all* source diagrams, not
a supplied candidate list:
- no connected zero-edge diagram is saturated;
- every nonempty ray-injective source diagram is canonically isomorphic
  to exactly one of the two known source-labelled diagrams;
- both known diagrams are saturated, correct, have principal solutions,
  and actualise the same free neutral ground ray a.

This establishes the exact cardinality of a **selected source witness
quotient**. It does NOT assert that the 2022 published execution
set-comprehension or thesis convention counts these two classes.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Relative saturation alone, before any correctness or output
    conditions, classifies precisely the two source-labelled
    diagram classes. Every diagram-quotient representative is included;
    no enumeration bound or canonical representative is assumed. -/
theorem rayInjective_saturated_iff_two_classes
    (d : RayInjectiveDiagram (quotientOfRaw Φ) C) :
    RayInjectiveSaturated d ↔
      d.val = chosenDiagram true ∨ d.val = chosenDiagram false := by
  constructor
  · intro hs
    have classify :
        ∀ (x : SourceDiagram (quotientOfRaw Φ) C)
          (hx : x.rayInjective),
          RayInjectiveSaturated
            (⟨x, hx⟩ : RayInjectiveDiagram (quotientOfRaw Φ) C) →
          x = chosenDiagram true ∨ x = chosenDiagram false := by
      intro x
      induction x using Quotient.inductionOn with
      | _ δ =>
        intro hi hsat
        change DiagramRayInjective δ at hi
        by_cases hz : δ.diagram.presentation.graph.edgeCount = 0
        · exact False.elim
            (zeroEdge_not_rayInjective_saturated δ hi hz hsat)
        · have hp : 0 < δ.diagram.presentation.graph.edgeCount :=
            Nat.pos_of_ne_zero hz
          let e₀ : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, hp⟩
          exact any_nonempty_rayInjective_is_chosen δ hi e₀
    exact classify d.val d.property hs
  · intro h
    rcases h with htrue | hfalse
    · have heq : d =
          (⟨chosenDiagram true, rayInjective true⟩ :
            RayInjectiveDiagram (quotientOfRaw Φ) C) :=
        Subtype.ext htrue
      rw [heq]
      exact candidate_ray_injective_saturated true
    · have heq : d =
          (⟨chosenDiagram false, rayInjective false⟩ :
            RayInjectiveDiagram (quotientOfRaw Φ) C) :=
        Subtype.ext hfalse
      rw [heq]
      exact candidate_ray_injective_saturated false

/-- The complete *qualified ground-a fibre* is exactly the two
    source diagram classes already constructed. Both are correct2020,
    principal and relatively ray-injective saturated, with ground
    residual a; no other source class satisfies all qualifications. -/
theorem qualified_ground_a_iff_two_classes
    (d : SourceDiagram (quotientOfRaw Φ) C) :
    QualifiedGroundA d ↔
      d = chosenDiagram true ∨ d = chosenDiagram false := by
  constructor
  · intro h
    obtain ⟨hi, hsat, _⟩ := h
    exact (rayInjective_saturated_iff_two_classes ⟨d, hi⟩).mp hsat
  · intro h
    rcases h with htrue | hfalse
    · rw [htrue]
      exact chosen_qualified_ground_a true
    · rw [hfalse]
      exact chosen_qualified_ground_a false

/-- An explicit exact two-element result, without choosing any
    multiset or quotient on published execution histories. -/
theorem exact_two_qualified_ground_classes :
    (∀ d : SourceDiagram (quotientOfRaw Φ) C,
      QualifiedGroundA d ↔
        d = chosenDiagram true ∨ d = chosenDiagram false) ∧
    chosenDiagram true ≠ chosenDiagram false := by
  exact ⟨qualified_ground_a_iff_two_classes, distinctDiagramClasses⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
