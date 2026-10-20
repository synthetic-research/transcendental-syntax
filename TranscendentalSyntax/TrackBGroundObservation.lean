import TranscendentalSyntax.TrackBRayInjectiveSaturation

/-!
# Track B1.0 — two genuinely qualifying equal-valued ground witnesses

This is a *source-qualified candidate observation*, not an
unqualified reconstruction of ES2022 Definition 2.27 or the thesis's
counting carrier. It requires actual ray-injective structural
saturation, a source witness of 2020 correctness, a principal
whole-problem solution, and an occurrence-local free-ray actualisation
equal to the neutral ground \`a\`.

The representative is explicitly existential; no unproved descent of
the general principal MGU/actualisation map through the source diagram
quotient is assumed.

The theorem shows **at least two** such distinct source diagram
classes. It does NOT enumerate all eligible diagrams or infer exact
total cardinality of an unrestricted execution operator.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A proposed B1.0 witness observation: a ray-injective saturated
    source diagram class has an actually correct presentation and a
    whole-problem principal actualisation yielding the ground ray a.

    This definition makes all four qualifications explicit and does
    not claim that the published Ex operator adopts this carrier. -/
def QualifiedGroundA (d : SourceDiagram (quotientOfRaw Φ) C) : Prop :=
  ∃ hi : d.rayInjective,
    RayInjectiveSaturated
      (⟨d, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) C) ∧
    ∃ δ : DiagramOver (quotientOfRaw Φ) C,
      sourceDiagramOf δ = d ∧
      δ.correct2020 ∧
      ∃ (p : δ.PrincipalProblemSolution) (free : δ.FreeRayWitness),
        p.actualiseAt free =
          ScopedTerm.fromTerm free.port.vertex a

/-- This is no longer a mere "supplied-candidate" success:
    each concrete witness has already been checked correct,
    ray-injective, *and relatively saturated*. Its output is
    witnessed by the actual source free ray and principal solution. -/
theorem chosen_qualified_ground_a (first : Bool) :
    QualifiedGroundA (chosenDiagram first) := by
  refine ⟨rayInjective first,
    candidate_ray_injective_saturated first,
    diagram first, rfl, correct2020 first,
    principal first, freeRay first, ?_⟩
  change value first = ScopedTerm.fromTerm (0 : Fin 2) a
  exact value_is_a first

/-- At least two different *saturated and correct* source-diagram
    classes yield one and the same ground residual a.
    A census of all possible diagrams is NOT needed for this lower
    bound. -/
theorem at_least_two_qualified_equal_outputs :
    ∃ d e : SourceDiagram (quotientOfRaw Φ) C,
      QualifiedGroundA d ∧ QualifiedGroundA e ∧ d ≠ e := by
  exact ⟨chosenDiagram true, chosenDiagram false,
    chosen_qualified_ground_a true,
    chosen_qualified_ground_a false,
    distinctDiagramClasses⟩

/-- An exactly-one-witness interpretation of the *ground-a fibre*
    is false for this explicitly chosen ray-injective source carrier,
    since it would have to identify distinct diagram classes. -/
theorem qualified_ground_a_not_unique :
    ¬ (∀ d e : SourceDiagram (quotientOfRaw Φ) C,
        QualifiedGroundA d → QualifiedGroundA e → d = e) := by
  intro hunique
  exact distinctDiagramClasses
    (hunique (chosenDiagram true) (chosenDiagram false)
      (chosen_qualified_ground_a true)
      (chosen_qualified_ground_a false))

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
