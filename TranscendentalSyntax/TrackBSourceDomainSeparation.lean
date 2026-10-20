import TranscendentalSyntax.TrackBTemplateFan
import TranscendentalSyntax.TrackBRayInjectiveSaturation

/-!
# Track B1.0 — one ground example, two non-equivalent domains

This is a joint source-fidelity regression. The two one-edge diagrams
are valid and saturated when the ambient domain requires 2020-style
ray-injectivity, but they have proper extensions under the 2022-style
template-simple ray-link restriction. A common two-edge fan witnesses
both proper extensions. The fan satisfies the explicit 2020
correctness *predicate* but is not itself 2020 ray-injective.

Correctness, admissibility and saturation are thus kept separate:
proving a principal whole-problem unifier and a free ground ray does
not settle which graph domain the published execution counts.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- The two-edge common fan satisfies the same displayed 2020-style
    correctness predicate: it has a free neutral ray and a single
    principal global solution of all link equations. This does not
    make the fan ray-injective. -/
theorem template_fan_correct2020 : templateFan.correct2020 :=
  ⟨⟨⟨(0 : Fin 3), 0⟩, template_fan_a_free⟩,
    template_fan_correct2022⟩

/-- In the *same ground example*, both diagrams are saturated in the
    ray-injective domain and properly extend into a common correct
    template-simple fan outside that domain. No source definition is
    replaced and no printed output count is inferred. -/
theorem two_source_domains_differ_on_ground_fibre :
    TemplateSimpleRayLinks templateFan.diagram.presentation ∧
    templateFan.correct2020 ∧
    ¬ DiagramRayInjective templateFan ∧
    (∀ b : Bool,
      RayInjectiveSaturated
        (⟨chosenDiagram b, rayInjective b⟩ :
          RayInjectiveDiagram (quotientOfRaw Φ) C) ∧
      SourceExtension (chosenDiagram b) (sourceDiagramOf templateFan) ∧
      ¬ SourceExtension (sourceDiagramOf templateFan) (chosenDiagram b)) := by
  refine ⟨fan_template_simple, template_fan_correct2020,
    template_fan_not_ray_injective, ?_⟩
  intro b
  exact ⟨candidate_ray_injective_saturated b,
    either_candidate_extends_to_template_fan b,
    template_fan_not_extension_back b⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
