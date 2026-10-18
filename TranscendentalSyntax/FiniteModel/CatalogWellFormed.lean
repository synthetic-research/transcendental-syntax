import TranscendentalSyntax.FiniteModel.CompatibleCrossing

/-!
# Catalogue-index well-formedness for generated stellar occurrences

An occurrence stores an index into a reusable finite constellation.
The raw occurrence diagram permits arbitrary Nat indices; the generation
rules should not produce references to missing star templates, as long
as the chosen seed itself is present.

This proves existence of every generated occurrence's source template.
It complements occurrence-index validity and ray injectivity from the
previous modules. Validity of every *ray position* is a further proof
obligation and must not be inferred merely from template existence.
-/

namespace TranscendentalSyntax
namespace CatalogWellFormed

def TemplateDefined {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat) : Prop :=
  ∃ star, catalog[source]? = some star

def ValidTemplates {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ∀ source ∈ d.instances, TemplateDefined catalog source

theorem compatible_target_defined {Symbol : Type}
    (catalog : List (Star Symbol)) (a b : Port)
    (h : TemplateCompatible catalog a b) :
    TemplateDefined catalog b.occurrence := by
  obtain ⟨ra, rb, ρ, σ, ha, hb, hc, hp, he⟩ := h
  unfold templateRay at hb
  cases hsource : catalog[b.occurrence]? with
  | none =>
      simp [hsource] at hb
  | some star =>
      exact ⟨star, hsource⟩

theorem templates_seed {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat)
    (h : TemplateDefined catalog source) :
    ValidTemplates catalog (Generation.seed source) := by
  intro t ht
  have heq : t = source := by simpa [Generation.seed] using ht
  subst t
  exact h

theorem templates_external {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (p partner : Port) (source : Nat)
    (hcompatible : TemplateCompatible catalog
      ⟨source, p.ray⟩ partner)
    (hv : ValidTemplates catalog d) :
    ValidTemplates catalog
      (d.extendExternal p partner.occurrence partner.ray) := by
  intro t ht
  have hmem : t ∈ d.instances ∨ t = partner.occurrence := by
    simpa [OccurrenceDiagram.extendExternal] using ht
  rcases hmem with hold | hnew
  · exact hv t hold
  · subst t
    exact compatible_target_defined catalog ⟨source, p.ray⟩ partner hcompatible

theorem templates_internal {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (p q : Port) (hv : ValidTemplates catalog d) :
    ValidTemplates catalog (d.extendInternal p q) := by
  simpa [OccurrenceDiagram.extendInternal] using hv

theorem templates_step {Symbol : Type}
    (catalog : List (Star Symbol)) {d e : OccurrenceDiagram}
    (h : StructuralStep catalog d e)
    (hv : ValidTemplates catalog d) :
    ValidTemplates catalog e := by
  cases h with
  | external p partner source _ _ hc =>
      exact templates_external catalog _ p partner source hc hv
  | internal p q _ _ _ _ _ _ _ _ =>
      exact templates_internal catalog _ p q hv

/-- If the seed template is present, every occurrence reached by the
    structural calculus resolves to an existing source star template. -/
theorem templates_reachable {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat)
    (hseed : TemplateDefined catalog source)
    {d : OccurrenceDiagram}
    (h : TreeGeneration.Reachable catalog (Generation.seed source) d) :
    ValidTemplates catalog d := by
  induction h with
  | refl => exact templates_seed catalog source hseed
  | snoc _ step ih => exact templates_step catalog step ih

end CatalogWellFormed
end TranscendentalSyntax
