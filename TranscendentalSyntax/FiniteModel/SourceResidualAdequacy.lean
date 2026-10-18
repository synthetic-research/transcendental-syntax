import TranscendentalSyntax.FiniteModel.ReindexedResidual

/-!
# Study 21 — Fixed-solution transport and source-to-generated adequacy

This strengthens Study 20's existential joint-correctness preservation.
For **each specified** family of occurrence-local substitutions, the
push-forward family solves all translated equations exactly when the
original family solves the source equations.

Composed with the residual-port theorem and the previously certified
diagram equivalence, this identifies the same solution-sensitive residual
observations between the original source and an operationally generated
diagram. It does not select a principal unifier or quotient its instances.
-/

namespace TranscendentalSyntax
namespace SourceResidualAdequacy

open ResidualCorrespondence ReindexedResidual

/-- A specified substitution family satisfies precisely the same link
    equations after complete finite occurrence reindexing. Unlike
    `CorrectnessReindexing.correct_iff_reindexed`, this remembers the
    actual source solution and transports *that* solution in both directions. -/
theorem solves_iff_reindexed_push {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (order : List Nat)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (ρ : Nat → Nat → Term Symbol) :
    Solves catalog source ρ ↔
      Solves catalog (FullSourceReindexing.diagram source order)
        (pushSolution order ρ) := by
  constructor
  · intro hρ edge hedge
    have hm : edge ∈ source.wiring.map
        (FullSourceReindexing.translateLink order) := by
      simpa [FullSourceReindexing.diagram] using hedge
    obtain ⟨original, horiginal, heq⟩ := List.mem_map.mp hm
    subst edge
    obtain ⟨hboundL, hboundR⟩ := hvalid original horiginal
    obtain ⟨i, hi⟩ := FiniteReindexing.position_complete order
      original.left.occurrence
      (hcomplete original.left.occurrence hboundL)
    obtain ⟨j, hj⟩ := FiniteReindexing.position_complete order
      original.right.occurrence
      (hcomplete original.right.occurrence hboundR)
    have hreadL := FiniteReindexing.position_sound order
      original.left.occurrence i hi
    have hreadR := FiniteReindexing.position_sound order
      original.right.occurrence j hj
    obtain ⟨ra, rb, hra, hrb, hcol, hpol, hterm⟩ :=
      hρ original horiginal
    obtain ⟨tplL, htplL⟩ :=
      CorrectnessReindexing.source_template_defined
        source original.left.occurrence hboundL
    obtain ⟨tplR, htplR⟩ :=
      CorrectnessReindexing.source_template_defined
        source original.right.occurrence hboundR
    have hRayL := CorrectnessReindexing.ray_transport
      catalog source order original.left tplL i hi htplL
    have hRayR := CorrectnessReindexing.ray_transport
      catalog source order original.right tplR j hj htplR
    refine ⟨ra, rb, ?_, ?_, hcol, hpol, ?_⟩
    · simpa [FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort, hi] using hRayL.trans hra
    · simpa [FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort, hj] using hRayR.trans hrb
    · simpa [pushSolution, FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort, hi, hj, hreadL, hreadR] using hterm
  · intro hρ original horiginal
    obtain ⟨hboundL, hboundR⟩ := hvalid original horiginal
    obtain ⟨i, hi⟩ := FiniteReindexing.position_complete order
      original.left.occurrence
      (hcomplete original.left.occurrence hboundL)
    obtain ⟨j, hj⟩ := FiniteReindexing.position_complete order
      original.right.occurrence
      (hcomplete original.right.occurrence hboundR)
    have hreadL := FiniteReindexing.position_sound order
      original.left.occurrence i hi
    have hreadR := FiniteReindexing.position_sound order
      original.right.occurrence j hj
    have hmem : FullSourceReindexing.translateLink order original ∈
        (FullSourceReindexing.diagram source order).wiring :=
      List.mem_map.mpr ⟨original, horiginal, rfl⟩
    obtain ⟨ra, rb, hra, hrb, hcol, hpol, hterm⟩ :=
      hρ (FullSourceReindexing.translateLink order original) hmem
    obtain ⟨tplL, htplL⟩ :=
      CorrectnessReindexing.source_template_defined
        source original.left.occurrence hboundL
    obtain ⟨tplR, htplR⟩ :=
      CorrectnessReindexing.source_template_defined
        source original.right.occurrence hboundR
    have hRayL := CorrectnessReindexing.ray_transport
      catalog source order original.left tplL i hi htplL
    have hRayR := CorrectnessReindexing.ray_transport
      catalog source order original.right tplR j hj htplR
    refine ⟨ra, rb, ?_, ?_, hcol, hpol, ?_⟩
    · have hEq :
          occurrenceRay catalog
            (FullSourceReindexing.diagram source order)
            ⟨i, original.left.ray⟩ = some ra := by
        simpa [FullSourceReindexing.translateLink,
          ReindexedTree.translatedPort, hi] using hra
      exact hRayL.symm.trans hEq
    · have hEq :
          occurrenceRay catalog
            (FullSourceReindexing.diagram source order)
            ⟨j, original.right.ray⟩ = some rb := by
        simpa [FullSourceReindexing.translateLink,
          ReindexedTree.translatedPort, hj] using hrb
      exact hRayR.symm.trans hEq
    · simpa [pushSolution, FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort, hi, hj, hreadL, hreadR] using hterm

/-- Complete Study 21 fixed-witness correspondence, restricted to the
    certified finite distinct-occurrence fragment of Study 20.

    Each source solution maps to a solution on the generated diagram, and
    conversely the pushed solution cannot solve generated links without
    its original source solution solving the input links. All original
    in-bounds free ports have identical instantiated ray observations at
    their translated generated ports. -/
theorem finite_source_generated_solution_residual_profile {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence) :
    ∃ (cert : TreeGeneration.SpanningCertificate Symbol)
      (order : List Nat),
      cert.templates = catalog ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram ∧
      (∀ ρ : Nat → Nat → Term Symbol,
        (Solves catalog source ρ ↔
          Solves catalog cert.diagram (pushSolution order ρ)) ∧
        (∀ (p : Port), p.occurrence < source.instances.length →
          ∀ r : Ray Symbol,
            FreeRayAt catalog source ρ p r ↔
              FreeRayAt catalog cert.diagram
                (pushSolution order ρ)
                (ReindexedTree.translatedPort order p) r)) := by
  obtain ⟨cert, order, hcatalog, _, hcomplete, hequiv, hreachable⟩ :=
    Study20Completeness.finite_connected_diagram_generates
      catalog source hconnected hvalid hlocal hinjective hbetween
  refine ⟨cert, order, hcatalog, hreachable, ?_⟩
  intro ρ
  constructor
  · exact (solves_iff_reindexed_push catalog source order
      hvalid hcomplete ρ).trans
      (ResidualCorrespondence.solves_iff catalog hequiv
        (pushSolution order ρ))
  · intro p hp r
    exact (free_ray_iff_reindexed catalog source order
      hvalid hcomplete ρ p hp r).trans
      (ResidualCorrespondence.free_ray_iff catalog hequiv
        (pushSolution order ρ) (ReindexedTree.translatedPort order p) r)

end SourceResidualAdequacy
end TranscendentalSyntax
