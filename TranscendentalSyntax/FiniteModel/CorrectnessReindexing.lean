import TranscendentalSyntax.FiniteModel.Study20Completeness

/-!
# Jointly-correct stellar diagrams and finite occurrence reindexing

A complete discovery order changes occurrence indices. Since
JointlyCorrect quantifies over a common substitution for each
occurrence, semantic preservation must transport the whole family of
substitutions, not merely the unoriented link incidence.

This module proves both directions of correctness preservation between
the original source and its independently fully reindexed diagram.
-/

namespace TranscendentalSyntax
namespace CorrectnessReindexing

theorem source_template_defined (source : OccurrenceDiagram)
    (index : Nat) (hbound : index < source.instances.length) :
    ∃ t, source.instances[index]? = some t := by
  have hnot : source.instances[index]? ≠ none := by
    simp [hbound]
  cases ht : source.instances[index]? with
  | none => exact False.elim (hnot ht)
  | some t => exact ⟨t,rfl⟩

theorem ray_transport {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (order : List Nat) (p : Port)
    (template new : Nat)
    (hpos : FiniteReindexing.position order p.occurrence = some new)
    (hsource : source.instances[p.occurrence]? = some template) :
    occurrenceRay catalog (FullSourceReindexing.diagram source order)
      ⟨new,p.ray⟩ = occurrenceRay catalog source p := by
  have hread :=
    FiniteReindexing.position_sound order p.occurrence new hpos
  have h := FiniteReindexing.ray_at_new_index catalog source order
    p.occurrence new template p.ray hread hsource
  simpa [FullSourceReindexing.diagram,
    FiniteReindexing.reorderedSource] using h

/-- Joint correctness is invariant under a complete occurrence
    reindexing. Its source validity requirements are independent of
    whether a joint unifier actually exists. -/
theorem correct_iff_reindexed {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (order : List Nat)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order) :
    JointlyCorrect catalog source ↔
      JointlyCorrect catalog (FullSourceReindexing.diagram source order) := by
  constructor
  · rintro ⟨ρ,hρ⟩
    let σ : Nat → Nat → Term Symbol :=
      fun new => ρ ((order[new]?).getD 0)
    refine ⟨σ, ?_⟩
    intro edge hedge
    have hm : edge ∈ source.wiring.map
        (FullSourceReindexing.translateLink order) := by
      simpa [FullSourceReindexing.diagram] using hedge
    obtain ⟨original,horiginal,heq⟩ := List.mem_map.mp hm
    subst edge
    obtain ⟨hboundL,hboundR⟩ := hvalid original horiginal
    obtain ⟨i,hi⟩ := FiniteReindexing.position_complete order
      original.left.occurrence
      (hcomplete original.left.occurrence hboundL)
    obtain ⟨j,hj⟩ := FiniteReindexing.position_complete order
      original.right.occurrence
      (hcomplete original.right.occurrence hboundR)
    have hreadL := FiniteReindexing.position_sound order
      original.left.occurrence i hi
    have hreadR := FiniteReindexing.position_sound order
      original.right.occurrence j hj
    obtain ⟨ra,rb,hra,hrb,hcol,hpol,hterm⟩ :=
      hρ original horiginal
    obtain ⟨tplL,htplL⟩ :=
      source_template_defined source original.left.occurrence hboundL
    obtain ⟨tplR,htplR⟩ :=
      source_template_defined source original.right.occurrence hboundR
    have hRayL := ray_transport catalog source order
      original.left tplL i hi htplL
    have hRayR := ray_transport catalog source order
      original.right tplR j hj htplR
    refine ⟨ra,rb,?_,?_,hcol,hpol,?_⟩
    · simpa [FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort,hi] using hRayL.trans hra
    · simpa [FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort,hj] using hRayR.trans hrb
    · simpa [σ, FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort,hi,hj,hreadL,hreadR] using hterm
  · rintro ⟨ρ,hρ⟩
    let τ : Nat → Nat → Term Symbol :=
      fun old => ρ ((FiniteReindexing.position order old).getD 0)
    refine ⟨τ, ?_⟩
    intro original horiginal
    obtain ⟨hboundL,hboundR⟩ := hvalid original horiginal
    obtain ⟨i,hi⟩ := FiniteReindexing.position_complete order
      original.left.occurrence
      (hcomplete original.left.occurrence hboundL)
    obtain ⟨j,hj⟩ := FiniteReindexing.position_complete order
      original.right.occurrence
      (hcomplete original.right.occurrence hboundR)
    have hmem : FullSourceReindexing.translateLink order original ∈
        (FullSourceReindexing.diagram source order).wiring :=
      List.mem_map.mpr ⟨original,horiginal,rfl⟩
    obtain ⟨ra,rb,hra,hrb,hcol,hpol,hterm⟩ :=
      hρ (FullSourceReindexing.translateLink order original) hmem
    obtain ⟨tplL,htplL⟩ :=
      source_template_defined source original.left.occurrence hboundL
    obtain ⟨tplR,htplR⟩ :=
      source_template_defined source original.right.occurrence hboundR
    have hRayL := ray_transport catalog source order
      original.left tplL i hi htplL
    have hRayR := ray_transport catalog source order
      original.right tplR j hj htplR
    refine ⟨ra,rb,?_,?_,hcol,hpol,?_⟩
    · have hEq :
          occurrenceRay catalog
            (FullSourceReindexing.diagram source order)
            ⟨i,original.left.ray⟩ = some ra := by
        simpa [FullSourceReindexing.translateLink,
          ReindexedTree.translatedPort,hi] using hra
      exact hRayL.symm.trans hEq
    · have hEq :
          occurrenceRay catalog
            (FullSourceReindexing.diagram source order)
            ⟨j,original.right.ray⟩ = some rb := by
        simpa [FullSourceReindexing.translateLink,
          ReindexedTree.translatedPort,hj] using hrb
      exact hRayR.symm.trans hEq
    · simpa [τ, FullSourceReindexing.translateLink,
        ReindexedTree.translatedPort,hi,hj] using hterm

/-- The independently generated certified diagram has exactly the
    same global occurrence-scoped first-order correctness truth value
    as the original source, despite renumbering, edge reordering,
    and independent orientation reversals.

    Structural generation does not require that this judgment is true. -/
theorem finite_source_generated_correct_iff {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence) :
    ∃ cert : TreeGeneration.SpanningCertificate Symbol,
      cert.templates = catalog ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram ∧
      (JointlyCorrect catalog source ↔
       JointlyCorrect catalog cert.diagram) := by
  obtain ⟨cert,order,hcatalog,hnodup,hcomplete,hequiv,hreachable⟩ :=
    Study20Completeness.finite_connected_diagram_generates
      catalog source hconnected hvalid hlocal hinjective hbetween
  refine ⟨cert,hcatalog,hreachable,?_⟩
  exact (correct_iff_reindexed catalog source order hvalid hcomplete).trans
    (UndirectedSemantics.correct_iff catalog hequiv)

end CorrectnessReindexing
end TranscendentalSyntax
