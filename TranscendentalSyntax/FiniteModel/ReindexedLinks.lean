import TranscendentalSyntax.FiniteModel.ReindexedRays

/-!
# Readdressing original stellar ray links

Given a complete discovery order, each locally compatible original link
has reindexed endpoint ports with identical source-ray meanings and
the same template-level structural compatibility. This does NOT yet
install the links or prove the full generation converse.
-/

namespace TranscendentalSyntax
namespace ReindexedLinks

def CompatiblePorts {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (p q : Port) : Prop :=
  ∃ source target,
    d.instances[p.occurrence]? = some source ∧
    d.instances[q.occurrence]? = some target ∧
    TemplateCompatible catalog
      ⟨source, p.ray⟩ ⟨target, q.ray⟩

theorem original_pair_transport {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (order : List Nat)
    (hcomplete : ∀ i, i < d.instances.length → i ∈ order)
    (p q : Port)
    (hpair : RayTrace.OriginalPair catalog d p q) :
    ∃ p' q',
      FiniteReindexing.movePort order p = some p' ∧
      FiniteReindexing.movePort order q = some q' ∧
      occurrenceRay catalog (FiniteReindexing.reorderedSource d order) p' =
        occurrenceRay catalog d p ∧
      occurrenceRay catalog (FiniteReindexing.reorderedSource d order) q' =
        occurrenceRay catalog d q ∧
      CompatiblePorts catalog (FiniteReindexing.reorderedSource d order)
        p' q' := by
  obtain ⟨src, dst, _, hs, ht, hcompat⟩ := hpair
  have hpbound := OccurrenceBounds.lookup_in_bounds d p src hs
  have hqbound := OccurrenceBounds.lookup_in_bounds d q dst ht
  obtain ⟨ip, hip⟩ :=
    FiniteReindexing.position_complete order p.occurrence
      (hcomplete p.occurrence hpbound)
  obtain ⟨iq, hiq⟩ :=
    FiniteReindexing.position_complete order q.occurrence
      (hcomplete q.occurrence hqbound)
  have hpread := FiniteReindexing.position_sound order p.occurrence ip hip
  have hqread := FiniteReindexing.position_sound order q.occurrence iq hiq
  have hpt := FiniteReindexing.template_at_new_index d order
    p.occurrence ip src hpread hs
  have hqt := FiniteReindexing.template_at_new_index d order
    q.occurrence iq dst hqread ht
  refine ⟨⟨ip,p.ray⟩, ⟨iq,q.ray⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FiniteReindexing.movePort, hip]
  · simp [FiniteReindexing.movePort, hiq]
  · exact FiniteReindexing.ray_at_new_index catalog d order
      p.occurrence ip src p.ray hpread hs
  · exact FiniteReindexing.ray_at_new_index catalog d order
      q.occurrence iq dst q.ray hqread ht
  · exact ⟨src,dst,hpt,hqt,hcompat⟩

end ReindexedLinks
end TranscendentalSyntax
