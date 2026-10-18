import TranscendentalSyntax.FiniteModel.GeneratedIncidence

namespace TranscendentalSyntax
namespace Study20Completeness

/-- Finite generation, modulo a complete reindexing and unoriented
    incidence, for connected locally compatible ray-injective diagrams
    whose links join distinct occurrences. -/
theorem finite_connected_diagram_generates {Symbol : Type}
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
      order.Nodup ∧
      (∀ i, i < source.instances.length → i ∈ order) ∧
      UndirectedSemantics.Equivalent
        (FullSourceReindexing.diagram source order) cert.diagram ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram := by
  obtain ⟨cert,order,chosen,hcatalog,htrace,hnodup,hcomplete,
    hchords,hdiagram⟩ :=
    Study20Converse.connected_source_has_spanning_certificate
      catalog source hconnected hvalid hlocal hinjective hbetween
  have hequiv :=
    GeneratedIncidence.assembled_equivalent catalog source order
      chosen htrace
  have heq : cert.diagram =
      FullSourceReindexing.assembled source order chosen := by
    simpa [FullSourceReindexing.assembled] using hdiagram
  refine ⟨cert,order,hcatalog,hnodup,hcomplete,?_,?_⟩
  · rw [heq]
    exact hequiv
  · exact hcatalog ▸ TreeGeneration.certificate_generates cert

end Study20Completeness
end TranscendentalSyntax
