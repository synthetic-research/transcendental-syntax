import TranscendentalSyntax.FiniteModel.ChordSequenceCertification

/-!
# Study 20: construction of a complete stellar spanning certificate

A connected, finite, occurrence-index-valid, locally compatible,
ray-injective source diagram admits a complete operational construction:
first a certified spanning tree with consecutively reindexed occurrences,
then a certified list containing every original unselected source link.

The current internal-link grammar only allows connections between
distinct occurrences. The theorem explicitly requires this source
well-formedness condition; ray injectivity alone does not imply it.

The result constructs an actual SpanningCertificate, and therefore
operational reachability, not merely a proof of individual chord
admissibility. A separate extensional/semantic equivalence theorem is
needed to identify the generated diagram with the fully reindexed
original input, independent of link ordering and orientation.
-/

namespace TranscendentalSyntax
namespace Study20Converse

theorem connected_source_has_spanning_certificate {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence) :
    ∃ (cert : TreeGeneration.SpanningCertificate Symbol)
      (order : List Nat) (chosen : List (Port × Port)),
      cert.templates = catalog ∧
      RayTrace.History catalog source [0] chosen order ∧
      order.Nodup ∧
      (∀ i, i < source.instances.length → i ∈ order) ∧
      cert.chords =
        ChordSequence.candidates order chosen source.wiring ∧
      cert.diagram =
        TreeGeneration.installChords
          (ReindexedTree.diagram source order chosen)
          (ChordSequence.candidates order chosen source.wiring) := by
  obtain ⟨root,order,chosen,branches,htrace,hnodup,hcomplete,hvalidTree,htreeEq⟩ :=
    CertifiedTreeExtraction.connected_source_has_certified_tree catalog
      source hconnected hvalid hlocal hinjective
  have hvalidChords :=
    ChordSequenceCertification.certify_all_remaining catalog source
      hinjective hvalid hlocal hbetween
      order chosen htrace hcomplete
  let cert : TreeGeneration.SpanningCertificate Symbol := {
    templates := catalog
    root := root
    tree := branches
    treeValid := hvalidTree
    chords := ChordSequence.candidates order chosen source.wiring
    chordsValid := by
      rw [htreeEq]
      exact hvalidChords
  }
  refine ⟨cert,order,chosen,rfl,htrace,hnodup,hcomplete,rfl,?_⟩
  change TreeGeneration.installChords (TreeGeneration.realize root branches)
      (ChordSequence.candidates order chosen source.wiring) =
    TreeGeneration.installChords (ReindexedTree.diagram source order chosen)
      (ChordSequence.candidates order chosen source.wiring)
  rw [htreeEq]

theorem connected_source_operationally_generated {Symbol : Type}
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
        (Generation.seed cert.root) cert.diagram := by
  obtain ⟨cert,order,chosen,htemplates,htrace,hnodup,hcomplete,
    hchords,hdiagram⟩ :=
    connected_source_has_spanning_certificate catalog source
      hconnected hvalid hlocal hinjective hbetween
  exact ⟨cert,htemplates,
    htemplates ▸ TreeGeneration.certificate_generates cert⟩

end Study20Converse
end TranscendentalSyntax
