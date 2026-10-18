import TranscendentalSyntax.FiniteModel.ChordStart

/-!
# A genuine certified chord added to the extracted stellar tree

A source link not chosen for the spanning tree can be reindexed and
installed as a valid internal chord, provided its two occurrence indices
are distinct, as required by the current structural grammar.

This constructs a TreeGeneration.CertifiedChords proof for a singleton
rather than merely showing that the candidate endpoints are free.
-/

namespace TranscendentalSyntax
namespace ChordCertification

def translate (order : List Nat) (e : Link) : TreeGeneration.Chord :=
  ⟨ReindexedTree.translatedPort order e.left,
   ReindexedTree.translatedPort order e.right⟩

theorem certify_single {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (edge : Link) (he : edge ∈ ChordSelection.Remaining source chosen)
    (hdifferent : edge.left.occurrence ≠ edge.right.occurrence) :
    TreeGeneration.CertifiedChords catalog
      (ReindexedTree.diagram source order chosen)
      [translate order edge] := by
  obtain ⟨heSource, hnot⟩ :=
    ChordSelection.remaining_not_selected source chosen edge he
  obtain ⟨src,dst,hs,ht,hcompatible⟩ := hlocal edge heSource
  obtain ⟨hbl,hbr⟩ := hvalid edge heSource
  obtain ⟨i, hi⟩ := FiniteReindexing.position_complete order
    edge.left.occurrence (hcomplete edge.left.occurrence hbl)
  obtain ⟨j, hj⟩ := FiniteReindexing.position_complete order
    edge.right.occurrence (hcomplete edge.right.occurrence hbr)
  have hsource :
      (ReindexedTree.diagram source order chosen).instances[
        (translate order edge).first.occurrence]? = some src := by
    have hlookup := FiniteReindexing.template_at_new_index source order
      edge.left.occurrence i src
      (FiniteReindexing.position_sound order edge.left.occurrence i hi)
      hs
    simpa [translate, ReindexedTree.diagram,
      ReindexedTree.translatedPort, hi] using hlookup
  have htarget :
      (ReindexedTree.diagram source order chosen).instances[
        (translate order edge).second.occurrence]? = some dst := by
    have hlookup := FiniteReindexing.template_at_new_index source order
      edge.right.occurrence j dst
      (FiniteReindexing.position_sound order edge.right.occurrence j hj)
      ht
    simpa [translate, ReindexedTree.diagram,
      ReindexedTree.translatedPort, hj] using hlookup
  have hdifferentNew :
      (translate order edge).first.occurrence ≠
        (translate order edge).second.occurrence := by
    intro hEq
    have hij : i = j := by
      simpa [translate, ReindexedTree.translatedPort, hi, hj] using hEq
    apply hdifferent
    apply FiniteReindexing.position_injective order
      edge.left.occurrence edge.right.occurrence i hi
    simpa [hij] using hj
  obtain ⟨hfreeL,hfreeR⟩ :=
    ChordStart.remaining_endpoints_free catalog source
      hinjective hvalid order chosen htrace hcomplete edge he
  apply TreeGeneration.CertifiedChords.append (translate order edge)
    src dst (TreeGeneration.CertifiedChords.empty)
  · simpa [TreeGeneration.installChords_nil] using hsource
  · simpa [TreeGeneration.installChords_nil] using htarget
  · exact hdifferentNew
  · simpa [translate, TreeGeneration.installChords_nil] using hfreeL
  · simpa [translate, TreeGeneration.installChords_nil] using hfreeR
  · exact hcompatible

end ChordCertification
end TranscendentalSyntax
