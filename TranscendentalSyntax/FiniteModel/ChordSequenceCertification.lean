import TranscendentalSyntax.FiniteModel.ChordSequence

/-!
# Certifying all unselected original source links as sequential chords

The original source wiring is pairwise port-disjoint. We process its links
in reverse order; when an edge was selected for the spanning tree, we skip
it. Otherwise we append its reindexed chord after the previously processed
links.

Every newly added chord is free in the original certified tree because
it was not selected, and remains free after the previously added chords
because these are translations of *different* original links. The
source-template inventory is unaffected by earlier chord insertions.

The theorem works for arbitrary finite lengths and assumes only local
rather than joint global unification correctness. As in the current
structural grammar, all source links must join distinct occurrences.
-/

namespace TranscendentalSyntax
namespace ChordSequenceCertification

theorem translated_chord_data {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (order : List Nat) (chosen : List (Port × Port))
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (e : Link) (he : e ∈ source.wiring)
    (hdifferent : e.left.occurrence ≠ e.right.occurrence) :
    ∃ src dst,
      (ReindexedTree.diagram source order chosen).instances[
          (ChordCertification.translate order e).first.occurrence]? = some src ∧
      (ReindexedTree.diagram source order chosen).instances[
          (ChordCertification.translate order e).second.occurrence]? = some dst ∧
      (ChordCertification.translate order e).first.occurrence ≠
          (ChordCertification.translate order e).second.occurrence ∧
      TemplateCompatible catalog
        ⟨src, (ChordCertification.translate order e).first.ray⟩
        ⟨dst, (ChordCertification.translate order e).second.ray⟩ := by
  obtain ⟨src,dst,hs,ht,hcompatible⟩ := hlocal e he
  obtain ⟨hbL,hbR⟩ := hvalid e he
  obtain ⟨i,hi⟩ := FiniteReindexing.position_complete order
    e.left.occurrence (hcomplete e.left.occurrence hbL)
  obtain ⟨j,hj⟩ := FiniteReindexing.position_complete order
    e.right.occurrence (hcomplete e.right.occurrence hbR)
  have hreadL := FiniteReindexing.position_sound order e.left.occurrence i hi
  have hreadR := FiniteReindexing.position_sound order e.right.occurrence j hj
  have htplL := FiniteReindexing.template_at_new_index source order
    e.left.occurrence i src hreadL hs
  have htplR := FiniteReindexing.template_at_new_index source order
    e.right.occurrence j dst hreadR ht
  have hleft :
      (ReindexedTree.diagram source order chosen).instances[
        (ChordCertification.translate order e).first.occurrence]? = some src := by
    simpa [ReindexedTree.diagram, ChordCertification.translate,
      ReindexedTree.translatedPort, hi] using htplL
  have hright :
      (ReindexedTree.diagram source order chosen).instances[
        (ChordCertification.translate order e).second.occurrence]? = some dst := by
    simpa [ReindexedTree.diagram, ChordCertification.translate,
      ReindexedTree.translatedPort, hj] using htplR
  have hneq :
      (ChordCertification.translate order e).first.occurrence ≠
      (ChordCertification.translate order e).second.occurrence := by
    intro heq
    have hij : i = j := by
      simpa [ChordCertification.translate, ReindexedTree.translatedPort,
        hi, hj] using heq
    apply hdifferent
    apply FiniteReindexing.position_injective order
      e.left.occurrence e.right.occurrence i hi
    simpa [hij] using hj
  refine ⟨src,dst,hleft,hright,hneq,?_⟩
  simpa [ChordCertification.translate, ReindexedTree.translatedPort] using
    hcompatible

/-- Any pairwise ray-disjoint finite sublist of the original source wiring
    admits a certified sequence containing exactly its non-tree links
    (in reverse list order). All links must join distinct occurrences. -/
theorem certify_sublist {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (edges : List Link) :
    (∀ e ∈ edges, e ∈ source.wiring) →
    edges.Pairwise Link.Disjoint →
    TreeGeneration.CertifiedChords catalog
      (ReindexedTree.diagram source order chosen)
      (ChordSequence.candidates order chosen edges) := by
  classical
  induction edges with
  | nil =>
      intro _ _
      simpa [ChordSequence.candidates] using
        (TreeGeneration.CertifiedChords.empty :
          TreeGeneration.CertifiedChords catalog
            (ReindexedTree.diagram source order chosen) [])
  | cons head tail ih =>
      intro hsubset hpair
      cases hpair with
      | cons hhead htail =>
          have hheadSource : head ∈ source.wiring :=
            hsubset head (by simp)
          have hsubsetTail : ∀ e ∈ tail, e ∈ source.wiring := by
            intro e he
            exact hsubset e (by simp [he])
          have hpast := ih hsubsetTail htail
          by_cases hselected : ChordSelection.Selected chosen head
          · have hb : ChordSequence.selectedBit chosen head = true := by
              simp [ChordSequence.selectedBit, hselected]
            have hdecomp :
                ChordSequence.candidates order chosen (head :: tail) =
                  ChordSequence.candidates order chosen tail := by
              simp [ChordSequence.candidates_cons, hb]
            rw [hdecomp]
            exact hpast
          · have hb : ChordSequence.selectedBit chosen head = false := by
              simp [ChordSequence.selectedBit, hselected]
            have hdecomp :
                ChordSequence.candidates order chosen (head :: tail) =
                  ChordSequence.candidates order chosen tail ++
                    [ChordCertification.translate order head] := by
              simp [ChordSequence.candidates_cons, hb]
            have hrem : head ∈ ChordSelection.Remaining source chosen :=
              (ChordSelection.remaining_mem_iff source chosen head).mpr
                ⟨hheadSource, hselected⟩
            let start := ReindexedTree.diagram source order chosen
            let prior := ChordSequence.candidates order chosen tail
            obtain ⟨hfreeL,hfreeR⟩ :=
              ChordStart.remaining_endpoints_free catalog source
                hinjective hvalid order chosen htrace hcomplete head hrem
            have havoidL :
                ∀ c ∈ prior,
                  ReindexedTree.translatedPort order head.left ≠ c.first ∧
                  ReindexedTree.translatedPort order head.left ≠ c.second := by
              intro c hc
              obtain ⟨old,hold,hceq⟩ :=
                ChordSequence.candidate_from_source order chosen tail c hc
              have holdSource : old ∈ source.wiring :=
                hsubsetTail old hold
              have hdis : Link.Disjoint head old := hhead old hold
              have hsep := ChordSequence.translated_avoids source hvalid order
                hcomplete head old hheadSource holdSource hdis
              rw [hceq]
              exact hsep.1
            have havoidR :
                ∀ c ∈ prior,
                  ReindexedTree.translatedPort order head.right ≠ c.first ∧
                  ReindexedTree.translatedPort order head.right ≠ c.second := by
              intro c hc
              obtain ⟨old,hold,hceq⟩ :=
                ChordSequence.candidate_from_source order chosen tail c hc
              have holdSource : old ∈ source.wiring :=
                hsubsetTail old hold
              have hdis : Link.Disjoint head old := hhead old hold
              have hsep := ChordSequence.translated_avoids source hvalid order
                hcomplete head old hheadSource holdSource hdis
              rw [hceq]
              exact hsep.2
            have hfreeAfterL :
                (TreeGeneration.installChords start prior).Free
                  (ChordCertification.translate order head).first := by
              exact ChordPersistence.free_after_chords start prior
                (ReindexedTree.translatedPort order head.left)
                hfreeL havoidL
            have hfreeAfterR :
                (TreeGeneration.installChords start prior).Free
                  (ChordCertification.translate order head).second := by
              exact ChordPersistence.free_after_chords start prior
                (ReindexedTree.translatedPort order head.right)
                hfreeR havoidR
            obtain ⟨src,dst,hsrc,hdst,hdiff,hcompatible⟩ :=
              translated_chord_data catalog source hvalid hlocal
                order chosen hcomplete head hheadSource
                (hbetween head hheadSource)
            have hinstances := ChordPersistence.instances_after_chords
              start prior
            have hsrcAfter :
                (TreeGeneration.installChords start prior).instances[
                  (ChordCertification.translate order head).first.occurrence]? =
                  some src := by
              rw [hinstances]
              exact hsrc
            have hdstAfter :
                (TreeGeneration.installChords start prior).instances[
                  (ChordCertification.translate order head).second.occurrence]? =
                  some dst := by
              rw [hinstances]
              exact hdst
            have hnext :
                TreeGeneration.CertifiedChords catalog start
                  (prior ++ [ChordCertification.translate order head]) :=
              TreeGeneration.CertifiedChords.append
                (ChordCertification.translate order head) src dst
                hpast hsrcAfter hdstAfter hdiff
                hfreeAfterL hfreeAfterR hcompatible
            rw [hdecomp]
            exact hnext

/-- The complete source wiring, filtered by original tree selection and
    reindexed, yields a valid arbitrary-length internal-chord certificate. -/
theorem certify_all_remaining {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order) :
    TreeGeneration.CertifiedChords catalog
      (ReindexedTree.diagram source order chosen)
      (ChordSequence.candidates order chosen source.wiring) := by
  apply certify_sublist catalog source hinjective hvalid hlocal
    hbetween order chosen htrace hcomplete source.wiring
  · intro e he
    exact he
  · exact hinjective.1

end ChordSequenceCertification
end TranscendentalSyntax
