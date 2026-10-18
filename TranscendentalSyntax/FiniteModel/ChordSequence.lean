import TranscendentalSyntax.FiniteModel.ChordPersistence

/-!
# Ordering and translating the remaining independent source chords

We process remaining source links in reverse original-list order. This
lets a proof by cons induction append one certified chord after processing
the tail, exactly matching the CertifiedChords.append constructor.

Source ray injectivity prevents any one candidate source chord from
touching a different candidate chord, and injective occurrence reindexing
preserves those four ray inequalities.
-/

namespace TranscendentalSyntax
namespace ChordSequence

noncomputable def selectedBit (chosen : List (Port × Port)) (e : Link) : Bool := by
  classical
  exact decide (ChordSelection.Selected chosen e)

noncomputable def candidates
    (order : List Nat) (chosen : List (Port × Port))
    (edges : List Link) : List TreeGeneration.Chord := by
  classical
  exact (edges.reverse.filter
    (fun e => !selectedBit chosen e)).map
      (ChordCertification.translate order)

theorem candidates_cons
    (order : List Nat) (chosen : List (Port × Port))
    (head : Link) (tail : List Link) :
    candidates order chosen (head :: tail) =
      candidates order chosen tail ++
        (if selectedBit chosen head then []
         else [ChordCertification.translate order head]) := by
  classical
  by_cases hsel : ChordSelection.Selected chosen head
  · have hb : selectedBit chosen head = true := by
      simp [selectedBit, hsel]
    simp [candidates, List.reverse_cons,
      List.filter_append, List.map_append, hb]
  · have hb : selectedBit chosen head = false := by
      simp [selectedBit, hsel]
    simp [candidates, List.reverse_cons,
      List.filter_append, List.map_append, hb]

theorem candidate_from_source
    (order : List Nat) (chosen : List (Port × Port))
    (edges : List Link)
    (c : TreeGeneration.Chord) (hc : c ∈ candidates order chosen edges) :
    ∃ e ∈ edges, c = ChordCertification.translate order e := by
  classical
  unfold candidates at hc
  obtain ⟨e, hf, heq⟩ := List.mem_map.mp hc
  have hm : e ∈ edges.reverse := (List.mem_filter.mp hf).1
  exact ⟨e, by simpa using hm, heq.symm⟩

theorem endpoint_defined
    (source : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (order : List Nat)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (e : Link) (he : e ∈ source.wiring) :
    ReindexedTree.PortDefined order e.left ∧
      ReindexedTree.PortDefined order e.right := by
  obtain ⟨hl,hr⟩ := hvalid e he
  constructor
  · exact FiniteReindexing.position_complete order e.left.occurrence
      (hcomplete e.left.occurrence hl)
  · exact FiniteReindexing.position_complete order e.right.occurrence
      (hcomplete e.right.occurrence hr)

theorem translated_distinct
    (order : List Nat) (p q : Port)
    (hp : ReindexedTree.PortDefined order p)
    (hq : ReindexedTree.PortDefined order q)
    (hneq : p ≠ q) :
    ReindexedTree.translatedPort order p ≠
      ReindexedTree.translatedPort order q := by
  intro heq
  apply hneq
  exact ReindexedLinearity.movePort_injective order p q
    (ReindexedTree.translatedPort order p)
    (ReindexedTree.translatedPort order q)
    (ReindexedTree.successful_move order p hp)
    (ReindexedTree.successful_move order q hq)
    heq

/-- Every source-level disjointness inequality survives readdressing.
    We express it in the direction needed by free_after_chords. -/
theorem translated_avoids (source : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (order : List Nat)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (fresh old : Link)
    (hfresh : fresh ∈ source.wiring)
    (hold : old ∈ source.wiring)
    (hdis : Link.Disjoint fresh old) :
    (ReindexedTree.translatedPort order fresh.left ≠
        (ChordCertification.translate order old).first ∧
     ReindexedTree.translatedPort order fresh.left ≠
        (ChordCertification.translate order old).second) ∧
    (ReindexedTree.translatedPort order fresh.right ≠
        (ChordCertification.translate order old).first ∧
     ReindexedTree.translatedPort order fresh.right ≠
        (ChordCertification.translate order old).second) := by
  obtain ⟨hfl,hfr⟩ :=
    endpoint_defined source hvalid order hcomplete fresh hfresh
  obtain ⟨hol,hor⟩ :=
    endpoint_defined source hvalid order hcomplete old hold
  obtain ⟨hll,hlr,hrl,hrr⟩ := hdis
  simp only [ChordCertification.translate]
  exact ⟨⟨translated_distinct order fresh.left old.left hfl hol hll,
    translated_distinct order fresh.left old.right hfl hor hlr⟩,
    ⟨translated_distinct order fresh.right old.left hfr hol hrl,
    translated_distinct order fresh.right old.right hfr hor hrr⟩⟩

end ChordSequence
end TranscendentalSyntax
