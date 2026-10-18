import TranscendentalSyntax.FiniteModel.Study20Converse

/-!
# Complete source-link coverage by tree selection or certified chords

The full construction has two disjoint structural phases:
- one original ray pair per discovery-tree edge; and
- each remaining original source link, selected up to orientation,
  translated and installed as an internal chord.

This module verifies the finite decomposition of original links and
the source membership of every emitted chord. The final equivalence
of the generated diagram and fully reindexed source under undirected
incidence is a separate theorem.
-/

namespace TranscendentalSyntax
namespace ChordCoverage

/-- An unselected source edge is included in the finite reverse-ordered
    chord list; the proof uses the exact Boolean selection predicate. -/
theorem unselected_mem_candidates
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port))
    (e : Link) (he : e ∈ source.wiring)
    (hnot : ¬ ChordSelection.Selected chosen e) :
    ChordCertification.translate order e ∈
      ChordSequence.candidates order chosen source.wiring := by
  classical
  have hb : ChordSequence.selectedBit chosen e = false := by
    simp [ChordSequence.selectedBit, hnot]
  have hfiltered : e ∈
      (source.wiring.reverse.filter
        (fun edge => ! ChordSequence.selectedBit chosen edge)) := by
    apply List.mem_filter.mpr
    constructor
    · simpa using he
    · simp [hb]
  unfold ChordSequence.candidates
  exact List.mem_map.mpr
    ⟨e,hfiltered,rfl⟩

/-- Conversely, every emitted chord is the readdressing of an
    unselected original source link. No fabricated chord is possible. -/
theorem candidate_is_unselected
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port))
    (c : TreeGeneration.Chord)
    (hc : c ∈ ChordSequence.candidates order chosen source.wiring) :
    ∃ e ∈ source.wiring,
      ¬ ChordSelection.Selected chosen e ∧
      c = ChordCertification.translate order e := by
  classical
  unfold ChordSequence.candidates at hc
  obtain ⟨e,he,htranslate⟩ := List.mem_map.mp hc
  obtain ⟨heReverse,hfilter⟩ := List.mem_filter.mp he
  have heSource : e ∈ source.wiring := by
    simpa using heReverse
  have hnot : ¬ ChordSelection.Selected chosen e := by
    have hb : ChordSequence.selectedBit chosen e = false := by
      cases hdec : ChordSequence.selectedBit chosen e with
      | false => rfl
      | true =>
          simp [hdec] at hfilter
    intro hsel
    have htrue : ChordSequence.selectedBit chosen e = true := by
      simp [ChordSequence.selectedBit, hsel]
    rw [htrue] at hb
    cases hb
  exact ⟨e,heSource,hnot,htranslate.symm⟩

/-- Exhaustive structural partition of the original source's link set,
    with tree links identified up to orientation. -/
theorem every_source_link_accounted_for
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port))
    (e : Link) (he : e ∈ source.wiring) :
    ChordSelection.Selected chosen e ∨
      ChordCertification.translate order e ∈
        ChordSequence.candidates order chosen source.wiring := by
  classical
  by_cases h : ChordSelection.Selected chosen e
  · exact Or.inl h
  · exact Or.inr (unselected_mem_candidates source order chosen e he h)

end ChordCoverage
end TranscendentalSyntax
