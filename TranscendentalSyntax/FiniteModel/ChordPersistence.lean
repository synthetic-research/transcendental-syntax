import TranscendentalSyntax.FiniteModel.ChordCertification

/-!
# Port freshness and template stability under any finite chord sequence

Installation of internal chords never changes the source-template
inventory. A ray unused in the starting diagram remains unused after
a sequence of chord insertions if none of those inserted chords uses it.

These elementary invariants will be used to certify every remaining
source link, rather than only a single chord.
-/

namespace TranscendentalSyntax
namespace ChordPersistence

theorem free_extendInternal (d : OccurrenceDiagram)
    (a b p : Port)
    (hfree : d.Free p) (ha : p ≠ a) (hb : p ≠ b) :
    (d.extendInternal a b).Free p := by
  intro hused
  obtain ⟨e,he,hor⟩ := hused
  have hcase : e ∈ d.wiring ∨ e = ⟨a,b⟩ := by
    simpa [OccurrenceDiagram.extendInternal] using he
  rcases hcase with hold | hnew
  · exact hfree ⟨e,hold,hor⟩
  · subst e
    rcases hor with hp | hp
    · exact ha hp.symm
    · exact hb hp.symm

theorem free_after_chords
    (start : OccurrenceDiagram) (cs : List TreeGeneration.Chord)
    (p : Port)
    (hfree : start.Free p)
    (havoid : ∀ c ∈ cs, p ≠ c.first ∧ p ≠ c.second) :
    (TreeGeneration.installChords start cs).Free p := by
  induction cs generalizing start with
  | nil =>
      simpa [TreeGeneration.installChords] using hfree
  | cons c rest ih =>
      have hnone := havoid c (by simp)
      have hrest : ∀ x ∈ rest, p ≠ x.first ∧ p ≠ x.second := by
        intro x hx
        exact havoid x (by simp [hx])
      have hnext := free_extendInternal start c.first c.second p
        hfree hnone.1 hnone.2
      simpa [TreeGeneration.installChords, List.foldl_cons] using
        ih (start.extendInternal c.first c.second) hnext hrest

theorem instances_after_chords
    (start : OccurrenceDiagram) (cs : List TreeGeneration.Chord) :
    (TreeGeneration.installChords start cs).instances =
      start.instances := by
  induction cs generalizing start with
  | nil =>
      rfl
  | cons c rest ih =>
      simpa [TreeGeneration.installChords, List.foldl_cons,
        OccurrenceDiagram.extendInternal] using
        ih (start.extendInternal c.first c.second)

end ChordPersistence
end TranscendentalSyntax
