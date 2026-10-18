import TranscendentalSyntax.FiniteModel.ChordOrderInvariance

/-!
# Study 21 — A conservative equivalence of certified histories

Two certified spanning presentations are schedule-equivalent when
they have the same source root, the same ordered tree branches, and
the same multiset of internal chords.

This identifies reordering of *independent chord installation steps*
without identifying different tree choices, root choices, or arbitrary
graph isomorphisms. Both presentations must already be certified.
-/

namespace TranscendentalSyntax
namespace WitnessSchedule

open IndexedExecutionWitnesses

variable {Symbol : Type} {catalog : List (Star Symbol)}

/-- Equality of source root and tree presentation, together with
    multiset equality of the subsequently installed chords. -/
def Equivalent (a b : Candidate Symbol catalog) : Prop :=
  a.certificate.root = b.certificate.root ∧
  a.certificate.tree = b.certificate.tree ∧
  a.certificate.chords.Perm b.certificate.chords

theorem equivalent_refl (a : Candidate Symbol catalog) :
    Equivalent a a := by
  exact ⟨rfl,rfl,List.Perm.refl _⟩

theorem equivalent_symm (a b : Candidate Symbol catalog)
    (h : Equivalent a b) : Equivalent b a := by
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem equivalent_trans (a b c : Candidate Symbol catalog)
    (hab : Equivalent a b) (hbc : Equivalent b c) :
    Equivalent a c := by
  exact ⟨hab.1.trans hbc.1,
    hab.2.1.trans hbc.2.1,
    hab.2.2.trans hbc.2.2⟩

def setoid (Symbol : Type) (catalog : List (Star Symbol)) :
    Setoid (Candidate Symbol catalog) where
  r := Equivalent
  iseqv := ⟨
    (fun a => equivalent_refl a),
    (fun {a b} h => equivalent_symm a b h),
    (fun {a b c} hab hbc => equivalent_trans a b c hab hbc)⟩

/-- The completed diagrams agree on occurrence inventory and link
    membership; the underlying proof preserves multiplicity too. -/
theorem equivalent_same_links (a b : Candidate Symbol catalog)
    (h : Equivalent a b) :
    DiagramEquivalence.SameLinks
      a.certificate.diagram b.certificate.diagram := by
  have hbase :
      TreeGeneration.realize a.certificate.root a.certificate.tree =
      TreeGeneration.realize b.certificate.root b.certificate.tree := by
    rw [h.1,h.2.1]
  change DiagramEquivalence.SameLinks
    (TreeGeneration.installChords
      (TreeGeneration.realize a.certificate.root a.certificate.tree)
      a.certificate.chords)
    (TreeGeneration.installChords
      (TreeGeneration.realize b.certificate.root b.certificate.tree)
      b.certificate.chords)
  rw [hbase]
  exact ChordOrderInvariance.permuted_chords_same_links
    _ _ _ h.2.2

/-- Structural scheduling equivalence preserves joint correctness. -/
theorem equivalent_correct_iff (a b : Candidate Symbol catalog)
    (h : Equivalent a b) :
    JointlyCorrect catalog a.certificate.diagram ↔
    JointlyCorrect catalog b.certificate.diagram :=
  DiagramEquivalence.correct_iff catalog
    (equivalent_same_links a b h)

/-- The executable finite census accepts both equivalent certified
    presentations or rejects both; it does not yet quotient them. -/
theorem equivalent_success_iff [DecidableEq Symbol]
    (a b : Candidate Symbol catalog) (h : Equivalent a b) :
    (∃ α, output a = some α) ↔ (∃ β, output b = some β) := by
  rw [output_some_iff_correct,output_some_iff_correct]
  exact equivalent_correct_iff a b h

end WitnessSchedule
end TranscendentalSyntax
