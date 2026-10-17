import TranscendentalSyntax.SpanningCertificate

/-!
# Cardinality invariants of certified finite diagram generation

A certified spanning-tree presentation with n tree branches and k extra
chords has precisely n+1 indexed occurrences and n+k selected links.
This counts indexed links, without quotienting parallel observations.

These are the structural numerical invariants underlying the spanning-tree
argument in Study 20, not a proof of certificate existence for arbitrary
connected graphs.
-/

namespace TranscendentalSyntax
namespace TreeGeneration

theorem tree_counts (root : Nat) (bs : List TreeBranch) :
    (realize root bs).instances.length = bs.length + 1 ∧
    (realize root bs).wiring.length = bs.length := by
  induction bs using List.reverseRecOn with
  | nil =>
      simp [realize, Generation.seed]
  | append bs b ih =>
      constructor
      · rw [realize_snoc, OccurrenceDiagram.extendExternal_instances_length]
        rw [ih.1]
        simp
      · rw [realize_snoc, OccurrenceDiagram.extendExternal_wiring_length]
        rw [ih.2]
        simp

theorem chord_counts (start : OccurrenceDiagram) (cs : List Chord) :
    (installChords start cs).instances.length = start.instances.length ∧
    (installChords start cs).wiring.length =
      start.wiring.length + cs.length := by
  induction cs using List.reverseRecOn with
  | nil =>
      simp [installChords]
  | append cs c ih =>
      constructor
      · rw [installChords_snoc]
        simpa [OccurrenceDiagram.extendInternal] using ih.1
      · rw [installChords_snoc, OccurrenceDiagram.extendInternal_wiring_length]
        rw [ih.2]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The count follows from the certificate presentation, regardless of the
    corresponding source terms and unification constraints. -/
theorem certificate_counts {Symbol : Type}
    (c : SpanningCertificate Symbol) :
    c.diagram.instances.length = c.tree.length + 1 ∧
    c.diagram.wiring.length = c.tree.length + c.chords.length := by
  have ht := tree_counts c.root c.tree
  have hc := chord_counts (realize c.root c.tree) c.chords
  constructor
  · exact hc.1.trans ht.1
  · exact hc.2.trans (congrArg (fun n => n + c.chords.length) ht.2)

end TreeGeneration
end TranscendentalSyntax
