import TranscendentalSyntax.FiniteModel.SpanningCertificate

/-!
# Cardinality invariants of certified finite diagram generation

An ordered spanning-tree presentation with n branches and k chords has
n+1 occurrences and n+k links. Theorems count indexed link occurrences,
rather than quotienting execution witnesses by their residual values.

The existence of such a certificate for every independently given
connected finite graph is a separate open theorem.
-/

namespace TranscendentalSyntax
namespace TreeGeneration

private theorem foldTreeCounts (start : OccurrenceDiagram)
    (bs : List TreeBranch) :
    (bs.foldl
      (fun d b => d.extendExternal b.parent b.childTemplate b.childRay)
      start).instances.length = start.instances.length + bs.length ∧
    (bs.foldl
      (fun d b => d.extendExternal b.parent b.childTemplate b.childRay)
      start).wiring.length = start.wiring.length + bs.length := by
  induction bs generalizing start with
  | nil =>
      simp
  | cons b rest ih =>
      have h := ih (start := start.extendExternal b.parent b.childTemplate b.childRay)
      constructor
      · calc
          _ = (start.extendExternal b.parent b.childTemplate b.childRay).instances.length +
                rest.length := h.1
          _ = start.instances.length + (rest.length + 1) := by
                simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · calc
          _ = (start.extendExternal b.parent b.childTemplate b.childRay).wiring.length +
                rest.length := h.2
          _ = start.wiring.length + (rest.length + 1) := by
                simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem tree_counts (root : Nat) (bs : List TreeBranch) :
    (realize root bs).instances.length = bs.length + 1 ∧
    (realize root bs).wiring.length = bs.length := by
  have h := foldTreeCounts (Generation.seed root) bs
  constructor
  · simpa [realize, Generation.seed, Nat.add_comm] using h.1
  · simpa [realize, Generation.seed] using h.2

private theorem foldChordCounts (start : OccurrenceDiagram)
    (cs : List Chord) :
    (cs.foldl (fun d c => d.extendInternal c.first c.second)
      start).instances.length = start.instances.length ∧
    (cs.foldl (fun d c => d.extendInternal c.first c.second)
      start).wiring.length = start.wiring.length + cs.length := by
  induction cs generalizing start with
  | nil =>
      simp
  | cons c rest ih =>
      have h := ih (start := start.extendInternal c.first c.second)
      constructor
      · calc
          _ = (start.extendInternal c.first c.second).instances.length := h.1
          _ = start.instances.length := rfl
      · calc
          _ = (start.extendInternal c.first c.second).wiring.length +
                rest.length := h.2
          _ = start.wiring.length + (rest.length + 1) := by
                simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem chord_counts (start : OccurrenceDiagram) (cs : List Chord) :
    (installChords start cs).instances.length = start.instances.length ∧
    (installChords start cs).wiring.length =
      start.wiring.length + cs.length :=
  foldChordCounts start cs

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
