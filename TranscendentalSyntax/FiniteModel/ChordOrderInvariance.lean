import TranscendentalSyntax.FiniteModel.IndexedExecutionWitnesses
import TranscendentalSyntax.FiniteModel.DiagramEquivalence

/-!
# Study 21 — Independent chord scheduling and witness identity

When the spanning tree is fixed, installing the same chord list in
different orders preserves the full multiset of links, not merely
membership. The ordering of such independent chord steps is therefore
presentation data, not a change to the completed structural diagram.

We retain link multiplicity in the proof, rather than using the
weaker extensional SameLinks relation as the definition of equality.
No claim is made yet for reordering tree steps that allocate fresh
occurrence identifiers, or for unrestricted stellar executions.
-/

namespace TranscendentalSyntax
namespace ChordOrderInvariance

open TreeGeneration

/-- Internal chord insertion does not change occurrence identities. -/
theorem installChords_instances
    (start : OccurrenceDiagram) (cs : List Chord) :
    (installChords start cs).instances = start.instances := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
      change (installChords (start.extendInternal c.first c.second) cs).instances =
        start.instances
      rw [ih]
      rfl

/-- Chord insertion appends exactly the chosen links, including
    repeated links (if present). This makes multiplicity explicit. -/
theorem installChords_wiring
    (start : OccurrenceDiagram) (cs : List Chord) :
    (installChords start cs).wiring =
      start.wiring ++
        cs.map (fun c => {left := c.first, right := c.second}) := by
  induction cs generalizing start with
  | nil =>
      simp [installChords]
  | cons c cs ih =>
      change (installChords (start.extendInternal c.first c.second) cs).wiring =
        start.wiring ++
          (c :: cs).map (fun c => {left := c.first, right := c.second})
      rw [ih]
      simp [OccurrenceDiagram.extendInternal, List.append_assoc]

/-- Permuting scheduled chords preserves the *multiset* of all
    installed links, rather than just extensional edge membership. -/
theorem permuted_chords_same_wiring
    (start : OccurrenceDiagram) (cs ds : List Chord)
    (h : cs.Perm ds) :
    (installChords start cs).wiring.Perm
      (installChords start ds).wiring := by
  rw [installChords_wiring, installChords_wiring]
  exact List.Perm.append_left _
    (h.map (fun c : Chord => (⟨c.first, c.second⟩ : Link)))

/-- Existing graph-equivalence invariants apply to the stronger
    multiset-preserving chord-order equivalence. -/
theorem permuted_chords_same_links
    (start : OccurrenceDiagram) (cs ds : List Chord)
    (h : cs.Perm ds) :
    DiagramEquivalence.SameLinks
      (installChords start cs) (installChords start ds) := by
  refine ⟨?_, ?_⟩
  · rw [installChords_instances, installChords_instances]
  · intro link
    exact (permuted_chords_same_wiring start cs ds h).mem_iff

/-- Joint semantic correctness is unchanged by the order in which
    independently permissible chords were installed. -/
theorem permuted_chords_correct_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    (start : OccurrenceDiagram) (cs ds : List Chord)
    (h : cs.Perm ds) :
    JointlyCorrect catalog (installChords start cs) ↔
    JointlyCorrect catalog (installChords start ds) :=
  DiagramEquivalence.correct_iff catalog
    (permuted_chords_same_links start cs ds h)

end ChordOrderInvariance
end TranscendentalSyntax
