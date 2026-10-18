import TranscendentalSyntax.TreePrefixFreshness

/-!
# One reindexed ray-trace step equals one operational external extension

The previously verified source-ray trace and finite reindexing define a
concrete tree-only seen: occurrences listed in discovery order and edges
represented by translated original ray pairs.

Here we prove the key computation theorem: appending a fresh discovered
child and its original parent-child ray pair produces EXACTLY the diagram
obtained by the operational `extendExternal` function on the old seen.

All already selected ports must reference previously discovered vertices;
a RayTrace.History provides precisely this property.

The theorem concerns the syntactic shape of the extension. Its legality
(source lookup, compatible rays, and free parent port) is proved in the
CertifiedTree extraction theorem using separate invariants.
-/

namespace TranscendentalSyntax
namespace TreePrefixUpdate

theorem translatedPort_stable
    (seen tail : List Nat) (p : Port)
    (h : p.occurrence ∈ seen) :
    ReindexedTree.translatedPort (seen ++ tail) p =
      ReindexedTree.translatedPort seen p := by
  simp [ReindexedTree.translatedPort,
    FiniteReindexing.position_append_stable seen tail p.occurrence h]

theorem translatedPort_fresh
    (seen : List Nat) (child : Port)
    (h : child.occurrence ∉ seen) :
    ReindexedTree.translatedPort
      (seen ++ [child.occurrence]) child =
        ⟨seen.length,child.ray⟩ := by
  simp [ReindexedTree.translatedPort,
    FiniteReindexing.position_snoc_fresh seen child.occurrence h]

/-- The independent reindexed-tree construction commutes with the
    primitive fresh-occurrence extension at each legal discovery. -/
theorem reindexed_snoc
    (source : OccurrenceDiagram)
    (seen : List Nat) (chosen : List (Port × Port))
    (p q : Port)
    (hprevious : ∀ pair ∈ chosen,
      pair.1.occurrence ∈ seen ∧ pair.2.occurrence ∈ seen)
    (hparent : p.occurrence ∈ seen)
    (hfresh : q.occurrence ∉ seen) :
    ReindexedTree.diagram source (seen ++ [q.occurrence])
      (chosen ++ [(p,q)]) =
    (ReindexedTree.diagram source seen chosen).extendExternal
      (ReindexedTree.translatedPort seen p)
      ((source.instances[q.occurrence]?).getD 0) q.ray := by
  have hmap :
      chosen.map (ReindexedTree.translatedLink
        (seen ++ [q.occurrence])) =
      chosen.map (ReindexedTree.translatedLink seen) := by
    apply List.map_congr_left
    intro pair hp
    obtain ⟨hleft,hright⟩ := hprevious pair hp
    simp [ReindexedTree.translatedLink,
      translatedPort_stable seen [q.occurrence] pair.1 hleft,
      translatedPort_stable seen [q.occurrence] pair.2 hright]
  have hnew :
      ReindexedTree.translatedLink
        (seen ++ [q.occurrence]) (p,q) =
      ⟨ReindexedTree.translatedPort seen p,
       ⟨seen.length,q.ray⟩⟩ := by
    simp [ReindexedTree.translatedLink,
      translatedPort_stable seen [q.occurrence] p hparent,
      translatedPort_fresh seen q hfresh]
  apply congrArg₂ OccurrenceDiagram.mk
  · simp [ReindexedTree.diagram, OccurrenceDiagram.extendExternal,
      FiniteReindexing.instancesInOrder, List.map_append]
  · simp [ReindexedTree.diagram, OccurrenceDiagram.extendExternal,
      List.map_append, hmap, hnew,
      FiniteReindexing.instancesInOrder]

end TreePrefixUpdate
end TranscendentalSyntax
