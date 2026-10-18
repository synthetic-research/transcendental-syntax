import TranscendentalSyntax.TreePrefixFreshness

/-!
# One reindexed ray-trace step equals one operational external extension

The previously verified source-ray trace and finite reindexing define a
concrete tree-only prefix: occurrences listed in discovery order and edges
represented by translated original ray pairs.

Here we prove the key computation theorem: appending a fresh discovered
child and its original parent-child ray pair produces EXACTLY the diagram
obtained by the operational `extendExternal` function on the old prefix.

All already selected ports must reference previously discovered vertices;
a RayTrace.History provides precisely this property.

The theorem concerns the syntactic shape of the extension. Its legality
(source lookup, compatible rays, and free parent port) is proved in the
CertifiedTree extraction theorem using separate invariants.
-/

namespace TranscendentalSyntax
namespace TreePrefixUpdate

theorem translatedPort_stable
    (prefix tail : List Nat) (p : Port)
    (h : p.occurrence ∈ prefix) :
    ReindexedTree.translatedPort (prefix ++ tail) p =
      ReindexedTree.translatedPort prefix p := by
  simp [ReindexedTree.translatedPort,
    FiniteReindexing.position_append_stable prefix tail p.occurrence h]

theorem translatedPort_fresh
    (prefix : List Nat) (child : Port)
    (h : child.occurrence ∉ prefix) :
    ReindexedTree.translatedPort
      (prefix ++ [child.occurrence]) child =
        ⟨prefix.length,child.ray⟩ := by
  simp [ReindexedTree.translatedPort,
    FiniteReindexing.position_snoc_fresh prefix child.occurrence h]

/-- The independent reindexed-tree construction commutes with the
    primitive fresh-occurrence extension at each legal discovery. -/
theorem reindexed_snoc
    (source : OccurrenceDiagram)
    (prefix : List Nat) (chosen : List (Port × Port))
    (p q : Port)
    (hprevious : ∀ pair ∈ chosen,
      pair.1.occurrence ∈ prefix ∧ pair.2.occurrence ∈ prefix)
    (hparent : p.occurrence ∈ prefix)
    (hfresh : q.occurrence ∉ prefix) :
    ReindexedTree.diagram source (prefix ++ [q.occurrence])
      (chosen ++ [(p,q)]) =
    (ReindexedTree.diagram source prefix chosen).extendExternal
      (ReindexedTree.translatedPort prefix p)
      ((source.instances[q.occurrence]?).getD 0) q.ray := by
  have hmap :
      chosen.map (ReindexedTree.translatedLink
        (prefix ++ [q.occurrence])) =
      chosen.map (ReindexedTree.translatedLink prefix) := by
    apply List.map_congr_left
    intro pair hp
    obtain ⟨hleft,hright⟩ := hprevious pair hp
    simp [ReindexedTree.translatedLink,
      translatedPort_stable prefix [q.occurrence] pair.1 hleft,
      translatedPort_stable prefix [q.occurrence] pair.2 hright]
  have hnew :
      ReindexedTree.translatedLink
        (prefix ++ [q.occurrence]) (p,q) =
      ⟨ReindexedTree.translatedPort prefix p,
       ⟨prefix.length,q.ray⟩⟩ := by
    simp [ReindexedTree.translatedLink,
      translatedPort_stable prefix [q.occurrence] p hparent,
      translatedPort_fresh prefix q hfresh]
  apply congrArg₂ OccurrenceDiagram.mk
  · simp [ReindexedTree.diagram, OccurrenceDiagram.extendExternal,
      FiniteReindexing.instancesInOrder, List.map_append]
  · simp [ReindexedTree.diagram, OccurrenceDiagram.extendExternal,
      List.map_append, hmap, hnew,
      FiniteReindexing.instancesInOrder]

end TreePrefixUpdate
end TranscendentalSyntax
