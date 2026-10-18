import TranscendentalSyntax.ReindexedTree

/-!
# Prefix port freshness in the reindexed discovered tree

For a ray-injective input diagram and an independently certified
RayTrace.History, each next source parent ray is free in the *actual
reindexed tree-only diagram of the previous prefix*. This bridges
source-level pairwise ray disjointness and operational port-freshness.

The proof does not assume that the prefix has already been accepted
as TreeGeneration.CertifiedTree; it computes its selected wiring from
the original ray pairs and excludes every possible old incident edge.

The remaining induction must establish equality between that computed
prefix and the operational TreeGeneration.realize function.
-/

namespace TranscendentalSyntax
namespace TreePrefixFreshness

theorem parent_ray_free {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective source)
    {chosen : List (Port × Port)} {prefix : List Nat}
    (hprefix : RayTrace.History catalog source [0] chosen prefix)
    (p q : Port)
    (hparent : p.occurrence ∈ prefix)
    (hfresh : q.occurrence ∉ prefix)
    (hlink : RayTrace.OriginalPair catalog source p q) :
    (ReindexedTree.diagram source prefix chosen).Free
      (ReindexedTree.translatedPort prefix p) := by
  intro hused
  obtain ⟨edge, hedge, heither⟩ := hused
  have hmap : edge ∈ chosen.map (ReindexedTree.translatedLink prefix) := by
    simpa [ReindexedTree.diagram] using hedge
  obtain ⟨oldPair, hold, heq⟩ := List.mem_map.mp hmap
  subst edge
  obtain ⟨holdLeft, holdRight⟩ :=
    TraceLinearity.selected_vertices_visited catalog source
      hprefix oldPair hold
  obtain ⟨src,dst,holdLink,_,_,_⟩ :=
    RayTrace.selected_in_original catalog source hprefix oldPair hold
  obtain ⟨newSrc,newDst,hnewLink,_,_,_⟩ := hlink
  have hseparated := TraceLinearity.separated_of_fresh_child source hi
    (fun idx => idx ∈ prefix)
    oldPair.1 oldPair.2 p q holdLink hnewLink
    holdLeft holdRight hfresh
  have hdefLeft : ReindexedTree.PortDefined prefix oldPair.1 :=
    FiniteReindexing.position_complete prefix oldPair.1.occurrence holdLeft
  have hdefRight : ReindexedTree.PortDefined prefix oldPair.2 :=
    FiniteReindexing.position_complete prefix oldPair.2.occurrence holdRight
  have hdefParent : ReindexedTree.PortDefined prefix p :=
    FiniteReindexing.position_complete prefix p.occurrence hparent
  rcases heither with hleft | hright
  · have heq : ReindexedTree.translatedPort prefix oldPair.1 =
        ReindexedTree.translatedPort prefix p := by
      simpa [ReindexedTree.translatedLink] using hleft
    have holdEq := ReindexedLinearity.movePort_injective prefix
      oldPair.1 p
      (ReindexedTree.translatedPort prefix oldPair.1)
      (ReindexedTree.translatedPort prefix p)
      (ReindexedTree.successful_move prefix oldPair.1 hdefLeft)
      (ReindexedTree.successful_move prefix p hdefParent) heq
    exact hseparated.1 holdEq
  · have heq : ReindexedTree.translatedPort prefix oldPair.2 =
        ReindexedTree.translatedPort prefix p := by
      simpa [ReindexedTree.translatedLink] using hright
    have holdEq := ReindexedLinearity.movePort_injective prefix
      oldPair.2 p
      (ReindexedTree.translatedPort prefix oldPair.2)
      (ReindexedTree.translatedPort prefix p)
      (ReindexedTree.successful_move prefix oldPair.2 hdefRight)
      (ReindexedTree.successful_move prefix p hdefParent) heq
    exact hseparated.2.2.1 holdEq

end TreePrefixFreshness
end TranscendentalSyntax
