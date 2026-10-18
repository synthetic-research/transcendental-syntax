import TranscendentalSyntax.FiniteModel.ReindexedTree

/-!
# Prefix port freshness in the reindexed discovered tree

For a ray-injective input diagram and an independently certified
RayTrace.History, each next source parent ray is free in the *actual
reindexed tree-only diagram of the previous seen*. This bridges
source-level pairwise ray disjointness and operational port-freshness.

The proof does not assume that the seen has already been accepted
as TreeGeneration.CertifiedTree; it computes its selected wiring from
the original ray pairs and excludes every possible old incident edge.

The remaining induction must establish equality between that computed
seen and the operational TreeGeneration.realize function.
-/

namespace TranscendentalSyntax
namespace TreePrefixFreshness

theorem parent_ray_free {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective source)
    {chosen : List (Port × Port)} {seen : List Nat}
    (hprefix : RayTrace.History catalog source [0] chosen seen)
    (p q : Port)
    (hparent : p.occurrence ∈ seen)
    (hfresh : q.occurrence ∉ seen)
    (hlink : RayTrace.OriginalPair catalog source p q) :
    (ReindexedTree.diagram source seen chosen).Free
      (ReindexedTree.translatedPort seen p) := by
  intro hused
  obtain ⟨edge, hedge, heither⟩ := hused
  have hmap : edge ∈ chosen.map (ReindexedTree.translatedLink seen) := by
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
    (fun idx => idx ∈ seen)
    oldPair.1 oldPair.2 p q holdLink hnewLink
    holdLeft holdRight hfresh
  have hdefLeft : ReindexedTree.PortDefined seen oldPair.1 :=
    FiniteReindexing.position_complete seen oldPair.1.occurrence holdLeft
  have hdefRight : ReindexedTree.PortDefined seen oldPair.2 :=
    FiniteReindexing.position_complete seen oldPair.2.occurrence holdRight
  have hdefParent : ReindexedTree.PortDefined seen p :=
    FiniteReindexing.position_complete seen p.occurrence hparent
  rcases heither with hleft | hright
  · have heq : ReindexedTree.translatedPort seen oldPair.1 =
        ReindexedTree.translatedPort seen p := by
      simpa [ReindexedTree.translatedLink] using hleft
    have holdEq := ReindexedLinearity.movePort_injective seen
      oldPair.1 p
      (ReindexedTree.translatedPort seen oldPair.1)
      (ReindexedTree.translatedPort seen p)
      (ReindexedTree.successful_move seen oldPair.1 hdefLeft)
      (ReindexedTree.successful_move seen p hdefParent) heq
    exact hseparated.1 holdEq
  · have heq : ReindexedTree.translatedPort seen oldPair.2 =
        ReindexedTree.translatedPort seen p := by
      simpa [ReindexedTree.translatedLink] using hright
    have holdEq := ReindexedLinearity.movePort_injective seen
      oldPair.2 p
      (ReindexedTree.translatedPort seen oldPair.2)
      (ReindexedTree.translatedPort seen p)
      (ReindexedTree.successful_move seen oldPair.2 hdefRight)
      (ReindexedTree.successful_move seen p hdefParent) heq
    exact hseparated.2.2.1 holdEq

end TreePrefixFreshness
end TranscendentalSyntax
