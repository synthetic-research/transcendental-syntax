import TranscendentalSyntax.FiniteModel.ChordSelection

/-!
# Admissibility of a remaining original chord after tree extraction

An original unselected link has both endpoints free in the independently
reindexed and certified tree-only diagram. Source ray-injectivity excludes
all selected tree links from consuming either source ray; the injective
occurrence readdressing transfers this exclusion to the target ports.

The statement concerns the entire selected tree, not merely a graph cut.
-/

namespace TranscendentalSyntax
namespace ChordStart

theorem remaining_endpoint_free {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (edge : Link) (he : edge ∈ ChordSelection.Remaining source chosen)
    (port : Port) (hport : port = edge.left ∨ port = edge.right) :
    (ReindexedTree.diagram source order chosen).Free
      (ReindexedTree.translatedPort order port) := by
  obtain ⟨heSource,_⟩ :=
    ChordSelection.remaining_not_selected source chosen edge he
  obtain ⟨hleftBound,hrightBound⟩ := hvalid edge heSource
  have hportBound : port.occurrence < source.instances.length := by
    rcases hport with h | h
    · simpa [h] using hleftBound
    · simpa [h] using hrightBound
  have hportDefined : ReindexedTree.PortDefined order port :=
    FiniteReindexing.position_complete order port.occurrence
      (hcomplete port.occurrence hportBound)
  intro hu
  obtain ⟨occupied,hoccupied,hor⟩ := hu
  have hm : occupied ∈
      chosen.map (ReindexedTree.translatedLink order) := by
    simpa [ReindexedTree.diagram] using hoccupied
  obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp hm
  subst occupied
  have hsep := ChordSelection.remaining_separated_from_tree
    catalog source hinjective htrace edge he pair hpair
  have hpairDefined := ReindexedTree.trace_ports_defined catalog source
    order chosen htrace hcomplete pair hpair
  have hneqFirst : pair.1 ≠ port := by
    rcases hport with hp | hp
    · subst port
      exact hsep.1
    · subst port
      exact hsep.2.1
  have hneqSecond : pair.2 ≠ port := by
    rcases hport with hp | hp
    · subst port
      exact hsep.2.2.1
    · subst port
      exact hsep.2.2.2
  rcases hor with hor | hor
  · have htranslated :
        ReindexedTree.translatedPort order pair.1 =
          ReindexedTree.translatedPort order port := by
      simpa [ReindexedTree.translatedLink] using hor
    apply hneqFirst
    exact ReindexedLinearity.movePort_injective order
      pair.1 port
      (ReindexedTree.translatedPort order pair.1)
      (ReindexedTree.translatedPort order port)
      (ReindexedTree.successful_move order pair.1 hpairDefined.1)
      (ReindexedTree.successful_move order port hportDefined)
      htranslated
  · have htranslated :
        ReindexedTree.translatedPort order pair.2 =
          ReindexedTree.translatedPort order port := by
      simpa [ReindexedTree.translatedLink] using hor
    apply hneqSecond
    exact ReindexedLinearity.movePort_injective order
      pair.2 port
      (ReindexedTree.translatedPort order pair.2)
      (ReindexedTree.translatedPort order port)
      (ReindexedTree.successful_move order pair.2 hpairDefined.2)
      (ReindexedTree.successful_move order port hportDefined)
      htranslated

theorem remaining_endpoints_free {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (edge : Link) (he : edge ∈ ChordSelection.Remaining source chosen) :
    (ReindexedTree.diagram source order chosen).Free
      (ReindexedTree.translatedPort order edge.left) ∧
    (ReindexedTree.diagram source order chosen).Free
      (ReindexedTree.translatedPort order edge.right) := by
  constructor
  · exact remaining_endpoint_free catalog source hinjective hvalid
      order chosen htrace hcomplete edge he edge.left (Or.inl rfl)
  · exact remaining_endpoint_free catalog source hinjective hvalid
      order chosen htrace hcomplete edge he edge.right (Or.inr rfl)

end ChordStart
end TranscendentalSyntax
