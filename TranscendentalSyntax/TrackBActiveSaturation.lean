import TranscendentalSyntax.TrackBActivePairCensus
import TranscendentalSyntax.TemplateOneLinkSaturation

/-!
# Restricted template-link shape inside either active source component

This discharges the local hypothesis of the one-template-link
saturation theorem. The ambient source classifier is universal,
including repeated occurrences and arbitrary representative choices.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem active_group0_implies_first_pair
    (ε : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hs : ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 0 ∨
      ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 1) :
    SameUndirectedLink (⟨0,1⟩ : TemplateRayPort) ⟨1,0⟩
      (ε.diagram.presentation.leftTemplatePort e)
      (ε.diagram.presentation.rightTemplatePort e) := by
  rcases active_every_edge_two_template_pairs ε ht e with h | h
  · exact h
  · rcases h with ⟨hl, _⟩ | ⟨_, hl⟩
    · have hsrc := congrArg TemplateRayPort.starIndex hl
      change (2 : Nat) = ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) at hsrc
      rcases hs with hs0 | hs1
      · have hbad : (2 : Nat) = 0 := hsrc.trans hs0
        cases hbad
      · have hbad : (2 : Nat) = 1 := hsrc.trans hs1
        cases hbad
    · have hsrc := congrArg TemplateRayPort.starIndex hl
      change (3 : Nat) = ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) at hsrc
      rcases hs with hs0 | hs1
      · have hbad : (3 : Nat) = 0 := hsrc.trans hs0
        cases hbad
      · have hbad : (3 : Nat) = 1 := hsrc.trans hs1
        cases hbad

private theorem active_group1_implies_second_pair
    (ε : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hs : ¬ (ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 0 ∨
      ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 1)) :
    SameUndirectedLink (⟨2,1⟩ : TemplateRayPort) ⟨3,0⟩
      (ε.diagram.presentation.leftTemplatePort e)
      (ε.diagram.presentation.rightTemplatePort e) := by
  rcases active_every_edge_two_template_pairs ε ht e with h | h
  · rcases h with ⟨hl, _⟩ | ⟨_, hl⟩
    · have hsrc := congrArg TemplateRayPort.starIndex hl
      change (0 : Nat) = ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) at hsrc
      exact False.elim (hs (Or.inl hsrc.symm))
    · have hsrc := congrArg TemplateRayPort.starIndex hl
      change (1 : Nat) = ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) at hsrc
      exact False.elim (hs (Or.inr hsrc.symm))
  · exact h

/-- Any source extension of either active one-link candidate which
still satisfies the 2022 template-simple condition is already an
isomorphism of source-labelled diagrams. Source extension graph-size,
orientation, repeated occurrences, and raw alpha choices are unrestricted. -/
theorem active_oneLink_embedding_is_iso
    (first : Bool)
    (ε : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (f : DiagramEmbedding (activeDiagram first) ε)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation) :
    Nonempty (DiagramOverIsomorphism (activeDiagram first) ε) := by
  cases first
  · let t : Fin (activeDiagram false).diagram.presentation.graph.edgeCount :=
      ⟨0, by decide⟩
    have root : ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 2 := by
      have hh := f.starLabel (0 : Fin 2)
      change (2 : Nat) = ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) at hh
      exact hh.symm
    have hnroot : ¬ (ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 0 ∨
      ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 1) := by
      rw [root]
      decide
    have hgroup (e : Fin ε.diagram.presentation.graph.edgeCount) :
        ¬ (ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) = 0 ∨
          ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) = 1) := by
      intro h
      exact hnroot ((active_connected_diagram_same_colour_pair ε
        (f.vertex.forward (0 : Fin 2))
        (ε.diagram.presentation.graph.source e)).mpr h)
    have hall (e : Fin ε.diagram.presentation.graph.edgeCount) :
        SameUndirectedLink
          (ε.diagram.presentation.leftTemplatePort (f.edge.forward t))
          (ε.diagram.presentation.rightTemplatePort (f.edge.forward t))
          (ε.diagram.presentation.leftTemplatePort e)
          (ε.diagram.presentation.rightTemplatePort e) := by
      exact SameUndirectedLink.trans
        (SameUndirectedLink.symm
          (active_group1_implies_second_pair ε ht
            (f.edge.forward t) (hgroup (f.edge.forward t))))
        (active_group1_implies_second_pair ε ht e (hgroup e))
    exact templateSimple_oneLink_embedding_is_iso f t ht hall
  · let t : Fin (activeDiagram true).diagram.presentation.graph.edgeCount :=
      ⟨0, by decide⟩
    have root : ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 0 := by
      have hh := f.starLabel (0 : Fin 2)
      change (0 : Nat) = ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) at hh
      exact hh.symm
    have hroot : ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 0 ∨
      ε.diagram.presentation.map.vertex
        (f.vertex.forward (0 : Fin 2)) = 1 :=
      Or.inl root
    have hgroup (e : Fin ε.diagram.presentation.graph.edgeCount) :
        ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) = 0 ∨
        ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) = 1 :=
      (active_connected_diagram_same_colour_pair ε
        (f.vertex.forward (0 : Fin 2))
        (ε.diagram.presentation.graph.source e)).mp hroot
    have hall (e : Fin ε.diagram.presentation.graph.edgeCount) :
        SameUndirectedLink
          (ε.diagram.presentation.leftTemplatePort (f.edge.forward t))
          (ε.diagram.presentation.rightTemplatePort (f.edge.forward t))
          (ε.diagram.presentation.leftTemplatePort e)
          (ε.diagram.presentation.rightTemplatePort e) := by
      exact SameUndirectedLink.trans
        (SameUndirectedLink.symm
          (active_group0_implies_first_pair ε ht
            (f.edge.forward t) (hgroup (f.edge.forward t))))
        (active_group0_implies_first_pair ε ht e (hgroup e))
    exact templateSimple_oneLink_embedding_is_iso f t ht hall

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
