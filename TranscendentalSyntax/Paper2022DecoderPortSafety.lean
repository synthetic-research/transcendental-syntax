import TranscendentalSyntax.Paper2022AvailablePortDecode

/-!
# No canonical survivor position decodes to a consumed ray port

This is the substantive source-position safety condition needed for
the converse free-occurrence theorem: the partial port decoder may
only return positions outside the two deleted selected edge-end rays.

It handles the one-star self-loop case separately from the disjoint
two-star nonloop case and never identifies equal-coloured ray values.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Any old port satisfying the local fused-survivor bounds is disjoint
from BOTH selected ray occurrences when the original edge is nonloop. -/
theorem DiagramOver.fusionLocalSurvivor_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : δ.FusionLocalSurvivor e₀ p) :
    ¬ PortUsedBy δ p e₀ := by
  rintro (hleft | hright)
  · have hselected : p.vertex =
        δ.diagram.presentation.graph.source e₀ :=
      (congrArg RayPort.vertex hleft).symm
    rcases hp with ⟨hv, _, hn⟩ | ⟨hv, _, _⟩
    · exact hn (congrArg RayPort.position hleft).symm
    · exact hne (hselected.symm.trans hv)
  · have hselected : p.vertex =
        δ.diagram.presentation.graph.target e₀ :=
      (congrArg RayPort.vertex hright).symm
    rcases hp with ⟨hv, _, _⟩ | ⟨hv, _, hn⟩
    · exact hne (hv.symm.trans hselected)
    · exact hn (congrArg RayPort.position hright).symm

/-- Same property for the self-loop's single surviving star.
Both selected positions are excluded, without duplicating the star. -/
theorem DiagramOver.loopLocalSurvivor_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : δ.LoopLocalSurvivor e₀ hloop p) :
    ¬ PortUsedBy δ p e₀ := by
  rintro (hleft | hright)
  · exact hp.2.2.1 (congrArg RayPort.position hleft).symm
  · exact hp.2.2.2 (congrArg RayPort.position hright).symm

/-- The old port returned by the canonical source decoder can NEVER
be one of the two consumed endpoints of the selected edge, regardless
of whether the new queried ray is free or used. -/
theorem DiagramOver.canonicalPortDecode_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (q : RayPort indices.toFiniteMultigraph)
    (p : RayPort δ.diagram.presentation.graph)
    (hdecode : δ.canonicalPortDecode e₀ indices q = some p) :
    ¬ PortUsedBy δ p e₀ := by
  classical
  cases hv : indices.vertex.forward q.vertex with
  | inl old =>
      have hport : (⟨old.val, q.position⟩ :
          RayPort δ.diagram.presentation.graph) = p := by
        have hh := hdecode
        simp [DiagramOver.canonicalPortDecode, hv] at hh
        exact hh
      intro hused
      rcases hused with hs | ht
      · have hvertex : old.val =
          δ.diagram.presentation.graph.source e₀ := by
          exact (congrArg RayPort.vertex hport).trans
            (congrArg RayPort.vertex hs).symm
        exact old.property.1 hvertex
      · have hvertex : old.val =
          δ.diagram.presentation.graph.target e₀ := by
          exact (congrArg RayPort.vertex hport).trans
            (congrArg RayPort.vertex ht).symm
        exact old.property.2 hvertex
  | inr unitV =>
      cases unitV
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · by_cases hj : q.position < δ.loopFusionRayCount e₀
        · let s := (δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hj⟩
          have hport : δ.loopFusedOriginalPort e₀ hloop s = p := by
            have hh := hdecode
            simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
            exact hh
          have hp := δ.loopFusedOriginalPort_local e₀ hloop s
          rw [hport] at hp
          exact δ.loopLocalSurvivor_not_selected e₀ hloop p hp
        · have hh := hdecode
          simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
      · by_cases hj : q.position < δ.nonloopFusionRayCount e₀
        · let s := (δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩
          have hport : δ.fusedStarOriginalPort e₀ s = p := by
            have hh := hdecode
            simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
            exact hh
          have hp := δ.fusedStarOriginalPort_local e₀ s
          rw [hport] at hp
          exact δ.fusionLocalSurvivor_not_selected e₀ hloop p hp
        · have hh := hdecode
          simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh

end TranscendentalSyntax.SourceStellar
