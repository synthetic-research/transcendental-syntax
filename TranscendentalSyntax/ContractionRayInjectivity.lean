import TranscendentalSyntax.ContractionResidual

/-!
# Ray-injectivity after one contraction step

A contraction step is ray-injective (ES2020 Def 18, thesis §49.16): the
step's edge ends reflect their old ports, and the old diagram is
ray-injective.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}
variable {A : Bool → Nat → Prop}

/-- **The step is ray-injective.** This is not merely the weaker
simple-link condition of the diagram carrier: distinct surviving edge ends
never collapse to one ray position, even at the fused vertex. -/
theorem DiagramOver.contractEdge_rayInjective
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramRayInjective
      (δ.contractEdge hi ho hc e₀ u) := by
  apply (δ.contractEdge hi ho hc e₀ u).rayInjective_of_incidencePortInjective
  intro x y hxy
  apply (δ.contractEdgeRealisation hi ho hc e₀ u).endPort_injective hi
  obtain ⟨e, s⟩ := x
  obtain ⟨f, t⟩ := y
  cases s <;> cases t <;> exact hxy

end TranscendentalSyntax.SourceStellar
