import TranscendentalSyntax.Paper2022PrefixPreservation
import TranscendentalSyntax.Paper2022ResidualIncidence
import TranscendentalSyntax.Paper2022ResidualCoherence

/-!
# Iterability of 2022 nondeleting objective/prefix-only fusion

Studies 48–50 establish the exact closure conditions needed to apply
the SAME mathematical fusion construction again after one step.
This does not assume existence of a principal MGU for each next edge,
nor claim preservation of paper actualisation or free-ray output.

The proof remains deliberately restricted to the stronger
ray-injective/occurrence-simple objective fragment; it does not turn
the printed 2022 permissive diagram definition into that fragment.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Mathematically sufficient *state predicate* for one more objective
source fusion (given a selected edge and principal unifier). -/
structure DiagramOver.ObjectiveFusionReady (δ : DiagramOver Ψ A) : Prop where
  correct : δ.correct2022
  rayInjective : DiagramRayInjective δ
  prefixOnly : δ.ObjectivePrefixOnly

/-- The exact nondeleting 2022 paper-source residual preserves all
three assumptions of the source-level fusion construction.
No new post-fusion proof obligation is supplied by the caller. -/
theorem DiagramOver.ObjectiveFusionReady.closed_under_paper2022
    {δ : DiagramOver Ψ A}
    (h : δ.ObjectiveFusionReady)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectivePaper2022InstanceResidualDiagramOver
       h.rayInjective h.prefixOnly h.correct e₀ u).ObjectiveFusionReady := by
  exact {
    correct := δ.objectivePaper2022InstanceResidual_correct2022
      h.rayInjective h.prefixOnly h.correct e₀ u
    rayInjective := δ.objectivePaper2022InstanceResidual_rayInjective
      h.rayInjective h.prefixOnly h.correct e₀ u
    prefixOnly := δ.objectivePaper2022InstanceResidual_prefixOnly
      h.rayInjective h.prefixOnly h.correct e₀ u
  }

/-- Exact indexed-EDGE count of the canonical residual is one fewer,
including when different edges encode duplicate underlying equations.
This is NOT the paper's ambiguous cardinality of the *set* P(δ). -/
theorem DiagramOver.objectivePaper2022Residual_edgeCount
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).diagram.presentation.graph.edgeCount =
        δ.diagram.presentation.graph.edgeCount - 1 := by
  change
    (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount =
      δ.diagram.presentation.graph.edgeCount - 1
  by_cases h : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀
  · simp [FiniteMultigraph.canonicalContractionFinIndex, h]
  · simp [FiniteMultigraph.canonicalContractionFinIndex, h]

/-- The source fusion construction strictly lowers the indexed edge
count whenever a selected edge exists. This is a natural well-founded
measure for *conditional* iterated reduction, not a proof of the
paper's printed set-cardinality iteration statement. -/
theorem DiagramOver.objectivePaper2022Residual_edgeCount_lt
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).diagram.presentation.graph.edgeCount <
        δ.diagram.presentation.graph.edgeCount := by
  rw [δ.objectivePaper2022Residual_edgeCount hi ho hc e₀ u]
  exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) e₀.isLt) (by decide)

end TranscendentalSyntax.SourceStellar
