import TranscendentalSyntax.EquationReduction
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.EquationInvariance
import TranscendentalSyntax.ScopedUnifierReification
import TranscendentalSyntax.ContractionReindex

/-!
# Genuine source-diagram equation solvability after selected contraction

The source graph's FINITE contraction indices identify the surviving
edges with the exact old edge identities other than e₀. This theorem
combines that source-index equivalence with the already verified
principal equation-fusion lemma. It proves that *after applying the
selected equation's principal substitution*, the residual equations
are jointly UNIFIABLE. They are not necessarily already equal.

The result is bidirectional and preserves parallel-edge multiplicity,
loops, and source-vertex variable scopes. It does NOT by itself convert
a scoped residual unifier into a source Nat substitution or prove that
particular new IndexedRays realize these residual scoped terms.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The precise solvability statement for the residual indexed edge
family of a contracted source diagram, conditional only on a selected
edge MGU. The general algebraic fusion result is transported across
the *actual graph contraction's* edge-index isomorphism. -/
theorem DiagramOver.principalContraction_erasedRemainder_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀) :
    (∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ e : Fin indices.edgeCount,
        ScopedEquation.Satisfied μ
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution)) ↔ δ.correct2022 := by
  let P := δ.underlyingProblem
  have hreindex :=
    ScopedEquation.familySolvable_reindex_iff
      indices.edge.symm (ScopedEquation.fusionRemainder P e₀ u)
  have hfusion :=
    ScopedEquation.familySolvable_fusionRemainder_iff P e₀ u
  exact hreindex.trans hfusion

/-- Source correctness genuinely gives a COMMON continuation unifier
for ALL remaining edges after either loop or non-loop contraction.
We do not assert those edges' erased terms are already equal. -/
theorem DiagramOver.principalContraction_erasedRemainder_solvable
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀) :
    ∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ e : Fin indices.edgeCount,
        ScopedEquation.Satisfied μ
          ((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution) :=
  (δ.principalContraction_erasedRemainder_iff e₀ u indices).mpr hc


/-- Source-Nat translation of the SAME continuation solution for all
surviving erased equations. Every old occurrence scope retains its
own Nat-variable identity under ScopeCode.forFin. This bridges the
mathematical scope type to the source unifier expected by Dual.

The reified equations in the conclusion are the post-selection
SCOPED rays. Their identification with actual newly indexed source
rays requires a separate concrete ray-provenance theorem. -/
theorem DiagramOver.principalContraction_reifiedRemainder_solvable
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀) :
    ∃ η : Nat → Term σ,
      ∀ e : Fin indices.edgeCount,
        Term.subst η
          ((((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).lhs).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) =
        Term.subst η
          ((((δ.underlyingEquation (indices.edge.forward e).val).substitute
            u.substitution).rhs).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  obtain ⟨μ, hμ⟩ :=
    δ.principalContraction_erasedRemainder_solvable hc e₀ u indices
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  refine ⟨ScopedTerm.sourceSubstitution code μ, ?_⟩
  intro e
  have h := hμ e
  change ScopedTerm.subst μ
      ((δ.underlyingEquation (indices.edge.forward e).val).substitute
        u.substitution).lhs =
    ScopedTerm.subst μ
      ((δ.underlyingEquation (indices.edge.forward e).val).substitute
        u.substitution).rhs at h
  rw [← ScopedTerm.toSource_subst, ← ScopedTerm.toSource_subst]
  exact congrArg (ScopedTerm.toSource code) h

end TranscendentalSyntax.SourceStellar
