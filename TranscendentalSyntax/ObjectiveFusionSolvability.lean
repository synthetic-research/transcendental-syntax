import TranscendentalSyntax.PrefixResidualRealisation
import TranscendentalSyntax.Fusion
import TranscendentalSyntax.Correctness
import TranscendentalSyntax.EquationTransport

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

end TranscendentalSyntax.SourceStellar
