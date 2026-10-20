import TranscendentalSyntax.ObjectiveFragment
import TranscendentalSyntax.EquationReduction
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.EquationInvariance
import TranscendentalSyntax.ScopedUnifierReification
import TranscendentalSyntax.ContractionGraph

/-!
# The remaining equations after a principal unifier

After the selected edge's principal unifier, the diagram's other equations
still have one common solution
(`principalContraction_reifiedRemainder_solvable`). With colours erased,
each surviving edge end is the matching side of its equation after the
unifier (`principal_oldEdgeSide_erasedProvenance`). The contraction step uses
both to prove its links dual and its result correct.

This module merges `PrincipalRayErasureProvenance`, `ObjectiveFusionSolvability` (batch 4 of the
ownership blueprint, #123). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Underlying source-ray provenance after any mathematically principal MGU

An old source ray and its erased underlying equation are two
representations of the same occurrence-indexed term. After applying a
plain-valued principal edge unifier, erasure commutes with substitution.
The contraction step uses this to show that the substituted ends of every
surviving edge are dual (`DiagramOver.substitutedEdgeSide_underlying`).

No solver algorithm or arbitrary colour-coherence assumption is used:
principal plainness was proved for ANY source underlying edge MGU.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Tagging source variables by their diagram occurrence commutes
with fully recursive colour erasure, including internal colours. -/
theorem ScopedTerm.fromTerm_underlying
    {σ : Signature} {ι : Type}
    (v : ι) (r : Term σ) :
    ScopedTerm.fromTerm v (Term.underlying r) =
      (ScopedTerm.fromTerm v r).underlying := by
  induction r with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.fromTerm v (Term.underlying (args i))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => (ScopedTerm.fromTerm v (args i)).underlying)
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- A source MGU is plain on variable images, so fully recursive
colour erasure of the substituted term equals substitution applied
to the already erased term. -/
theorem ScopedTerm.underlying_subst_plain
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x))
    (t : ScopedTerm σ ι) :
    (ScopedTerm.subst θ t).underlying =
      ScopedTerm.subst θ (t.underlying) := by
  have hfun :
      (fun v x => ScopedTerm.eraseColours (θ v x)) = θ := by
    funext v x
    exact (hθ v x).eraseColours_eq
  calc
    (ScopedTerm.subst θ t).underlying =
        ScopedTerm.eraseColours (ScopedTerm.subst θ t) :=
      (ScopedTerm.eraseColours_eq_underlying _).symm
    _ = ScopedTerm.subst
          (fun v x => ScopedTerm.eraseColours (θ v x))
          (ScopedTerm.eraseColours t) :=
      ScopedTerm.eraseColours_subst θ t
    _ = ScopedTerm.subst θ (t.underlying) := by
      rw [hfun, ScopedTerm.eraseColours_eq_underlying]

/-- The actual Nat-variable source reification of a substituted
coloured old ray has erasure equal to the reification of its
substituted underlying source ray, without relying on a graph
homomorphism for the new constellation. -/
theorem ScopedTerm.reified_underlying_subst_plain
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x))
    (v : ι) (r : Term σ) :
    Term.underlying
        ((ScopedTerm.subst θ (ScopedTerm.fromTerm v r)).toSource code) =
      (ScopedTerm.subst θ
        (ScopedTerm.fromTerm v (Term.underlying r))).toSource code := by
  rw [ScopedTerm.toSource_underlying]
  rw [ScopedTerm.underlying_subst_plain θ hθ]
  rw [ScopedTerm.fromTerm_underlying]

/-- The selected principal edge MGU automatically gives exact
ERASED provenance of the two occurrence-scoped original rays of
EVERY surviving edge (and the selected edge). The selected edge
need not be disjoint from the other edge: source variable scopes are
preserved throughout the substitution. -/
theorem DiagramOver.principal_oldEdgeSide_erasedProvenance
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    Term.underlying
      ((ScopedTerm.subst u.substitution
        (if side then
          ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
            (δ.diagram.presentation.map.edge e).right.value
         else
          ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
            (δ.diagram.presentation.map.edge e).left.value)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) =
      (if side then
        ((δ.underlyingEquation e).substitute u.substitution).rhs
       else
        ((δ.underlyingEquation e).substitute u.substitution).lhs).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  have hplain := δ.selectedEdgePrincipal_plain e₀ u
  cases side with
  | false =>
      exact ScopedTerm.reified_underlying_subst_plain
        _ u.substitution hplain _
          (δ.diagram.presentation.map.edge e).left.value
  | true =>
      exact ScopedTerm.reified_underlying_subst_plain
        _ u.substitution hplain _
          (δ.diagram.presentation.map.edge e).right.value

end TranscendentalSyntax.SourceStellar


/-!
## Genuine source-diagram equation solvability after selected contraction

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
