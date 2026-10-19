import TranscendentalSyntax.CanonicalSourceRayMembership
import TranscendentalSyntax.ScopedPrefixFusionDual
import TranscendentalSyntax.ScopedUnifierReification

/-!
# Underlying source-ray provenance after any mathematically principal MGU

An old source ray and its erased underlying equation are two
representations of the same occurrence-indexed term. After applying a
plain-valued principal edge unifier, erasure commutes with substitution.
This is the algebraic side of PrincipalPrefixResidualCarrier's exact
erasedProvenance field, independent of the graph routing construction.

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
