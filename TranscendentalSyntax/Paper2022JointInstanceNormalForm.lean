import TranscendentalSyntax.Paper2022OutputNormalForm

/-!
# Track A2 — joint substitution behaviour on the fused normal forms

A genuine global scope inverse is impossible when the nondeleting
contraction retains untouched vertices. Yet the reembedded old
family occupies the FIXED points of the canonical projector S ∘ τ.

On this correctly delimited support, the old and new uniform
substitution preorders are isomorphic: one substitution operates on
the ENTIRE indexed family in both directions. This is a statement
about the normal-form image, not about all un-specialised principal
outputs of the new residual.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- An arbitrary NEW-scoped post-substitution, when evaluated on
the fused reembedding of an OLD term and decoded by τ, behaves
exactly as a SINGLE induced OLD-scoped substitution.

This proof works for fully coloured nested terms, not only variables. -/
theorem DiagramOver.paper2022Reembed_subst_decode
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ν : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.subst ν (δ.paper2022OldReembed e₀ t)) =
    ScopedTerm.subst
      (fun v x => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (ν ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()))
          ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x)))
      t := by
  induction t with
  | var v x =>
      rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.subst ν (δ.paper2022OldReembed e₀ (args i)))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst
          (fun v x => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
            (ν ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
                (.inr ()))
              ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x)))
          (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The *entire family's* joint-instantiation preorder is preserved
AND reflected by the concrete fused-variable reembedding S.

In particular, the noninjectivity of τ outside S's image does not
invalidate simultaneous variable-sharing observations INSIDE it.
All indices and all values are compared at once; there is no
per-ray choice of a substitution, no template-index quotient, and
no restriction to nullary or uncoloured terms. -/
theorem DiagramOver.paper2022Reembedded_jointInstances_iff
    {I : Type}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (f g : I → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (∃ θ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ i, ScopedTerm.subst θ (f i) = g i) ↔
    (∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ i, ScopedTerm.subst μ (δ.paper2022OldReembed e₀ (f i)) =
        δ.paper2022OldReembed e₀ (g i)) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨δ.paper2022LiftRemainder e₀ u θ, ?_⟩
    intro i
    calc
      _ = δ.paper2022OldReembed e₀
        (ScopedTerm.subst θ
          (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
            (δ.paper2022OldReembed e₀ (f i)))) :=
          δ.paper2022LiftRemainder_term e₀ u θ _
      _ = δ.paper2022OldReembed e₀ (ScopedTerm.subst θ (f i)) := by
          rw [δ.paper2022OldReembed_scopeBack e₀ u (f i)]
      _ = δ.paper2022OldReembed e₀ (g i) :=
          congrArg (δ.paper2022OldReembed e₀) (hθ i)
  · rintro ⟨μ, hμ⟩
    let θ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
      fun v x => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (μ ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()))
          ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x))
    refine ⟨θ, ?_⟩
    intro i
    have hEval := δ.paper2022Reembed_subst_decode e₀ u μ (f i)
    have hTarget := δ.paper2022OldReembed_scopeBack e₀ u (g i)
    change ScopedTerm.subst θ (f i) = g i
    exact hEval.symm.trans <|
      (congrArg
        (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u))
        (hμ i)).trans hTarget

end TranscendentalSyntax.SourceStellar
