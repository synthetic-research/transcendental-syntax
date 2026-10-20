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


/-- Consequence for the GENUINE two diagram output families:
every simultaneous valuation of the original principal output family
is also realized, after collision-free fused reembedding, as a
simultaneous valuation of the NEW principal output family.

All free-port occurrences share one μ; this is JOINT, not marginal
observational inclusion. The reverse inclusion is intentionally NOT
claimed and remains Track A2's outstanding question. -/
theorem DiagramOver.paper2022Principal_jointBehaviour_inclusion
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution)
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hgoal : ∃ θ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.subst θ
        ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).actualisation p) = goal p) :
    ∃ κ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.subst κ (ν.actualisation q) =
          δ.paper2022OldReembed e₀ (goal p) := by
  obtain ⟨μ, hμ⟩ := δ.paper2022Principal_actualisation_fusedNormalForm
    hi ho hc e₀ u r ν
  obtain ⟨ρ, hρ⟩ :=
    (δ.paper2022Reembedded_jointInstances_iff e₀ u
      (fun p => (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p) goal).mp hgoal
  refine ⟨fun w x => ScopedTerm.subst ρ (μ w x), ?_⟩
  intro p
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  change ScopedTerm.subst (fun w x => ScopedTerm.subst ρ (μ w x))
      (ν.actualisation q) = δ.paper2022OldReembed e₀ (goal p)
  calc
    _ = ScopedTerm.subst ρ
        (ScopedTerm.subst μ (ν.actualisation q)) :=
          (ScopedTerm.subst_comp μ ρ _).symm
    _ = ScopedTerm.subst ρ
        (δ.paper2022OldReembed e₀
          ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
            δ e₀ u r).actualisation p)) :=
          congrArg (ScopedTerm.subst ρ) (hμ p)
    _ = δ.paper2022OldReembed e₀ (goal p) := hρ p

end TranscendentalSyntax.SourceStellar
