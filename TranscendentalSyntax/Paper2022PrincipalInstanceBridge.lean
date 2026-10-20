import TranscendentalSyntax.Paper2022ActualisationScopeTransport

/-!
# Track A2 — principal output as a common transported instance

Instead of demanding literal equality between arbitrarily chosen
principal substitutions in the original and contracted variable
supplies, this file lifts an OLD remainder solution to the NEW
variable supply using the existing fused-star occurrence code.

This gives a concrete NEW solution whenever the old solution satisfies
the scope-back images of the genuine new equations. Principality of a
separately supplied new solution then yields ONE common factorization
for all free-ray values.

The equation-image condition is explicit. Proving it from the
2022 retained-edge construction is the next, genuinely source-level
step; it is NOT smuggled into a postulated principal substitution.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Reembed an old-scoped term into the fused vertex of the new graph.
Old occurrence/name pairs are encoded as Nat source variable names,
so distinct old variables remain distinct inside one new occurrence. -/
noncomputable def DiagramOver.paper2022OldReembed
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :=
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  ScopedTerm.substAcross
    (fun v x => ScopedTerm.var
      (indices.vertex.backward (.inr ()))
      ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x)) t

/-- Scope-back is a left inverse of reembedding, for every original
term and every selected principal edge unifier. The selected MGU is
irrelevant on the fused part because it is already stored in its rays. -/
theorem DiagramOver.paper2022OldReembed_scopeBack
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (δ.paper2022OldReembed e₀ t) = t := by
  induction t with
  | var v x =>
      exact δ.paper2022ScopeBack_fused_var e₀ u v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes
          (δ.paper2022ScopeBack e₀ u)
          (δ.paper2022OldReembed e₀ (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- An arbitrary old-scope remainder substitution can be lifted to
a new-scope substitution, using the explicit back map and its fused
section. This construction is a solution candidate, NOT an MGU. -/
noncomputable def DiagramOver.paper2022LiftRemainder
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :=
  fun w x => δ.paper2022OldReembed e₀
    (ScopedTerm.subst r (δ.paper2022ScopeBack e₀ u w x))

/-- The proposed lift acts on entire coloured new-scoped terms
exactly by pulling back, solving in old scope, and reembedding. -/
theorem DiagramOver.paper2022LiftRemainder_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm.subst (δ.paper2022LiftRemainder e₀ u r) t =
      δ.paper2022OldReembed e₀
        (ScopedTerm.subst r
          (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t)) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst (δ.paper2022LiftRemainder e₀ u r) (args i)) =
        ScopedTerm.app head
          (fun i => δ.paper2022OldReembed e₀
            (ScopedTerm.subst r
              (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) (args i))))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The lift commutes with evaluation in old scope, for ANY new term.
In particular, the lifted substitution has the global-coherence law,
even though principality has NOT been established. -/
theorem DiagramOver.paper2022LiftRemainder_scopeBack
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.subst (δ.paper2022LiftRemainder e₀ u r) t) =
      ScopedTerm.subst r
        (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t) := by
  rw [δ.paper2022LiftRemainder_term e₀ u r t]
  exact δ.paper2022OldReembed_scopeBack e₀ u _

/-- A CONDITION ONLY ON THE RESIDUAL EQUATIONS (not on any proposed
output equality) suffices to turn the lift into a genuine solution of
the 2022 contracted diagram's complete indexed problem. -/
theorem DiagramOver.paper2022LiftRemainder_solves
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hmapped : ∀ e,
      ScopedTerm.subst r (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).lhs) =
      ScopedTerm.subst r (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).rhs)) :
    ∀ e, ScopedEquation.Satisfied
      (δ.paper2022LiftRemainder e₀ u r)
      ((δ.objectivePaper2022InstanceResidualDiagramOver
        hi ho hc e₀ u).underlyingEquation e) := by
  intro e
  unfold ScopedEquation.Satisfied
  rw [δ.paper2022LiftRemainder_term e₀ u r
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).lhs,
      δ.paper2022LiftRemainder_term e₀ u r
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).rhs,
      hmapped e]

/-- NEW principal actualisation specializes coherently to the OLD
principal actualisation, under a source-level equation-transport
condition. The ONE factorization μ applies to ALL free rays.

This is strictly weaker than asserting direct equality of arbitrary
old and new principal substitutions. It does not assert μ is an
alpha-renaming, nor that the two output families are equivalent. -/
theorem DiagramOver.paper2022Principal_actualisation_commonInstance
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
    (hmapped : ∀ e,
      ScopedTerm.subst r.substitution (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).lhs) =
      ScopedTerm.subst r.substitution (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).rhs)) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.subst μ (ν.actualisation q)) =
          (DiagramOver.PrincipalProblemSolution.afterEquationFusion
            δ e₀ u r).actualisation p := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let lifted := δ.paper2022LiftRemainder e₀ u r.substitution
  have hlift : ∀ e, ScopedEquation.Satisfied lifted (Δ.underlyingEquation e) :=
    δ.paper2022LiftRemainder_solves hi ho hc e₀ u
      r.substitution hmapped
  obtain ⟨μ, hfactor⟩ := ν.principal lifted hlift
  refine ⟨μ, ?_⟩
  intro p
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  have hcomp (t : ScopedTerm σ (Fin Δ.diagram.presentation.graph.vertexCount)) :
      ScopedTerm.subst μ (ScopedTerm.subst ν.substitution t) =
        ScopedTerm.subst lifted t := by
    rw [ScopedTerm.subst_comp]
    have hf : (fun w x => ScopedTerm.subst μ (ν.substitution w x)) =
        lifted := by
      funext w x
      exact (hfactor w x).symm
    rw [hf]
    rfl
  change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.subst μ
        (ScopedTerm.subst ν.substitution (Δ.freeRayTerm q))) =
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation p
  calc
    _ = ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.subst lifted (Δ.freeRayTerm q)) := by
            exact congrArg (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u))
              (hcomp (Δ.freeRayTerm q))
    _ = ScopedTerm.subst r.substitution
          (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
            (Δ.freeRayTerm q)) :=
              δ.paper2022LiftRemainder_scopeBack e₀ u r.substitution _
    _ = ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) := by
            rw [δ.paper2022ScopeBack_actualFreeRay hi ho hc e₀ u p]
    _ = _ := (DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
      δ e₀ u r p).symm

end TranscendentalSyntax.SourceStellar
