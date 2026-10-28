import TranscendentalSyntax.ContractionVariableForm
import Calibration.TwoStepRepeatedFixture

/-!
# Bare-variable free rays survive contraction: a calibration

`ContractionVariableForm` on the repeated-template diagram of
`RepeatedOccurrenceFreeRays`: a hub `[−g(X), −g(Y)]` linked to two occurrences
of the leaf `[+g(X), X]`, whose two `X` rays are free.

- Both edges equate `g` applied to one variable on each side, so their two
  sides have the same skeleton, and every principal unifier at either edge is
  variable-valued (`edge_unifier_variableValued`). One edge is exact in the
  sense of ES2022 Def 3.9 (`exact_edge_zero`).
- So whichever edge is contracted first, with whichever principal unifier, both
  free rays are still bare variables (`first_step_keeps_variable_form`).
- After the second step they are bare variables too
  (`two_steps_keep_variable_form`): the first step keeps the second edge's
  skeleton, so the second unifier is variable-valued as well
  (`DiagramOver.TwoStepContraction.second_variableValued`).
- So the two orders give each free ray the same skeleton, with no hypothesis
  left (`cross_order_same_skeletons`).
- More generally the diagram is balanced (`balanced`), so every contraction run
  from it keeps both free rays bare variables (`every_run_keeps_variable_form`).

Adapted from #77's fixture.
-/

namespace TranscendentalSyntax.SourceStellar.RepeatedLeafVariableForm

private abbrev δ := RepeatedOccurrenceFreeRays.δ

private abbrev left : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩

private abbrev right : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

/-- Edge `0` is exact: both rays have the underlying term `g(X)`. -/
theorem exact_edge_zero :
    Term.underlying (δ.diagram.presentation.map.edge (0 : Fin 2)).left.value =
      Term.underlying (δ.diagram.presentation.map.edge (0 : Fin 2)).right.value :=
  rfl

/-- **Every principal unifier at either edge is variable-valued**: the two
sides of each equation have the same skeleton. -/
private theorem edge_skeleton (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedTerm.VariableSkeleton (δ.underlyingEquation e).lhs =
      ScopedTerm.VariableSkeleton (δ.underlyingEquation e).rhs := by
  have he : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    have hb : e.val < 2 := e.isLt
    have hs : e.val = 0 ∨ e.val = 1 := by omega
    rcases hs with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases he with h | h <;> subst e <;> rfl

theorem edge_unifier_variableValued (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution :=
  u.variableValued_of_skeleton (δ.diagram.presentation.graph.source e) (edge_skeleton e)

/-- Both free rays of the diagram are bare variables. -/
theorem free_rays_variableForm :
    ScopedTerm.VariableForm (δ.freeRayTerm left) ∧
      ScopedTerm.VariableForm (δ.freeRayTerm right) := by
  constructor
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_left]
    trivial
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_right]
    trivial

/-- **Whichever edge is contracted first, with whichever principal unifier,
both free rays stay bare variables.** -/
theorem first_step_keeps_variable_form
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    let bij := δ.contractEdgeFreePortBijection RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix RepeatedOccurrenceFreeRays.correct2022 e u
    let Δ := δ.contractEdge RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix RepeatedOccurrenceFreeRays.correct2022 e u
    ScopedTerm.VariableForm (Δ.freeRayTerm (bij.forward left)) ∧
      ScopedTerm.VariableForm (Δ.freeRayTerm (bij.forward right)) :=
  ⟨δ.contractEdge_forward_variableForm _ _ _ e u (edge_unifier_variableValued e u) left
      free_rays_variableForm.1,
    δ.contractEdge_forward_variableForm _ _ _ e u (edge_unifier_variableValued e u) right
      free_rays_variableForm.2⟩

/-- **After two steps, both free rays are bare variables**: the second step's
unifier is variable-valued too (`DiagramOver.TwoStepContraction.second_variableValued`). -/
theorem two_steps_keep_variable_form
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_inDomain e₀ e₁ hne) :
    ScopedTerm.VariableForm (w.finalDiagram.freeRayTerm (w.freePortBijection.forward left)) ∧
      ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortBijection.forward right)) :=
  have h₀ := edge_unifier_variableValued e₀ w.first
  have h₁ := w.second_variableValued h₀ (edge_skeleton e₁)
  ⟨w.variableForm_after_two_steps h₀ h₁ left free_rays_variableForm.1,
    w.variableForm_after_two_steps h₀ h₁ right free_rays_variableForm.2⟩

/-- **The two orders give each free ray the same skeleton**, with no hypothesis
left: every unifier involved is variable-valued. -/
theorem cross_order_same_skeletons
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} (hne : e₁ ≠ e₀)
    (w₀₁ : δ.TwoStepContraction TwoStepRepeatedFixture.source_inDomain e₀ e₁ hne)
    (w₁₀ : δ.TwoStepContraction TwoStepRepeatedFixture.source_inDomain e₁ e₀ hne.symm)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton
        (w₀₁.finalDiagram.freeRayTerm (w₀₁.freePortBijection.forward p)) =
      ScopedTerm.VariableSkeleton
        (w₁₀.finalDiagram.freeRayTerm (w₁₀.freePortBijection.forward p)) :=
  have h₀ := edge_unifier_variableValued e₀ w₀₁.first
  have k₀ := edge_unifier_variableValued e₁ w₁₀.first
  DiagramOver.TwoStepContraction.variableSkeleton_crossOrder hne w₀₁ w₁₀ h₀
    (w₀₁.second_variableValued h₀ (edge_skeleton e₁)) k₀
    (w₁₀.second_variableValued k₀ (edge_skeleton e₀)) p

/-- The diagram is balanced: each edge equates `g` of one variable on each
side. -/
theorem balanced : δ.SkeletonBalanced := edge_skeleton

/-- **Every contraction run from the diagram keeps both free rays bare
variables**, whatever principal unifiers and solutions it chooses
(`ContractionStage.Reaches.variableForm`). -/
theorem every_run_keeps_variable_form (θ : δ.PrincipalProblemSolution)
    {t : ContractionStage _ _} {i} {n : Nat}
    (h : (⟨_, δ, TwoStepRepeatedFixture.source_inDomain, θ⟩ : ContractionStage _ _).Reaches t i n) :
    ScopedTerm.VariableForm (t.diagram.freeRayTerm (i.forward left)) ∧
      ScopedTerm.VariableForm (t.diagram.freeRayTerm (i.forward right)) :=
  ⟨h.variableForm balanced left free_rays_variableForm.1,
    h.variableForm balanced right free_rays_variableForm.2⟩

end TranscendentalSyntax.SourceStellar.RepeatedLeafVariableForm
