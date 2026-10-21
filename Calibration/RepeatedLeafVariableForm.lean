import TranscendentalSyntax.ContractionVariableForm
import Calibration.Paper2022TwoStepRepeatedFixture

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
- After the second step they are bare variables too, provided the second
  unifier is variable-valued (`two_steps_keep_variable_form`). That hypothesis
  concerns the middle diagram's equation, and is not discharged here.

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
theorem edge_unifier_variableValued (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution := by
  refine u.variableValued_of_skeleton (δ.diagram.presentation.graph.source e) ?_
  have he : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    have hb : e.val < 2 := e.isLt
    have hs : e.val = 0 ∨ e.val = 1 := by omega
    rcases hs with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases he with h | h <;> subst e <;> rfl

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

/-- After two steps, both free rays are bare variables, **if the second step's
unifier is variable-valued**. -/
theorem two_steps_keep_variable_form
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne)
    (h₁ : ScopedTerm.VariableValued w.second.substitution) :
    ScopedTerm.VariableForm (w.finalDiagram.freeRayTerm (w.freePortBijection.forward left)) ∧
      ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortBijection.forward right)) :=
  ⟨w.variableForm_after_two_steps (edge_unifier_variableValued e₀ w.first) h₁ left
      free_rays_variableForm.1,
    w.variableForm_after_two_steps (edge_unifier_variableValued e₀ w.first) h₁ right
      free_rays_variableForm.2⟩

end TranscendentalSyntax.SourceStellar.RepeatedLeafVariableForm
