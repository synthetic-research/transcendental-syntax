import TranscendentalSyntax.Paper2022VariableFreeShape
import Calibration.ExternalOpenPairFixture
import Calibration.Paper2022TwoStepRepeatedFixture
import Calibration.RepeatedOccurrenceFreeRays

/-! Concrete connected repeated-star source fixture for the variable-form and
external-observation theorems. Kept in Calibration after main #91 splits
source theory from calibration evidence. -/

namespace TranscendentalSyntax.SourceStellar

namespace RepeatedSourceVariableShape

private abbrev δ := RepeatedOccurrenceFreeRays.δ

private abbrev left :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩

private abbrev right :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

/-- The already certified principal global solution of the real
connected TWO-edge diagram is itself variable-valued. Both old
equations equate unary g heads over scoped variables, without
forcing any constructor at a variable. -/
theorem principal_global_variableValued :
    ScopedTerm.VariableValued
      RepeatedOccurrenceFreeRays.principal.substitution := by
  classical
  intro v x
  obtain ⟨w, y, himage⟩ := RepeatedOccurrenceFreeRays.principal_variable_image v x
  rw [himage]
  trivial

/-- EVERY selected-edge principal MGU for EITHER original edge of
the genuine repeated-template diagram maps *all* scoped variables
to bare variables. This is derived from the existing certified
WHOLE-diagram variable-only solution and mathematical principality
of the independently selected single-edge MGU. Not a choice of a
specific unification algorithm or MGU orientation. -/
theorem any_first_selected_MGU_variableValued
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution :=
  u.variableValued_of_solution
    RepeatedOccurrenceFreeRays.principal.substitution
    (RepeatedOccurrenceFreeRays.principal.solves e)
    principal_global_variableValued


/-- The independent ORIGINAL leaf free-ray values remain DISTINCT
after ANY selected first-edge principal MGU (either edge,
either MGU orientation). If that MGU identified them, the known
certified global source unifier could not later separate them.

The statement compares old-scope selected-MGU images, and does NOT
silently assert equality of their differently re-scoped source
residual terms or independence after the second contraction. -/
theorem any_first_selected_MGU_keeps_old_open_outputs_distinct
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.subst u.substitution (δ.freeRayTerm left) ≠
      ScopedTerm.subst u.substitution (δ.freeRayTerm right) := by
  apply u.separates_of_solution
    RepeatedOccurrenceFreeRays.principal.substitution
    (RepeatedOccurrenceFreeRays.principal.solves e)
  change RepeatedOccurrenceFreeRays.principal.actualisation left ≠
    RepeatedOccurrenceFreeRays.principal.actualisation right
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    RepeatedOccurrenceFreeRays.canonical_principal_right]
  intro h
  cases h

/-- The actual two free occurrences of the repeated leaf template
are bare variables, not the ground outputs covered by #75. -/
theorem original_open_both :
    ScopedTerm.VariableForm (δ.freeRayTerm left) ∧
    ScopedTerm.VariableForm (δ.freeRayTerm right) := by
  constructor
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_left]
    trivial
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_right]
    trivial

/-- On the REAL source diagram, the two observed open-variable
free rays remain BARE VARIABLES after the first nondeleting
Φ+φ contraction, uniformly for ANY choice of first selected edge
and ANY mathematical principal edge unifier.

This checks both the fused and untouched branches of the exact
real source free-ray port bijection; it is stronger than an
abstract first-order equation-list statement. -/
theorem either_first_contraction_retains_open_variable_form
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    let Δ := δ.contractEdge
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
    let portIso := δ.contractEdgeFreePortIso
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
    ScopedTerm.VariableForm (Δ.freeRayTerm (portIso.forward left)) ∧
    ScopedTerm.VariableForm (Δ.freeRayTerm (portIso.forward right)) := by
  constructor
  · exact δ.paper2022VariableFree_forward
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
      (any_first_selected_MGU_variableValued e u)
      left original_open_both.1
  · exact δ.paper2022VariableFree_forward
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
      (any_first_selected_MGU_variableValued e u)
      right original_open_both.2


/-- The only still-necessary *shape* premise for the real two-link
fixture is a VARIABLE-VALUED solution of the NEW retained equation
after the first actual fusion. This condition depends on the real
middle source scope, not the old equation-list scope.

Given such a solution, principality FORCES the second selected MGU
to remain variable-valued, and both provenance-matched final outputs
are bare variables. The hypothesis must not be silently discharged
using old-scope MGU existence or a globally invertible scope map. -/
theorem both_actual_final_outputs_variableForm_if_second_solvable_by_variables
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne)
    (θ : Fin w.middle.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm _ (Fin w.middle.diagram.presentation.graph.vertexCount))
    (hs : ScopedEquation.Satisfied θ
      (w.middle.underlyingEquation
        (δ.contractEdgeSurvivorEdge TwoStepRepeatedFixture.source_ready
          e₀ e₁ hne w.first)))
    (hv : ScopedTerm.VariableValued θ) :
    ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward left)) ∧
    ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward right)) := by
  have hfirst := any_first_selected_MGU_variableValued e₀ w.first
  have hsecond := w.second.variableValued_of_solution θ hs hv
  exact ⟨w.variable_free_after_two_steps hfirst hsecond left original_open_both.1,
    w.variable_free_after_two_steps hfirst hsecond right original_open_both.2⟩


/-- The EXACT output-support criterion for a genuine physical two-step
source contraction on the connected repeated-template fixture:
both provenance-matched terminal free rays are bare scoped variables
and they are distinct as fully coloured terms. This predicate does
not confuse free-port nonidentification with term-value independence. -/
def TerminalOpenPairIndependent
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne) :
    Prop :=
  ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward left)) ∧
  ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward right)) ∧
  w.finalDiagram.freeRayTerm (w.freePortIso.forward left) ≠
      w.finalDiagram.freeRayTerm (w.freePortIso.forward right)

/-- If a TRUE twice-contracted source result passes the precise
output-support criterion, it has complete paired external contextual
freedom for all requested terms, at any common observation scope W.

The final diagram has zero edges, so the principal witness is
constructed unconditionally and evaluates to its actual raw output. -/
theorem terminal_external_pair_universal_of_independent
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne)
    (hs : TerminalOpenPairIndependent w)
    {W : Type} (a b : ScopedTerm _ W) :
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w)
        (w.freePortIso.forward left) (w.freePortIso.forward right) a b := by
  apply DiagramOver.PrincipalProblemSolution.externalPair_all_of_variableForms_distinct
    (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w)
    (w.freePortIso.forward left) (w.freePortIso.forward right)
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.1
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.2.1
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw,
        ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.2.2

/-- A genuine TWO-ORDER non-ground contextual confluence theorem,
conditional on the one remaining source-output support observation.
Unlike the earlier ground-only theorem, it compares TWO original
variable-bearing free-ray occurrences, with arbitrary external
targets a,b and one common substitution inside each final diagram.

Nothing about the internal vertex scopes is identified across orders;
the common target scope W is observer-controlled. -/
theorem crossOrder_terminal_external_pair_iff_of_independent
    (w₀₁ : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      (0 : Fin 2) (1 : Fin 2)
      (by intro h; have hv := congrArg Fin.val h; omega))
    (w₁₀ : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      (1 : Fin 2) (0 : Fin 2)
      (by intro h; have hv := congrArg Fin.val h; omega))
    (h₀₁ : TerminalOpenPairIndependent w₀₁)
    (h₁₀ : TerminalOpenPairIndependent w₁₀)
    {W : Type} (a b : ScopedTerm _ W) :
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w₀₁)
        (w₀₁.freePortIso.forward left) (w₀₁.freePortIso.forward right)
        a b ↔
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w₁₀)
        (w₁₀.freePortIso.forward left) (w₁₀.freePortIso.forward right)
        a b := by
  constructor
  · intro _
    exact terminal_external_pair_universal_of_independent w₁₀ h₁₀ a b
  · intro _
    exact terminal_external_pair_universal_of_independent w₀₁ h₀₁ a b

end RepeatedSourceVariableShape

end TranscendentalSyntax.SourceStellar
