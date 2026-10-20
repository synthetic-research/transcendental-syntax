import TranscendentalSyntax.PrincipalActualisationObservations
import TranscendentalSyntax.RepeatedOccurrenceFreeRays
import TranscendentalSyntax.ScopedReification

/-!
# Open-variable output counterexample on an ACTUAL two-edge source

RepeatedOccurrenceFreeRays contains the genuine connected, correct,
ray-injective objective two-edge source diagram with two identical leaf
templates. That module now proves TWO principal whole-diagram solutions,
not merely arbitrary satisfying substitutions, with opposite first
variable-equation orientations.

Here we show their identical original free-ray occurrence has unequal
literal outputs, even after the source's collision-free Nat reification.
Nevertheless their *JOINT* realisable-output relations agree, and the
two independently open rays can simultaneously realize any pair of
source-scoped target terms by a single common substitution.

This refutes a naive unquotiented principal-output equality contract,
NOT an execution confluence theorem for two distinct contracted diagrams.
-/

namespace TranscendentalSyntax.SourceStellar.OpenVariableTwoEdge

private abbrev δ := RepeatedOccurrenceFreeRays.δ
private abbrev pL :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩
private abbrev pR :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

/-- The SAME source diagram, SAME indexed port, TWO genuine principal
solutions, yet their open-variable output terms are unequal. -/
theorem literal_open_principal_output_not_canonical :
    RepeatedOccurrenceFreeRays.principal.actualisation pL ≠
      RepeatedOccurrenceFreeRays.alternatePrincipal.actualisation pL := by
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    RepeatedOccurrenceFreeRays.alternate_principal_left]
  intro h
  cases h

/-- The difference persists even when reifying both scoped results
into source Nat names: the source code keeps old variable origins
distinct, rather than silently alpha-identifying different codes. -/
theorem reified_principal_outputs_not_equal :
    (RepeatedOccurrenceFreeRays.principal.actualisation pL).toSource
      (ScopeCode.forFin 3) ≠
    (RepeatedOccurrenceFreeRays.alternatePrincipal.actualisation pL).toSource
      (ScopeCode.forFin 3) := by
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    RepeatedOccurrenceFreeRays.alternate_principal_left]
  change (Term.var 1 : _) ≠ Term.var 0
  intro h
  cases h

/-- The two chosen principal outputs nevertheless give EXACTLY the
same jointly realisable two-port observation relation for ALL targets;
neither independent per-port substitution nor literal name equality
is needed. -/
theorem alternative_same_joint_observations :
    ∀ a b, RepeatedOccurrenceFreeRays.principal.PairRealisable
      pL pR a b ↔
      RepeatedOccurrenceFreeRays.alternatePrincipal.PairRealisable
        pL pR a b := by
  intro a b
  exact RepeatedOccurrenceFreeRays.principal.pairRealisable_iff
    RepeatedOccurrenceFreeRays.alternatePrincipal pL pR a b

/-- This connected two-edge source diagram imposes NO joint equality
between its two distinct free variables: any two desired targets can
be attained simultaneously by ONE post-substitution. The proof is
not a product of separate per-port existential witnesses. -/
theorem canonical_independent_joint_targets :
    ∀ a b, RepeatedOccurrenceFreeRays.principal.PairRealisable
      pL pR a b := by
  intro a b
  unfold DiagramOver.PrincipalProblemSolution.PairRealisable
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    RepeatedOccurrenceFreeRays.canonical_principal_right]
  change ∃ θ : Fin 3 → Nat → ScopedTerm _ (Fin 3),
    θ 1 0 = a ∧ θ 1 1 = b
  classical
  refine ⟨fun (v : Fin 3) (x : Nat) =>
    if v = (1 : Fin 3) ∧ x = 0 then a
    else if v = (1 : Fin 3) ∧ x = 1 then b
    else .var v x, ?_, ?_⟩
  · rfl
  · rfl

/-- Consequently the independent joint observation property holds
for EVERY mathematical principal MGU of this genuine source diagram,
regardless of whether its literal outputs are those displayed above. -/
theorem any_principal_independent_joint_targets
    (u : δ.PrincipalProblemSolution) :
    ∀ a b, u.PairRealisable pL pR a b := by
  intro a b
  exact (RepeatedOccurrenceFreeRays.principal.pairRealisable_iff
    u pL pR a b).mp (canonical_independent_joint_targets a b)

end TranscendentalSyntax.SourceStellar.OpenVariableTwoEdge
