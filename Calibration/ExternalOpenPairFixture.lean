import TranscendentalSyntax.ExternalOpenPairObservations
import Calibration.Paper2022TwoStepRepeatedFixture
import TranscendentalSyntax.ScopedGroundUnification

/-!
# The two-port external observation on the repeated-template fixture

Instantiates `DiagramOver.PrincipalProblemSolution.ExternalPairRealisable`
and its criterion NONVACUOUSLY on the connected, locally ray-injective,
correct2022, objective-prefix TWO-EDGE real source diagram with repeated
leaf-star templates, and reduces both actual two-step source orders on it
to a zero-edge diagram.
-/

namespace TranscendentalSyntax.SourceStellar

namespace ExternalRepeatedSourceFixture

private abbrev δ := RepeatedOccurrenceFreeRays.δ

private abbrev left :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩

private abbrev right :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

/-- Both original selected free ray occurrences contain variables.
Consequently the ground-only confluence result of #75 does NOT
test either of these two genuinely open-variable output positions. -/
theorem the_two_observed_free_rays_are_not_ground :
    ¬ ScopedTerm.Ground (δ.freeRayTerm left) ∧
    ¬ ScopedTerm.Ground (δ.freeRayTerm right) := by
  constructor
  · intro hg
    rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_left] at hg
    exact hg
  · intro hg
    rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_right] at hg
    exact hg

/-- The existing connected objective TWO-EDGE source diagram admits
ANY jointly requested two-port terms in ANY external variable scope,
not merely substitutions into its own internal Fin 3 scope.
This is a genuine non-ground test, since both outputs are variables. -/
theorem every_external_pair_for_canonical
    {W : Type}
    (a b : ScopedTerm _ W) :
    RepeatedOccurrenceFreeRays.principal.ExternalPairRealisable
      left right a b := by
  exact RepeatedOccurrenceFreeRays.principal.externalPair_all_of_distinct_vars
    left right (1 : Fin 3) (1 : Fin 3) 0 1
    RepeatedOccurrenceFreeRays.canonical_principal_left
    RepeatedOccurrenceFreeRays.canonical_principal_right
    (by decide) a b

/-- The same complete external pair universality holds for EVERY
principal whole-diagram solution, even ones that orient the linked
variable equations differently (#74). -/
theorem every_external_pair_for_any_principal
    (u : δ.PrincipalProblemSolution)
    {W : Type}
    (a b : ScopedTerm _ W) :
    u.ExternalPairRealisable left right a b := by
  exact (RepeatedOccurrenceFreeRays.principal.externalPairRealisable_iff
    u left right a b).mp (every_external_pair_for_canonical a b)

/-- In the shared external scope Unit, a context can demand two
DISTINCT variable results at once. The actual source's two open free
occurrences satisfy it; a hypothetical output that identified them
as a single variable could not pass the same simultaneous test. -/
theorem two_distinct_external_variables_are_simultaneously_realisable
    (u : δ.PrincipalProblemSolution) :
    u.ExternalPairRealisable left right
      (ScopedTerm.var () 0) (ScopedTerm.var () 1) :=
  every_external_pair_for_any_principal u _ _


/-!
## Operational reduction for BOTH actual two-step source orders

The genuine two-link source path has exactly two old graph edges.
Both selected physical contractions therefore leave NO graph edges.
The terminal principal solution can be chosen as the identity, and
the final actualisation is exactly its raw fully-coloured source ray.

This is not the missing lemma that such a final free-ray VALUE is a
variable or has independent support. It isolates that remaining
check from all solver/principality concerns.
-/

/-- Every REAL two-step physical source reduction of the genuine
connected two-edge fixture ends at a zero-edge source diagram,
regardless of order or selected principal MGU representatives. -/
theorem actual_two_step_final_no_edges
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      e₀ e₁ hne) :
    w.finalDiagram.diagram.presentation.graph.edgeCount = 0 := by
  have heq := w.final_edgeCount
  have hn : δ.diagram.presentation.graph.edgeCount = 2 := rfl
  rw [hn] at heq
  simpa only [Nat.reduceSub] using heq

/-- The final REAL Φ+φ source diagram therefore admits a principal
whole-diagram solution without any additional MGU-existence
hypothesis: there are literally no residual edge equations. -/
noncomputable def actual_two_step_terminal_principal
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      e₀ e₁ hne) :
    w.finalDiagram.PrincipalProblemSolution :=
  DiagramOver.PrincipalProblemSolution.ofNoEdges w.finalDiagram
    (actual_two_step_final_no_edges w)

/-- Every fully coloured FINAL free-port actualisation is exactly
its source-scoped raw ray, not a further selected substitution.
Hence checking cross-order open-variable support for this concrete
two-edge source diagram reduces to inspecting two actual raw ray
terms in each final contracted constellation. -/
theorem actual_two_step_terminal_actualisation_is_raw
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      e₀ e₁ hne)
    (q : {p : RayPort w.finalDiagram.diagram.presentation.graph //
      FreePort w.finalDiagram p}) :
    (actual_two_step_terminal_principal w).actualisation q =
      w.finalDiagram.freeRayTerm q :=
  DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
    w.finalDiagram (actual_two_step_final_no_edges w) q

end ExternalRepeatedSourceFixture

end TranscendentalSyntax.SourceStellar
