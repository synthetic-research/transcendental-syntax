import TranscendentalSyntax.Paper2022ActualisationValueBridge
import TranscendentalSyntax.Paper2022TwoStepRepeatedFixture
import TranscendentalSyntax.ScopedGroundUnification

/-!
# A discriminating heterogeneous contextual test for open free rays

Two freely observable VARIABLE RAYS need not have literal canonical
principal output names (#74). The correct contextual test asks if ONE
shared substitution, targeting a common external variable scope W, can
assign a specified pair of values to two distinct ORIGINAL free
occurrences.

This file proves a two-variable criterion (independent vs shared
support) for such tests, proves its independence from chosen principal
representatives, and instantiates it NONVACUOUSLY on the connected,
locally ray-injective, correct2022, objective-prefix TWO-EDGE real
source diagram with repeated leaf-star templates.

This establishes the missing open-variable OBSERVER TEST, not yet its
preservation between separately contracted source diagrams. In
particular, no global inverse of A2's noninjective scope-back map is
assumed or postulated.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A genuinely simultaneous TWO-port external observation.
The target terms may live in an unrelated variable scope W. A
SINGLE heterogeneous substitution must match BOTH selected real
free-ray occurrences simultaneously. -/
def DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    {W : Type}
    (a b : ScopedTerm σ W) : Prop :=
  ∃ η : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ W,
    ScopedTerm.substAcross η (u.actualisation p) = a ∧
    ScopedTerm.substAcross η (u.actualisation q) = b

/-- Every mathematical principal solution of the SAME source diagram
has precisely the same heterogeneous paired contextual behavior.
The proof has a *single witness across both observations* in both
directions, not independent existential marginal substitutions. -/
theorem DiagramOver.PrincipalProblemSolution.externalPairRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    {W : Type}
    (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b ↔
      v.ExternalPairRealisable p q a b := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    u.actualisations_mutual_instances v
  constructor
  · rintro ⟨η, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (ν w x), ?_, ?_⟩
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (ν w x))
          (v.actualisation p) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst ν (v.actualisation p)) :=
          (ScopedTerm.substAcross_comp ν η _).symm
        _ = ScopedTerm.substAcross η (u.actualisation p) :=
          congrArg (ScopedTerm.substAcross η) (hν p)
        _ = a := hp
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (ν w x))
          (v.actualisation q) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst ν (v.actualisation q)) :=
          (ScopedTerm.substAcross_comp ν η _).symm
        _ = ScopedTerm.substAcross η (u.actualisation q) :=
          congrArg (ScopedTerm.substAcross η) (hν q)
        _ = b := hq
  · rintro ⟨η, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (μ w x), ?_, ?_⟩
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (μ w x))
          (u.actualisation p) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst μ (u.actualisation p)) :=
          (ScopedTerm.substAcross_comp μ η _).symm
        _ = ScopedTerm.substAcross η (v.actualisation p) :=
          congrArg (ScopedTerm.substAcross η) (hμ p)
        _ = a := hp
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (μ w x))
          (u.actualisation q) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst μ (u.actualisation q)) :=
          (ScopedTerm.substAcross_comp μ η _).symm
        _ = ScopedTerm.substAcross η (v.actualisation q) :=
          congrArg (ScopedTerm.substAcross η) (hμ q)
        _ = b := hq

/-- If two fully coloured principal free-ray outputs are DISTINCT
variable occurrences (v,x) and (w,y), a SINGLE external substitution
can simultaneously assign them ANY requested values a and b.
No assumption about the external scope's size or the signature's
ground constants is needed. -/
theorem DiagramOver.PrincipalProblemSolution.externalPair_all_of_distinct_vars
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (v w : Fin δ.diagram.presentation.graph.vertexCount)
    (x y : Nat)
    (hp : u.actualisation p = ScopedTerm.var v x)
    (hq : u.actualisation q = ScopedTerm.var w y)
    (hne : (v, x) ≠ (w, y))
    {W : Type} (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b := by
  classical
  have hnot : ¬ (w = v ∧ y = x) := by
    intro hh
    exact hne (Prod.ext hh.1.symm hh.2.symm)
  refine ⟨fun z k =>
    if z = v ∧ k = x then a
    else if z = w ∧ k = y then b
    else a, ?_, ?_⟩
  · rw [hp]
    change (if v = v ∧ x = x then a
      else if v = w ∧ x = y then b else a) = a
    simp
  · rw [hq]
    change (if w = v ∧ y = x then a
      else if w = w ∧ y = y then b else a) = b
    simp [hnot]

/-- In contrast, if two actual free-ray outputs share the SAME
variable occurrence, ONE uniform external substitution can only
realize equal targets. This is a checked context that detects
variable sharing, rather than a pair of independent marginal tests. -/
theorem DiagramOver.PrincipalProblemSolution.externalPair_shared_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (v : Fin δ.diagram.presentation.graph.vertexCount) (x : Nat)
    (hp : u.actualisation p = ScopedTerm.var v x)
    (hq : u.actualisation q = ScopedTerm.var v x)
    {W : Type} (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b ↔ a = b := by
  constructor
  · rintro ⟨η, ha, hb⟩
    rw [hp] at ha
    rw [hq] at hb
    exact ha.symm.trans hb
  · intro hab
    refine ⟨fun _ _ => a, ?_, ?_⟩
    · rw [hp]
      rfl
    · rw [hq]
      exact hab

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
