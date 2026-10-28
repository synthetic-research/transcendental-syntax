import TranscendentalSyntax.ContractionIteration
import TranscendentalSyntax.ContractionFreePorts
import TranscendentalSyntax.FinitePrincipalMGUExistence

/-!
# One source-qualified diagram contraction step

This is the public *one-step* mathematical interface anticipated by #82.
The thesis calls the diagram operation **contraction** (§49.33);
Eng–Seiller 2022 Definition 2.22 calls it *fusion*. Here a step uses
the latter's **nondeleting** source constellation Φ + φ, not the
thesis's printed deletion policy.

A step records precisely its admissible input, selected *edge identity*
and a principal unifier of that edge's occurrence-scoped equation.
Its result is DEFINED by the already-checked actual source diagram
construction. Admissibility, exact edge decrease and free-port
occurrence correspondence are derived, not supplied as certificates.

The assumptions restrict the operation to a correct2022, ray-injective,
objective-prefix diagram. No existence of a single-equation MGU is
inferred from mere solvability: that is a separate, explicit theorem
hypothesis below. The results say nothing about equality of actualised
ray values, stellar execution or general source confluence (#58 A2/A3).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A valid *selected* contraction of one diagram in the contraction domain
(`ContractionDomain`): an edge and its principal unifier, for ES2022's
nondeleting step.
The target is computed rather than postulated; semantic preservation
is deliberately not a field. -/
structure DiagramOver.ContractionStep (δ : DiagramOver Ψ A) where
  inDomain : δ.ContractionDomain
  edge : Fin δ.diagram.presentation.graph.edgeCount
  unifier : ScopedEquation.PrincipalUnifier (δ.underlyingEquation edge)

/-- The actual source-labelled, occurrence-sensitive residual over Φ+φ.
Its constellation and scoped variable supply belong to the new diagram. -/
noncomputable def DiagramOver.ContractionStep.target
    {δ : DiagramOver Ψ A} (s : δ.ContractionStep) :=
  δ.contractEdge
    s.inDomain.rayInjective s.inDomain.objectiveLinks s.inDomain.correct
    s.edge s.unifier

/-- The constructed result is again in the contraction domain, so a further
contraction can be formed at any edge left, given its principal unifier. -/
theorem DiagramOver.ContractionStep.target_inDomain
    {δ : DiagramOver Ψ A} (s : δ.ContractionStep) :
    s.target.ContractionDomain :=
  s.inDomain.contractEdge s.edge s.unifier

/-- Contracting an indexed edge deletes exactly one *edge occurrence*,
even for repeated equation values or parallel links. -/
theorem DiagramOver.ContractionStep.target_edgeCount
    {δ : DiagramOver Ψ A} (s : δ.ContractionStep) :
    s.target.diagram.presentation.graph.edgeCount =
      δ.diagram.presentation.graph.edgeCount - 1 :=
  δ.contractEdge_edgeCount
    s.inDomain.rayInjective s.inDomain.objectiveLinks s.inDomain.correct
    s.edge s.unifier

/-- Every contraction step strictly decreases the finite graph's
indexed edge count. This supports well-founded recursion for A3,
but does not by itself prove actualisation or execution preservation. -/
theorem DiagramOver.ContractionStep.target_edgeCount_lt
    {δ : DiagramOver Ψ A} (s : δ.ContractionStep) :
    s.target.diagram.presentation.graph.edgeCount <
      δ.diagram.presentation.graph.edgeCount :=
  δ.contractEdge_edgeCount_lt
    s.inDomain.rayInjective s.inDomain.objectiveLinks s.inDomain.correct
    s.edge s.unifier

/-- Genuine free-port **occurrences** correspond bijectively. This is
not an equality of their actualised source terms. -/
noncomputable def DiagramOver.ContractionStep.freePortBijection
    {δ : DiagramOver Ψ A} (s : δ.ContractionStep) :
    IndexBijection
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort s.target.diagram.presentation.graph //
        FreePort s.target q} :=
  δ.contractEdgeFreePortBijection
    s.inDomain.rayInjective s.inDomain.objectiveLinks s.inDomain.correct
    s.edge s.unifier

/-- A correct eligible diagram has a step at *any chosen indexed edge*
when solvable single equations admit principal unifiers: a step whose edge
is the chosen one. No choice of a global principal residual solution is
assumed. -/
theorem DiagramOver.ContractionStep.exists_for_edge
    (δ : DiagramOver Ψ A)
    (h : δ.ContractionDomain)
    (hMGU : ScopedEquation.SingleEquationMGUExists σ
      (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ∃ s : δ.ContractionStep, s.edge = e := by
  obtain ⟨θ, hθ⟩ := h.correct
  obtain ⟨u⟩ := hMGU (δ.underlyingEquation e) ⟨θ, hθ e⟩
  exact ⟨{ inDomain := h, edge := e, unifier := u }, rfl⟩

/-- If the source graph has any edge and its single-equation MGU
obligation is met, an eligible diagram admits at least one contraction.
This existential statement makes no deterministic edge-choice claim. -/
theorem DiagramOver.ContractionStep.exists_of_positive_edgeCount
    (δ : DiagramOver Ψ A)
    (h : δ.ContractionDomain)
    (hMGU : ScopedEquation.SingleEquationMGUExists σ
      (Fin δ.diagram.presentation.graph.vertexCount))
    (hpos : 0 < δ.diagram.presentation.graph.edgeCount) :
    Nonempty δ.ContractionStep :=
  let ⟨s, _⟩ := DiagramOver.ContractionStep.exists_for_edge δ h hMGU ⟨0, hpos⟩
  ⟨s⟩

end TranscendentalSyntax.SourceStellar
