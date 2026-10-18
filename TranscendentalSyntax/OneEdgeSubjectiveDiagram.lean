import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.Correctness
import TranscendentalSyntax.RayInjectivity
import TranscendentalSyntax.PolarityOrientationExample

/-!
# Eng 2026, §49.50: the one-edge subjective diagram

This uses the existing source-inspired SourceStellar mathematical
objects, NOT the closed FiniteModel experiment.

The left star has one ray -f(+g(X)), and the right star has
the free neutral ray Y followed by the selected ray +f(Y).
This checks connected, indexed, ray-injective source-diagram
membership and correctness prior to comparing differently
coloured fusion and erased-actualisation outputs.

The thesis has separate outstanding source fidelity issues:
global free rays, quotient and the fresh contraction index.
-/

namespace TranscendentalSyntax.SourceStellar.OneEdgeSubjectiveDiagram

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def A : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)

private def negF : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => posG)

private def posF : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)

private def starL : Star σ 1 := fun _ => negF
private def starR : Star σ 2 :=
  fun i => if i.val = 0 then .var 0 else posF

private def Φ : RawConstellation σ :=
  fun i =>
    if i = 0 then some ⟨1, starL⟩
    else if i = 1 then some ⟨2, starR⟩
    else none

private theorem linkedDual : Dual A negF posF := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 1 then posG else .var n), ?_⟩
  rfl

private def rayL : IndexedRay Φ 0 where
  count := 1
  star := starL
  found := by simp [Φ]
  index := 0

private def rayR : IndexedRay Φ 1 where
  count := 2
  star := starR
  found := by simp [Φ]
  index := 1

private def selectedEdge : DependencyEdge Φ A where
  source := 0
  target := 1
  left := rayL
  right := rayR
  dual := by
    simpa [IndexedRay.value, rayL, rayR, starL, starR] using linkedDual

private def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem graphConnected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left; exact Fin.ext h
      · right
        apply Fin.ext
        have hw : w.val < 2 := by simpa using w.isLt
        omega
    rcases split u with rfl | rfl
    · rcases split v with rfl | rfl
      · exact .refl _
      · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · rcases split v with rfl | rfl
      · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .refl _

private def graphMap : GraphHomomorphism Φ A graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have split : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · left; exact Fin.ext h
      · right
        have hlt : v.val < 2 := by
          simpa [graph] using v.isLt
        have hv : v.val = 1 := by omega
        exact Fin.ext hv
    rcases split with h | h
    · subst v
      simp [Occurs, Φ]
    · subst v
      simp [Occurs, Φ]
  edge := fun _ => selectedEdge
  preservesSource := by
    intro e
    rfl
  preservesTarget := by
    intro e
    rfl

private def presentation : DiagramPresentation Φ A :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def sourceDiagram : PresentedDiagram Φ A where
  presentation := presentation
  connected := graphConnected
  rayLinksSimple := simple

/-- Connected source-diagram presentation, not merely unlinked terms. -/
def δ : DiagramOver (quotientOfRaw Φ) A :=
  presentedDiagramOver sourceDiagram

/-- A designated, canonically indexed sole edge. -/
private def e0 : Fin δ.diagram.presentation.graph.edgeCount :=
  ⟨0, by decide⟩

/-- A one-link presentation really has only that edge. -/
private theorem uniqueEdge
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    e = e0 := by
  apply Fin.ext
  have hlt : e.val < 1 := by
    simpa [δ, presentedDiagramOver, sourceDiagram, presentation, graph] using e.isLt
  have he : e.val = 0 := by omega
  simpa [e0] using he

/-- The selected edge connects different numeric ray positions. -/
theorem endpoint_positions_distinct :
    ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      (δ.diagram.presentation.map.edge e).left.index.val ≠
      (δ.diagram.presentation.map.edge e).right.index.val := by
  decide

/-- Single edge prevents incident-ray reuse by distinct edges. -/
theorem rayInjective : DiagramRayInjective δ := by
  intro p e f _ _
  exact (uniqueEdge e).trans (uniqueEdge f).symm

/-- The right star's ray at position 0 is the unconsumed Y port. -/
theorem neutralPortFree :
    FreePort δ ⟨(1 : Fin 2), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, starR⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, h⟩
    letI : DecidableEq (RayPort δ.diagram.presentation.graph) := inferInstance
    have absent :
        ∀ f : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort f ≠
              ⟨(1 : Fin 2), 0⟩ ∧
          δ.diagram.presentation.rightPort f ≠
              ⟨(1 : Fin 2), 0⟩ := by
      decide
    rcases h with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- Underlying selected equation: right Y becomes neutral g(left X). -/
private def μ : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x =>
    if v.val = 1 ∧ x = 0 then
      .app (.plain 1) (fun _ => .var (0 : Fin 2) 0)
    else .var v x

private theorem solvesEdge :
    ScopedEquation.Satisfied μ
      (δ.underlyingEquation (0 : Fin 1)) := by
  rfl

/-- Correct for both 2022 and 2020 source conditions. -/
theorem correct2022 : δ.correct2022 := by
  change δ.equationsSolvable
  refine ⟨μ, ?_⟩
  intro e
  have he : e = e0 := uniqueEdge e
  subst e
  exact solvesEdge

theorem correct2020 : δ.correct2020 :=
  ⟨⟨⟨(1 : Fin 2), 0⟩, neutralPortFree⟩, correct2022⟩

/-- Every solution of the sole uncoloured f(g(X))=f(Y) equation
    assigns right Y exactly g(left X), with the same arbitrary image
    of X as that solution uses everywhere else. -/
private theorem anySolution_y
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η (1 : Fin 2) 0 =
      ScopedTerm.app (.plain 1) (fun _ => η (0 : Fin 2) 0) := by
  have he := hη e0
  change
    ScopedTerm.app (.plain 0)
      (fun _ => ScopedTerm.app (.plain 1)
        (fun _ => η (0 : Fin 2) 0)) =
    ScopedTerm.app (.plain 0)
      (fun _ => η (1 : Fin 2) 0) at he
  simp only [ScopedTerm.app.injEq] at he
  have hargs := eq_of_heq he.2
  exact (congrFun hargs (0 : Fin 1)).symm

/-- No *ordinary* solution of the underlying equation can
    expose +g at the free ray: solving f(g(X))=f(Y) forces the
    outermost constructor of Y to be the plain g. This result is
    universal over solutions, not just the chosen principal one. -/
theorem every_underlying_solution_stays_neutral
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e))
    (ρ : Fin 2 → Fin 2) :
    ScopedTerm.mapScope ρ (η (1 : Fin 2) 0) ≠
      ScopedTerm.fromTerm (0 : Fin 2) posG := by
  rw [anySolution_y η hη]
  intro h
  simp [ScopedTerm.mapScope, ScopedTerm.fromTerm, posG] at h

/-- The selected uncoloured equation has an exact principal solution.
    Any mathematical solution factors through the neutral g(X) image,
    over every variable in both occurrence namespaces. -/
def principal : δ.PrincipalProblemSolution where
  substitution := μ
  solves := by
    intro e
    have he : e = e0 := uniqueEdge e
    subst e
    exact solvesEdge
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v.val = 1 ∧ x = 0
    · have hv : v = (1 : Fin 2) := Fin.ext h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      change η (1 : Fin 2) 0 =
        ScopedTerm.subst η (μ (1 : Fin 2) 0)
      rw [anySolution_y η hη]
      rfl
    · change η v x = ScopedTerm.subst η (μ v x)
      simp [μ, h, ScopedTerm.subst]

/-- The unconsumed right-hand ray is a witnessed diagram free port. -/
private def freeRay : δ.FreeRayWitness where
  port := ⟨(1 : Fin 2), 0⟩
  ray := {
    count := 2
    star := starR
    found := by rfl
    index := 0
  }
  position_eq := rfl
  free := neutralPortFree

/-- The actualisation of the diagram under its *principal* source-
    equation witness is the neutral ray g(X), not the positive +g(X)
    that the thesis reports as the outcome of its coloured fusion. -/
theorem principal_actualisation_is_neutral :
    principal.actualiseAt freeRay =
    ScopedTerm.app (.plain 1)
      (fun _ => .var (0 : Fin 2) 0) := by
  rfl

/-- Literal underlying-equation substitution on the free occurrence. -/
theorem erasedResidual :
    ScopedTerm.subst μ
      (ScopedTerm.fromTerm (1 : Fin 2) (.var 0 : Term σ)) =
    ScopedTerm.app (.plain 1) (fun _ => .var (0 : Fin 2) 0) := by
  rfl

/-- No relabelling of variable scopes changes neutral g to +g. -/
theorem erased_not_coloured
    (ρ : Fin 2 → Fin 2) :
    ScopedTerm.mapScope ρ
      (ScopedTerm.subst μ
        (ScopedTerm.fromTerm (1 : Fin 2) (.var 0 : Term σ))) ≠
      ScopedTerm.fromTerm (0 : Fin 2) posG := by
  intro h
  simp [μ, ScopedTerm.mapScope, ScopedTerm.subst,
    ScopedTerm.fromTerm, posG] at h

end TranscendentalSyntax.SourceStellar.OneEdgeSubjectiveDiagram
