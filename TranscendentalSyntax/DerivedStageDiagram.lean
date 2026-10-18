import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.Correctness
import TranscendentalSyntax.DiagramIncidence
import TranscendentalSyntax.DynamicPortExposure

/-!
# The new g-edge is legal over the DERIVED constellation, not original Φ.

Original Eng §51.18 Φ has an unpolarised X port and cannot contain
a g-edge at that original port (proved in SpaceToSpaceCandidate).
But after one f-interaction, its reported intermediate constellation is
  Ψ₁ = [+g(X)] + [-g(+g(X)), a].
We construct a real SourceStellar DiagramOver *this derived Ψ₁*,
prove incidence injectivity and 2020/2022 correctness, and actualise
its one free ray with a principal solution of the *published, fully
colour-erased* underlying one-edge equation.

This is NOT a diagram over the unchanged original Φ, a formal
construction of the f-step graph, an unproved coloured fusion rule,
or a theorem about the number of full hyperexecution outputs.
The two Ψ₁ star occurrences are explicitly distinct, and their
local variable scopes are refreshed again at this new stage.
-/

namespace TranscendentalSyntax.SourceStellar.DerivedStageDiagram

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negGPosG : Term σ :=
  .app (.colour false 0 rfl) (fun _ => posG)

private def a : Term σ :=
  .app (.plain 1) Fin.elim0

private def leftStar : Star σ 1 := fun _ => posG
private def rightStar : Star σ 2 :=
  fun j => if j.val = 0 then negGPosG else a

/-- Two derived STAR OCCURRENCES, with independently refreshed
    variable scopes, not the same original-source occurrence. -/
private def Ψraw : RawConstellation σ :=
  fun i =>
    if i = 0 then some ⟨1, leftStar⟩
    else if i = 1 then some ⟨2, rightStar⟩
    else none

private theorem signed_pair_dual : Dual C posG negGPosG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 0 then
      Term.app (.colour false 0 rfl) (fun _ => .var 2)
    else if n = 1 then .var 2 else .var n), ?_⟩
  rfl

private def leftRay : IndexedRay Ψraw 0 where
  count := 1
  star := leftStar
  found := by simp [Ψraw]
  index := 0

private def rightRay : IndexedRay Ψraw 1 where
  count := 2
  star := rightStar
  found := by simp [Ψraw]
  index := 0

private def gEdge : DependencyEdge Ψraw C where
  source := 0
  target := 1
  left := leftRay
  right := rightRay
  dual := by
    simpa [IndexedRay.value, leftRay, rightRay, leftStar, rightStar] using
      signed_pair_dual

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

private def graphMap : GraphHomomorphism Ψraw C graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have split : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · left; exact Fin.ext h
      · right
        have hv : v.val < 2 := by simpa [graph] using v.isLt
        have hval : v.val = 1 := by omega
        exact Fin.ext hval
    rcases split with h | h
    · subst v
      simp [Occurs, Ψraw]
    · subst v
      simp [Occurs, Ψraw]
  edge := fun _ => gEdge
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

private def presentation : DiagramPresentation Ψraw C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def presented : PresentedDiagram Ψraw C where
  presentation := presentation
  connected := graphConnected
  rayLinksSimple := simple

/-- One EDGE of the new dependency graph over Ψ₁. This really is
    the source-inspired diagram graph structure, not merely a pair
    of isolated signed terms. -/
def δ : DiagramOver (quotientOfRaw Ψraw) C :=
  presentedDiagramOver presented

private def soleEdge : Fin δ.diagram.presentation.graph.edgeCount :=
  ⟨0, by decide⟩

private theorem everyEdgeIsSole
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    e = soleEdge := by
  apply Fin.ext
  have he : e.val < 1 := by
    simpa [δ, presentedDiagramOver, presented, presentation, graph] using e.isLt
  have hv : e.val = 0 := by omega
  simpa [soleEdge] using hv

/-- The two selected g-ports belong to distinct derived occurrences,
    so they have distinct *full* port identities even though their
    per-star numerical ray positions both happen to be zero. -/
theorem gEndpointsDistinct :
    δ.diagram.presentation.leftPort soleEdge ≠
      δ.diagram.presentation.rightPort soleEdge := by
  decide

/-- The new edge cannot reuse any ray occurrence. Here it is
    the sole edge, which suffices for the 2020-style injectivity. -/
theorem rayInjective : DiagramRayInjective δ := by
  intro p e f _ _
  exact (everyEdgeIsSole e).trans (everyEdgeIsSole f).symm

/-- Stronger: indexed EDGE-END INCIDENCE is injective, including the
    side of the edge. This is the repository's source-inspired loop-
    aware criterion, not a rewrite of printed thesis §49.16. -/
theorem endpointIncidenceInjective :
    δ.IncidencePortInjective :=
  δ.incidencePortInjective_of_rayInjective rayInjective

/-- The only free port is the derived right star's constant a,
    numerically the right-hand ray position 1. -/
theorem aPortFree :
    FreePort δ ⟨(1 : Fin 2), 1⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, rightStar⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, h⟩
    letI : DecidableEq (RayPort δ.diagram.presentation.graph) := inferInstance
    have absent :
        ∀ f : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort f ≠ ⟨(1 : Fin 2), 1⟩ ∧
          δ.diagram.presentation.rightPort f ≠ ⟨(1 : Fin 2), 1⟩ := by
      decide
    rcases h with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- Not just an exhibited free ray: the derived diagram has
    exactly ONE free source port, the right-hand constant a. -/
theorem onlyFreePort
    (p : RayPort δ.diagram.presentation.graph)
    (hp : FreePort δ p) :
    p = ⟨(1 : Fin 2), 1⟩ := by
  rcases p with ⟨v, k⟩
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  change k < s.1 at hlt
  have hv : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases hz : v = (0 : Fin 2)
    · exact Or.inl hz
    · right
      have hbound := v.isLt
      change v.val < 2 at hbound
      have hn : v.val ≠ 0 := by
        intro hzero
        apply hz
        exact Fin.ext hzero
      have hval : v.val = 1 := by omega
      exact Fin.ext hval
  rcases hv with hv | hv
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw Ψraw) 0 = some s at hs
      simp [quotientOfRaw, Ψraw] at hs
      cases hs
      rfl
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨soleEdge, Or.inl rfl⟩
  · subst v
    have hn : s.1 = 2 := by
      change (quotientOfRaw Ψraw) 1 = some s at hs
      simp [quotientOfRaw, Ψraw] at hs
      cases hs
      rfl
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk
    · subst k
      exfalso
      apply hnot
      exact ⟨soleEdge, Or.inr rfl⟩
    · subst k
      rfl

/-- Consequently the exact quotient-level index family free(δ)
    contains precisely the constant a port, not extra results. -/
theorem uniqueFreePortIndex
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val = ⟨(1 : Fin 2), 1⟩ :=
  onlyFreePort p.val p.property

/-- Underlying source problem is the *fully erased*
    g(X_left)=g(g(X_right)), whose MGU has neutral g. -/
private def erasedMGU : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x =>
    if v = (0 : Fin 2) ∧ x = 0 then
      .app (.plain 0) (fun _ => .var (1 : Fin 2) 0)
    else .var v x

private theorem erasureSolves :
    ScopedEquation.Satisfied erasedMGU
      (δ.underlyingEquation soleEdge) := by
  rfl

private theorem anyErasureSolutionLeft
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η (0 : Fin 2) 0 =
      ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 2) 0) := by
  have he := hη soleEdge
  change
    ScopedTerm.app (.plain 0)
      (fun _ => η (0 : Fin 2) 0) =
    ScopedTerm.app (.plain 0)
      (fun _ =>
        ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 2) 0)) at he
  simp only [ScopedTerm.app.injEq] at he
  exact congrFun (eq_of_heq he.2) (0 : Fin 1)

/-- A principal solution of the ORIGINAL (stage-one derived) graph
    equation, not the suggested coloured space-to-space equation. -/
def principal : δ.PrincipalProblemSolution where
  substitution := erasedMGU
  solves := by
    intro e
    have he : e = soleEdge := everyEdgeIsSole e
    subst e
    exact erasureSolves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v = (0 : Fin 2) ∧ x = 0
    · have hv : v = (0 : Fin 2) := h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      change η (0 : Fin 2) 0 =
        ScopedTerm.subst η (erasedMGU (0 : Fin 2) 0)
      rw [anyErasureSolutionLeft η hη]
      rfl
    · change η v x = ScopedTerm.subst η (erasedMGU v x)
      have hμ : erasedMGU v x = ScopedTerm.var v x := by
        classical
        change (if v = (0 : Fin 2) ∧ x = 0 then
            ScopedTerm.app (.plain 0)
              (fun _ => ScopedTerm.var (1 : Fin 2) 0)
          else ScopedTerm.var v x) = ScopedTerm.var v x
        split
        · rename_i hh
          exact False.elim (h hh)
        · rfl
      rw [hμ]
      rfl

theorem correct2022 : δ.correct2022 := by
  change δ.equationsSolvable
  exact ⟨principal.substitution, principal.solves⟩

theorem correct2020 : δ.correct2020 :=
  ⟨⟨⟨(1 : Fin 2), 1⟩, aPortFree⟩, correct2022⟩

private def aFreeRay : δ.FreeRayWitness where
  port := ⟨(1 : Fin 2), 1⟩
  ray := {
    count := 2
    star := rightStar
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := aPortFree

/-- The published *underlying-equation actualisation* on the newly
    derived graph has exactly the ground a ray as a free output.
    This local result does NOT count other correct diagrams of Ψ₁. -/
theorem derived_actualisation_is_a :
    principal.actualiseAt aFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) a := by
  change ScopedTerm.subst erasedMGU
    (ScopedTerm.fromTerm (1 : Fin 2) a) =
      ScopedTerm.fromTerm (1 : Fin 2) a
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

end TranscendentalSyntax.SourceStellar.DerivedStageDiagram
