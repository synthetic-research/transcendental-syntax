import TranscendentalSyntax.Correctness
import TranscendentalSyntax.RayInjectivity
import TranscendentalSyntax.DiagramIncidence
import TranscendentalSyntax.Actualisation

/-!
# Track D — a shared contextual test as actual source stellar diagrams

We lift Issue #64's portwise-interface experiment from bare scoped equations
to two connected, ray-injective diagrams over genuine source constellations.
No output-counting or execution-orthogonality semantics is chosen here.

The Boolean `share` controls whether the central star has +p(X),+q(X)
or +p(X),+q(Y).  Both are tested against exactly the same two ground
reference stars [-p(a)] and [-q(b)]. The third central ray c remains free.

This uses Eng–Seiller 2022 source diagram and equation definitions with
the explicitly separately selected 2020 ray-injective restriction.
-/

namespace TranscendentalSyntax.SourceStellar.ContextualDiagramTest

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def C : Bool → Nat → Prop :=
  fun _ f => f = 0 ∨ f = 1

private def a : Term σ := .app (.plain 2) Fin.elim0
private def b : Term σ := .app (.plain 3) Fin.elim0
private def c : Term σ := .app (.plain 4) Fin.elim0

private def plusP (t : Term σ) : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => t)
private def plusQ (t : Term σ) : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => t)
private def minusP : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => a)
private def minusQ : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => b)

private def centre (share : Bool) : Star σ 3 :=
  fun i =>
    if i.val = 0 then plusP (.var 0)
    else if i.val = 1 then plusQ (.var (if share then 0 else 1))
    else c

private def negativeP : Star σ 1 := fun _ => minusP
private def negativeQ : Star σ 1 := fun _ => minusQ

private def ambient (share : Bool) : RawConstellation σ :=
  fun i =>
    if i = 0 then some ⟨3, centre share⟩
    else if i = 1 then some ⟨1, negativeP⟩
    else if i = 2 then some ⟨1, negativeQ⟩
    else none

private theorem pDual : Dual C (plusP (.var 0)) minusP := by
  refine ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
    (fun _ => a), ?_⟩
  simp [plusP, minusP, a, Term.subst, Term.rename,
    Term.opposite, Head.opposite]
  funext i
  apply congrArg (Term.app (.plain 2))
  funext j
  exact Fin.elim0 j

private theorem qDual (x : Nat) : Dual C (plusQ (.var x)) minusQ := by
  refine ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl),
    (fun _ => b), ?_⟩
  simp [plusQ, minusQ, b, Term.subst, Term.rename,
    Term.opposite, Head.opposite]
  funext i
  apply congrArg (Term.app (.plain 3))
  funext j
  exact Fin.elim0 j

private def centrePRay (share : Bool) : IndexedRay (ambient share) 0 where
  count := 3
  star := centre share
  found := by simp [ambient]
  index := 0

private def centreQRay (share : Bool) : IndexedRay (ambient share) 0 where
  count := 3
  star := centre share
  found := by simp [ambient]
  index := 1

private def negativePRay (share : Bool) : IndexedRay (ambient share) 1 where
  count := 1
  star := negativeP
  found := by simp [ambient]
  index := 0

private def negativeQRay (share : Bool) : IndexedRay (ambient share) 2 where
  count := 1
  star := negativeQ
  found := by simp [ambient]
  index := 0

private def pEdge (share : Bool) : DependencyEdge (ambient share) C where
  source := 0
  target := 1
  left := centrePRay share
  right := negativePRay share
  dual := by
    simpa [IndexedRay.value, centrePRay, centre, negativePRay,
      negativeP] using pDual

private def qEdge (share : Bool) : DependencyEdge (ambient share) C where
  source := 0
  target := 2
  left := centreQRay share
  right := negativeQRay share
  dual := by
    simpa [IndexedRay.value, centreQRay, centre, negativeQRay,
      negativeQ] using qDual (if share then 0 else 1)

private abbrev graph : FiniteMultigraph := {
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
  target := fun e => if e.val = 0 then 1 else 2
}

private theorem graphConnected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have fromRoot (w : Fin 3) : FiniteMultigraph.Walk graph 0 w := by
      have cases : w = 0 ∨ w = 1 ∨ w = 2 := by
        by_cases h0 : w.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : w.val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · right
            right
            apply Fin.ext
            have hw : w.val < 3 := by simp
            omega
      rcases cases with h | h | h
      · subst w
        exact .refl _
      · subst w
        exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
      · subst w
        exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    exact FiniteMultigraph.Walk.trans
      (FiniteMultigraph.Walk.symm (fromRoot u)) (fromRoot v)

private def map (share : Bool) : GraphHomomorphism (ambient share) C graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by
      have hv : v.val < 3 := by simp [graph]
      omega
    rcases cases with h | h | h <;>
      simp [Occurs, ambient, h]
  edge := fun e => if e.val = 0 then pEdge share else qEdge share
  preservesSource := by
    intro e
    by_cases he : e.val = 0
    · simp [graph, he, pEdge]
    · simp [graph, he, qEdge]
  preservesTarget := by
    intro e
    by_cases h : e.val = 0
    · simp [graph, h, pEdge]
    · simp [graph, h, qEdge]

private abbrev presentation (share : Bool) : DiagramPresentation (ambient share) C :=
  ⟨graph, map share⟩

private theorem finTwoCases (x : Fin 2) : x = 0 ∨ x = 1 := by
  by_cases h : x.val = 0
  · exact Or.inl (Fin.ext h)
  · right
    apply Fin.ext
    have bound := x.isLt
    omega

/-- Actual source occurrence ports; the relation is independent of X/Y choice. -/
private theorem left0 (share : Bool) :
    (presentation share).leftPort (0 : Fin 2) = ⟨(0 : Fin 3), 0⟩ := by rfl
private theorem right0 (share : Bool) :
    (presentation share).rightPort (0 : Fin 2) = ⟨(1 : Fin 3), 0⟩ := by rfl
private theorem left1 (share : Bool) :
    (presentation share).leftPort (1 : Fin 2) = ⟨(0 : Fin 3), 1⟩ := by rfl
private theorem right1 (share : Bool) :
    (presentation share).rightPort (1 : Fin 2) = ⟨(2 : Fin 3), 0⟩ := by rfl

private theorem simple (share : Bool) : SimpleRayLinks (presentation share) := by
  constructor
  · intro e
    rcases finTwoCases e with he | he
    · subst e
      rw [left0, right0]
      simp
    · subst e
      rw [left1, right1]
      simp
  · intro e f hne
    rcases finTwoCases e with he | he <;>
      rcases finTwoCases f with hf | hf
    · exact False.elim (hne (he.trans hf.symm))
    · subst e
      subst f
      rw [left0, right0, left1, right1]
      simp
    · subst e
      subst f
      rw [left0, right0, left1, right1]
      simp
    · exact False.elim (hne (he.trans hf.symm))

private abbrev presented (share : Bool) : PresentedDiagram (ambient share) C where
  presentation := presentation share
  connected := graphConnected
  rayLinksSimple := simple share

/-- Both configurations are genuine connected source-level stellar diagrams. -/
abbrev diagram (share : Bool) : DiagramOver (quotientOfRaw (ambient share)) C :=
  presentedDiagramOver (presented share)

/-- The two edges cannot reuse a source port in either configuration. -/
private theorem distinctEdgePorts (share : Bool)
    (p : RayPort graph) :
    ¬ (PortUsedBy (diagram share) p (0 : Fin 2) ∧
       PortUsedBy (diagram share) p (1 : Fin 2)) := by
  rintro ⟨hp, hq⟩
  change ((presentation share).leftPort 0 = p ∨
      (presentation share).rightPort 0 = p) at hp
  change ((presentation share).leftPort 1 = p ∨
      (presentation share).rightPort 1 = p) at hq
  rw [left0, right0] at hp
  rw [left1, right1] at hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  all_goals
    cases hp
    simp at hq

theorem rayInjective (share : Bool) : DiagramRayInjective (diagram share) := by
  intro p e f he hf
  rcases finTwoCases e with he0 | he1 <;>
    rcases finTwoCases f with hf0 | hf1
  · exact he0.trans hf0.symm
  · exfalso
    subst e
    subst f
    exact distinctEdgePorts share p ⟨he, hf⟩
  · exfalso
    subst e
    subst f
    exact distinctEdgePorts share p ⟨hf, he⟩
  · exact he1.trans hf1.symm

/-- Neutral c at the original central star is a free occurrence port. -/
theorem freeC (share : Bool) :
    FreePort (diagram share) ⟨(0 : Fin 3), 2⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨3, centre share⟩ : RawStar σ), ?_, ?_⟩
    · rfl
    · change 2 < 3
      omega
  · rintro ⟨e, he⟩
    have noTouch : ∀ e : Fin 2,
        (diagram share).diagram.presentation.leftPort e ≠ ⟨(0 : Fin 3), 2⟩ ∧
        (diagram share).diagram.presentation.rightPort e ≠ ⟨(0 : Fin 3), 2⟩ := by
      intro e
      rcases finTwoCases e with h | h
      · subst e
        change (presentation share).leftPort 0 ≠ _ ∧
          (presentation share).rightPort 0 ≠ _
        rw [left0, right0]
        constructor
        · intro h
          have hp := congrArg RayPort.position h
          cases hp
        · intro h
          have hv := congrArg RayPort.vertex h
          cases hv
      · subst e
        change (presentation share).leftPort 1 ≠ _ ∧
          (presentation share).rightPort 1 ≠ _
        rw [left1, right1]
        constructor
        · intro h
          have hp := congrArg RayPort.position h
          cases hp
        · intro h
          have hv := congrArg RayPort.vertex h
          cases hv
    rcases he with h | h
    · exact (noTouch e).1 h
    · exact (noTouch e).2 h


/-- Every free occurrence in either three-vertex candidate is its
central neutral c-ray. All four selected p/q endpoints are consumed. -/
theorem onlyCFree (share : Bool)
    (p : RayPort (diagram share).diagram.presentation.graph)
    (hp : FreePort (diagram share) p) :
    p = ⟨(0 : Fin 3), 2⟩ := by
  rcases p with ⟨v,k⟩
  obtain ⟨s, hs, hlt⟩ := hp.1
  change k < s.1 at hlt
  have hn : v = (0 : Fin 3) ∨
      v = (1 : Fin 3) ∨ v = (2 : Fin 3) := by
    have h : ∀ w : Fin 3,
        w = (0 : Fin 3) ∨ w = (1 : Fin 3) ∨ w = (2 : Fin 3) := by
      decide
    exact h v
  rcases hn with hv | hv | hv
  · subst v
    have count : s.1 = 3 := by
      change (quotientOfRaw (ambient share)) 0 = some s at hs
      simp [quotientOfRaw, ambient] at hs
      cases hs
      rfl
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
      rw [count] at hlt
      omega
    rcases hk with h | h | h
    · subst k
      exact False.elim (hp.2 ⟨(0 : Fin 2), Or.inl (by
        change (presentation share).leftPort 0 = _
        exact left0 share)⟩)
    · subst k
      exact False.elim (hp.2 ⟨(1 : Fin 2), Or.inl (by
        change (presentation share).leftPort 1 = _
        exact left1 share)⟩)
    · subst k
      rfl
  · subst v
    have count : s.1 = 1 := by
      change (quotientOfRaw (ambient share)) 1 = some s at hs
      simp [quotientOfRaw, ambient] at hs
      cases hs
      rfl
    have hk : k = 0 := by
      rw [count] at hlt
      omega
    subst k
    exact False.elim (hp.2 ⟨(0 : Fin 2), Or.inr (by
      change (presentation share).rightPort 0 = _
      exact right0 share)⟩)
  · subst v
    have count : s.1 = 1 := by
      change (quotientOfRaw (ambient share)) 2 = some s at hs
      simp [quotientOfRaw, ambient] at hs
      cases hs
      rfl
    have hk : k = 0 := by
      rw [count] at hlt
      omega
    subst k
    exact False.elim (hp.2 ⟨(1 : Fin 2), Or.inr (by
      change (presentation share).rightPort 1 = _
      exact right1 share)⟩)

/-- The complete local residual boundary is exactly the sole c-port. -/
theorem freePortIffC (share : Bool)
    (p : RayPort (diagram share).diagram.presentation.graph) :
    FreePort (diagram share) p ↔ p = ⟨(0 : Fin 3), 2⟩ := by
  constructor
  · exact onlyCFree share p
  · intro h
    subst p
    exact freeC share

/-- These are 2020/2022 diagrams with an available nonempty residual interface. -/
theorem hasFreeC (share : Bool) : HasFreePort (diagram share) :=
  ⟨_, freeC share⟩

private abbrev V := Fin 3

private def groundA : ScopedTerm σ V := .app (.plain 2) Fin.elim0
private def groundB : ScopedTerm σ V := .app (.plain 3) Fin.elim0

private def equationP : ScopedEquation σ V :=
  ⟨.app (.plain 0) (fun _ => .var 0 0),
   .app (.plain 0) (fun _ => groundA)⟩

private def equationQ (share : Bool) : ScopedEquation σ V :=
  ⟨.app (.plain 1) (fun _ => .var 0 (if share then 0 else 1)),
   .app (.plain 1) (fun _ => groundB)⟩

private theorem sourceEquationP (share : Bool) :
    (diagram share).underlyingEquation (0 : Fin 2) = equationP := by
  cases share <;>
    simp [DiagramOver.underlyingEquation, diagram,
      presentedDiagramOver, presented, presentation, map, graph,
      pEdge, centrePRay, negativePRay, IndexedRay.value, centre,
      negativeP, plusP, minusP, equationP, Term.underlying,
      Head.underlying, ScopedTerm.fromTerm]
  all_goals
    funext i
    apply congrArg (ScopedTerm.app (.plain 2))
    funext j
    exact Fin.elim0 j

private theorem sourceEquationQ (share : Bool) :
    (diagram share).underlyingEquation (1 : Fin 2) = equationQ share := by
  cases share <;>
    simp [DiagramOver.underlyingEquation, diagram,
      presentedDiagramOver, presented, presentation, map, graph,
      qEdge, centreQRay, negativeQRay, IndexedRay.value, centre,
      negativeQ, plusQ, minusQ, equationQ, Term.underlying,
      Head.underlying, ScopedTerm.fromTerm]
  all_goals
    funext i
    apply congrArg (ScopedTerm.app (.plain 3))
    funext j
    exact Fin.elim0 j

private theorem groundASubst (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.subst θ groundA = groundA := by
  apply congrArg (ScopedTerm.app (.plain 2))
  funext i
  exact Fin.elim0 i

private theorem groundBSubst (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.subst θ groundB = groundB := by
  apply congrArg (ScopedTerm.app (.plain 3))
  funext i
  exact Fin.elim0 i

private def independentWitness : V → Nat → ScopedTerm σ V :=
  fun v x =>
    if v.val = 0 ∧ x = 0 then groundA
    else if v.val = 0 ∧ x = 1 then groundB
    else .var v x

/-- The explicit source-level substitution satisfies both diagram edges. -/
private theorem independentWitnessSolves :
    ∀ e, ScopedEquation.Satisfied independentWitness
      ((diagram false).underlyingEquation e) := by
  intro e
  have h : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := finTwoCases e
  rcases h with rfl | rfl
  · rw [sourceEquationP]
    simp [ScopedEquation.Satisfied, equationP, independentWitness,
      ScopedTerm.subst]
    apply congrArg (ScopedTerm.app (.plain 0))
    funext i
    exact (groundASubst independentWitness).symm
  · rw [sourceEquationQ]
    simp [ScopedEquation.Satisfied, equationQ, independentWitness,
      ScopedTerm.subst]
    apply congrArg (ScopedTerm.app (.plain 1))
    funext i
    exact (groundBSubst independentWitness).symm

/-- Distinct central variables allow both contextual ground links. -/
theorem independentCorrect2022 : (diagram false).correct2022 :=
  ⟨independentWitness, independentWitnessSolves⟩

theorem independentCorrect2020 : (diagram false).correct2020 :=
  ⟨hasFreeC false, independentCorrect2022⟩

/-- Shared variable requires both a and b, impossible for distinct constants. -/
theorem sharedNotCorrect2022 : ¬ (diagram true).correct2022 := by
  rintro ⟨θ, hall⟩
  have hp := hall (0 : Fin 2)
  have hq := hall (1 : Fin 2)
  rw [sourceEquationP] at hp
  rw [sourceEquationQ] at hq
  have ha : θ (0 : Fin 3) 0 = groundA := by
    simp [ScopedEquation.Satisfied, equationP, ScopedTerm.subst] at hp
    exact (congrFun hp (0 : Fin 1)).trans (groundASubst θ)
  have hb : θ (0 : Fin 3) 0 = groundB := by
    simp [ScopedEquation.Satisfied, equationQ, ScopedTerm.subst] at hq
    exact (congrFun hq (0 : Fin 1)).trans (groundBSubst θ)
  have unequal : groundA ≠ groundB := by
    intro h
    cases h
  exact unequal (ha.symm.trans hb)

/-- The stricter 2020 test also rejects this diagram. -/
theorem sharedNotCorrect2020 : ¬ (diagram true).correct2020 := by
  intro h
  exact sharedNotCorrect2022 h.2

/-- The initial concrete diagram witness has an observable correctness split,
before any claim that a whole execution's saturated outputs differ. -/
theorem fixedDiagramCorrectnessSeparation :
    (diagram false).correct2020 ∧ ¬ (diagram true).correct2022 :=
  ⟨independentCorrect2020, sharedNotCorrect2022⟩


/-!
## Principal whole-diagram solution and witnessed residual

The two ground constraints not only have a solution: their displayed
substitution is most general in the actual occurrence-scoped calculus.
No assumption about the arbitrary-arity source MGU solver is needed.
-/

/-- Every competing solution of the actual source diagram fixes X to a. -/
private theorem anyIndependentSolutionX
    (η : V → Nat → ScopedTerm σ V)
    (hη : ∀ e, ScopedEquation.Satisfied η
      ((diagram false).underlyingEquation e)) :
    η 0 0 = groundA := by
  have hp := hη (0 : Fin 2)
  rw [sourceEquationP] at hp
  simp [ScopedEquation.Satisfied, equationP, ScopedTerm.subst] at hp
  exact (congrFun hp (0 : Fin 1)).trans (groundASubst η)

/-- Every competing solution fixes the independent Y to b. -/
private theorem anyIndependentSolutionY
    (η : V → Nat → ScopedTerm σ V)
    (hη : ∀ e, ScopedEquation.Satisfied η
      ((diagram false).underlyingEquation e)) :
    η 0 1 = groundB := by
  have hq := hη (1 : Fin 2)
  rw [sourceEquationQ] at hq
  simp [ScopedEquation.Satisfied, equationQ, ScopedTerm.subst] at hq
  exact (congrFun hq (0 : Fin 1)).trans (groundBSubst η)

/-- A genuine principal solution of both source-edge equations. -/
def principalIndependent : (diagram false).PrincipalProblemSolution where
  substitution := independentWitness
  solves := independentWitnessSolves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h0 : v.val = 0 ∧ x = 0
    · rcases h0 with ⟨hv, hx⟩
      have hve : v = (0 : V) := Fin.ext hv
      subst v
      subst x
      change η (0 : V) 0 = ScopedTerm.subst η groundA
      exact (anyIndependentSolutionX η hη).trans
        (groundASubst η).symm
    · by_cases h1 : v.val = 0 ∧ x = 1
      · rcases h1 with ⟨hv, hx⟩
        have hve : v = (0 : V) := Fin.ext hv
        subst v
        subst x
        change η (0 : V) 1 = ScopedTerm.subst η groundB
        exact (anyIndependentSolutionY η hη).trans
          (groundBSubst η).symm
      · change η v x = ScopedTerm.subst η (independentWitness v x)
        simp [independentWitness, h0, h1, ScopedTerm.subst]

/-- The neutral c-port really is a source-indexed free-ray witness,
not a free symbol invented by a model-level residual projection. -/
private def cFreeRay : (diagram false).FreeRayWitness where
  port := ⟨(0 : Fin 3), 2⟩
  ray := {
    count := 3
    star := centre false
    found := by rfl
    index := 2
  }
  position_eq := rfl
  free := freeC false

/-- Source Definition 2.23 actualisation of c under the principal
whole-diagram solution is exactly the same neutral ground c-ray. -/
theorem independentPrincipalActualisesC :
    principalIndependent.actualiseAt cFreeRay =
      ScopedTerm.fromTerm (0 : Fin 3) c := by
  change ScopedTerm.subst independentWitness
      (ScopedTerm.fromTerm (0 : Fin 3) c) =
    ScopedTerm.fromTerm (0 : Fin 3) c
  simp [c, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

end TranscendentalSyntax.SourceStellar.ContextualDiagramTest
