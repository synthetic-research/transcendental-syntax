import TranscendentalSyntax.EquationInvariance
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.RayInjectiveSaturation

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

/-!
## Literal ES2022 template-simple admissibility of the two witnesses

2022 Definition 2.16 uses (source-template index, ray position) as
ray-link vertices, not occurrence-local ports. These concrete diagrams
use each source template exactly once, so both selected links also
satisfy that printed template-simple graph constraint. This checks
their *admissibility*, not 2022-global saturation.
-/

private theorem templateLeft0 (share : Bool) :
    (presentation share).leftTemplatePort (0 : Fin 2) =
      ⟨0, 0⟩ := by rfl
private theorem templateRight0 (share : Bool) :
    (presentation share).rightTemplatePort (0 : Fin 2) =
      ⟨1, 0⟩ := by rfl
private theorem templateLeft1 (share : Bool) :
    (presentation share).leftTemplatePort (1 : Fin 2) =
      ⟨0, 1⟩ := by rfl
private theorem templateRight1 (share : Bool) :
    (presentation share).rightTemplatePort (1 : Fin 2) =
      ⟨2, 0⟩ := by rfl

/-- Both canonical contextual test diagrams satisfy the literal-style
2022 *template-indexed* simple ray-link graph condition, even though
our existing global saturation theorem uses 2020 ray injectivity. -/
theorem canonicalTemplateSimpleRayLinks (share : Bool) :
    TemplateSimpleRayLinks (presentation share) := by
  constructor
  · intro e
    rcases finTwoCases e with h | h
    · subst e
      rw [templateLeft0, templateRight0]
      decide
    · subst e
      rw [templateLeft1, templateRight1]
      decide
  · intro e f hne
    rcases finTwoCases e with he | he <;>
      rcases finTwoCases f with hf | hf
    · exact False.elim (hne (he.trans hf.symm))
    · subst e
      subst f
      rw [templateLeft0, templateRight0, templateLeft1, templateRight1]
      decide
    · subst e
      subst f
      rw [templateLeft0, templateRight0, templateLeft1, templateRight1]
      decide
    · exact False.elim (hne (he.trans hf.symm))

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
    funext i
    exact (groundASubst independentWitness).symm
  · rw [sourceEquationQ]
    simp [ScopedEquation.Satisfied, equationQ, independentWitness,
      ScopedTerm.subst]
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


/-!
## Source actualisation's solver- and free-ray-choice invariance

For the *canonical independent contextual diagram*, the free source
family consists of precisely the occurrence port (central vertex 0,
position 2). The term there is the ground neutral c. Thus neither a
choice of principal whole-equation solution nor a choice of concrete
free-ray lookup witness affects its actualisation.

This is a fixed-diagram strengthening of Definition 2.23 calibration;
it is NOT a general quotient-level result for all stellar diagrams.
-/

/-- ANY principal solution, not only our chosen independentWitness,
actualises the canonical free ground-c ray to the same exact scoped
term. This equality does not use principal factorisation: c is ground,
so every substitution fixes it. -/
theorem everyIndependentPrincipalActualisesCanonicalC
    (u : (diagram false).PrincipalProblemSolution) :
    u.actualiseAt cFreeRay =
      ScopedTerm.fromTerm (0 : Fin 3) c := by
  change ScopedTerm.subst u.substitution
      (ScopedTerm.fromTerm (0 : Fin 3) c) =
    ScopedTerm.fromTerm (0 : Fin 3) c
  simp [c, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    apply congrArg (ScopedTerm.app (.plain 4))
    funext i
    exact Fin.elim0 i

/-- The canonical independent diagram has exactly one *actualisation
index* at the source free-port level: every free-ray occurrence port
equals the centre's neutral c port. Distinct proof witnesses of ray
membership do not create extra output occurrences. -/
theorem everyIndependentFreePortIsC
    (p : {p : RayPort (diagram false).diagram.presentation.graph //
      FreePort (diagram false) p}) :
    p.val = cFreeRay.port :=
  onlyCFree false p.val p.property

/-- Strong fixed-source version of output choice independence: for
every principal whole-diagram solution and EVERY free-ray lookup
witness, actualisation is literally the ground c ray in centre scope.
No equality of arbitrary source output stars is assumed. -/
theorem everyIndependentPrincipalEveryFreeRayActualisesC
    (u : (diagram false).PrincipalProblemSolution)
    (w : (diagram false).FreeRayWitness) :
    u.actualiseAt w =
      ScopedTerm.fromTerm (0 : Fin 3) c := by
  let pw : {p : RayPort (diagram false).diagram.presentation.graph //
      FreePort (diagram false) p} := ⟨w.port, w.free⟩
  let pc : {p : RayPort (diagram false).diagram.presentation.graph //
      FreePort (diagram false) p} := ⟨cFreeRay.port, cFreeRay.free⟩
  have hp : pw = pc := by
    apply Subtype.ext
    exact onlyCFree false w.port w.free
  have hvalue : u.actualisation pw = u.actualisation pc :=
    congrArg u.actualisation hp
  have hw : u.actualiseAt w = u.actualisation pw :=
    (u.actualisation_witness w).symm
  have hc : u.actualisation pc = u.actualiseAt cFreeRay :=
    u.actualisation_witness cFreeRay
  exact (hw.trans hvalue).trans
    (hc.trans (everyIndependentPrincipalActualisesCanonicalC u))


/-!
## No-colour boundary and saturation in the ray-injective source quotient

This section reasons over ARBITRARY extensions and their independent
bijections of raw star variables. No finite occurrence cutoff is imposed.
-/

private theorem cIsUnselected : ¬ HasSelectedColour C c := by
  intro hc
  simp [c, HasSelectedColour] at hc
  obtain ⟨i, _⟩ := hc
  exact Fin.elim0 i

/-- Any raw presentation of our canonical alpha-quotient has exactly
the ground ray c at the third port of the centre source template.
In particular, alpha-renaming cannot manufacture a selected colour. -/
private theorem anyPresentationC (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0)
    (hp : r.index.val = 2) :
    r.value = c := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  rcases r with ⟨n, star, found, j⟩
  have hstar : ε.raw 0 =
      some (⟨3, renameStar (ρ 0).forward (centre share)⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 0) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨3, renameStar (ρ 0).forward (centre share)⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  have h2 : j.val = 2 := hp
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ 1 := by omega
  simp [IndexedRay.value, renameStar, centre, h2,
    Term.rename, c]
  all_goals
    apply congrArg (Term.app (.plain 4))
    funext i
    exact Fin.elim0 i

private theorem positionAfterCast (Φ : RawConstellation σ)
    {i j : Nat} (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

private theorem valueAfterCast (Φ : RawConstellation σ)
    {i j : Nat} (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

/-- No admissible ray-injective extension can add an edge at the
source endpoint of an existing vertex. A new edge would have to use
the one free neutral c-port, but Dual requires a selected colour. -/
private theorem noNewLeft (share : Bool)
    {ε : DiagramOver (quotientOfRaw (ambient share)) C}
    (f : DiagramEmbedding (diagram share) ε)
    (hi : DiagramRayInjective ε)
    (v : Fin 3)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hnew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hnot ⟨t, ht⟩
  have hp := new_left_edge_forces_free_port f hi v e hsrc hnew
  have hc := onlyCFree share
    ⟨v, (ε.diagram.presentation.leftPort e).position⟩ hp
  have hv : v = (0 : Fin 3) := congrArg RayPort.vertex hc
  have hpos : (ε.diagram.presentation.leftPort e).position = 2 :=
    congrArg RayPort.position hc
  have hlabel :
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 0 := by
    calc
      ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) =
        ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hsrc
      _ = (diagram share).diagram.presentation.map.vertex v :=
          (f.starLabel v).symm
      _ = 0 := by rw [hv]; rfl
  have hs : (ε.diagram.presentation.map.edge e).source = 0 :=
    (ε.diagram.presentation.map.preservesSource e).trans hlabel
  let r : IndexedRay ε.raw 0 :=
    hs ▸ (ε.diagram.presentation.map.edge e).left
  have hrpos : r.index.val = 2 := by
    have h : (ε.diagram.presentation.map.edge e).left.index.val = 2 := by
      simpa [DiagramPresentation.leftPort] using hpos
    exact (positionAfterCast ε.raw hs
      (ε.diagram.presentation.map.edge e).left).trans h
  have hrval : r.value =
      (ε.diagram.presentation.map.edge e).left.value := by
    exact valueAfterCast ε.raw hs
      (ε.diagram.presentation.map.edge e).left
  have hselected : HasSelectedColour C r.value := by
    rw [hrval]
    exact (ε.diagram.presentation.map.edge e).dual.1
  rw [anyPresentationC share ε r hrpos] at hselected
  exact cIsUnselected hselected

/-- Symmetric exclusion: an extension may reverse the orientation
of the undirected dependency edge, and the proof covers that case. -/
private theorem noNewRight (share : Bool)
    {ε : DiagramOver (quotientOfRaw (ambient share)) C}
    (f : DiagramEmbedding (diagram share) ε)
    (hi : DiagramRayInjective ε)
    (v : Fin 3)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hnew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hnot ⟨t, ht⟩
  have hp := new_right_edge_forces_free_port f hi v e hdst hnew
  have hc := onlyCFree share
    ⟨v, (ε.diagram.presentation.rightPort e).position⟩ hp
  have hv : v = (0 : Fin 3) := congrArg RayPort.vertex hc
  have hpos : (ε.diagram.presentation.rightPort e).position = 2 :=
    congrArg RayPort.position hc
  have hlabel :
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 0 := by
    calc
      ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.target e) =
        ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hdst
      _ = (diagram share).diagram.presentation.map.vertex v :=
          (f.starLabel v).symm
      _ = 0 := by rw [hv]; rfl
  have hs : (ε.diagram.presentation.map.edge e).target = 0 :=
    (ε.diagram.presentation.map.preservesTarget e).trans hlabel
  let r : IndexedRay ε.raw 0 :=
    hs ▸ (ε.diagram.presentation.map.edge e).right
  have hrpos : r.index.val = 2 := by
    have h : (ε.diagram.presentation.map.edge e).right.index.val = 2 := by
      simpa [DiagramPresentation.rightPort] using hpos
    exact (positionAfterCast ε.raw hs
      (ε.diagram.presentation.map.edge e).right).trans h
  have hrval : r.value =
      (ε.diagram.presentation.map.edge e).right.value := by
    exact valueAfterCast ε.raw hs
      (ε.diagram.presentation.map.edge e).right
  have hselected : HasSelectedColour C r.value := by
    rw [hrval]
    exact (ε.diagram.presentation.map.edge e).dual.2.1
  rw [anyPresentationC share ε r hrpos] at hselected
  exact cIsUnselected hselected

/-- The actual three-vertex connected diagram is saturated under
ALL ray-injective connected finite extensions, not merely extensions
within the three source occurrences already displayed. -/
theorem contextualDiagramRayInjectiveSaturated (share : Bool) :
    RayInjectiveSaturated
      (⟨sourceDiagramOf (diagram share), rayInjective share⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C) := by
  let d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C :=
    ⟨sourceDiagramOf (diagram share), rayInjective share⟩
  change RayInjectiveSaturated d
  intro e hext
  have hext' : SourceExtension d.val e.val := hext
  have hcopy : SourceExtension d.val e.val := hext'
  obtain ⟨δ', ε', hd, he, ⟨f⟩⟩ := hcopy
  obtain ⟨g⟩ : Nonempty (DiagramEmbedding (diagram share) ε') :=
    sourceExtension_all_presentations hext' (diagram share) ε' rfl he
  have hi : DiagramRayInjective ε' := by
    have h : (sourceDiagramOf ε').rayInjective := by
      rw [he]
      exact e.property
    exact h
  obtain ⟨iso⟩ : Nonempty (DiagramOverIso (diagram share) ε') :=
    incidence_complete_embedding_is_iso g
      (noNewLeft share g hi) (noNewRight share g hi)
  have hEq : e.val = d.val := by
    calc
      e.val = sourceDiagramOf ε' := he.symm
      _ = sourceDiagramOf (diagram share) :=
        (sourceDiagram_eq_of_iso iso).symm
      _ = d.val := rfl
  change SourceExtension e.val d.val
  rw [← hEq]
  exact sourceExtension_refl e.val


/-- The complete checked counterexample checkpoint: both actual
diagrams are globally saturated in the chosen ray-injective source
subtheory, but only the independent-variable diagram is correct.
Its source principal actualisation returns the neutral root c.

This statement does NOT assert that these are the ONLY saturated
diagram classes for either ambient constellation; that exhaustion
would be needed before promotion to an execution orthogonality. -/
theorem saturatedCorrectnessAndResidualCheckpoint :
    RayInjectiveSaturated
      (⟨sourceDiagramOf (diagram false), rayInjective false⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient false)) C) ∧
    (diagram false).correct2020 ∧
    (principalIndependent.actualiseAt cFreeRay =
      ScopedTerm.fromTerm (0 : Fin 3) c) ∧
    RayInjectiveSaturated
      (⟨sourceDiagramOf (diagram true), rayInjective true⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient true)) C) ∧
    ¬ (diagram true).correct2022 := by
  exact ⟨contextualDiagramRayInjectiveSaturated false,
    independentCorrect2020, independentPrincipalActualisesC,
    contextualDiagramRayInjectiveSaturated true,
    sharedNotCorrect2022⟩


/-!
## Exact extension cone: conditional uniqueness, without guessing a census

The strong saturation proof already implies that every ray-injective
source diagram CONTAINING our candidate is isomorphic to it.
We expose that exact result before attempting the harder opposite
direction: every saturated diagram contains the candidate.
-/

/-- Every embedding of the candidate into any ray-injective source
diagram over the same ambient is an isomorphism. Unlike an instance of
saturation, this returns the actual occurrence/edge isomorphism. -/
theorem candidateEmbeddingIsIso (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (f : DiagramEmbedding (diagram share) ε)
    (hi : DiagramRayInjective ε) :
    Nonempty (DiagramOverIso (diagram share) ε) :=
  incidence_complete_embedding_is_iso f
    (noNewLeft share f hi) (noNewRight share f hi)

/-- Even if the target chooses an independent raw alpha-presentation,
any quotient-level extension of the candidate must be THE SAME
source diagram class. In particular, there is no alternative saturated
class lying strictly above the candidate. -/
theorem candidateExtensionIsEqual (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (hext : SourceExtension
      (sourceDiagramOf (diagram share)) (sourceDiagramOf ε)) :
    sourceDiagramOf ε = sourceDiagramOf (diagram share) := by
  obtain ⟨f⟩ : Nonempty (DiagramEmbedding (diagram share) ε) :=
    sourceExtension_all_presentations hext (diagram share) ε rfl rfl
  obtain ⟨iso⟩ := candidateEmbeddingIsIso share ε f hi
  exact (sourceDiagram_eq_of_iso iso).symm

/-- The remaining global census obligation is NOT a multiplicity
claim: every saturated restricted source class should have the
candidate as a (necessarily isomorphic) source subdiagram. -/
def ExhaustionCoverage (share : Bool) : Prop :=
  ∀ d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C,
    RayInjectiveSaturated d →
    SourceExtension (sourceDiagramOf (diagram share)) d.val

/-- Under EXACTLY the source quotient and ray-injective restriction,
global uniqueness of the saturated class is equivalent to the
independent extension-coverage obligation. This theorem DOES NOT prove
that coverage holds; the latter remains Track D's explicit gate. -/
theorem uniquenessIffExhaustionCoverage (share : Bool) :
    (∀ d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C,
      RayInjectiveSaturated d →
      d.val = sourceDiagramOf (diagram share)) ↔
    ExhaustionCoverage share := by
  constructor
  · intro h d hs
    rw [h d hs]
    exact sourceExtension_refl _
  · intro h d hs
    have hext := h d hs
    have hcopy : SourceExtension (sourceDiagramOf (diagram share)) d.val := hext
    obtain ⟨δ', ε', hδ', hε', ⟨f⟩⟩ := hcopy
    obtain ⟨g⟩ : Nonempty (DiagramEmbedding (diagram share) ε') :=
      sourceExtension_all_presentations hext (diagram share) ε' rfl hε'
    have hi : DiagramRayInjective ε' := by
      have hεinj : (sourceDiagramOf ε').rayInjective := by
        rw [hε']
        exact d.property
      exact hεinj
    obtain ⟨iso⟩ := candidateEmbeddingIsIso share ε' g hi
    calc
      d.val = sourceDiagramOf ε' := hε'.symm
      _ = sourceDiagramOf (diagram share) := (sourceDiagram_eq_of_iso iso).symm


/-!
## First exhaustive structural obstruction: no centre–centre links

The global census cannot follow merely from saturation of one diagram.
To prove coverage independently, we begin by ruling out any dependency
edge between two copies of the positive-only centre template, in any
raw alpha presentation. This is a property of the actual source `Dual`
relation, not just the displayed three-vertex candidate.
-/

private def CentreRayPattern (share : Bool) (t : Term σ) : Prop :=
  t = plusP (.var 0) ∨
  t = plusQ (.var (if share then 0 else 1)) ∨
  t = c

private theorem canonicalCentreRayPattern (share : Bool)
    (j : Fin 3) : CentreRayPattern share (centre share j) := by
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
    have hj := j.isLt
    omega
  rcases h with h | h | h
  · exact Or.inl (by simp [centre, h])
  · exact Or.inr (Or.inl (by simp [centre, h]))
  · exact Or.inr (Or.inr (by simp [centre, h]))

private theorem canonicalCentreCannotDual (share : Bool)
    (t s : Term σ)
    (ht : CentreRayPattern share t)
    (hs : CentreRayPattern share s) :
    ¬ Dual C t s := by
  unfold CentreRayPattern at ht hs
  rcases ht with ht | ht | ht <;>
    rcases hs with hs | hs | hs <;>
    subst t <;> subst s <;>
    intro hd
  all_goals
    rcases hd with ⟨hselectedLeft, hselectedRight, θ, h⟩
    simp [plusP, plusQ, c, Term.rename, Term.subst,
      Term.opposite, Head.opposite] at h
  all_goals
    first
    | exact cIsUnselected hselectedLeft
    | exact cIsUnselected hselectedRight
    | cases h.1

/-- Every centre-template ray in an arbitrary presentation is exactly
an independent bijective renaming of a ray in the canonical centre
template. The same occurrence is not identified with a mere term
shape: its finite index is preserved. -/
private theorem anyPresentationCentreRayPattern (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0) :
    ∃ (t : Term σ) (ρ : VariablePermutation),
      CentreRayPattern share t ∧
      r.value = Term.rename ρ.forward t := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 0 =
      some (⟨3, renameStar (ρ 0).forward (centre share)⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 0) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n,star,found,j⟩
  have hh : (⟨n,star⟩ : RawStar σ) =
      ⟨3, renameStar (ρ 0).forward (centre share)⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  exact ⟨centre share j, ρ 0,
    canonicalCentreRayPattern share j, rfl⟩

/-- Every pair of rays from centre-template occurrences is non-dual,
even when its two occurrences use different raw alpha representatives.
Consequently no correctly typed source dependency edge may join
two centre vertices in the same quotient-level constellation. -/
theorem centreTemplateRaysNeverDual (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r s : IndexedRay ε.raw 0) :
    ¬ Dual C r.value s.value := by
  obtain ⟨t, ρ, ht, hr⟩ :=
    anyPresentationCentreRayPattern share ε r
  obtain ⟨u, τ, hu, hs⟩ :=
    anyPresentationCentreRayPattern share ε s
  rw [hr, hs]
  exact mt (dual_rename_iff C t u ρ τ).mp
    (canonicalCentreCannotDual share t u ht hu)


/-!
## Second exhaustive structural obstruction: no test–test links

The two negative, unary test templates have only one ray each.
Under arbitrary bijective alpha-renaming their ground ray contents
remain negative p(a) and negative q(b) respectively. Thus no
dependency edge can join two test-star occurrences.
-/

private def TestRayPattern (t : Term σ) : Prop :=
  t = minusP ∨ t = minusQ

private theorem canonicalTestRaysCannotDual
    (t s : Term σ)
    (ht : TestRayPattern t) (hs : TestRayPattern s) :
    ¬ Dual C t s := by
  unfold TestRayPattern at ht hs
  rcases ht with ht | ht <;>
    rcases hs with hs | hs <;>
    subst t <;> subst s <;>
    intro hd
  all_goals
    rcases hd with ⟨_, _, θ, h⟩
    simp [minusP, minusQ, a, b, Term.rename, Term.subst,
      Term.opposite, Head.opposite] at h
  all_goals
    cases h.1

private theorem anyPresentationNegativePRay
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 1) :
    ∃ ρ : VariablePermutation,
      r.value = Term.rename ρ.forward minusP := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 1 =
      some (⟨1, renameStar (ρ 1).forward negativeP⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 1) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨1, renameStar (ρ 1).forward negativeP⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  exact ⟨ρ 1, rfl⟩

private theorem anyPresentationNegativeQRay
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 2) :
    ∃ ρ : VariablePermutation,
      r.value = Term.rename ρ.forward minusQ := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 2 =
      some (⟨1, renameStar (ρ 2).forward negativeQ⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 2) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨1, renameStar (ρ 2).forward negativeQ⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  exact ⟨ρ 2, rfl⟩

private theorem anyPresentationTestRayPattern
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (i : Nat) (hi : i = 1 ∨ i = 2)
    (r : IndexedRay ε.raw i) :
    ∃ (t : Term σ) (ρ : VariablePermutation),
      TestRayPattern t ∧
      r.value = Term.rename ρ.forward t := by
  rcases hi with h | h
  · subst i
    obtain ⟨ρ, hr⟩ := anyPresentationNegativePRay share ε r
    exact ⟨minusP, ρ, Or.inl rfl, hr⟩
  · subst i
    obtain ⟨ρ, hr⟩ := anyPresentationNegativeQRay share ε r
    exact ⟨minusQ, ρ, Or.inr rfl, hr⟩

/-- For arbitrary raw alpha presentations and arbitrary repetitions
of source template 1 or 2, no two negative test rays can be dual. -/
theorem testTemplateRaysNeverDual (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (i j : Nat) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2)
    (r : IndexedRay ε.raw i) (s : IndexedRay ε.raw j) :
    ¬ Dual C r.value s.value := by
  obtain ⟨t, ρ, ht, hr⟩ :=
    anyPresentationTestRayPattern share ε i hi r
  obtain ⟨u, τ, hu, hs⟩ :=
    anyPresentationTestRayPattern share ε j hj s
  rw [hr, hs]
  exact mt (dual_rename_iff C t u ρ τ).mp
    (canonicalTestRaysCannotDual t u ht hu)


/-!
## Bipartite dependency-edge exhaustiveness for arbitrary diagrams

All source-star labels are 0 (the positive centre), 1 (-p(a)),
or 2 (-q(b)). We combine the two alpha-stable no-duality
obstructions to classify every actual dependency edge.
-/

private theorem sourceTemplateIndexExhaustive (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (i : Nat) (hi : Occurs ε.raw i) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hraw : renameRawConstellation ρ (ambient share) = ε.raw := by
    simpa [diagram, presentedDiagramOver] using hρ
  have hocc : Occurs (renameRawConstellation ρ (ambient share)) i := by
    rw [hraw]
    exact hi
  by_cases h0 : i = 0
  · exact Or.inl h0
  by_cases h1 : i = 1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : i = 2
  · exact Or.inr (Or.inr h2)
  · simp [Occurs, renameRawConstellation, ambient, h0, h1, h2] at hocc

private theorem centreCentreImpossible (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hs : d.source = 0) (ht : d.target = 0) : False := by
  let leftRay : IndexedRay ε.raw 0 := hs ▸ d.left
  let rightRay : IndexedRay ε.raw 0 := ht ▸ d.right
  have hleft : leftRay.value = d.left.value :=
    valueAfterCast ε.raw hs d.left
  have hright : rightRay.value = d.right.value :=
    valueAfterCast ε.raw ht d.right
  have hnot := centreTemplateRaysNeverDual share ε leftRay rightRay
  apply hnot
  rw [hleft, hright]
  exact d.dual

private theorem testTestImpossible (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hs : d.source = 1 ∨ d.source = 2)
    (ht : d.target = 1 ∨ d.target = 2) : False :=
  testTemplateRaysNeverDual share ε d.source d.target hs ht
    d.left d.right d.dual

/-- Complete source-calibrated edge-shape theorem: every dependency
edge of any valid connected source diagram over this constellation
crosses the positive centre label and one of the two negative test
labels. Alpha representatives, repeated occurrences, edge
orientation, graph size and correctness are unrestricted here. -/
theorem everyDependencyEdgeCrossesCentreAndTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    let d := ε.diagram.presentation.map.edge e
    (d.source = 0 ∧ (d.target = 1 ∨ d.target = 2)) ∨
    (d.target = 0 ∧ (d.source = 1 ∨ d.source = 2)) := by
  dsimp
  let d := ε.diagram.presentation.map.edge e
  have hs : d.source = 0 ∨ d.source = 1 ∨ d.source = 2 := by
    apply sourceTemplateIndexExhaustive share ε d.source
    have hf := d.left.found
    simp [Occurs, hf]
  have ht : d.target = 0 ∨ d.target = 1 ∨ d.target = 2 := by
    apply sourceTemplateIndexExhaustive share ε d.target
    have hf := d.right.found
    simp [Occurs, hf]
  by_cases hs0 : d.source = 0
  · by_cases ht0 : d.target = 0
    · exact False.elim (centreCentreImpossible share ε d hs0 ht0)
    · left
      refine ⟨hs0, ?_⟩
      rcases ht with h | h | h
      · exact False.elim (ht0 h)
      · exact Or.inl h
      · exact Or.inr h
  · by_cases ht0 : d.target = 0
    · right
      refine ⟨ht0, ?_⟩
      rcases hs with h | h | h
      · exact False.elim (hs0 h)
      · exact Or.inl h
      · exact Or.inr h
    · have hsTest : d.source = 1 ∨ d.source = 2 := by
        rcases hs with h | h | h
        · exact False.elim (hs0 h)
        · exact Or.inl h
        · exact Or.inr h
      have htTest : d.target = 1 ∨ d.target = 2 := by
        rcases ht with h | h | h
        · exact False.elim (ht0 h)
        · exact Or.inl h
        · exact Or.inr h
      exact False.elim (testTestImpossible share ε d hsTest htTest)


/-!
## Exhaustion step: negative-test vertices have precisely one possible port

The bipartite edge-classification theorem is independent of
ray-injectivity. Here we impose that restriction and show that every
test-star occurrence has incident EDGE DEGREE at most one, even for
arbitrary raw alpha representatives, loops and parallel graph edges.
-/

/-- Any ray of source template 1 or 2 has exactly one index, position
zero. This is invariant under presentation-changing bijections. -/
private theorem arbitraryTestRayPositionZero (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (i : Nat) (hi : i = 1 ∨ i = 2)
    (r : IndexedRay ε.raw i) : r.index.val = 0 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hraw : renameRawConstellation ρ (ambient share) = ε.raw := by
    simpa [diagram, presentedDiagramOver] using hρ
  have hbase : ∃ s : Star σ 1,
      (ambient share) i = some ⟨1, s⟩ := by
    rcases hi with h | h
    · subst i
      exact ⟨negativeP, by simp [ambient]⟩
    · subst i
      exact ⟨negativeQ, by simp [ambient]⟩
  obtain ⟨s, hs⟩ := hbase
  have hpres : ε.raw i =
      some (⟨1, renameStar (ρ i).forward s⟩ : RawStar σ) := by
    have he := congrArg (fun Φ : RawConstellation σ => Φ i) hraw
    simpa [renameRawConstellation, renameRawStar, hs] using he.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨1, renameStar (ρ i).forward s⟩ :=
    Option.some.inj (found.symm.trans hpres)
  cases hh
  have hj : j.val < 1 := j.isLt
  change j.val = 0
  omega

private theorem arbitraryVertexTemplate (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (v : Fin ε.diagram.presentation.graph.vertexCount) :
    ε.diagram.presentation.map.vertex v = 0 ∨
    ε.diagram.presentation.map.vertex v = 1 ∨
    ε.diagram.presentation.map.vertex v = 2 :=
  sourceTemplateIndexExhaustive share ε _
    (ε.diagram.presentation.map.vertexDefined v)

/-- At a ground-test vertex, every incident edge uses the same
occurrence port, namely index zero. This is a non-vacuous statement
over arbitrary connected source diagrams, not our fixture. -/
private theorem testIncidentUsesZero (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (v : Fin ε.diagram.presentation.graph.vertexCount)
    (hv : ε.diagram.presentation.map.vertex v = 1 ∨
          ε.diagram.presentation.map.vertex v = 2)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (he : ε.diagram.presentation.graph.source e = v ∨
          ε.diagram.presentation.graph.target e = v) :
    PortUsedBy ε ⟨v, 0⟩ e := by
  rcases he with he | he
  · left
    change (⟨ε.diagram.presentation.graph.source e,
      (ε.diagram.presentation.map.edge e).left.index.val⟩ :
      RayPort ε.diagram.presentation.graph) = ⟨v, 0⟩
    have hindex : (ε.diagram.presentation.map.edge e).left.index.val = 0 := by
      apply arbitraryTestRayPositionZero share ε
        (ε.diagram.presentation.map.edge e).source
        ?_ (ε.diagram.presentation.map.edge e).left
      rw [ε.diagram.presentation.map.preservesSource e, he]
      exact hv
    cases he
    simp [hindex]
  · right
    change (⟨ε.diagram.presentation.graph.target e,
      (ε.diagram.presentation.map.edge e).right.index.val⟩ :
      RayPort ε.diagram.presentation.graph) = ⟨v, 0⟩
    have hindex : (ε.diagram.presentation.map.edge e).right.index.val = 0 := by
      apply arbitraryTestRayPositionZero share ε
        (ε.diagram.presentation.map.edge e).target
        ?_ (ε.diagram.presentation.map.edge e).right
      rw [ε.diagram.presentation.map.preservesTarget e, he]
      exact hv
    cases he
    simp [hindex]

/-- Universal degree-one bound at a negative test occurrence. No
assumption about the number of repeated occurrences, independent
source alpha representatives, or edge orientation is required. -/
theorem arbitraryTestVertexIncidentEdgeUnique (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (v : Fin ε.diagram.presentation.graph.vertexCount)
    (hv : ε.diagram.presentation.map.vertex v = 1 ∨
          ε.diagram.presentation.map.vertex v = 2)
    (e f : Fin ε.diagram.presentation.graph.edgeCount)
    (he : ε.diagram.presentation.graph.source e = v ∨
          ε.diagram.presentation.graph.target e = v)
    (hf : ε.diagram.presentation.graph.source f = v ∨
          ε.diagram.presentation.graph.target f = v) : e = f :=
  hi ⟨v, 0⟩ e f
    (testIncidentUsesZero share ε v hv e he)
    (testIncidentUsesZero share ε v hv f hf)


/-!
## Connectedness and single-centre-component theorem

The only possible edges are centre–test and test vertices have degree
at most one. Instead of enumerating candidate diagrams, we use an
induction on the ACTUAL source graph walk to show that all vertices
lie in the same one-hop star about any given centre occurrence.
-/

/-- Undirected adjacency at a fixed edge identity of a source graph. -/
private def AdjacentAt (g : FiniteMultigraph)
    (e : Fin g.edgeCount) (u v : Fin g.vertexCount) : Prop :=
  (g.source e = u ∧ g.target e = v) ∨
  (g.target e = u ∧ g.source e = v)

/-- Being the centre itself, or being immediately incident to it.
This is a graph invariant rather than a source meaning judgment. -/
private def OneHopFrom (g : FiniteMultigraph)
    (root w : Fin g.vertexCount) : Prop :=
  w = root ∨ ∃ e, AdjacentAt g e root w

private theorem targetTestOfSourceCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hs : ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 0) :
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) = 1 ∨
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) = 2 := by
  have hsrc : (ε.diagram.presentation.map.edge e).source = 0 := by
    rw [ε.diagram.presentation.map.preservesSource e]
    exact hs
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · rw [← ε.diagram.presentation.map.preservesTarget e]
    exact h.2
  · have hcontra := h.2
    rw [hsrc] at hcontra
    rcases hcontra with x | x <;> cases x

private theorem sourceTestOfTargetCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (ht : ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) = 0) :
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 1 ∨
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 2 := by
  have htgt : (ε.diagram.presentation.map.edge e).target = 0 := by
    rw [ε.diagram.presentation.map.preservesTarget e]
    exact ht
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · have hcontra := h.2
    rw [htgt] at hcontra
    rcases hcontra with x | x <;> cases x
  · rw [← ε.diagram.presentation.map.preservesSource e]
    exact h.2

private theorem neighbourOfCentreIsTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (root w : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (h : AdjacentAt ε.diagram.presentation.graph e root w) :
    ε.diagram.presentation.map.vertex w = 1 ∨
    ε.diagram.presentation.map.vertex w = 2 := by
  rcases h with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · have he := targetTestOfSourceCentre share ε e (by
      rw [hs]
      exact hr)
    rw [ht] at he
    exact he
  · have he := sourceTestOfTargetCentre share ε e (by
      rw [ht]
      exact hr)
    rw [hs] at he
    exact he

/-- The one-hop star about a chosen central vertex is preserved by
ANY walk step in any ray-injective source diagram. The difficult
case uses the degree-one theorem to rule out crossing a test vertex
to a different centre. -/
private theorem oneHopPreservedByStep (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root u v : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hu : OneHopFrom ε.diagram.presentation.graph root u)
    (hstep : (u = ε.diagram.presentation.graph.source e ∧
              v = ε.diagram.presentation.graph.target e) ∨
             (u = ε.diagram.presentation.graph.target e ∧
              v = ε.diagram.presentation.graph.source e)) :
    OneHopFrom ε.diagram.presentation.graph root v := by
  rcases hu with hur | ⟨t, hrt⟩
  · subst u
    right
    refine ⟨e, ?_⟩
    rcases hstep with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact Or.inl ⟨hs.symm, ht.symm⟩
    · exact Or.inr ⟨ht.symm, hs.symm⟩
  · have huTest := neighbourOfCentreIsTest share ε root u hr t hrt
    have hne : u ≠ root := by
      intro h
      subst u
      rw [hr] at huTest
      rcases huTest with h | h <;> cases h
    have htIncident :
        ε.diagram.presentation.graph.source t = u ∨
        ε.diagram.presentation.graph.target t = u := by
      rcases hrt with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
    have heIncident :
        ε.diagram.presentation.graph.source e = u ∨
        ε.diagram.presentation.graph.target e = u := by
      rcases hstep with h | h
      · exact Or.inl h.1.symm
      · exact Or.inr h.1.symm
    have heq : t = e :=
      arbitraryTestVertexIncidentEdgeUnique share ε hi u huTest
        t e htIncident heIncident
    subst t
    left
    rcases hrt with h | h <;> rcases hstep with j | j
    · exact False.elim (hne (j.1.trans h.1))
    · exact j.2.trans h.1
    · exact j.2.trans h.1
    · exact False.elim (hne (j.1.trans h.1))

/-- Walk induction: from any designated centre vertex, even arbitrarily
long walks can only reach that centre or a directly attached test. -/
private theorem oneHopPreservedByWalk (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    {u v : Fin ε.diagram.presentation.graph.vertexCount}
    (w : FiniteMultigraph.Walk ε.diagram.presentation.graph u v) :
    OneHopFrom ε.diagram.presentation.graph root u →
    OneHopFrom ε.diagram.presentation.graph root v := by
  induction w with
  | refl _ =>
      intro hu
      exact hu
  | step e h tail ih =>
      intro hu
      exact ih (oneHopPreservedByStep share ε hi root _ _ hr e hu h)

/-- All vertices of an arbitrary connected ray-injective source
diagram belong to a single graph-theoretic star around any centre
occurrence. This is NOT a finite diagram enumeration. -/
theorem arbitraryConnectedDiagramOneHopFromCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (w : Fin ε.diagram.presentation.graph.vertexCount) :
    OneHopFrom ε.diagram.presentation.graph root w := by
  have hw := ε.diagram.connected.2 root w
  exact oneHopPreservedByWalk share ε hi root hr hw (Or.inl rfl)

/-- No connected ray-injective source diagram over either contextual
test constellation can contain TWO distinct centre occurrences, even
though its source raw constellation permits unbounded repetition. -/
theorem arbitraryConnectedDiagramCentreUnique (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (u v : Fin ε.diagram.presentation.graph.vertexCount)
    (hu : ε.diagram.presentation.map.vertex u = 0)
    (hv : ε.diagram.presentation.map.vertex v = 0) : u = v := by
  have hin := arbitraryConnectedDiagramOneHopFromCentre share ε hi u hu v
  rcases hin with h | ⟨e, he⟩
  · exact h.symm
  · have ht := neighbourOfCentreIsTest share ε u v hu e he
    rw [hv] at ht
    rcases ht with h | h <;> cases h


/-- A walk between distinct vertices must use at least one edge.
This is independent of any finiteness cutoff. -/
private theorem walkBetweenDistinctVerticesHasEdge
    (g : FiniteMultigraph)
    {u v : Fin g.vertexCount}
    (w : FiniteMultigraph.Walk g u v)
    (hne : u ≠ v) : Nonempty (Fin g.edgeCount) := by
  cases w with
  | refl _ => exact False.elim (hne rfl)
  | step e _ _ => exact ⟨e⟩

/-- Any connected source diagram having at least two vertices must
contain a positive central occurrence. It cannot consist entirely
of the negative one-port tests. -/
theorem arbitraryNonSingletonDiagramHasCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (u v : Fin ε.diagram.presentation.graph.vertexCount)
    (hne : u ≠ v) :
    ∃ root : Fin ε.diagram.presentation.graph.vertexCount,
      ε.diagram.presentation.map.vertex root = 0 := by
  obtain ⟨e⟩ :=
    walkBetweenDistinctVerticesHasEdge ε.diagram.presentation.graph
      (ε.diagram.connected.2 u v) hne
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · refine ⟨ε.diagram.presentation.graph.source e, ?_⟩
    rw [← ε.diagram.presentation.map.preservesSource e]
    exact h.1
  · refine ⟨ε.diagram.presentation.graph.target e, ?_⟩
    rw [← ε.diagram.presentation.map.preservesTarget e]
    exact h.1


/-- More than one-hop reachability: every actual dependency edge of a
connected ray-injective diagram is incident to its unique centre. -/
theorem arbitraryDiagramEveryEdgeTouchesCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    ε.diagram.presentation.graph.source e = root ∨
    ε.diagram.presentation.graph.target e = root := by
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · left
    apply arbitraryConnectedDiagramCentreUnique share ε hi _ root
    · rw [← ε.diagram.presentation.map.preservesSource e]
      exact h.1
    · exact hr
  · right
    apply arbitraryConnectedDiagramCentreUnique share ε hi _ root
    · rw [← ε.diagram.presentation.map.preservesTarget e]
      exact h.1
    · exact hr

/-- A raw α-representative may change variable names, but cannot
change the number of source rays at the positive centre template. -/
private theorem anyPresentationCentreCountThree (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0) : r.count = 3 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 0 =
      some (⟨3, renameStar (ρ 0).forward (centre share)⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 0) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨3, renameStar (ρ 0).forward (centre share)⟩ :=
    Option.some.inj (found.symm.trans hstar)
  exact congrArg Sigma.fst hh

/-- No genuine dependency edge can use centre port c; all source
dependency edges incident to a centre must use ray index 0 or 1. -/
private theorem selectedCentreRayPosition (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0)
    (hc : HasSelectedColour C r.value) :
    r.index.val = 0 ∨ r.index.val = 1 := by
  have hn : r.count = 3 := anyPresentationCentreCountThree share ε r
  have hlt : r.index.val < 3 := by
    have h := r.index.isLt
    omega
  have hne : r.index.val ≠ 2 := by
    intro h2
    have hval : r.value = c := anyPresentationC share ε r h2
    rw [hval] at hc
    exact cIsUnselected hc
  omega

/-- The centre port used by an edge is always one of the two
non-neutral occurrence ports, regardless of endpoint orientation. -/
private theorem edgeCentrePortPosition (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    (ε.diagram.presentation.graph.source e = root ∧
      ((ε.diagram.presentation.map.edge e).left.index.val = 0 ∨
       (ε.diagram.presentation.map.edge e).left.index.val = 1)) ∨
    (ε.diagram.presentation.graph.target e = root ∧
      ((ε.diagram.presentation.map.edge e).right.index.val = 0 ∨
       (ε.diagram.presentation.map.edge e).right.index.val = 1)) := by
  rcases arbitraryDiagramEveryEdgeTouchesCentre share ε hi root hr e with h | h
  · left
    refine ⟨h, ?_⟩
    have hs : (ε.diagram.presentation.map.edge e).source = 0 := by
      rw [ε.diagram.presentation.map.preservesSource e, h]
      exact hr
    let r : IndexedRay ε.raw 0 := hs ▸ (ε.diagram.presentation.map.edge e).left
    have hselected : HasSelectedColour C r.value := by
      rw [valueAfterCast ε.raw hs (ε.diagram.presentation.map.edge e).left]
      exact (ε.diagram.presentation.map.edge e).dual.1
    have hpos := selectedCentreRayPosition share ε r hselected
    rwa [positionAfterCast ε.raw hs (ε.diagram.presentation.map.edge e).left] at hpos
  · right
    refine ⟨h, ?_⟩
    have ht : (ε.diagram.presentation.map.edge e).target = 0 := by
      rw [ε.diagram.presentation.map.preservesTarget e, h]
      exact hr
    let r : IndexedRay ε.raw 0 := ht ▸ (ε.diagram.presentation.map.edge e).right
    have hselected : HasSelectedColour C r.value := by
      rw [valueAfterCast ε.raw ht (ε.diagram.presentation.map.edge e).right]
      exact (ε.diagram.presentation.map.edge e).dual.2.1
    have hpos := selectedCentreRayPosition share ε r hselected
    rwa [positionAfterCast ε.raw ht (ε.diagram.presentation.map.edge e).right] at hpos


/-!
## Universal two-edge bound from central occurrence-port injectivity

Since every edge touches the unique centre, give each edge the index
of its centre-side port. This is injective by diagram ray-injectivity.
Only two indices (p and q) can be selected, hence three distinct
edges cannot exist. The proof does not impose a search bound.
-/

private def centreEdgePort (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount) : Nat :=
  if ε.diagram.presentation.graph.source e = root then
    (ε.diagram.presentation.map.edge e).left.index.val
  else
    (ε.diagram.presentation.map.edge e).right.index.val

private theorem centreEdgePortSmall (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    centreEdgePort share ε root e = 0 ∨ centreEdgePort share ε root e = 1 := by
  rcases edgeCentrePortPosition share ε hi root hr e with h | h
  · simpa [centreEdgePort, h.1] using h.2
  · have hs : ε.diagram.presentation.graph.source e ≠ root := by
      intro hsrc
      have ht := targetTestOfSourceCentre share ε e (by
        rw [hsrc]
        exact hr)
      rw [h.1, hr] at ht
      rcases ht with h | h <;> cases h
    simpa [centreEdgePort, hs] using h.2

private theorem centreEdgePortUsed (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    PortUsedBy ε ⟨root, centreEdgePort share ε root e⟩ e := by
  by_cases hsrc : ε.diagram.presentation.graph.source e = root
  · exact Or.inl (by
      simp [DiagramPresentation.leftPort, centreEdgePort, hsrc])
  · have ht := (arbitraryDiagramEveryEdgeTouchesCentre
      share ε hi root hr e).resolve_left hsrc
    exact Or.inr (by
      simp [DiagramPresentation.rightPort, centreEdgePort, hsrc, ht])

private theorem centreEdgePortInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0) :
    Function.Injective (centreEdgePort share ε root) := by
  intro e f h
  have he := centreEdgePortUsed share ε hi root hr e
  have hf := centreEdgePortUsed share ε hi root hr f
  have he' : PortUsedBy ε ⟨root, centreEdgePort share ε root f⟩ e := by
    simpa only [h] using he
  exact hi _ e f he' hf

/-- Arbitrary finite connected ray-injective diagrams containing a
centre have at most two edges. This follows from an injective map
from the edge identities to the TWO selected centre ports; no
enumeration cutoff or graph-generation premise is used. -/
theorem arbitraryConnectedDiagramAtMostTwoEdges (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0) :
    ε.diagram.presentation.graph.edgeCount ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro h
  have hn : 3 ≤ ε.diagram.presentation.graph.edgeCount := by omega
  let e0 : Fin ε.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  let e1 : Fin ε.diagram.presentation.graph.edgeCount := ⟨1, by omega⟩
  let e2 : Fin ε.diagram.presentation.graph.edgeCount := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e1] at hv
  have h02 : e0 ≠ e2 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e2] at hv
  have h12 : e1 ≠ e2 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e1, e2] at hv
  have inj := centreEdgePortInjective share ε hi root hr
  have h0 := centreEdgePortSmall share ε hi root hr e0
  have h1 := centreEdgePortSmall share ε hi root hr e1
  have h2 := centreEdgePortSmall share ε hi root hr e2
  rcases h0 with h0 | h0 <;>
    rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2
  all_goals
    first
    | exact h01 (inj (h0.trans h1.symm))
    | exact h02 (inj (h0.trans h2.symm))
    | exact h12 (inj (h1.trans h2.symm))


/-- The other half of the structural dichotomy: a connected diagram
with no central occurrence must be a singleton negative test star.
All non-singleton connected diagrams contain a centre. -/
theorem arbitraryCentreFreeDiagramIsSingleton (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (h : ∀ v : Fin ε.diagram.presentation.graph.vertexCount,
      ε.diagram.presentation.map.vertex v ≠ 0) :
    ε.diagram.presentation.graph.vertexCount = 1 := by
  have hp := ε.diagram.connected.1
  apply Classical.byContradiction
  intro hn
  have htwo : 2 ≤ ε.diagram.presentation.graph.vertexCount := by omega
  let u : Fin ε.diagram.presentation.graph.vertexCount := ⟨0, by omega⟩
  let v : Fin ε.diagram.presentation.graph.vertexCount := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [u, v] at hv
  obtain ⟨r, hr⟩ := arbitraryNonSingletonDiagramHasCentre
    share ε u v huv
  exact h r hr


/-!
## Constructive completion, base case: arbitrary singleton diagrams

A singleton centre or test occurrence, in any raw alpha presentation,
embeds into the fully linked candidate. The argument is over the
actual source quotient, with no enumeration of representative objects.
-/

/-- A one-vertex source diagram over our ambient cannot have an edge:
there are no source duality loops between equal occurrence labels. -/
theorem arbitrarySingletonHasNoEdges (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hv : ε.diagram.presentation.graph.vertexCount = 1) :
    ε.diagram.presentation.graph.edgeCount = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  let e : Fin ε.diagram.presentation.graph.edgeCount := ⟨0, hpos⟩
  have hsame :
      ε.diagram.presentation.graph.source e =
      ε.diagram.presentation.graph.target e := by
    apply Fin.ext
    have hs := (ε.diagram.presentation.graph.source e).isLt
    have ht := (ε.diagram.presentation.graph.target e).isLt
    omega
  have heq :
      (ε.diagram.presentation.map.edge e).source =
      (ε.diagram.presentation.map.edge e).target := by
    rw [ε.diagram.presentation.map.preservesSource e,
      ε.diagram.presentation.map.preservesTarget e, hsame]
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · rw [heq] at h
    rcases h.2 with h1 | h2 <;> omega
  · rw [← heq] at h
    rcases h.2 with h1 | h2 <;> omega

/-- Each single-vertex presentation admits a labelled embedding into
the complete two-edge candidate, even after independently α-renaming
the raw source stars. The edge preservation condition is vacuous only
because the no-loop result has been proved above. -/
def arbitrarySingletonEmbedding (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hv : ε.diagram.presentation.graph.vertexCount = 1) :
    DiagramEmbedding ε (diagram share) := by
  have he : ε.diagram.presentation.graph.edgeCount = 0 :=
    arbitrarySingletonHasNoEdges share ε hv
  let targetVertex
      (v : Fin ε.diagram.presentation.graph.vertexCount) : Fin 3 :=
    ⟨ε.diagram.presentation.map.vertex v, by
      have h := arbitraryVertexTemplate share ε v
      rcases h with h | h | h <;> omega⟩
  refine {
    vertex := {
      forward := targetVertex
      injective := ?_
    }
    edge := {
      forward := fun e => False.elim (by
        have h := e.isLt
        omega)
      injective := by
        intro e f h
        exact False.elim (by
          have he' := e.isLt
          omega)
    }
    starLabel := ?_
    rayLink := ?_
  }
  · intro u v h
    apply Fin.ext
    have hu := u.isLt
    have hv' := v.isLt
    omega
  · intro v
    change ε.diagram.presentation.map.vertex v =
      ((targetVertex v) : Fin 3).val
    rfl
  · intro e
    exact False.elim (by
      have h := e.isLt
      omega)

/-- Every singleton source-diagram class lies below the complete
candidate in the labelled source extension preorder. -/
theorem singletonExtendsToCandidate (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hv : ε.diagram.presentation.graph.vertexCount = 1) :
    SourceExtension (sourceDiagramOf ε)
      (sourceDiagramOf (diagram share)) :=
  ⟨ε, diagram share, rfl, rfl,
    ⟨arbitrarySingletonEmbedding share ε hv⟩⟩

/-- No singleton can be saturated in the ray-injective subtheory:
a reverse embedding would inject the three distinct candidate
vertices into a one-vertex graph. -/
theorem arbitrarySingletonNotRayInjectiveSaturated (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hv : ε.diagram.presentation.graph.vertexCount = 1)
    (hi : DiagramRayInjective ε) :
    ¬ RayInjectiveSaturated
        (⟨sourceDiagramOf ε, hi⟩ :
          RayInjectiveDiagram (quotientOfRaw (ambient share)) C) := by
  intro hs
  let candidate : RayInjectiveDiagram
      (quotientOfRaw (ambient share)) C :=
    ⟨sourceDiagramOf (diagram share), rayInjective share⟩
  have hforward : RayInjectiveExtension
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C)
      candidate :=
    singletonExtendsToCandidate share ε hv
  have hback := hs candidate hforward
  obtain ⟨embed⟩ : Nonempty (DiagramEmbedding (diagram share) ε) :=
    sourceExtension_all_presentations hback (diagram share) ε rfl rfl
  have hsame : embed.vertex.forward (0 : Fin 3) =
      embed.vertex.forward (1 : Fin 3) := by
    apply Fin.ext
    have h0 := (embed.vertex.forward (0 : Fin 3)).isLt
    have h1 := (embed.vertex.forward (1 : Fin 3)).isLt
    omega
  have hdiff : (0 : Fin 3) = 1 :=
    embed.vertex.injective hsame
  have impossible := congrArg Fin.val hdiff
  simp at impossible


/-- Every saturated ray-injective diagram over these test constellations
has a centre. In particular, there is no isolated saturated ground
test, nor a saturated singleton centre. -/
theorem saturatedDiagramHasCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (hs : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C)) :
    ∃ root : Fin ε.diagram.presentation.graph.vertexCount,
      ε.diagram.presentation.map.vertex root = 0 := by
  have hnotone : ε.diagram.presentation.graph.vertexCount ≠ 1 := by
    intro hv
    exact arbitrarySingletonNotRayInjectiveSaturated share ε hv hi hs
  have hn : 2 ≤ ε.diagram.presentation.graph.vertexCount := by
    have hp := ε.diagram.connected.1
    omega
  let u : Fin ε.diagram.presentation.graph.vertexCount := ⟨0, by omega⟩
  let v : Fin ε.diagram.presentation.graph.vertexCount := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro h
    have he := congrArg Fin.val h
    simp [u,v] at he
  exact arbitraryNonSingletonDiagramHasCentre share ε u v huv

/-- A saturated diagram has one or two edges, *before* the remaining
one-edge completion case is resolved. The class-wide bound is an
unconditional source theorem, not a completeness assumption. -/
theorem saturatedDiagramHasOneOrTwoEdges (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (hs : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C)) :
    ε.diagram.presentation.graph.edgeCount = 1 ∨
    ε.diagram.presentation.graph.edgeCount = 2 := by
  obtain ⟨root, hroot⟩ := saturatedDiagramHasCentre share ε hi hs
  have hn : 2 ≤ ε.diagram.presentation.graph.vertexCount := by
    have hp := ε.diagram.connected.1
    have hnotone : ε.diagram.presentation.graph.vertexCount ≠ 1 := by
      intro hv
      exact arbitrarySingletonNotRayInjectiveSaturated share ε hv hi hs
    omega
  let u : Fin ε.diagram.presentation.graph.vertexCount := ⟨0, by omega⟩
  let v : Fin ε.diagram.presentation.graph.vertexCount := ⟨1, by omega⟩
  have hne : u ≠ v := by
    intro h
    have he := congrArg Fin.val h
    simp [u,v] at he
  obtain ⟨edge⟩ := walkBetweenDistinctVerticesHasEdge
    ε.diagram.presentation.graph (ε.diagram.connected.2 u v) hne
  have hpos : 0 < ε.diagram.presentation.graph.edgeCount := by
    have h := edge.isLt
    omega
  have hup := arbitraryConnectedDiagramAtMostTwoEdges share ε hi root hroot
  omega


/-!
## Completion step: a centre's p/q port determines its test label

The previous bipartite theorem distinguished positive centre from
negative test, but did not classify *which* test may consume each
positive port. We strengthen it using the actual source Dual relation.
-/

/-- The p-ray of the centre in any raw alpha representative. -/
private theorem anyPresentationCentrePRay (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0)
    (hp : r.index.val = 0) :
    ∃ ρ : VariablePermutation,
      r.value = Term.rename ρ.forward (plusP (.var 0)) := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 0 =
      some (⟨3, renameStar (ρ 0).forward (centre share)⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 0) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨3, renameStar (ρ 0).forward (centre share)⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  have hj : j = (0 : Fin 3) := Fin.ext hp
  subst j
  exact ⟨ρ 0, by rfl⟩

/-- The q-ray of the centre in any raw alpha representative. -/
private theorem anyPresentationCentreQRay (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0)
    (hp : r.index.val = 1) :
    ∃ ρ : VariablePermutation,
      r.value = Term.rename ρ.forward
        (plusQ (.var (if share then 0 else 1))) := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram share) ε
  have hstar : ε.raw 0 =
      some (⟨3, renameStar (ρ 0).forward (centre share)⟩ : RawStar σ) := by
    have hr := congrArg (fun Φ : RawConstellation σ => Φ 0) hρ
    simpa [diagram, presentedDiagramOver, renameRawConstellation,
      renameRawStar, ambient] using hr.symm
  rcases r with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) =
      ⟨3, renameStar (ρ 0).forward (centre share)⟩ :=
    Option.some.inj (found.symm.trans hstar)
  cases hh
  have hj : j = (1 : Fin 3) := Fin.ext hp
  subst j
  exact ⟨ρ 0, by rfl⟩

/-- Opposite polarity is not enough: p and q are different
selected colour identities, hence their heads cannot unify. -/
private theorem pNotDualMinusQ :
    ¬ Dual C (plusP (.var 0)) minusQ := by
  intro hd
  obtain ⟨_, _, θ, h⟩ := hd
  simp [plusP, minusQ, b, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at h
  all_goals cases h.1

private theorem minusQNotDualP :
    ¬ Dual C minusQ (plusP (.var 0)) := by
  intro hd
  obtain ⟨_, _, θ, h⟩ := hd
  simp [plusP, minusQ, b, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at h
  all_goals cases h.1

private theorem qNotDualMinusP (share : Bool) :
    ¬ Dual C (plusQ (.var (if share then 0 else 1))) minusP := by
  intro hd
  obtain ⟨_, _, θ, h⟩ := hd
  simp [plusQ, minusP, a, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at h
  all_goals cases h.1

private theorem minusPNotDualQ (share : Bool) :
    ¬ Dual C minusP (plusQ (.var (if share then 0 else 1))) := by
  intro hd
  obtain ⟨_, _, θ, h⟩ := hd
  simp [plusQ, minusP, a, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at h
  all_goals cases h.1

/-- Actual source duality forbids a p-centre ray from interacting with
the q-test ray, in either undirected edge orientation. -/
private theorem pRayNeverPairsQTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0) (hp : r.index.val = 0)
    (s : IndexedRay ε.raw 2) :
    ¬ Dual C r.value s.value ∧ ¬ Dual C s.value r.value := by
  obtain ⟨ρ, hr⟩ := anyPresentationCentrePRay share ε r hp
  obtain ⟨τ, hs⟩ := anyPresentationNegativeQRay share ε s
  rw [hr, hs]
  constructor
  · exact mt (dual_rename_iff C (plusP (.var 0)) minusQ ρ τ).mp
      pNotDualMinusQ
  · exact mt (dual_rename_iff C minusQ (plusP (.var 0)) τ ρ).mp
      minusQNotDualP

/-- Actual source duality also forbids the q-centre ray from pairing
with the p-test, under arbitrary alpha presentations. -/
private theorem qRayNeverPairsPTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (r : IndexedRay ε.raw 0) (hp : r.index.val = 1)
    (s : IndexedRay ε.raw 1) :
    ¬ Dual C r.value s.value ∧ ¬ Dual C s.value r.value := by
  obtain ⟨ρ, hr⟩ := anyPresentationCentreQRay share ε r hp
  obtain ⟨τ, hs⟩ := anyPresentationNegativePRay share ε s
  rw [hr, hs]
  constructor
  · exact mt (dual_rename_iff C
      (plusQ (.var (if share then 0 else 1))) minusP ρ τ).mp
      (qNotDualMinusP share)
  · exact mt (dual_rename_iff C minusP
      (plusQ (.var (if share then 0 else 1))) τ ρ).mp
      (minusPNotDualQ share)


/-- The centre's p-ray never appears as the left endpoint of a
source dependency edge whose right endpoint is the q-test template. -/
private theorem noEdgePToQTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hsource : d.source = 0)
    (htarget : d.target = 2)
    (hpos : d.left.index.val = 0) : False := by
  let r : IndexedRay ε.raw 0 := hsource ▸ d.left
  let s : IndexedRay ε.raw 2 := htarget ▸ d.right
  have hp : r.index.val = 0 := by
    rw [positionAfterCast ε.raw hsource d.left]
    exact hpos
  have hnot := (pRayNeverPairsQTest share ε r hp s).1
  apply hnot
  rw [valueAfterCast ε.raw hsource d.left,
    valueAfterCast ε.raw htarget d.right]
  exact d.dual

private theorem noEdgeQToPTest (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hsource : d.source = 0)
    (htarget : d.target = 1)
    (hpos : d.left.index.val = 1) : False := by
  let r : IndexedRay ε.raw 0 := hsource ▸ d.left
  let s : IndexedRay ε.raw 1 := htarget ▸ d.right
  have hp : r.index.val = 1 := by
    rw [positionAfterCast ε.raw hsource d.left]
    exact hpos
  have hnot := (qRayNeverPairsPTest share ε r hp s).1
  apply hnot
  rw [valueAfterCast ε.raw hsource d.left,
    valueAfterCast ε.raw htarget d.right]
  exact d.dual

private theorem noEdgeQTestToP (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hsource : d.source = 2)
    (htarget : d.target = 0)
    (hpos : d.right.index.val = 0) : False := by
  let s : IndexedRay ε.raw 2 := hsource ▸ d.left
  let r : IndexedRay ε.raw 0 := htarget ▸ d.right
  have hp : r.index.val = 0 := by
    rw [positionAfterCast ε.raw htarget d.right]
    exact hpos
  have hnot := (pRayNeverPairsQTest share ε r hp s).2
  apply hnot
  rw [valueAfterCast ε.raw hsource d.left,
    valueAfterCast ε.raw htarget d.right]
  exact d.dual

private theorem noEdgePTestToQ (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (d : DependencyEdge ε.raw C)
    (hsource : d.source = 1)
    (htarget : d.target = 0)
    (hpos : d.right.index.val = 1) : False := by
  let s : IndexedRay ε.raw 1 := hsource ▸ d.left
  let r : IndexedRay ε.raw 0 := htarget ▸ d.right
  have hp : r.index.val = 1 := by
    rw [positionAfterCast ε.raw htarget d.right]
    exact hpos
  have hnot := (qRayNeverPairsPTest share ε r hp s).2
  apply hnot
  rw [valueAfterCast ε.raw hsource d.left,
    valueAfterCast ε.raw htarget d.right]
  exact d.dual

/-- Exhaustive source label–port coupling: centre p (position zero)
links only to test template 1; centre q (position one) links only to
test template 2, whatever the original edge orientation. -/
theorem everyDependencyEdgeHasMatchingTestPort (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    let d := ε.diagram.presentation.map.edge e
    (d.source = 0 ∧
       ((d.left.index.val = 0 ∧ d.target = 1) ∨
        (d.left.index.val = 1 ∧ d.target = 2))) ∨
    (d.target = 0 ∧
       ((d.right.index.val = 0 ∧ d.source = 1) ∨
        (d.right.index.val = 1 ∧ d.source = 2))) := by
  dsimp
  let d := ε.diagram.presentation.map.edge e
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · left
    refine ⟨h.1, ?_⟩
    let r : IndexedRay ε.raw 0 := h.1 ▸ d.left
    have hselected : HasSelectedColour C r.value := by
      rw [valueAfterCast ε.raw h.1 d.left]
      exact d.dual.1
    have hpos := selectedCentreRayPosition share ε r hselected
    rw [positionAfterCast ε.raw h.1 d.left] at hpos
    rcases hpos with hp | hq
    · left
      refine ⟨hp, ?_⟩
      rcases h.2 with ht | ht
      · exact ht
      · exact False.elim (noEdgePToQTest share ε d h.1 ht hp)
    · right
      refine ⟨hq, ?_⟩
      rcases h.2 with ht | ht
      · exact False.elim (noEdgeQToPTest share ε d h.1 ht hq)
      · exact ht
  · right
    refine ⟨h.1, ?_⟩
    let r : IndexedRay ε.raw 0 := h.1 ▸ d.right
    have hselected : HasSelectedColour C r.value := by
      rw [valueAfterCast ε.raw h.1 d.right]
      exact d.dual.2.1
    have hpos := selectedCentreRayPosition share ε r hselected
    rw [positionAfterCast ε.raw h.1 d.right] at hpos
    rcases hpos with hp | hq
    · left
      refine ⟨hp, ?_⟩
      rcases h.2 with ht | ht
      · exact ht
      · exact False.elim (noEdgeQTestToP share ε d ht h.1 hp)
    · right
      refine ⟨hq, ?_⟩
      rcases h.2 with ht | ht
      · exact False.elim (noEdgePTestToQ share ε d ht h.1 hq)
      · exact ht


/-!
## The one-edge case: all vertices and source labels are determined

A graph with just one edge and a connected walk relation has no hidden
isolated vertices; every vertex is one of that edge's endpoints.
Together with source bipartiteness this makes the source-template
label an injective vertex coordinate for any one-edge diagram.
-/

/-- A connected graph with exactly one edge has all its vertices at
one of that edge's two endpoints. This is a generic walk theorem:
no assumptions about labels, edge orientation, or duality. -/
private theorem oneEdgeGraphVertexSupport
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hone : g.edgeCount = 1)
    (e₀ : Fin g.edgeCount)
    (v : Fin g.vertexCount) :
    v = g.source e₀ ∨ v = g.target e₀ := by
  have walkSupport {u v : Fin g.vertexCount}
      (w : g.Walk u v) :
      (u = g.source e₀ ∨ u = g.target e₀) →
      (v = g.source e₀ ∨ v = g.target e₀) := by
    induction w with
    | refl _ =>
        intro h
        exact h
    | step e adjacent tail ih =>
        intro _
        have heq : e = e₀ := by
          apply Fin.ext
          have h := e.isLt
          have h0 := e₀.isLt
          omega
        subst e
        apply ih
        rcases adjacent with h | h
        · exact Or.inr h.2
        · exact Or.inl h.2
  exact walkSupport (hc.2 (g.source e₀) v) (Or.inl rfl)

/-- Every dependency edge of these source constellations has distinct
source and target *labels*. A dependency edge cannot be a self-loop
on a single labelled occurrence. -/
private theorem dependencyEdgeEndpointLabelsDiffer (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) ≠
    ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) := by
  intro h
  have heq :
      (ε.diagram.presentation.map.edge e).source =
      (ε.diagram.presentation.map.edge e).target := by
    calc
      (ε.diagram.presentation.map.edge e).source =
        ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) :=
            ε.diagram.presentation.map.preservesSource e
      _ = ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.target e) := h
      _ = (ε.diagram.presentation.map.edge e).target :=
        (ε.diagram.presentation.map.preservesTarget e).symm
  rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
  · rw [heq] at h
    rcases h.2 with h1 | h2 <;> omega
  · rw [← heq] at h
    rcases h.2 with h1 | h2 <;> omega

/-- If there is only one edge, the underlying source label uniquely
determines its graph vertex; in particular no repeated occurrence of
the same source template is possible in that connected graph. -/
theorem arbitraryOneEdgeSourceLabelsInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hone : ε.diagram.presentation.graph.edgeCount = 1) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  intro u v heq
  let e₀ : Fin ε.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  have hu := oneEdgeGraphVertexSupport
    ε.diagram.presentation.graph ε.diagram.connected hone e₀ u
  have hv := oneEdgeGraphVertexSupport
    ε.diagram.presentation.graph ε.diagram.connected hone e₀ v
  have hneq := dependencyEdgeEndpointLabelsDiffer share ε e₀
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hu.trans hv.symm
  · exfalso
    exact hneq (hu ▸ hv ▸ heq)
  · exfalso
    exact hneq ((hv ▸ hu ▸ heq).symm)
  · exact hu.trans hv.symm


/-!
## Canonical label-and-port embedding coordinates

The source label 0/1/2 and the centre ray index 0/1 determine the
underlying COMPLETE candidate's vertex and edge coordinates.
These maps are meaningful even before one has proved they are
injective on arbitrary ray-injective diagrams.
-/

private def canonicalLabelVertex (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (v : Fin ε.diagram.presentation.graph.vertexCount) : Fin 3 :=
  ⟨ε.diagram.presentation.map.vertex v, by
    have h := arbitraryVertexTemplate share ε v
    rcases h with h | h | h <;> omega⟩

private def canonicalCentreEdge (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) : Fin 2 :=
  ⟨if (ε.diagram.presentation.map.edge e).source = 0 then
      (ε.diagram.presentation.map.edge e).left.index.val
    else (ε.diagram.presentation.map.edge e).right.index.val,
    by
      have h := everyDependencyEdgeHasMatchingTestPort share ε e
      rcases h with ⟨hs, hpq⟩ | ⟨ht, hpq⟩
      · rcases hpq with hp | hq
        · simp [hs, hp.1]
        · simp [hs, hq.1]
      · have hs : (ε.diagram.presentation.map.edge e).source ≠ 0 := by
          rcases hpq with hp | hq <;> omega
        rcases hpq with hp | hq
        · simp [hs, hp.1]
        · simp [hs, hq.1]⟩

private theorem canonicalSourceVertex (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (i : Nat)
    (h : (ε.diagram.presentation.map.edge e).source = i)
    (hi : i < 3) :
    canonicalLabelVertex share ε
      (ε.diagram.presentation.graph.source e) = ⟨i, hi⟩ := by
  apply Fin.ext
  change ε.diagram.presentation.map.vertex
    (ε.diagram.presentation.graph.source e) = i
  rw [← ε.diagram.presentation.map.preservesSource e]
  exact h

private theorem canonicalTargetVertex (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (i : Nat)
    (h : (ε.diagram.presentation.map.edge e).target = i)
    (hi : i < 3) :
    canonicalLabelVertex share ε
      (ε.diagram.presentation.graph.target e) = ⟨i, hi⟩ := by
  apply Fin.ext
  change ε.diagram.presentation.map.vertex
    (ε.diagram.presentation.graph.target e) = i
  rw [← ε.diagram.presentation.map.preservesTarget e]
  exact h

/-- Every actual source dependency link, irrespective of the graph
shape, maps to the matching canonical candidate link (or its reversal).
Thus only injectivity of the vertex/edge maps is left to show before
it is a source DiagramEmbedding. -/
theorem canonicalRayLink (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink
      (mapPortBy (canonicalLabelVertex share ε)
        (ε.diagram.presentation.leftPort e))
      (mapPortBy (canonicalLabelVertex share ε)
        (ε.diagram.presentation.rightPort e))
      ((presentation share).leftPort
        (canonicalCentreEdge share ε e))
      ((presentation share).rightPort
        (canonicalCentreEdge share ε e)) := by
  let d := ε.diagram.presentation.map.edge e
  rcases everyDependencyEdgeHasMatchingTestPort share ε e with
    ⟨hs, hpq⟩ | ⟨ht, hpq⟩
  · rcases hpq with ⟨hp, ht⟩ | ⟨hq, ht⟩
    · have he : canonicalCentreEdge share ε e = (0 : Fin 2) := by
        apply Fin.ext
        simp [canonicalCentreEdge, hs, hp]
      have hvs : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.source e) = (0 : Fin 3) :=
        canonicalSourceVertex share ε e 0 hs (by decide)
      have hvt : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.target e) = (1 : Fin 3) :=
        canonicalTargetVertex share ε e 1 ht (by decide)
      have htest : d.right.index.val = 0 :=
        arbitraryTestRayPositionZero share ε d.target (Or.inl ht) d.right
      change (ε.diagram.presentation.map.edge e).right.index.val = 0 at htest
      refine Or.inl ⟨?_, ?_⟩
      · rw [he, left0]
        simp [mapPortBy, DiagramPresentation.leftPort, hvs, hp]
      · rw [he, right0]
        simp [mapPortBy, DiagramPresentation.rightPort, hvt, htest]
    · have he : canonicalCentreEdge share ε e = (1 : Fin 2) := by
        apply Fin.ext
        simp [canonicalCentreEdge, hs, hq]
      have hvs : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.source e) = (0 : Fin 3) :=
        canonicalSourceVertex share ε e 0 hs (by decide)
      have hvt : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.target e) = (2 : Fin 3) :=
        canonicalTargetVertex share ε e 2 ht (by decide)
      have htest : d.right.index.val = 0 :=
        arbitraryTestRayPositionZero share ε d.target (Or.inr ht) d.right
      change (ε.diagram.presentation.map.edge e).right.index.val = 0 at htest
      refine Or.inl ⟨?_, ?_⟩
      · rw [he, left1]
        simp [mapPortBy, DiagramPresentation.leftPort, hvs, hq]
      · rw [he, right1]
        simp [mapPortBy, DiagramPresentation.rightPort, hvt, htest]
  · rcases hpq with ⟨hp, hs⟩ | ⟨hq, hs⟩
    · have hs0 : d.source ≠ 0 := by
        change (ε.diagram.presentation.map.edge e).source ≠ 0
        omega
      have he : canonicalCentreEdge share ε e = (0 : Fin 2) := by
        apply Fin.ext
        change (if d.source = 0 then d.left.index.val else d.right.index.val) = 0
        by_cases h : d.source = 0
        · exact False.elim (hs0 h)
        · simpa [h] using hp
      have hvs : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.source e) = (1 : Fin 3) :=
        canonicalSourceVertex share ε e 1 hs (by decide)
      have hvt : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.target e) = (0 : Fin 3) :=
        canonicalTargetVertex share ε e 0 ht (by decide)
      have htest : d.left.index.val = 0 :=
        arbitraryTestRayPositionZero share ε d.source (Or.inl hs) d.left
      change (ε.diagram.presentation.map.edge e).left.index.val = 0 at htest
      refine Or.inr ⟨?_, ?_⟩
      · rw [he, right0]
        simp [mapPortBy, DiagramPresentation.leftPort, hvs, htest]
      · rw [he, left0]
        simp [mapPortBy, DiagramPresentation.rightPort, hvt, hp]
    · have hs0 : d.source ≠ 0 := by
        change (ε.diagram.presentation.map.edge e).source ≠ 0
        omega
      have he : canonicalCentreEdge share ε e = (1 : Fin 2) := by
        apply Fin.ext
        change (if d.source = 0 then d.left.index.val else d.right.index.val) = 1
        by_cases h : d.source = 0
        · exact False.elim (hs0 h)
        · simpa [h] using hq
      have hvs : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.source e) = (2 : Fin 3) :=
        canonicalSourceVertex share ε e 2 hs (by decide)
      have hvt : canonicalLabelVertex share ε
          (ε.diagram.presentation.graph.target e) = (0 : Fin 3) :=
        canonicalTargetVertex share ε e 0 ht (by decide)
      have htest : d.left.index.val = 0 :=
        arbitraryTestRayPositionZero share ε d.source (Or.inr hs) d.left
      change (ε.diagram.presentation.map.edge e).left.index.val = 0 at htest
      refine Or.inr ⟨?_, ?_⟩
      · rw [he, right1]
        simp [mapPortBy, DiagramPresentation.leftPort, hvs, htest]
      · rw [he, left1]
        simp [mapPortBy, DiagramPresentation.rightPort, hvt, hq]


/-!
## The 2022 template-simple domain collapses to ray injectivity here

This is *specific* to the two-colour p/q ground-context constellation.
Source duality determines a unique negative test template for each
selected positive centre port. A simple graph on the corresponding
template ray ports therefore cannot reuse any occurrence ray.
There is no such implication for arbitrary stellar constellations.
-/

/-- Forgetting occurrence labels after canonical source-label
transport agrees *definitionally* with the template-ray port map. -/
private def templateOfCanonicalPort (p : RayPort graph) :
    TemplateRayPort := ⟨p.vertex.val, p.position⟩

/-- Each arbitrary dependency edge has the exact unordered pair of
template ports of its canonical p- or q-link. This is independent of
orientation, raw alpha representative and graph-vertex indexing. -/
private theorem eachEdgeHasCanonicalTemplatePair (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink
      (ε.diagram.presentation.leftTemplatePort e)
      (ε.diagram.presentation.rightTemplatePort e)
      ((presentation share).leftTemplatePort
        (canonicalCentreEdge share ε e))
      ((presentation share).rightTemplatePort
        (canonicalCentreEdge share ε e)) := by
  exact SameUndirectedLink.map templateOfCanonicalPort
    (canonicalRayLink share ε e)

/-- Template-simple admissibility forces the canonical p/q map to
be edge-injective. No ray-injectivity assumption is used. -/
theorem templateSimpleCanonicalEdgeInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation) :
    Function.Injective (canonicalCentreEdge share ε) := by
  intro e f heq
  by_cases hne : e = f
  · exact hne
  · have h₁ := eachEdgeHasCanonicalTemplatePair share ε e
    have h₂ := eachEdgeHasCanonicalTemplatePair share ε f
    have hp : SameUndirectedLink
        (ε.diagram.presentation.leftTemplatePort e)
        (ε.diagram.presentation.rightTemplatePort e)
        (ε.diagram.presentation.leftTemplatePort f)
        (ε.diagram.presentation.rightTemplatePort f) := by
      rw [heq] at h₁
      exact SameUndirectedLink.trans h₁ (SameUndirectedLink.symm h₂)
    exact False.elim ((ht.2 e f hne) hp)


/-- Actual use of an occurrence port transports along the
source-label-and-ray map to use of the canonical p/q port. -/
private theorem canonicalPortUsedOfSourcePort (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (p : RayPort ε.diagram.presentation.graph)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hp : PortUsedBy ε p e) :
    PortUsedBy (diagram share)
      (mapPortBy (canonicalLabelVertex share ε) p)
      (canonicalCentreEdge share ε e) := by
  rcases canonicalRayLink share ε e with
    ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rcases hp with he | he
    · subst p
      exact Or.inl hl.symm
    · subst p
      exact Or.inr hr.symm
  · rcases hp with he | he
    · subst p
      exact Or.inr hl.symm
    · subst p
      exact Or.inl hr.symm

/-- For this fixed p/q ground context, the 2022-style
template-simple condition ALREADY forces the older 2020
occurrence-wise ray-injectivity condition for every finite connected
diagram, including arbitrary repeated source-star occurrences. -/
theorem contextualTemplateSimpleImpliesRayInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation) :
    DiagramRayInjective ε := by
  intro p e f he hf
  have hce : PortUsedBy (diagram share)
      (mapPortBy (canonicalLabelVertex share ε) p)
      (canonicalCentreEdge share ε e) :=
    canonicalPortUsedOfSourcePort share ε p e he
  have hcf : PortUsedBy (diagram share)
      (mapPortBy (canonicalLabelVertex share ε) p)
      (canonicalCentreEdge share ε f) :=
    canonicalPortUsedOfSourcePort share ε p f hf
  have heq : canonicalCentreEdge share ε e =
      canonicalCentreEdge share ε f :=
    rayInjective share _ _ _ hce hcf
  exact templateSimpleCanonicalEdgeInjective share ε ht heq


/-- On a connected ray-injective diagram containing a centre, the
canonical p/q edge index agrees with the earlier injective map from
edge identities to their chosen centre occurrence port. -/
private theorem canonicalEdgeIndexEqCentrePort (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    (canonicalCentreEdge share ε e).val =
      centreEdgePort share ε root e := by
  by_cases hs : (ε.diagram.presentation.map.edge e).source = 0
  · have hsrc : ε.diagram.presentation.graph.source e = root :=
      arbitraryConnectedDiagramCentreUnique share ε hi _ root
        (by
          rw [← ε.diagram.presentation.map.preservesSource e]
          exact hs) hr
    simp [canonicalCentreEdge, centreEdgePort, hs, hsrc]
  · have hsrc : ε.diagram.presentation.graph.source e ≠ root := by
      intro hsrc
      apply hs
      rw [ε.diagram.presentation.map.preservesSource e, hsrc]
      exact hr
    simp [canonicalCentreEdge, centreEdgePort, hs, hsrc]

/-- Every edge of a connected ray-injective source diagram maps
injectively to one of the two canonical centre-port edges. -/
private theorem canonicalEdgeMapInjectiveOfCentre (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0) :
    Function.Injective (canonicalCentreEdge share ε) := by
  intro e f heq
  apply centreEdgePortInjective share ε hi root hr
  have h := congrArg Fin.val heq
  rw [canonicalEdgeIndexEqCentrePort share ε hi root hr e,
    canonicalEdgeIndexEqCentrePort share ε hi root hr f] at h
  exact h


/-!
## One-edge diagrams embed into the complete candidate

The canonical incidence theorem supplies a map of every source edge
to a matching candidate edge. On a ONE-edge connected diagram, its
vertex map is injective by the proved source-label separation, and
its edge map is injective simply by cardinality.
-/

/-- A genuine quotient-compatible labelled graph embedding of any
connected one-edge source diagram into the fully linked candidate,
allowing all raw α-presentations and both edge orientations. -/
def arbitraryOneEdgeEmbedding (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hone : ε.diagram.presentation.graph.edgeCount = 1) :
    DiagramEmbedding ε (diagram share) where
  vertex := {
    forward := canonicalLabelVertex share ε
    injective := by
      intro u v h
      exact arbitraryOneEdgeSourceLabelsInjective share ε hone
        (congrArg Fin.val h)
  }
  edge := {
    forward := canonicalCentreEdge share ε
    injective := by
      intro e f h
      apply Fin.ext
      have he := e.isLt
      have hf := f.isLt
      omega
  }
  starLabel := by
    intro v
    change ε.diagram.presentation.map.vertex v =
      (canonicalLabelVertex share ε v).val
    rfl
  rayLink := by
    intro e
    exact canonicalRayLink share ε e

/-- Every one-edge source diagram has a concrete extension to the
full canonical two-edge source diagram, in the same α-quotient. -/
theorem oneEdgeExtendsToCandidate (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hone : ε.diagram.presentation.graph.edgeCount = 1) :
    SourceExtension (sourceDiagramOf ε)
      (sourceDiagramOf (diagram share)) :=
  ⟨ε, diagram share, rfl, rfl,
    ⟨arbitraryOneEdgeEmbedding share ε hone⟩⟩

/-- No one-edge ray-injective diagram is saturated; its extension
has two edges and a backwards edge injection Fin 2 → Fin 1 cannot
exist. This is independent of how the raw stars are alpha-renamed. -/
theorem arbitraryOneEdgeNotRayInjectiveSaturated (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hone : ε.diagram.presentation.graph.edgeCount = 1)
    (hi : DiagramRayInjective ε) :
    ¬ RayInjectiveSaturated
        (⟨sourceDiagramOf ε, hi⟩ :
          RayInjectiveDiagram (quotientOfRaw (ambient share)) C) := by
  intro hs
  let candidate : RayInjectiveDiagram
      (quotientOfRaw (ambient share)) C :=
    ⟨sourceDiagramOf (diagram share), rayInjective share⟩
  have hforward : RayInjectiveExtension
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C)
      candidate :=
    oneEdgeExtendsToCandidate share ε hone
  have hback := hs candidate hforward
  obtain ⟨embed⟩ : Nonempty (DiagramEmbedding (diagram share) ε) :=
    sourceExtension_all_presentations hback (diagram share) ε rfl rfl
  have heq : embed.edge.forward (0 : Fin 2) =
      embed.edge.forward (1 : Fin 2) := by
    apply Fin.ext
    have h0 := (embed.edge.forward (0 : Fin 2)).isLt
    have h1 := (embed.edge.forward (1 : Fin 2)).isLt
    omega
  have hbad : (0 : Fin 2) = 1 := embed.edge.injective heq
  have hval := congrArg Fin.val hbad
  simp at hval

/-- The remaining saturated class, if any other than the candidate,
must contain EXACTLY two edges. Singleton and one-edge classes are
now constructively excluded, rather than merely bounded. -/
theorem saturatedDiagramHasExactlyTwoEdges (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (hs : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C)) :
    ε.diagram.presentation.graph.edgeCount = 2 := by
  rcases saturatedDiagramHasOneOrTwoEdges share ε hi hs with hone | htwo
  · exact False.elim (arbitraryOneEdgeNotRayInjectiveSaturated
      share ε hone hi hs)
  · exact htwo


/-!
## Two-edge class completion: source labels of the test leaves

At a non-central endpoint, source duality determines the canonical
edge identity from that endpoint's source-template label. Coupled
with centre-port injectivity, two distinct leaves cannot carry
the same source-template label.
-/

/-- For a test vertex incident to an edge, the source label determines
the candidate's edge coordinate. The source edge may be reversed. -/
private theorem testEndpointMatchedEdge (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (v : Fin ε.diagram.presentation.graph.vertexCount)
    (hv : ε.diagram.presentation.map.vertex v ≠ 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (he : ε.diagram.presentation.graph.source e = v ∨
          ε.diagram.presentation.graph.target e = v) :
    (ε.diagram.presentation.map.vertex v = 1 ∧
      canonicalCentreEdge share ε e = (0 : Fin 2)) ∨
    (ε.diagram.presentation.map.vertex v = 2 ∧
      canonicalCentreEdge share ε e = (1 : Fin 2)) := by
  let d := ε.diagram.presentation.map.edge e
  rcases everyDependencyEdgeHasMatchingTestPort share ε e with
    ⟨hs0, hcases⟩ | ⟨ht0, hcases⟩
  · rcases he with he | he
    · have hv0 : ε.diagram.presentation.map.vertex v = 0 := by
        rw [← he, ← ε.diagram.presentation.map.preservesSource e]
        exact hs0
      exact False.elim (hv hv0)
    · rcases hcases with ⟨hp, ht⟩ | ⟨hq, ht⟩
      · left
        constructor
        · rw [← he, ← ε.diagram.presentation.map.preservesTarget e]
          exact ht
        · apply Fin.ext
          change (if d.source = 0 then d.left.index.val
            else d.right.index.val) = 0
          change (if (ε.diagram.presentation.map.edge e).source = 0 then
            (ε.diagram.presentation.map.edge e).left.index.val
            else (ε.diagram.presentation.map.edge e).right.index.val) = 0
          simp [hs0, hp]
      · right
        constructor
        · rw [← he, ← ε.diagram.presentation.map.preservesTarget e]
          exact ht
        · apply Fin.ext
          change (if d.source = 0 then d.left.index.val
            else d.right.index.val) = 1
          change (if (ε.diagram.presentation.map.edge e).source = 0 then
            (ε.diagram.presentation.map.edge e).left.index.val
            else (ε.diagram.presentation.map.edge e).right.index.val) = 1
          simp [hs0, hq]
  · rcases he with he | he
    · rcases hcases with ⟨hp, hs⟩ | ⟨hq, hs⟩
      · left
        constructor
        · rw [← he, ← ε.diagram.presentation.map.preservesSource e]
          exact hs
        · have hnot : d.source ≠ 0 := by
            change (ε.diagram.presentation.map.edge e).source ≠ 0
            omega
          apply Fin.ext
          change (if d.source = 0 then d.left.index.val
            else d.right.index.val) = 0
          change (if (ε.diagram.presentation.map.edge e).source = 0 then
            (ε.diagram.presentation.map.edge e).left.index.val
            else (ε.diagram.presentation.map.edge e).right.index.val) = 0
          by_cases h : d.source = 0
          · exact False.elim (hnot h)
          · have hh : (ε.diagram.presentation.map.edge e).source ≠ 0 := h
            change (if (ε.diagram.presentation.map.edge e).source = 0 then
              (ε.diagram.presentation.map.edge e).left.index.val else
              (ε.diagram.presentation.map.edge e).right.index.val) = 0
            simpa [hh] using hp
      · right
        constructor
        · rw [← he, ← ε.diagram.presentation.map.preservesSource e]
          exact hs
        · have hnot : d.source ≠ 0 := by
            change (ε.diagram.presentation.map.edge e).source ≠ 0
            omega
          apply Fin.ext
          change (if d.source = 0 then d.left.index.val
            else d.right.index.val) = 1
          change (if (ε.diagram.presentation.map.edge e).source = 0 then
            (ε.diagram.presentation.map.edge e).left.index.val
            else (ε.diagram.presentation.map.edge e).right.index.val) = 1
          by_cases h : d.source = 0
          · exact False.elim (hnot h)
          · have hh : (ε.diagram.presentation.map.edge e).source ≠ 0 := h
            change (if (ε.diagram.presentation.map.edge e).source = 0 then
              (ε.diagram.presentation.map.edge e).left.index.val else
              (ε.diagram.presentation.map.edge e).right.index.val) = 1
            simpa [hh] using hq
    · have hv0 : ε.diagram.presentation.map.vertex v = 0 := by
        rw [← he, ← ε.diagram.presentation.map.preservesTarget e]
        exact ht0
      exact False.elim (hv hv0)

/-- An edge has a unique non-central endpoint, even when it is
presented in either orientation. -/
private theorem noncentralAdjacentEndpointUnique (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (u v : Fin ε.diagram.presentation.graph.vertexCount)
    (hu : ε.diagram.presentation.map.vertex u ≠ 0)
    (hv : ε.diagram.presentation.map.vertex v ≠ 0)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hue : ε.diagram.presentation.graph.source e = u ∨
           ε.diagram.presentation.graph.target e = u)
    (hve : ε.diagram.presentation.graph.source e = v ∨
           ε.diagram.presentation.graph.target e = v) : u = v := by
  have hs : ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = 0 ∨
      ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) = 0 := by
    rcases everyDependencyEdgeCrossesCentreAndTest share ε e with h | h
    · left
      rw [← ε.diagram.presentation.map.preservesSource e]
      exact h.1
    · right
      rw [← ε.diagram.presentation.map.preservesTarget e]
      exact h.1
  rcases hue with hue | hue <;> rcases hve with hve | hve
  · exact hue.symm.trans hve
  · rcases hs with h | h
    · exact False.elim (hu (hue ▸ h))
    · exact False.elim (hv (hve ▸ h))
  · rcases hs with h | h
    · exact False.elim (hv (hve ▸ h))
    · exact False.elim (hu (hue ▸ h))
  · exact hue.symm.trans hve

/-- If the diagram contains a centre, source-star labels are
injective on ALL diagram vertices. Connectedness and the 2020
ray-injective port discipline are essential: two test leaves with
the same source label would use the same canonical p/q edge. -/
theorem arbitraryCentreDiagramVertexLabelsInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  intro u v hsame
  by_cases hu0 : ε.diagram.presentation.map.vertex u = 0
  · have hv0 : ε.diagram.presentation.map.vertex v = 0 := by
      rw [← hsame]
      exact hu0
    exact arbitraryConnectedDiagramCentreUnique share ε hi u v hu0 hv0
  · have hv0 : ε.diagram.presentation.map.vertex v ≠ 0 := by
      intro hv
      exact hu0 (hsame.trans hv)
    have huOne := arbitraryConnectedDiagramOneHopFromCentre
      share ε hi root hr u
    have hvOne := arbitraryConnectedDiagramOneHopFromCentre
      share ε hi root hr v
    have hun : u ≠ root := by
      intro h
      exact hu0 (h ▸ hr)
    have hvn : v ≠ root := by
      intro h
      exact hv0 (h ▸ hr)
    rcases huOne with h | ⟨e, hue⟩
    · exact False.elim (hun h)
    rcases hvOne with h | ⟨f, hve⟩
    · exact False.elim (hvn h)
    have huIncident : ε.diagram.presentation.graph.source e = u ∨
        ε.diagram.presentation.graph.target e = u := by
      rcases hue with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
    have hvIncident : ε.diagram.presentation.graph.source f = v ∨
        ε.diagram.presentation.graph.target f = v := by
      rcases hve with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
    have he := testEndpointMatchedEdge share ε u hu0 e huIncident
    have hf := testEndpointMatchedEdge share ε v hv0 f hvIncident
    have hcanonical : canonicalCentreEdge share ε e =
        canonicalCentreEdge share ε f := by
      rcases he with ⟨hulabel, hueq⟩ | ⟨hulabel, hueq⟩
      · rcases hf with ⟨hvlabel, hfeq⟩ | ⟨hvlabel, hfeq⟩
        · exact hueq.trans hfeq.symm
        · have hfalse : (1 : Nat) = 2 := by
            calc
              1 = ε.diagram.presentation.map.vertex u := hulabel.symm
              _ = ε.diagram.presentation.map.vertex v := hsame
              _ = 2 := hvlabel
          cases hfalse
      · rcases hf with ⟨hvlabel, hfeq⟩ | ⟨hvlabel, hfeq⟩
        · have hfalse : (2 : Nat) = 1 := by
            calc
              2 = ε.diagram.presentation.map.vertex u := hulabel.symm
              _ = ε.diagram.presentation.map.vertex v := hsame
              _ = 1 := hvlabel
          cases hfalse
        · exact hueq.trans hfeq.symm
    have hef : e = f :=
      canonicalEdgeMapInjectiveOfCentre share ε hi root hr hcanonical
    subst f
    exact noncentralAdjacentEndpointUnique share ε u v
      hu0 hv0 e huIncident hvIncident


/-!
## Global exhaustive saturation, over all finite connected diagrams

A single source-labelled embedding construction now handles every
ray-injective diagram, independently of its size, raw alpha
representative, edge orientation and correctness. Source saturation
then gives the reverse extension. Since the complete candidate was
already proved sealed, every saturated class is exactly its class.
-/

/-- Any ray-injective connected diagram containing a central
occurrence embeds canonically in the complete two-edge diagram. -/
def arbitraryCentreEmbedding (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε)
    (root : Fin ε.diagram.presentation.graph.vertexCount)
    (hr : ε.diagram.presentation.map.vertex root = 0) :
    DiagramEmbedding ε (diagram share) where
  vertex := {
    forward := canonicalLabelVertex share ε
    injective := by
      intro u v h
      apply arbitraryCentreDiagramVertexLabelsInjective share ε hi root hr
      exact congrArg Fin.val h
  }
  edge := {
    forward := canonicalCentreEdge share ε
    injective := canonicalEdgeMapInjectiveOfCentre share ε hi root hr
  }
  starLabel := by
    intro v
    change ε.diagram.presentation.map.vertex v =
      (canonicalLabelVertex share ε v).val
    rfl
  rayLink := by
    intro e
    exact canonicalRayLink share ε e

/-- Every ray-injective connected source diagram, including arbitrary
singleton/test presentations, has a labelled source extension into
the complete candidate over the SAME alpha-quotient ambient. -/
theorem arbitraryDiagramExtendsToCandidate (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hi : DiagramRayInjective ε) :
    SourceExtension (sourceDiagramOf ε)
      (sourceDiagramOf (diagram share)) := by
  by_cases hone : ε.diagram.presentation.graph.vertexCount = 1
  · exact singletonExtendsToCandidate share ε hone
  · have hn : 2 ≤ ε.diagram.presentation.graph.vertexCount := by
      have hp := ε.diagram.connected.1
      omega
    let u : Fin ε.diagram.presentation.graph.vertexCount :=
      ⟨0, by omega⟩
    let v : Fin ε.diagram.presentation.graph.vertexCount :=
      ⟨1, by omega⟩
    have hne : u ≠ v := by
      intro h
      have he := congrArg Fin.val h
      simp [u, v] at he
    obtain ⟨root, hr⟩ :=
      arbitraryNonSingletonDiagramHasCentre share ε u v hne
    exact ⟨ε, diagram share, rfl, rfl,
      ⟨arbitraryCentreEmbedding share ε hi root hr⟩⟩

/-- The completion theorem descends from all raw presentations to
the *entire* ray-injective source-diagram quotient. -/
theorem arbitraryRayInjectiveSourceExtendsToCandidate (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C)
    (hi : d.rayInjective) :
    SourceExtension d (sourceDiagramOf (diagram share)) := by
  induction d using Quotient.inductionOn with
  | _ ε =>
      exact arbitraryDiagramExtendsToCandidate share ε hi

/-- Track D exhaustive coverage: EVERY saturated ray-injective
diagram admits the fully linked candidate as a subdiagram. This is
the formerly open global census obligation, not a search bound. -/
theorem globalExhaustionCoverage (share : Bool) :
    ExhaustionCoverage share := by
  intro d hs
  let canonical : RayInjectiveDiagram
      (quotientOfRaw (ambient share)) C :=
    ⟨sourceDiagramOf (diagram share), rayInjective share⟩
  have hforward : RayInjectiveExtension d canonical :=
    arbitraryRayInjectiveSourceExtendsToCandidate share d.val d.property
  exact hs canonical hforward

/-- The entire ray-injective saturated source-diagram family is ONE
quotient class: the fully linked candidate. This is a theorem about
source diagram classes, not a choice of execution output multiplicity. -/
theorem globalSaturatedClassUnique (share : Bool) :
    ∀ d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C,
      RayInjectiveSaturated d →
      d.val = sourceDiagramOf (diagram share) :=
  (uniquenessIffExhaustionCoverage share).2
    (globalExhaustionCoverage share)


/-!
## Source-calibrated existential contextual observation

The published execution-output counting policies in Track B remain
underdetermined. A weaker but precise, quotient-invariant observation
does NOT need such a counting policy: whether the restricted source
has at least one correct saturated diagram. This tests exactly
correctness plus all saturated classes, not only our exhibited one.
-/

/-- An explicit source-domain observation, *not* a definition of
stellar-execution orthogonality or output cardinality. -/
def HasCorrectSaturatedSourceDiagram (share : Bool) : Prop :=
  ∃ d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C,
    RayInjectiveSaturated d ∧ d.val.correct2022

/-- In the independent-variable ambient, the candidate is a
2020-correct (hence 2022-correct) saturated source diagram. -/
theorem independentHasCorrectSaturatedSourceDiagram :
    HasCorrectSaturatedSourceDiagram false := by
  refine ⟨⟨sourceDiagramOf (diagram false), rayInjective false⟩,
    contextualDiagramRayInjectiveSaturated false, ?_⟩
  exact independentCorrect2020.2

/-- In the shared-variable ambient, NO saturated ray-injective
source diagram is 2022-correct. This is genuinely universal and
depends on the checked saturated-class exhaustion theorem; merely
finding one incorrect candidate would NOT suffice. -/
theorem sharedHasNoCorrectSaturatedSourceDiagram :
    ¬ HasCorrectSaturatedSourceDiagram true := by
  rintro ⟨d, hs, hc⟩
  have hclass := globalSaturatedClassUnique true d hs
  rw [hclass] at hc
  exact sharedNotCorrect2022 hc

/-- Counterexample to the adequacy of a portwise boundary summary
for the explicit observation "there exists a correct saturated
source diagram". No unproven claim is made about ⊥₁ or ⊥R. -/
theorem saturatedCorrectnessObservationDistinguishes :
    HasCorrectSaturatedSourceDiagram false ∧
    ¬ HasCorrectSaturatedSourceDiagram true :=
  ⟨independentHasCorrectSaturatedSourceDiagram,
    sharedHasNoCorrectSaturatedSourceDiagram⟩


/-- Candidate lossy interface on the ACTUAL source test: normalize
each ray independently by a non-injective variable renaming.
This deliberately forgets equality of variables across distinct
positions of one source star; it is NOT source alpha equivalence. -/
private def lossyPortwiseShape (s : Star σ 3) : Star σ 3 :=
  fun i => Term.rename (fun _ => 0) (s i)

/-- The shared and independent source constellations have identical
lossy portwise shapes, even though the former forces X = a = b and
the latter independently solves X = a, Y = b. -/
theorem sourceCentresHaveSameLossyPortwiseShape :
    lossyPortwiseShape (centre true) =
      lossyPortwiseShape (centre false) := by
  funext i
  by_cases h0 : i.val = 0
  · simp [lossyPortwiseShape, centre, h0]
  · by_cases h1 : i.val = 1
    · simp [lossyPortwiseShape, centre, h1,
        plusQ, Term.rename]
    · simp [lossyPortwiseShape, centre, h0, h1]

/-- One actual source-level adequacy counterexample for the EXPLICIT
correct-saturated-existence observation; it does not choose the
unsettled paper-level output-counting semantics. The distinguishing
ground context is [-p(a)] + [-q(b)] in both cases. -/
theorem lossyPortwiseSummaryNotAdequateForSourceObservation :
    lossyPortwiseShape (centre true) =
      lossyPortwiseShape (centre false) ∧
    HasCorrectSaturatedSourceDiagram false ∧
    ¬ HasCorrectSaturatedSourceDiagram true := by
  exact ⟨sourceCentresHaveSameLossyPortwiseShape,
    independentHasCorrectSaturatedSourceDiagram,
    sharedHasNoCorrectSaturatedSourceDiagram⟩


/-- The formal impossibility statement corresponding to the
source-calibrated distinguishing context. No function/predicate of
the independently normalized rays alone can recover the observation
"there exists a correct, saturated source diagram" for both ambients.

The quantification over all `predict` rules is intentional: this is
a non-factorization result, not a comparison of a chosen classifier.
It remains specific to the explicitly named source observation and
ray-injective subtheory, NOT a theorem about unrestricted execution. -/
theorem sourceObservationCannotFactorThroughLossyPortwiseShape :
    ¬ ∃ predict : Star σ 3 → Prop,
      ∀ share : Bool,
        (HasCorrectSaturatedSourceDiagram share ↔
          predict (lossyPortwiseShape (centre share))) := by
  rintro ⟨predict, hpredict⟩
  have hIndependent :
      predict (lossyPortwiseShape (centre false)) :=
    (hpredict false).mp independentHasCorrectSaturatedSourceDiagram
  have hShared : predict (lossyPortwiseShape (centre true)) := by
    rw [sourceCentresHaveSameLossyPortwiseShape]
    exact hIndependent
  exact sharedHasNoCorrectSaturatedSourceDiagram
    ((hpredict true).mpr hShared)

/-!
## Qualified source output classes (Track D ↔ Track B1.0)

The index here is the source-diagram quotient class, not an execution
schedule or a principal-unifier choice. Qualifying a class requires:
- occurrence-wise ray-injective saturation;
- 2022 source-diagram correctness;
- a representative with a principal whole-equation solution and a
  genuinely free ray whose actualisation is ground c.

Thus this is an explicit, source-qualified candidate carrier, analogous
in *kind* to Track B's qualified ground-a witness fibre. It is NOT the
published Ex operator, nor any of its orthogonality observations.
-/

/-- A qualified source class has a principal, witnessed free-ray
actualisation to the neutral ground term c. The representative is
existential evidence, not a separate counted output occurrence. -/
def QualifiedGroundCClass (share : Bool)
    (d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C) : Prop :=
  RayInjectiveSaturated d ∧ d.val.correct2022 ∧
    ∃ δ : DiagramOver (quotientOfRaw (ambient share)) C,
      sourceDiagramOf δ = d.val ∧
      ∃ (u : δ.PrincipalProblemSolution) (w : δ.FreeRayWitness),
        u.actualiseAt w = ScopedTerm.fromTerm w.port.vertex c

/-- Count source-diagram classes, not distinct principal solutions,
derivation schedules, output values, or a choice of raw numbering. -/
abbrev QualifiedGroundCWitness (share : Bool) :=
  { d : RayInjectiveDiagram (quotientOfRaw (ambient share)) C //
    QualifiedGroundCClass share d }

/-- The independent-variable source has an explicitly qualified
principal-output witness whose complete free-ray value is c. -/
theorem independentCanonicalQualifiedGroundC :
    QualifiedGroundCClass false
      (⟨sourceDiagramOf (diagram false), rayInjective false⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient false)) C) := by
  refine ⟨contextualDiagramRayInjectiveSaturated false,
    independentCorrect2020.2, diagram false, rfl,
    principalIndependent, cFreeRay, ?_⟩
  exact independentPrincipalActualisesC

def independentCanonicalQualifiedWitness :
    QualifiedGroundCWitness false :=
  ⟨⟨sourceDiagramOf (diagram false), rayInjective false⟩,
    independentCanonicalQualifiedGroundC⟩

/-- Every qualifying source class in the independent context is the
same diagram class, not merely an isomorphic graph of matching shape. -/
theorem independentQualifiedWitnessSubsingleton :
    ∀ x y : QualifiedGroundCWitness false, x = y := by
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  exact (globalSaturatedClassUnique false x.val x.property.1).trans
    (globalSaturatedClassUnique false y.val y.property.1).symm

/-- No saturated source class in the shared-variable context is
correct, hence none can qualify for principal ground-c output. -/
theorem sharedNoQualifiedGroundCWitness :
    ¬ Nonempty (QualifiedGroundCWitness true) := by
  rintro ⟨w⟩
  exact sharedHasNoCorrectSaturatedSourceDiagram
    ⟨w.val, w.property.1, w.property.2.1⟩

/-- Contrast with Track B's two-class ground-a fibre: the selected
Track D source quotient carries exactly one qualified class for the
independent context and none for the shared context. -/
theorem qualifiedGroundCClassCountContrast :
    (∃ x : QualifiedGroundCWitness false,
      ∀ z : QualifiedGroundCWitness false, z = x) ∧
      ¬ Nonempty (QualifiedGroundCWitness true) := by
  constructor
  · refine ⟨independentCanonicalQualifiedWitness, ?_⟩
    intro z
    exact independentQualifiedWitnessSubsingleton _ _
  · exact sharedNoQualifiedGroundCWitness

/-- A predicate computed only from independently standardized port
shapes cannot decide whether this candidate *qualified principal
ground-c witness carrier* is inhabited in the fixed ground test.
The observation, like its index quotient, is stated explicitly. -/
theorem qualifiedGroundCObservationCannotFactorThroughPortwiseShape :
    ¬ ∃ predict : Star σ 3 → Prop,
      ∀ share : Bool,
        (Nonempty (QualifiedGroundCWitness share) ↔
          predict (lossyPortwiseShape (centre share))) := by
  rintro ⟨predict, hpredict⟩
  have hIndependent :
      predict (lossyPortwiseShape (centre false)) :=
    (hpredict false).mp ⟨independentCanonicalQualifiedWitness⟩
  have hShared : predict (lossyPortwiseShape (centre true)) := by
    rw [sourceCentresHaveSameLossyPortwiseShape]
    exact hIndependent
  exact sharedNoQualifiedGroundCWitness ((hpredict true).mpr hShared)


/-!
## Robustness under witness indexing choices

Eng–Seiller 2022 Definition 2.27 prints actualised correct saturated
diagrams as an execution family and then discusses counting multiple
identical output stars. The text does NOT itself select an arbitrary
source-class / schedule-history equivalence, so the following results
quantify over alternative index carriers rather than equating one with
the paper's Ex.

There are two directions of change:

* **Collapse**: a surjection from qualified source diagram classes onto
  indices identifies witnesses (including, perhaps, equal residuals).
  The independent side still has exactly one index and the shared side
  has none, provided no new non-source witnesses were added.
* **Refinement**: a surjection from putative history indices onto
  qualified source classes permits several histories per diagram.
  Exact cardinality one is not preserved, but the nonempty/empty
  distinction is preserved if every qualified class is realised.

Neither direction changes the admissible diagram *domain*. That remains
the independent 2020-vs-2022 source gate, not a quotient issue.
-/

/-- Every surjective collapse of the qualified source-class carrier
retains the one-versus-zero index census. It does not assume a
particular equality of actualised output values. -/
theorem collapsedQualifiedIndicesOneVersusZero
    (I : Bool → Type)
    (indexOf : ∀ share, QualifiedGroundCWitness share → I share)
    (honto : ∀ share, Function.Surjective (indexOf share)) :
    (Nonempty (I false) ∧ ∀ x y : I false, x = y) ∧
      ¬ Nonempty (I true) := by
  constructor
  · constructor
    · exact ⟨indexOf false independentCanonicalQualifiedWitness⟩
    · intro x y
      obtain ⟨wx, hx⟩ := honto false x
      obtain ⟨wy, hy⟩ := honto false y
      calc
        x = indexOf false wx := hx.symm
        _ = indexOf false wy := congrArg (indexOf false)
          (independentQualifiedWitnessSubsingleton wx wy)
        _ = y := hy
  · rintro ⟨y⟩
    obtain ⟨w, _⟩ := honto true y
    exact sharedNoQualifiedGroundCWitness ⟨w⟩

/-- A history-index refinement can split the one independent source
class into multiple histories, so only the *inhabitation* contrast is
claimed. A total map alone proves no fake shared-side histories;
surjectivity ensures the independent canonical class is represented. -/
theorem refinedQualifiedIndicesNonemptyVersusEmpty
    (I : Bool → Type)
    (sourceClassOf : ∀ share, I share → QualifiedGroundCWitness share)
    (honto : ∀ share, Function.Surjective (sourceClassOf share)) :
    Nonempty (I false) ∧ ¬ Nonempty (I true) := by
  constructor
  · obtain ⟨i, _⟩ :=
      honto false independentCanonicalQualifiedWitness
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact sharedNoQualifiedGroundCWitness
      ⟨sourceClassOf true i⟩

/-- The already-checked lossiness is not repaired by any surjective
identification of qualified diagram indices. This is conditional on
the selected source-domain carrier; it is not a published Ex theorem. -/
theorem collapsedIndicesStillNotPortwisePredictable
    (I : Bool → Type)
    (indexOf : ∀ share, QualifiedGroundCWitness share → I share)
    (honto : ∀ share, Function.Surjective (indexOf share)) :
    ¬ ∃ predict : Star σ 3 → Prop,
      ∀ share : Bool,
        (Nonempty (I share) ↔
          predict (lossyPortwiseShape (centre share))) := by
  intro h
  obtain ⟨predict, hpredict⟩ := h
  have hs := collapsedQualifiedIndicesOneVersusZero I indexOf honto
  have hIndependent :
      predict (lossyPortwiseShape (centre false)) :=
    (hpredict false).mp hs.1.1
  have hShared : predict (lossyPortwiseShape (centre true)) := by
    rw [sourceCentresHaveSameLossyPortwiseShape]
    exact hIndependent
  exact hs.2 ((hpredict true).mpr hShared)

/-- Conversely, even a surjective history refinement cannot make
lossy per-ray shapes sufficient for successful-witness *existence*.
History multiplicity may change the exact-one test, not existence. -/
theorem refinedIndicesStillNotPortwisePredictable
    (I : Bool → Type)
    (sourceClassOf : ∀ share, I share → QualifiedGroundCWitness share)
    (honto : ∀ share, Function.Surjective (sourceClassOf share)) :
    ¬ ∃ predict : Star σ 3 → Prop,
      ∀ share : Bool,
        (Nonempty (I share) ↔
          predict (lossyPortwiseShape (centre share))) := by
  rintro ⟨predict, hpredict⟩
  have hs := refinedQualifiedIndicesNonemptyVersusEmpty I sourceClassOf honto
  have hIndependent :
      predict (lossyPortwiseShape (centre false)) :=
    (hpredict false).mp hs.1
  have hShared : predict (lossyPortwiseShape (centre true)) := by
    rw [sourceCentresHaveSameLossyPortwiseShape]
    exact hIndependent
  exact hs.2 ((hpredict true).mpr hShared)


/-!
## Global saturation and census in the 2022 template-simple fragment

A source-diagram quotient class is admitted when SOME actual raw
alpha-presentation has template-simple links. This avoids silently
asserting representative independence, which is not a generic source
lemma. In the fixed p/q test, every such presentation has already been
proved ray-injective. Therefore the previous source-global extension
and saturation machinery applies to every admitted class.

This is a theorem about the literal template-simple *fragment* of
Eng–Seiller 2022 Definition 2.16. It is not a proof that the published
execution Ex uses this class quotient or that arbitrary 2022 diagrams
inherit the specific p/q simplification.
-/

/-- Explicit representative-based admission to the source-quotient
carrier of template-simple diagrams for the fixed contextual test. -/
def ContextualTemplateSimpleClass (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) : Prop :=
  ∃ ε : DiagramOver (quotientOfRaw (ambient share)) C,
    sourceDiagramOf ε = d ∧
      TemplateSimpleRayLinks ε.diagram.presentation

/-- Saturation against ALL connected template-simple diagram classes,
not against a supplied finite set of graph candidates. -/
def ContextualTemplateSimpleSaturated (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) : Prop :=
  ContextualTemplateSimpleClass share d ∧
    ∀ e : SourceDiagram (quotientOfRaw (ambient share)) C,
      ContextualTemplateSimpleClass share e →
      SourceExtension d e → SourceExtension e d

/-- The complete two-edge p/q diagram is saturated even in the
template-simple source class domain: any admitted extension is
ray-injective here, and is closed by the earlier global proof. -/
theorem canonicalContextualTemplateSimpleSaturated (share : Bool) :
    ContextualTemplateSimpleSaturated share
      (sourceDiagramOf (diagram share)) := by
  constructor
  · exact ⟨diagram share, rfl, canonicalTemplateSimpleRayLinks share⟩
  · intro d hd hext
    obtain ⟨ε, hε, ht⟩ := hd
    have hi : DiagramRayInjective ε :=
      contextualTemplateSimpleImpliesRayInjective share ε ht
    have hforward : RayInjectiveExtension
        (⟨sourceDiagramOf (diagram share), rayInjective share⟩ :
          RayInjectiveDiagram (quotientOfRaw (ambient share)) C)
        (⟨sourceDiagramOf ε, hi⟩ :
          RayInjectiveDiagram (quotientOfRaw (ambient share)) C) := by
      change SourceExtension (sourceDiagramOf (diagram share))
        (sourceDiagramOf ε)
      rw [hε]
      exact hext
    have hback := (contextualDiagramRayInjectiveSaturated share)
      (⟨sourceDiagramOf ε, hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (ambient share)) C) hforward
    change SourceExtension (sourceDiagramOf ε)
      (sourceDiagramOf (diagram share)) at hback
    rwa [hε] at hback

/-- Every globally saturated template-simple source diagram class is
the canonical two-edge class. No bound on the tested graph's number
of vertices or edges is imposed as an experimental premise. -/
theorem allContextualTemplateSaturatedClassesAreCanonical (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share d) :
    d = sourceDiagramOf (diagram share) := by
  obtain ⟨ε, hε, ht⟩ := hs.1
  have hi : DiagramRayInjective ε :=
    contextualTemplateSimpleImpliesRayInjective share ε ht
  have hforward : SourceExtension (sourceDiagramOf ε)
      (sourceDiagramOf (diagram share)) :=
    arbitraryRayInjectiveSourceExtendsToCandidate share
      (sourceDiagramOf ε) hi
  have hcover : SourceExtension d
      (sourceDiagramOf (diagram share)) := by
    rw [← hε]
    exact hforward
  have hreverse : SourceExtension
      (sourceDiagramOf (diagram share)) d :=
    hs.2 (sourceDiagramOf (diagram share))
      ⟨diagram share, rfl, canonicalTemplateSimpleRayLinks share⟩
      hcover
  have hreverseRep : SourceExtension
      (sourceDiagramOf (diagram share)) (sourceDiagramOf ε) := by
    rw [hε]
    exact hreverse
  exact hε.symm.trans (candidateExtensionIsEqual share ε hi hreverseRep)

/-- The entire saturated class census in this chosen template-simple
domain is one precise source-labelled diagram class. -/
theorem contextualTemplateSaturatedIffCanonical (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) :
    ContextualTemplateSimpleSaturated share d ↔
      d = sourceDiagramOf (diagram share) := by
  constructor
  · exact allContextualTemplateSaturatedClassesAreCanonical share d
  · intro heq
    rw [heq]
    exact canonicalContextualTemplateSimpleSaturated share

/-- Correct saturated classes exist on the independent-variable side
also under the literal template-simple diagram admission rule. -/
theorem independentTemplateSimpleHasCorrectSaturatedClass :
    ∃ d : SourceDiagram (quotientOfRaw (ambient false)) C,
      ContextualTemplateSimpleSaturated false d ∧ d.correct2022 := by
  exact ⟨sourceDiagramOf (diagram false),
    canonicalContextualTemplateSimpleSaturated false,
    independentCorrect2020.2⟩

/-- The shared-variable side has no correct saturated class in the
template-simple fragment, since every saturated class is canonical
and its two ground equations are inconsistent. -/
theorem sharedTemplateSimpleHasNoCorrectSaturatedClass :
    ¬ ∃ d : SourceDiagram (quotientOfRaw (ambient true)) C,
      ContextualTemplateSimpleSaturated true d ∧ d.correct2022 := by
  rintro ⟨d, hs, hc⟩
  have hcanon := allContextualTemplateSaturatedClassesAreCanonical true d hs
  rw [hcanon] at hc
  exact sharedNotCorrect2022 hc


/-!
## Principal ground-c output under template-simple global saturation

This is a stronger chosen source-calibration carrier than the preceding
ray-injective one: its admitted classes must be saturated against the
literal template-simple diagram fragment. A qualified class must also
be correct and have an actual principal/free-ray witness of ground c.

Existence of this *chosen* output-indexed carrier is meaningful before
its identification with the full published 2022 execution family.
-/

/-- Restrict 2022-style saturated diagram classes to the source-checked
principal residual c, without counting alternative principal solutions
or raw presentations as distinct output indices. -/
def TemplateQualifiedGroundCClass (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) : Prop :=
  ContextualTemplateSimpleSaturated share d ∧ d.correct2022 ∧
    ∃ δ : DiagramOver (quotientOfRaw (ambient share)) C,
      sourceDiagramOf δ = d ∧
      ∃ (u : δ.PrincipalProblemSolution) (w : δ.FreeRayWitness),
        u.actualiseAt w = ScopedTerm.fromTerm w.port.vertex c

/-- The independent-variable complete diagram is qualified even in
the template-simple source domain. Its output is the actual free c-ray
under the explicitly proved principal whole-equation solution. -/
theorem independentTemplateQualifiedGroundC :
    TemplateQualifiedGroundCClass false
      (sourceDiagramOf (diagram false)) := by
  have h := independentCanonicalQualifiedGroundC
  exact ⟨canonicalContextualTemplateSimpleSaturated false,
    h.2.1, h.2.2⟩

/-- Exactly one source diagram class can have the template-simple,
globally saturated, principal ground-c qualification on the
independent side; this census ranges over all source diagram classes. -/
theorem independentTemplateQualifiedExactlyOne :
    ∃ d : SourceDiagram (quotientOfRaw (ambient false)) C,
      TemplateQualifiedGroundCClass false d ∧
      ∀ e : SourceDiagram (quotientOfRaw (ambient false)) C,
        TemplateQualifiedGroundCClass false e → e = d := by
  refine ⟨sourceDiagramOf (diagram false),
    independentTemplateQualifiedGroundC, ?_⟩
  intro e he
  exact allContextualTemplateSaturatedClassesAreCanonical false e he.1

/-- No shared-variable source class can qualify under the
template-simple 2022-style diagram admissibility and saturation
predicate: the unique saturated class has inconsistent p/q equations. -/
theorem sharedTemplateQualifiedGroundCEmpty :
    ¬ ∃ d : SourceDiagram (quotientOfRaw (ambient true)) C,
      TemplateQualifiedGroundCClass true d := by
  rintro ⟨d, hd⟩
  have hcanon := allContextualTemplateSaturatedClassesAreCanonical true d hd.1
  have hcorrect := hd.2.1
  rw [hcanon] at hcorrect
  exact sharedNotCorrect2022 hcorrect

/-- Explicit non-factorization for a principal-output-qualified
template-simple SOURCE observation, not published 2022 Ex or ⊥₁. -/
theorem templateQualifiedGroundCNotPredictableFromPortwiseShape :
    ¬ ∃ predict : Star σ 3 → Prop,
      ∀ share : Bool,
        ((∃ d : SourceDiagram (quotientOfRaw (ambient share)) C,
              TemplateQualifiedGroundCClass share d) ↔
          predict (lossyPortwiseShape (centre share))) := by
  rintro ⟨predict, hpredict⟩
  have hIndependent :
      predict (lossyPortwiseShape (centre false)) :=
    (hpredict false).mp
      ⟨sourceDiagramOf (diagram false), independentTemplateQualifiedGroundC⟩
  have hShared : predict (lossyPortwiseShape (centre true)) := by
    rw [sourceCentresHaveSameLossyPortwiseShape]
    exact hIndependent
  exact sharedTemplateQualifiedGroundCEmpty
    ((hpredict true).mpr hShared)


/-!
## No repeated source-template occurrences in saturated p/q diagrams

The paper's literal ray-index convention labels a ray by its source
template and port position, whereas our source-calibrated actualisation
carrier labels it by a graph-vertex occurrence and port position.
For general diagrams the projection can collapse distinct free rays.
Here we can derive a special-case *injectivity* result from the
already checked global saturated source-class census.

This concerns *all* raw representatives of template-simple saturated
source diagram classes, not only the displayed canonical presentation.
It does not claim that the literal 2022 and occurrence-indexed
definitions are interchangeable in unrestricted constellations.
-/

/-- Every representative of a globally saturated template-simple p/q
source class has injective source-template labels on diagram vertices.
The conclusion is about actual diagram occurrences, without
choosing a canonical vertex enumeration. -/
theorem saturatedTemplateSourceVertexLabelsInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share (sourceDiagramOf ε)) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  have hclass : sourceDiagramOf ε = sourceDiagramOf (diagram share) :=
    allContextualTemplateSaturatedClassesAreCanonical share
      (sourceDiagramOf ε) hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIso ε (diagram share)) :=
    Quotient.exact hclass
  intro u v heq
  have hu : ε.diagram.presentation.map.vertex u =
      (h.vertex.forward u).val := h.starLabel u
  have hv : ε.diagram.presentation.map.vertex v =
      (h.vertex.forward v).val := h.starLabel v
  have hforward : h.vertex.forward u = h.vertex.forward v := by
    apply Fin.ext
    exact hu.symm.trans (heq.trans hv)
  have hback := congrArg h.vertex.backward hforward
  exact (h.vertex.leftInv u).symm.trans
    (hback.trans (h.vertex.leftInv v))

/-- The occurrence-port to literal source-template-port projection
is injective on ALL rays of any saturated template-simple diagram in
this fixture. In particular no repeated-template free-ray occurrence
can be conflated by the 2022-style IdRays indexing here. -/
theorem saturatedTemplatePortProjectionInjective (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share (sourceDiagramOf ε)) :
    Function.Injective ε.diagram.presentation.mapTemplatePort := by
  intro p q heq
  rcases p with ⟨vp, jp⟩
  rcases q with ⟨vq, jq⟩
  have hlabel : ε.diagram.presentation.map.vertex vp =
      ε.diagram.presentation.map.vertex vq :=
    congrArg TemplateRayPort.starIndex heq
  have hpos : jp = jq := congrArg TemplateRayPort.position heq
  have hv := saturatedTemplateSourceVertexLabelsInjective share ε hs hlabel
  cases hv
  cases hpos
  rfl


/-!
## Every saturated representative has the same ground-c actualisation

This closes the representative-change issue *for the p/q fixture*:
arbitrary vertex and edge reindexing, edge reversal and bijective raw
alpha presentations cannot change the source value of any free ray in
a globally saturated template-simple diagram.

The result follows from the source quotient's labelled isomorphism,
uniqueness of the canonical free port and the raw-presentation lemma
saying the centre's third ray is always the ground neutral c.
-/

/-- In EVERY representative of a globally saturated template-simple
p/q source diagram, each actual free-ray witness denotes the ground
neutral c ray. This uses source isomorphism and an explicit raw-alpha
representative lemma; it is not a choice of principal MGU or a 2022 Ex
definition. -/
theorem saturatedTemplateEveryFreeRayValueIsC (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share (sourceDiagramOf ε))
    (w : ε.FreeRayWitness) :
    w.ray.value = c := by
  have hclass : sourceDiagramOf ε = sourceDiagramOf (diagram share) :=
    allContextualTemplateSaturatedClassesAreCanonical share
      (sourceDiagramOf ε) hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIso ε (diagram share)) :=
    Quotient.exact hclass
  have hfree : FreePort (diagram share)
      (mapRayPort h.vertex w.port) :=
    (freePort_iso_iff h w.port).mp w.free
  have hcanon : mapRayPort h.vertex w.port =
      (⟨(0 : Fin 3), 2⟩ :
        RayPort (diagram share).diagram.presentation.graph) :=
    onlyCFree share (mapRayPort h.vertex w.port) hfree
  have hv : h.vertex.forward w.port.vertex = (0 : Fin 3) := by
    exact congrArg RayPort.vertex hcanon
  have hpos : w.port.position = 2 := by
    have hx := congrArg RayPort.position hcanon
    exact hx
  have hlabel : ε.diagram.presentation.map.vertex w.port.vertex = 0 := by
    have hh := h.starLabel w.port.vertex
    change ε.diagram.presentation.map.vertex w.port.vertex =
      (h.vertex.forward w.port.vertex).val at hh
    rw [hv] at hh
    exact hh
  have hrpos : w.ray.index.val = 2 :=
    w.position_eq.trans hpos
  let r : IndexedRay ε.raw 0 := hlabel ▸ w.ray
  have hindex : r.index.val = 2 := by
    change (hlabel ▸ w.ray).index.val = 2
    rw [positionAfterCast ε.raw hlabel w.ray]
    exact hrpos
  have hvalue : r.value = w.ray.value := by
    change (hlabel ▸ w.ray).value = w.ray.value
    exact valueAfterCast ε.raw hlabel w.ray
  exact hvalue.symm.trans (anyPresentationC share ε r hindex)

/-- Source Definition 2.23's actualisation of ANY principal whole-
equation solution in ANY saturated template-simple representative is
the unchanged ground c term, scoped at that representative's free
vertex. In the shared-variable ambient there can be no such principal
solution; in the independent ambient the statement is nonvacuous. -/
theorem saturatedTemplateEveryPrincipalActualisesC (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share (sourceDiagramOf ε))
    (u : ε.PrincipalProblemSolution) (w : ε.FreeRayWitness) :
    u.actualiseAt w = ScopedTerm.fromTerm w.port.vertex c := by
  have hc := saturatedTemplateEveryFreeRayValueIsC share ε hs w
  change ScopedTerm.subst u.substitution
    (ScopedTerm.fromTerm w.port.vertex w.ray.value) =
    ScopedTerm.fromTerm w.port.vertex c
  rw [hc]
  simp [c, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

/-- Every template-simple saturated p/q source diagram presentation
has *exactly one free source occurrence port*. The isomorphism to the
canonical three-vertex diagram transports all free ports bijectively;
the inverse image of its unique c port supplies the witness. -/
theorem saturatedTemplateFreePortIndexUnique (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share (sourceDiagramOf ε)) :
    ∃ p : {p : RayPort ε.diagram.presentation.graph // FreePort ε p},
      ∀ q : {p : RayPort ε.diagram.presentation.graph // FreePort ε p},
        q = p := by
  have hclass : sourceDiagramOf ε = sourceDiagramOf (diagram share) :=
    allContextualTemplateSaturatedClassesAreCanonical share
      (sourceDiagramOf ε) hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIso ε (diagram share)) :=
    Quotient.exact hclass
  let root : RayPort ε.diagram.presentation.graph :=
    mapRayPort h.vertex.symm ⟨(0 : Fin 3), 2⟩
  have hfree : FreePort ε root :=
    (freePort_iso_iff h.symm _).mp (freeC share)
  refine ⟨⟨root, hfree⟩, ?_⟩
  intro q
  apply Subtype.ext
  have hfreeCanonical : FreePort (diagram share)
      (mapRayPort h.vertex q.val) :=
    (freePort_iso_iff h q.val).mp q.property
  have hcanon : mapRayPort h.vertex q.val =
      (⟨(0 : Fin 3), 2⟩ :
        RayPort (diagram share).diagram.presentation.graph) :=
    onlyCFree share (mapRayPort h.vertex q.val) hfreeCanonical
  have hback := congrArg (mapRayPort h.vertex.symm) hcanon
  simpa only [mapRayPort_symm] using hback


/-!
## Complete fixed-context execution-candidate certificate

This packages exactly what the original 2022 execution recipe needs
*before* selecting its output-occurrence identity: a census of all
correct saturated source diagram classes, the cardinality of the
free-ray index family at every representative, and all possible
principal actualisation values.

The remaining problem is a *correspondence* between this proven
source-calibrated reconstruction and the paper's printed Ex, not an
unproved combinatorial search or an MGU-choice assumption.
-/

/-- Comprehensive source-level certificate for the two fixed
contextual tests, over ALL connected template-simple diagram classes.

Independent ambient: exactly one saturated class; it is correct;
every representative has precisely one free occurrence ray and every
principal unifier actualises that ray to neutral ground c.

Shared ambient: NO globally saturated template-simple class is
correct. This statement does not itself define the published Ex
operator nor prove published orthogonality. -/
theorem completeContextualTemplateExecutionCertificate :
    (∃ d : SourceDiagram (quotientOfRaw (ambient false)) C,
      ContextualTemplateSimpleSaturated false d ∧
      d.correct2022 ∧
      (∀ e : SourceDiagram (quotientOfRaw (ambient false)) C,
        ContextualTemplateSimpleSaturated false e → e = d) ∧
      (∀ ε : DiagramOver (quotientOfRaw (ambient false)) C,
        sourceDiagramOf ε = d →
        (∃ p : {p : RayPort ε.diagram.presentation.graph // FreePort ε p},
          ∀ q : {p : RayPort ε.diagram.presentation.graph // FreePort ε p},
            q = p) ∧
        ∀ (u : ε.PrincipalProblemSolution) (w : ε.FreeRayWitness),
          u.actualiseAt w = ScopedTerm.fromTerm w.port.vertex c)) ∧
    (∀ d : SourceDiagram (quotientOfRaw (ambient true)) C,
      ContextualTemplateSimpleSaturated true d → ¬ d.correct2022) := by
  constructor
  · refine ⟨sourceDiagramOf (diagram false),
      canonicalContextualTemplateSimpleSaturated false,
      independentCorrect2020.2, ?_, ?_⟩
    · intro e he
      exact allContextualTemplateSaturatedClassesAreCanonical false e he
    · intro ε he
      have hs : ContextualTemplateSimpleSaturated false
          (sourceDiagramOf ε) := by
        rw [he]
        exact canonicalContextualTemplateSimpleSaturated false
      exact ⟨saturatedTemplateFreePortIndexUnique false ε hs,
        saturatedTemplateEveryPrincipalActualisesC false ε hs⟩
  · intro d hs hc
    have hclass :=
      allContextualTemplateSaturatedClassesAreCanonical true d hs
    rw [hclass] at hc
    exact sharedNotCorrect2022 hc


/-!
## Literal 2022 template-indexed free rays versus occurrence-free ports

Definition 2.16 of Eng–Seiller 2022 writes ray-link vertices as
(source template, ray position), and Notation 2.18 identifies free
rays with isolated vertices of that graph. This is NOT generally
the same as an occurrence port (graph vertex, ray position).

The following literal-inspired free-index predicate uses the
actual template-port endpoints of every source edge; its
available-index clause comes from an actual existing occurrence.
It does not silently define an output quotient or select an MGU.
-/

/-- Source-template-indexed ray, available at some occurrence
but untouched by every source edge at the template-ray level.
This is the *literal graph-isolation* reconstruction of 2022
Notation 2.18, distinct from occurrence-level FreePort. -/
def LiteralTemplateFreeIndex (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (t : TemplateRayPort) : Prop :=
  (∃ p : RayPort ε.diagram.presentation.graph,
      PortAvailable ε p ∧
        ε.diagram.presentation.mapTemplatePort p = t) ∧
    ¬ ∃ e : Fin ε.diagram.presentation.graph.edgeCount,
        ε.diagram.presentation.leftTemplatePort e = t ∨
        ε.diagram.presentation.rightTemplatePort e = t

/-- Whenever occurrence-to-template ray-port projection is
injective, literal template-level graph isolation is equivalent
to existence of a genuinely free occurrence with that index.
In general this implication FAILS without injectivity (as the
repeated-template cases in Track B demonstrate). -/
theorem literalTemplateFreeIffOccurrenceFree
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hinj : Function.Injective
      ε.diagram.presentation.mapTemplatePort)
    (t : TemplateRayPort) :
    LiteralTemplateFreeIndex share ε t ↔
      ∃ p : RayPort ε.diagram.presentation.graph,
        FreePort ε p ∧
          ε.diagram.presentation.mapTemplatePort p = t := by
  constructor
  · rintro ⟨⟨p, hp, hpt⟩, hnot⟩
    refine ⟨p, ⟨hp, ?_⟩, hpt⟩
    rintro ⟨e, he⟩
    apply hnot
    refine ⟨e, ?_⟩
    rcases he with hl | hr
    · left
      change ε.diagram.presentation.mapTemplatePort
        (ε.diagram.presentation.leftPort e) = t
      exact (congrArg ε.diagram.presentation.mapTemplatePort hl).trans hpt
    · right
      change ε.diagram.presentation.mapTemplatePort
        (ε.diagram.presentation.rightPort e) = t
      exact (congrArg ε.diagram.presentation.mapTemplatePort hr).trans hpt
  · rintro ⟨p, hp, hpt⟩
    refine ⟨⟨p, hp.1, hpt⟩, ?_⟩
    rintro ⟨e, he⟩
    apply hp.2
    refine ⟨e, ?_⟩
    rcases he with hl | hr
    · left
      apply hinj
      exact hl.trans hpt.symm
    · right
      apply hinj
      exact hr.trans hpt.symm

/-- For ALL saturated template-simple p/q source diagrams, the
paper's literal template-indexed free(δ) predicate and the
occurrence-indexed source-calibration FreePort have the same indices
after forgetting occurrence identity. This has no repeated-template
hypothesis: injectivity was derived from the global class census. -/
theorem saturatedLiteralTemplateFreeIffOccurrenceFree
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share
      (sourceDiagramOf ε)) (t : TemplateRayPort) :
    LiteralTemplateFreeIndex share ε t ↔
      ∃ p : RayPort ε.diagram.presentation.graph,
        FreePort ε p ∧
          ε.diagram.presentation.mapTemplatePort p = t :=
  literalTemplateFreeIffOccurrenceFree share ε
    (saturatedTemplatePortProjectionInjective share ε hs) t


/-- The 2022-literal template-indexed free-ray carrier for each
saturated contextual representative has *exactly one* member.
This is not postulated from the canonical diagram: the theorem uses
the global saturated class census, injectivity of source-template
projection, and the genuinely singleton occurrence-free index. -/
theorem saturatedLiteralTemplateFreeIndexUnique
    (share : Bool)
    (ε : DiagramOver (quotientOfRaw (ambient share)) C)
    (hs : ContextualTemplateSimpleSaturated share
      (sourceDiagramOf ε)) :
    ∃ t : {t : TemplateRayPort //
        LiteralTemplateFreeIndex share ε t},
      ∀ u : {t : TemplateRayPort //
        LiteralTemplateFreeIndex share ε t}, u = t := by
  obtain ⟨p, hp⟩ := saturatedTemplateFreePortIndexUnique share ε hs
  let t := ε.diagram.presentation.mapTemplatePort p.val
  have hfree : LiteralTemplateFreeIndex share ε t :=
    (saturatedLiteralTemplateFreeIffOccurrenceFree share ε hs t).mpr
      ⟨p.val, p.property, rfl⟩
  refine ⟨⟨t, hfree⟩, ?_⟩
  intro u
  obtain ⟨q, hq, hqt⟩ :=
    (saturatedLiteralTemplateFreeIffOccurrenceFree
      share ε hs u.val).mp u.property
  have hqp : (⟨q, hq⟩ :
      {p : RayPort ε.diagram.presentation.graph // FreePort ε p}) = p :=
    hp ⟨q, hq⟩
  apply Subtype.ext
  calc
    u.val = ε.diagram.presentation.mapTemplatePort q := hqt.symm
    _ = t := congrArg ε.diagram.presentation.mapTemplatePort
      (congrArg Subtype.val hqp)


/-!
## Faithful template-free-index qualification versus the existing carrier

The earlier output qualification used a *genuine free occurrence
witness*. We now define a distinct candidate that instead requires
an index isolated in the paper's literal (template, ray-position)
graph, together with a witnessed principal solution.

The following equivalence for all saturated source classes is a
substantive special-case index-descent fact: it does not identify the
full published Ex output occurrence quotient, but it proves that
the paper's printed free-ray indexing choice alone cannot change
the qualified source-class census for this contextual fixture.
-/

/-- Candidate output qualification using a literal template-indexed
free ray (ES2022 Notation 2.18), not the existing FreeRayWitness.
A source diagram class counts only once; the raw representative,
principal solution, and template free-ray index are witnesses. -/
def LiteralTemplateOutputClass (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) : Prop :=
  ContextualTemplateSimpleSaturated share d ∧ d.correct2022 ∧
    ∃ ε : DiagramOver (quotientOfRaw (ambient share)) C,
      sourceDiagramOf ε = d ∧
      ∃ (_u : ε.PrincipalProblemSolution) (t : TemplateRayPort),
        LiteralTemplateFreeIndex share ε t

/-- The literal-template-indexed execution qualification and the
occurrence-indexed principal-ground-c qualification identify the
SAME source diagram classes, for the full saturated p/q source domain.
This uses the proven index correspondence and every-principal-c
actualisation. No globally unproved output-quotient rule is assumed. -/
theorem literalTemplateOutputIffQualifiedGroundC (share : Bool)
    (d : SourceDiagram (quotientOfRaw (ambient share)) C) :
    LiteralTemplateOutputClass share d ↔
      TemplateQualifiedGroundCClass share d := by
  constructor
  · rintro ⟨hs, hc, ε, he, u, t, ht⟩
    have hse : ContextualTemplateSimpleSaturated share
        (sourceDiagramOf ε) := by
      rw [he]
      exact hs
    obtain ⟨p, hp, _⟩ :=
      (saturatedLiteralTemplateFreeIffOccurrenceFree share ε hse t).mp ht
    obtain ⟨r, hr⟩ := ε.rawRayAtAvailablePort p hp.1
    let w : ε.FreeRayWitness :=
      ⟨p, r, hr, hp⟩
    exact ⟨hs, hc, ε, he, u, w,
      saturatedTemplateEveryPrincipalActualisesC share ε hse u w⟩
  · rintro ⟨hs, hc, ε, he, u, w, _⟩
    have hse : ContextualTemplateSimpleSaturated share
        (sourceDiagramOf ε) := by
      rw [he]
      exact hs
    let t := ε.diagram.presentation.mapTemplatePort w.port
    have ht : LiteralTemplateFreeIndex share ε t :=
      (saturatedLiteralTemplateFreeIffOccurrenceFree share ε hse t).mpr
        ⟨w.port, w.free, rfl⟩
    exact ⟨hs, hc, ε, he, u, t, ht⟩

/-- Independently indexed p/q source context has exactly one
qualified diagram class even if free rays are indexed LITERALLY
by (source template, ray position) as printed in ES2022. -/
theorem independentLiteralTemplateOutputExactlyOne :
    ∃ d : SourceDiagram (quotientOfRaw (ambient false)) C,
      LiteralTemplateOutputClass false d ∧
      ∀ e : SourceDiagram (quotientOfRaw (ambient false)) C,
        LiteralTemplateOutputClass false e → e = d := by
  refine ⟨sourceDiagramOf (diagram false), ?_, ?_⟩
  · exact (literalTemplateOutputIffQualifiedGroundC false _).mpr
      independentTemplateQualifiedGroundC
  · intro e he
    exact allContextualTemplateSaturatedClassesAreCanonical false e he.1

/-- The shared-variable context has no correct saturated diagram
class even with the paper's literal template-ray free-index convention. -/
theorem sharedLiteralTemplateOutputEmpty :
    ¬ ∃ d : SourceDiagram (quotientOfRaw (ambient true)) C,
      LiteralTemplateOutputClass true d := by
  rintro ⟨d, hd⟩
  exact sharedTemplateQualifiedGroundCEmpty
    ⟨d, (literalTemplateOutputIffQualifiedGroundC true d).mp hd⟩


end TranscendentalSyntax.SourceStellar.ContextualDiagramTest
