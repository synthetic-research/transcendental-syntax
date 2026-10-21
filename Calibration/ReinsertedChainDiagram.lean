import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.DiagramAdmissibility

/-!
# The SECOND [a] route in Eng thesis §49.51 is a 3-vertex chain

The first [a] route is checked in DerivedStageDiagram. Here the
OTHER source-reported route uses two reinserted reference templates:
  P = [+g(X)]
  T = [-g(Y),+f(Y),a]
  F = [-f(+g(Z))]
with edges P:g -- T:g and T:f -- F:f.

This builds a real source-inspired two-edge DiagramOver an extended
stage-one constellation, not a claim that the source's general
hyperexecution automatically enumerates exactly these diagrams.
It uses the thesis's FULLY erased equation family (neutral g).
The separate initial subjective f-stage correctness remains open.
-/

namespace TranscendentalSyntax.SourceStellar.ReinsertedChainDiagram

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def C : Bool → Nat → Prop := fun _ _ => True

private def plusG : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)

private def minusG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => .var 0)

private def plusF : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)

private def minusFOfPlusG : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => plusG)

private def a : Term σ := .app (.plain 2) Fin.elim0

private def posGStar : Star σ 1 := fun _ => plusG
private def negGPosGStar : Star σ 2 :=
  fun i => if i.val = 0 then
    .app (.colour false 1 (Or.inr rfl)) (fun _ => plusG)
  else a
private def referenceThirdStar : Star σ 3 :=
  fun i => if i.val = 0 then minusG
    else if i.val = 1 then plusF else a
private def referenceFirstStar : Star σ 1 := fun _ => minusFOfPlusG

/-- The single extended stage-one constellation includes both
    intermediate Ψ₁ stars and the TWO reference reinsertion choices.
    This is an explicit comparison ambient, not a verified equality
    to the thesis §49.52 matchability-selected Φ' function. -/
def PiRaw : RawConstellation σ :=
  fun i =>
    if i = 0 then some ⟨1, posGStar⟩
    else if i = 1 then some ⟨2, negGPosGStar⟩
    else if i = 2 then some ⟨3, referenceThirdStar⟩
    else if i = 3 then some ⟨1, referenceFirstStar⟩
    else none

private theorem gDual : Dual C plusG minusG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun _ => .var 2), ?_⟩
  rfl

private theorem fDual : Dual C plusF minusFOfPlusG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 0 then
      Term.app (.colour false 1 (Or.inr rfl)) (fun _ => .var 2)
      else if n = 1 then .var 2 else .var n), ?_⟩
  rfl

private def sourceG : IndexedRay PiRaw 0 where
  count := 1
  star := posGStar
  found := by simp [PiRaw]
  index := 0
private def targetG : IndexedRay PiRaw 2 where
  count := 3
  star := referenceThirdStar
  found := by simp [PiRaw]
  index := 0
private def sourceF : IndexedRay PiRaw 2 where
  count := 3
  star := referenceThirdStar
  found := by simp [PiRaw]
  index := 1
private def targetF : IndexedRay PiRaw 3 where
  count := 1
  star := referenceFirstStar
  found := by simp [PiRaw]
  index := 0

private def gEdge : DependencyEdge PiRaw C where
  source := 0
  target := 2
  left := sourceG
  right := targetG
  dual := by
    simpa [IndexedRay.value, sourceG, targetG,
      posGStar, referenceThirdStar] using gDual

private def fEdge : DependencyEdge PiRaw C where
  source := 2
  target := 3
  left := sourceF
  right := targetF
  dual := by
    simpa [IndexedRay.value, sourceF, targetF,
      referenceThirdStar, referenceFirstStar] using fDual

private def graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun e => if e.val = 0 then 1 else 2

private theorem graphConnected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 3) :
        w = (0 : Fin 3) ∨ w = (1 : Fin 3) ∨ w = (2 : Fin 3) := by
      have hw := w.isLt
      change w.val < 3 at hw
      by_cases hz : w.val = 0
      · exact Or.inl (Fin.ext hz)
      · by_cases ho : w.val = 1
        · exact Or.inr (Or.inl (Fin.ext ho))
        · have ht : w.val = 2 := by omega
          exact Or.inr (Or.inr (Fin.ext ht))
    have h01 : graph.Walk (0 : Fin 3) (1 : Fin 3) :=
      .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    have h12 : graph.Walk (1 : Fin 3) (2 : Fin 3) :=
      .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    have h10 : graph.Walk (1 : Fin 3) (0 : Fin 3) :=
      .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    have h21 : graph.Walk (2 : Fin 3) (1 : Fin 3) :=
      .step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    have h02 : graph.Walk (0 : Fin 3) (2 : Fin 3) :=
      .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩)
        (by simpa [graph] using h12)
    have h20 : graph.Walk (2 : Fin 3) (0 : Fin 3) :=
      .step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩)
        (by simpa [graph] using h10)
    rcases split u with hu | hu | hu <;>
      rcases split v with hv | hv | hv
    all_goals subst u; subst v
    all_goals first
      | exact .refl _
      | exact h01
      | exact h02
      | exact h10
      | exact h12
      | exact h20
      | exact h21

private def graphMap : GraphHomomorphism PiRaw C graph where
  vertex := fun v => if v.val = 0 then 0
    else if v.val = 1 then 2 else 3
  vertexDefined := by
    intro v
    have h : v = (0 : Fin 3) ∨ v = (1 : Fin 3) ∨ v = (2 : Fin 3) := by
      have lt := v.isLt
      change v.val < 3 at lt
      by_cases hz : v.val = 0
      · exact Or.inl (Fin.ext hz)
      · by_cases ho : v.val = 1
        · exact Or.inr (Or.inl (Fin.ext ho))
        · have ht : v.val = 2 := by omega
          exact Or.inr (Or.inr (Fin.ext ht))
    rcases h with h | h | h
    all_goals (subst v; simp [Occurs, PiRaw])
  edge := fun e => if e.val = 0 then gEdge else fEdge
  preservesSource := by
    intro e
    have lt := e.isLt
    change e.val < 2 at lt
    by_cases he : e.val = 0
    · have h : e = (0 : Fin 2) := Fin.ext he
      subst e
      rfl
    · have he1 : e.val = 1 := by omega
      have h : e = (1 : Fin 2) := Fin.ext he1
      subst e
      rfl
  preservesTarget := by
    intro e
    have lt := e.isLt
    change e.val < 2 at lt
    by_cases he : e.val = 0
    · have h : e = (0 : Fin 2) := Fin.ext he
      subst e
      rfl
    · have he1 : e.val = 1 := by omega
      have h : e = (1 : Fin 2) := Fin.ext he1
      subst e
      rfl

private def presentation : DiagramPresentation PiRaw C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def presented : PresentedDiagram PiRaw C where
  presentation := presentation
  connected := graphConnected
  rayLinksSimple := simple

/-- Distinct from the two-vertex direct g-stage diagram: this one
    contains three vertices and both g and f edges. -/
def δchain : DiagramOver (quotientOfRaw PiRaw) C :=
  presentedDiagramOver presented

private def eG : Fin δchain.diagram.presentation.graph.edgeCount :=
  ⟨0, by decide⟩
private def eF : Fin δchain.diagram.presentation.graph.edgeCount :=
  ⟨1, by decide⟩

private theorem allEdgesAreGorF
    (e : Fin δchain.diagram.presentation.graph.edgeCount) :
    e = eG ∨ e = eF := by
  have lt := e.isLt
  change e.val < 2 at lt
  by_cases hz : e.val = 0
  · left
    exact Fin.ext hz
  · right
    have ho : e.val = 1 := by omega
    exact Fin.ext ho

theorem selectedPortsDistinct :
    δchain.diagram.presentation.leftPort eG ≠
      δchain.diagram.presentation.rightPort eG ∧
    δchain.diagram.presentation.leftPort eF ≠
      δchain.diagram.presentation.rightPort eF := by
  decide

theorem chainRayInjective : DiagramRayInjective δchain := by
  intro p e f he hf
  rcases allEdgesAreGorF e with hE | hE <;>
    rcases allEdgesAreGorF f with hF | hF
  · exact hE.trans hF.symm
  · subst e
    subst f
    exfalso
    have no :
        δchain.diagram.presentation.leftPort eG ≠
          δchain.diagram.presentation.leftPort eF ∧
        δchain.diagram.presentation.leftPort eG ≠
          δchain.diagram.presentation.rightPort eF ∧
        δchain.diagram.presentation.rightPort eG ≠
          δchain.diagram.presentation.leftPort eF ∧
        δchain.diagram.presentation.rightPort eG ≠
          δchain.diagram.presentation.rightPort eF := by decide
    rcases he with hl | hr <;> rcases hf with hl' | hr'
    · exact no.1 (hl.trans hl'.symm)
    · exact no.2.1 (hl.trans hr'.symm)
    · exact no.2.2.1 (hr.trans hl'.symm)
    · exact no.2.2.2 (hr.trans hr'.symm)
  · subst e
    subst f
    exfalso
    have no :
        δchain.diagram.presentation.leftPort eG ≠
          δchain.diagram.presentation.leftPort eF ∧
        δchain.diagram.presentation.leftPort eG ≠
          δchain.diagram.presentation.rightPort eF ∧
        δchain.diagram.presentation.rightPort eG ≠
          δchain.diagram.presentation.leftPort eF ∧
        δchain.diagram.presentation.rightPort eG ≠
          δchain.diagram.presentation.rightPort eF := by decide
    rcases hf with hl | hr <;> rcases he with hl' | hr'
    · exact no.1 (hl.trans hl'.symm)
    · exact no.2.1 (hl.trans hr'.symm)
    · exact no.2.2.1 (hr.trans hl'.symm)
    · exact no.2.2.2 (hr.trans hr'.symm)
  · exact hE.trans hF.symm

theorem chainIncidenceInjective :
    δchain.IncidencePortInjective :=
  δchain.incidencePortInjective_of_rayInjective chainRayInjective

theorem aFree :
    FreePort δchain ⟨(1 : Fin 3), 2⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw
      (⟨3, referenceThirdStar⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
        ∀ f : Fin δchain.diagram.presentation.graph.edgeCount,
          δchain.diagram.presentation.leftPort f ≠
            ⟨(1 : Fin 3), 2⟩ ∧
          δchain.diagram.presentation.rightPort f ≠
            ⟨(1 : Fin 3), 2⟩ := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- Exhaustively account for the chain's free-ray inventory:
    of five original ports, four are consumed by two links; only
    the neutral a at the third-reference star's port 2 remains. -/
theorem onlyFreePort
    (p : RayPort δchain.diagram.presentation.graph)
    (hp : FreePort δchain p) :
    p = ⟨(1 : Fin 3), 2⟩ := by
  rcases p with ⟨v, k⟩
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  change k < s.1 at hlt
  have split (w : Fin 3) :
      w = (0 : Fin 3) ∨ w = (1 : Fin 3) ∨ w = (2 : Fin 3) := by
    have bound := w.isLt
    change w.val < 3 at bound
    by_cases hz : w.val = 0
    · exact Or.inl (Fin.ext hz)
    · by_cases ho : w.val = 1
      · exact Or.inr (Or.inl (Fin.ext ho))
      · have ht : w.val = 2 := by omega
        exact Or.inr (Or.inr (Fin.ext ht))
  rcases split v with hv | hv | hv
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw PiRaw) 0 = some s at hs
      simp [quotientOfRaw, PiRaw] at hs
      cases hs
      rfl
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨eG, Or.inl rfl⟩
  · subst v
    have hn : s.1 = 3 := by
      change (quotientOfRaw PiRaw) 2 = some s at hs
      simp [quotientOfRaw, PiRaw] at hs
      cases hs
      rfl
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with hk | hk | hk
    · subst k
      exfalso
      apply hnot
      exact ⟨eG, Or.inr rfl⟩
    · subst k
      exfalso
      apply hnot
      exact ⟨eF, Or.inl rfl⟩
    · subst k
      rfl
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw PiRaw) 3 = some s at hs
      simp [quotientOfRaw, PiRaw] at hs
      cases hs
      rfl
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨eF, Or.inr rfl⟩

theorem uniqueFreePortIndex
    (p : {p : RayPort δchain.diagram.presentation.graph //
      FreePort δchain p}) :
    p.val = ⟨(1 : Fin 3), 2⟩ :=
  onlyFreePort p.val p.property

/-- Three occurrence-local variables U,V,W. The fully colour-erased
    graph problems are g(U)=g(V) and f(V)=f(g(W)).
    The principal normalised substitution is U=g(W), V=g(W). -/
private def erasedMGU : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x =>
    if v = (0 : Fin 3) ∧ x = 0 then
      .app (.plain 1) (fun _ => .var (2 : Fin 3) 0)
    else if v = (1 : Fin 3) ∧ x = 0 then
      .app (.plain 1) (fun _ => .var (2 : Fin 3) 0)
    else .var v x

private theorem solvesG :
    ScopedEquation.Satisfied erasedMGU
      (δchain.underlyingEquation eG) := by
  rfl

private theorem solvesF :
    ScopedEquation.Satisfied erasedMGU
      (δchain.underlyingEquation eF) := by
  rfl

private theorem everySolutionV
    (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η
      (δchain.underlyingEquation e)) :
    η (1 : Fin 3) 0 =
      ScopedTerm.app (.plain 1) (fun _ => η (2 : Fin 3) 0) := by
  have he := hη eF
  change
    ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 3) 0) =
    ScopedTerm.app (.plain 0)
      (fun _ => ScopedTerm.app (.plain 1)
        (fun _ => η (2 : Fin 3) 0)) at he
  simp only [ScopedTerm.app.injEq] at he
  exact congrFun (eq_of_heq he.2) (0 : Fin 1)

private theorem everySolutionU
    (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η
      (δchain.underlyingEquation e)) :
    η (0 : Fin 3) 0 = η (1 : Fin 3) 0 := by
  have he := hη eG
  change
    ScopedTerm.app (.plain 1) (fun _ => η (0 : Fin 3) 0) =
    ScopedTerm.app (.plain 1) (fun _ => η (1 : Fin 3) 0) at he
  simp only [ScopedTerm.app.injEq] at he
  exact congrFun (eq_of_heq he.2) (0 : Fin 1)

/-- Principal solution for the whole indexed TWO-edge family,
    with one common factoring substitution for both edge equations. -/
def principal : δchain.PrincipalProblemSolution where
  substitution := erasedMGU
  solves := by
    intro e
    rcases allEdgesAreGorF e with h | h
    · subst e; exact solvesG
    · subst e; exact solvesF
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · have hv : v = (0 : Fin 3) := h0.1
      have hx : x = 0 := h0.2
      subst v
      subst x
      change η (0 : Fin 3) 0 =
        ScopedTerm.subst η (erasedMGU (0 : Fin 3) 0)
      rw [everySolutionU η hη, everySolutionV η hη]
      rfl
    · by_cases h1 : v = (1 : Fin 3) ∧ x = 0
      · have hv : v = (1 : Fin 3) := h1.1
        have hx : x = 0 := h1.2
        subst v
        subst x
        change η (1 : Fin 3) 0 =
          ScopedTerm.subst η (erasedMGU (1 : Fin 3) 0)
        rw [everySolutionV η hη]
        rfl
      · change η v x = ScopedTerm.subst η (erasedMGU v x)
        have hμ : erasedMGU v x = ScopedTerm.var v x := by
          classical
          unfold erasedMGU
          split
          · rename_i hh
            exact False.elim (h0 hh)
          · split
            · rename_i hh
              exact False.elim (h1 hh)
            · rfl
        rw [hμ]
        rfl

theorem correct2022 : δchain.correct2022 :=
  ⟨principal.substitution, principal.solves⟩

theorem correct2020 : δchain.correct2020 :=
  ⟨⟨⟨(1 : Fin 3), 2⟩, aFree⟩, correct2022⟩

private def aFreeRay : δchain.FreeRayWitness where
  port := ⟨(1 : Fin 3), 2⟩
  ray := {
    count := 3
    star := referenceThirdStar
    found := by rfl
    index := 2
  }
  position_eq := rfl
  free := aFree

theorem actualisesToA :
    principal.actualiseAt aFreeRay =
      ScopedTerm.fromTerm (1 : Fin 3) a := by
  change ScopedTerm.subst erasedMGU
    (ScopedTerm.fromTerm (1 : Fin 3) a) =
      ScopedTerm.fromTerm (1 : Fin 3) a
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i


/-!
## The DIRECT route, now over the SAME comparison ambient PiRaw

This representation only compares two diagram shapes over one
explicitly specified extended constellation. It does NOT prove
that PiRaw is the exact Ψ ⊎ Φ' selected at a particular Eng §49.52
iteration or that these exhaust saturated source diagrams.
-/

private def minusGPlusG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => plusG)

private theorem nestedGDual : Dual C plusG minusGPlusG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 0 then
      Term.app (.colour false 1 (Or.inr rfl)) (fun _ => .var 2)
      else if n = 1 then .var 2 else .var n), ?_⟩
  rfl

private def targetDirect : IndexedRay PiRaw 1 where
  count := 2
  star := negGPosGStar
  found := by simp [PiRaw]
  index := 0

private def directEdge : DependencyEdge PiRaw C where
  source := 0
  target := 1
  left := sourceG
  right := targetDirect
  dual := by
    simpa [IndexedRay.value, sourceG, targetDirect,
      posGStar, negGPosGStar, minusGPlusG] using nestedGDual

private def directGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem directConnected : directGraph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left; exact Fin.ext h
      · right
        have bound := w.isLt
        change w.val < 2 at bound
        have one : w.val = 1 := by omega
        exact Fin.ext one
    rcases split u with hu | hu <;>
      rcases split v with hv | hv
    all_goals subst u; subst v
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _

private def directMap : GraphHomomorphism PiRaw C directGraph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have split : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · left; exact Fin.ext h
      · right
        have bound := v.isLt
        change v.val < 2 at bound
        have one : v.val = 1 := by omega
        exact Fin.ext one
    rcases split with h | h
    · subst v
      simp [Occurs, PiRaw]
    · subst v
      simp [Occurs, PiRaw]
  edge := fun _ => directEdge
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

private def directPresentation : DiagramPresentation PiRaw C :=
  ⟨directGraph, directMap⟩

private theorem directSimple : SimpleRayLinks directPresentation := by
  letI : DecidableEq (RayPort directPresentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def directPresented : PresentedDiagram PiRaw C where
  presentation := directPresentation
  connected := directConnected
  rayLinksSimple := directSimple

/-- Both δchain and δdirect are indexed source-style diagrams over
    EXACTLY THE SAME explicitly extended comparison constellation. -/
def δdirect : DiagramOver (quotientOfRaw PiRaw) C :=
  presentedDiagramOver directPresented

private def directSoleEdge :
    Fin δdirect.diagram.presentation.graph.edgeCount :=
  ⟨0, by decide⟩

theorem directRayInjective : DiagramRayInjective δdirect := by
  intro p e f _ _
  have single (x : Fin δdirect.diagram.presentation.graph.edgeCount) :
      x = directSoleEdge := by
    apply Fin.ext
    have bound := x.isLt
    change x.val < 1 at bound
    have zero : x.val = 0 := by omega
    exact zero
  exact (single e).trans (single f).symm

theorem directIncidenceInjective : δdirect.IncidencePortInjective :=
  δdirect.incidencePortInjective_of_rayInjective directRayInjective

theorem directAFree :
    FreePort δdirect ⟨(1 : Fin 2), 1⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw
      (⟨2, negGPosGStar⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
        ∀ e : Fin δdirect.diagram.presentation.graph.edgeCount,
          δdirect.diagram.presentation.leftPort e ≠
            ⟨(1 : Fin 2), 1⟩ ∧
          δdirect.diagram.presentation.rightPort e ≠
            ⟨(1 : Fin 2), 1⟩ := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- The common-ambient DIRECT diagram also has exactly one free
    original ray port: a at derived right vertex 1, position 1. -/
theorem directOnlyFreePort
    (p : RayPort δdirect.diagram.presentation.graph)
    (hp : FreePort δdirect p) :
    p = ⟨(1 : Fin 2), 1⟩ := by
  rcases p with ⟨v, k⟩
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  change k < s.1 at hlt
  have split : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases h : v.val = 0
    · exact Or.inl (Fin.ext h)
    · right
      have lt := v.isLt
      change v.val < 2 at lt
      have hv : v.val = 1 := by omega
      exact Fin.ext hv
  rcases split with hv | hv
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw PiRaw) 0 = some s at hs
      simp [quotientOfRaw, PiRaw] at hs
      cases hs
      rfl
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨directSoleEdge, Or.inl rfl⟩
  · subst v
    have hn : s.1 = 2 := by
      change (quotientOfRaw PiRaw) 1 = some s at hs
      simp [quotientOfRaw, PiRaw] at hs
      cases hs
      rfl
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk
    · subst k
      exfalso
      apply hnot
      exact ⟨directSoleEdge, Or.inr rfl⟩
    · subst k
      rfl

theorem directUniqueFreePortIndex
    (p : {p : RayPort δdirect.diagram.presentation.graph //
      FreePort δdirect p}) :
    p.val = ⟨(1 : Fin 2), 1⟩ :=
  directOnlyFreePort p.val p.property

private def directMGU : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x => if v = (0 : Fin 2) ∧ x = 0 then
    .app (.plain 1) (fun _ => .var (1 : Fin 2) 0)
  else .var v x

private theorem directMGUSolves :
    ScopedEquation.Satisfied directMGU
      (δdirect.underlyingEquation directSoleEdge) := by
  rfl

private theorem everyDirectSolution
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ∀ e, ScopedEquation.Satisfied η
      (δdirect.underlyingEquation e)) :
    η (0 : Fin 2) 0 =
      ScopedTerm.app (.plain 1)
        (fun _ => η (1 : Fin 2) 0) := by
  have h := hη directSoleEdge
  change
    ScopedTerm.app (.plain 1) (fun _ => η (0 : Fin 2) 0) =
    ScopedTerm.app (.plain 1)
      (fun _ => ScopedTerm.app (.plain 1)
        (fun _ => η (1 : Fin 2) 0)) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

/-- Principal actualisation witnesses for both graph shapes can now
    be directly compared *within the same comparison source*. -/
def directPrincipal : δdirect.PrincipalProblemSolution where
  substitution := directMGU
  solves := by
    intro e
    have h : e = directSoleEdge := by
      apply Fin.ext
      have bound := e.isLt
      change e.val < 1 at bound
      have zero : e.val = 0 := by omega
      exact zero
    subst e
    exact directMGUSolves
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
        ScopedTerm.subst η (directMGU (0 : Fin 2) 0)
      rw [everyDirectSolution η hη]
      rfl
    · change η v x = ScopedTerm.subst η (directMGU v x)
      have hμ : directMGU v x = ScopedTerm.var v x := by
        classical
        unfold directMGU
        split
        · rename_i hh
          exact False.elim (h hh)
        · rfl
      rw [hμ]
      rfl

theorem directCorrect2020 : δdirect.correct2020 :=
  ⟨⟨⟨(1 : Fin 2), 1⟩, directAFree⟩,
    ⟨directPrincipal.substitution, directPrincipal.solves⟩⟩

theorem directCorrect2022 : δdirect.correct2022 :=
  directCorrect2020.2

private def directAFreeRay : δdirect.FreeRayWitness where
  port := ⟨(1 : Fin 2), 1⟩
  ray := {
    count := 2
    star := negGPosGStar
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := directAFree

theorem directActualisesToA :
    directPrincipal.actualiseAt directAFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) a := by
  change ScopedTerm.subst directMGU
    (ScopedTerm.fromTerm (1 : Fin 2) a) =
      ScopedTerm.fromTerm (1 : Fin 2) a
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

/-- The two source-style diagrams are genuinely different graphs:
    they have different vertex AND edge counts. These equalities
    are not a theorem enumerating all source quotient classes. -/
theorem distinctGraphShapes :
    δdirect.diagram.presentation.graph.vertexCount ≠
      δchain.diagram.presentation.graph.vertexCount ∧
    δdirect.diagram.presentation.graph.edgeCount ≠
      δchain.diagram.presentation.graph.edgeCount := by
  decide

/-- A source-diagram isomorphism needs an edge-index bijection.
    There cannot be a bijection from the single direct edge to the
    two distinct chain edges. This is stronger than raw term outputs. -/
theorem noDiagramIso : ¬ Nonempty (DiagramOverIsomorphism δdirect δchain) := by
  rintro ⟨h⟩
  let x := h.edge.backward eG
  let y := h.edge.backward eF
  have hx := x.isLt
  have hy := y.isLt
  change x.val < 1 at hx
  change y.val < 1 at hy
  have hxy : x = y := Fin.ext (by omega)
  have hmap := congrArg h.edge.forward hxy
  change h.edge.forward
      (h.edge.backward eG) =
    h.edge.forward
      (h.edge.backward eF)
    at hmap
  rw [h.edge.rightInv, h.edge.rightInv] at hmap
  exact (by decide : eG ≠ eF) hmap

/-- The two correct output-producing routes are DISTINGUISHED even
    by the full existing alpha-renaming/undirected-graph-isomorphism
    source quotient. This still does NOT prove that §49.52 selects
    exactly these two diagrams at the correct iteration. -/
theorem distinctSourceDiagramClasses :
    sourceDiagramOf δdirect ≠ sourceDiagramOf δchain := by
  intro heq
  have hrel : Nonempty (DiagramOverIsomorphism δdirect δchain) := by
    exact Quotient.exact heq
  exact noDiagramIso hrel

end TranscendentalSyntax.SourceStellar.ReinsertedChainDiagram
