import TranscendentalSyntax.Correctness
import TranscendentalSyntax.RayInjectivity
import TranscendentalSyntax.Actualisation

/-!
# Track B1.0 — A source-level repeated-output calibration

Ground specialization of Eng's thesis §52.3:
  [a, +c] + [-c] + [-c]

The two negative source *indices* are distinct even though their stars
have the same value. Each one-edge diagram yields the same actualised
ground singleton [a], but the diagram classes differ because source
labels are preserved by the source quotient.

This file proves a local two-candidate separation. It does NOT assert
that these two diagrams exhaust CSatDiags or construct unbounded Ex.
The source's choice of output carrier is intentionally left open.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ f => f = 0

private def a : Term σ := .app (.plain 1) Fin.elim0
private def plus : Term σ := .app (.colour true 0 rfl) Fin.elim0
private def minus : Term σ := .app (.colour false 0 rfl) Fin.elim0

private def centre : Star σ 2 :=
  fun i => if i.val = 0 then a else plus

private def negative : Star σ 1 := fun _ => minus

/-- Source indices 1 and 2 are separate occurrences of the same star. -/
private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨2, centre⟩
    else if i = 1 ∨ i = 2 then some ⟨1, negative⟩
    else none

private theorem opposite : Dual C plus minus := by
  refine ⟨Or.inl rfl, Or.inl rfl, (fun x => .var x), ?_⟩
  dsimp [plus, minus, Term.rename, Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 0 rfl : Head σ))
  funext i
  exact Fin.elim0 i

private def positiveAt : IndexedRay Φ 0 where
  count := 2
  star := centre
  found := by simp [Φ]
  index := 1

private def negativeAtOne : IndexedRay Φ 1 where
  count := 1
  star := negative
  found := by simp [Φ]
  index := 0

private def negativeAtTwo : IndexedRay Φ 2 where
  count := 1
  star := negative
  found := by simp [Φ]
  index := 0

private def link (first : Bool) : DependencyEdge Φ C :=
  if first then
    { source := 0
      target := 1
      left := positiveAt
      right := negativeAtOne
      dual := by
        simpa [IndexedRay.value, positiveAt, negativeAtOne,
          centre, negative] using opposite }
  else
    { source := 0
      target := 2
      left := positiveAt
      right := negativeAtTwo
      dual := by
        simpa [IndexedRay.value, positiveAt, negativeAtTwo,
          centre, negative] using opposite }

private def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · exact Or.inl (Fin.ext h)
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

private def graphMap (first : Bool) : GraphHomomorphism Φ C graph where
  vertex := fun v => if v.val = 0 then 0 else if first then 1 else 2
  vertexDefined := by
    intro v
    have hv : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · exact Or.inl (Fin.ext h)
      · right
        have bound := v.isLt
        change v.val < 2 at bound
        have one : v.val = 1 := by omega
        exact Fin.ext one
    rcases hv with hv | hv
    · subst v
      simp [Occurs, Φ]
    · subst v
      cases first <;> simp [Occurs, Φ]
  edge := fun _ => link first
  preservesSource := by
    intro e
    cases first <;> rfl
  preservesTarget := by
    intro e
    cases first <;> rfl

private def presented (first : Bool) : PresentedDiagram Φ C where
  presentation := ⟨graph, graphMap first⟩
  connected := connected
  rayLinksSimple := by
    change SimpleRayLinks (⟨graph, graphMap first⟩ : DiagramPresentation Φ C)
    constructor
    · intro e
      have hz : e.val = 0 := by
        have bound := e.isLt
        change e.val < 1 at bound
        omega
      have he : e = (0 : Fin 1) := Fin.ext hz
      subst e
      cases first <;> decide
    · intro e f h
      have hef : e = f := by
        apply Fin.ext
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega
      exact False.elim (h hef)

/-- Two genuine presentations over one indexed source constellation. -/
def diagram (first : Bool) : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver (presented first)

theorem rayInjective (first : Bool) : DiagramRayInjective (diagram first) := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  change e.val < 1 at he
  change f.val < 1 at hf
  omega

/-- The neutral a ray of the central star is not linked. -/
private theorem aFree (first : Bool) :
    FreePort (diagram first) ⟨(0 : Fin 2), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, centre⟩ : RawStar σ), ?_, ?_⟩
    · rfl
    · change (0 : Nat) < 2
      decide
  · rintro ⟨e, he⟩
    have hn : ∀ e : Fin (diagram first).diagram.presentation.graph.edgeCount,
        (diagram first).diagram.presentation.leftPort e ≠
          ⟨(0 : Fin 2), 0⟩ ∧
        (diagram first).diagram.presentation.rightPort e ≠
          ⟨(0 : Fin 2), 0⟩ := by
      cases first <;> decide
    rcases he with he | he
    · exact (hn e).1 he
    · exact (hn e).2 he

/-- There is precisely one free ray occurrence in each diagram. -/
theorem onlyFree (first : Bool)
    (p : RayPort (diagram first).diagram.presentation.graph)
    (hp : FreePort (diagram first) p) :
    p = ⟨(0 : Fin 2), 0⟩ := by
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  rcases p with ⟨v, k⟩
  change k < s.1 at hlt
  have hv : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases h : v.val = 0
    · exact Or.inl (Fin.ext h)
    · right
      have bound := v.isLt
      change v.val < 2 at bound
      have one : v.val = 1 := by omega
      exact Fin.ext one
  rcases hv with hv | hv
  · subst v
    have hn : s.1 = 2 := by
      change (quotientOfRaw Φ) 0 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk
    · subst k; rfl
    · subst k
      exfalso
      apply hnot
      exact ⟨(0 : Fin 1), Or.inl (by cases first <;> decide)⟩
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) (if first then 1 else 2) = some s at hs
      cases first <;> simp [quotientOfRaw, Φ] at hs
      all_goals cases hs
      all_goals rfl
    rw [hn] at hlt
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨(0 : Fin 1), Or.inr (by cases first <;> decide)⟩

/-- All selected equations are ground c=c, so identity is principal. -/
def principal (first : Bool) : (diagram first).PrincipalProblemSolution where
  substitution := ScopedTerm.identitySubst
  solves := by
    intro e
    cases first
    · have bound : e.val < 1 := e.isLt
      have hz : e.val = 0 := by omega
      have he : e = (0 : Fin 1) := Fin.ext hz
      subst e
      simp only [ScopedEquation.Satisfied]
      simp [DiagramOver.underlyingEquation, diagram, presented,
        presentedDiagramOver, graphMap, link, IndexedRay.value,
        positiveAt, centre, negative, plus, minus, Term.underlying,
        ScopedTerm.fromTerm, ScopedTerm.subst]
      constructor
      · rfl
      · apply HEq.ofEq
        funext i
        exact Fin.elim0 i
    · have bound : e.val < 1 := e.isLt
      have hz : e.val = 0 := by omega
      have he : e = (0 : Fin 1) := Fin.ext hz
      subst e
      simp only [ScopedEquation.Satisfied]
      simp [DiagramOver.underlyingEquation, diagram, presented,
        presentedDiagramOver, graphMap, link, IndexedRay.value,
        positiveAt, centre, negative, plus, minus, Term.underlying,
        ScopedTerm.fromTerm, ScopedTerm.subst]
      constructor
      · rfl
      · apply HEq.ofEq
        funext i
        exact Fin.elim0 i
  principal := by
    intro η _
    refine ⟨η, ?_⟩
    intro v x
    rfl

theorem correct2022 (first : Bool) : (diagram first).correct2022 :=
  ⟨(principal first).substitution, (principal first).solves⟩

theorem correct2020 (first : Bool) : (diagram first).correct2020 :=
  ⟨⟨⟨(0 : Fin 2), 0⟩, aFree first⟩, correct2022 first⟩

private def freeRay (first : Bool) : (diagram first).FreeRayWitness where
  port := ⟨(0 : Fin 2), 0⟩
  ray := {
    count := 2
    star := centre
    found := by rfl
    index := 0
  }
  position_eq := rfl
  free := aFree first

/-- Both checked principal actualisations are literally the same a. -/
def value (first : Bool) : ScopedTerm σ (Fin 2) :=
  (principal first).actualiseAt (freeRay first)

theorem value_is_a (first : Bool) :
    value first = ScopedTerm.fromTerm (0 : Fin 2) a := by
  unfold value DiagramOver.PrincipalProblemSolution.actualiseAt
  change ScopedTerm.subst ScopedTerm.identitySubst
    (ScopedTerm.fromTerm (0 : Fin 2) a) =
      ScopedTerm.fromTerm (0 : Fin 2) a
  exact ScopedTerm.subst_identity _

/-- The two output-producing source diagrams are not isomorphic:
    their negative vertices carry different constellation indices. -/
theorem noIso :
    ¬ Nonempty (DiagramOverIso (diagram true) (diagram false)) := by
  rintro ⟨h⟩
  have hl := h.starLabel (1 : Fin 2)
  have hr : ∀ v : Fin 2,
      (diagram false).diagram.presentation.map.vertex v ≠ 1 := by
    intro v
    have hv : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · exact Or.inl (Fin.ext h)
      · right
        have bound := v.isLt
        change v.val < 2 at bound
        have one : v.val = 1 := by omega
        exact Fin.ext one
    rcases hv with hv | hv
    · subst v; decide
    · subst v; decide
  have hleft :
      (diagram true).diagram.presentation.map.vertex (1 : Fin 2) = 1 := rfl
  exact hr (h.vertex.forward (1 : Fin 2)) (hl.symm.trans hleft)

theorem distinctDiagramClasses :
    sourceDiagramOf (diagram true) ≠
      sourceDiagramOf (diagram false) := by
  intro h
  exact noIso (Quotient.exact h)

/-- This is a *chosen* two-element candidate family, not an
    exhaustive enumeration of all correct saturated diagrams. -/
def chosenDiagram (b : Bool) : SourceDiagram (quotientOfRaw Φ) C :=
  sourceDiagramOf (diagram b)

theorem chosen_injective : Function.Injective chosenDiagram := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact False.elim (distinctDiagramClasses h.symm)
  · exact False.elim (distinctDiagramClasses h)
  · rfl

/-- Both source-diagram classes are retained, with no duplicated class. -/
def chosen : List (SourceDiagram (quotientOfRaw Φ) C) :=
  [chosenDiagram true, chosenDiagram false]

theorem chosen_nodup : chosen.Nodup := by
  simp [chosen, chosenDiagram, distinctDiagramClasses]

theorem witness_count_two : chosen.length = 2 := rfl

/-- The two validated principal actualisations form a length-two
    indexed family even though their values agree. -/
def outputFamily : List (ScopedTerm σ (Fin 2)) :=
  [value true, value false]

theorem output_family_count_two : outputFamily.length = 2 := rfl

theorem output_family_repeats_value :
    outputFamily =
      [ScopedTerm.fromTerm (0 : Fin 2) a,
       ScopedTerm.fromTerm (0 : Fin 2) a] := by
  simp [outputFamily, value_is_a]

/-- The underlying *support* of residual values contains precisely
    the ground term a. This avoids presupposing a counting policy. -/
def valueSupport (t : ScopedTerm σ (Fin 2)) : Prop :=
  ∃ b : Bool, value b = t

theorem value_support_iff (t : ScopedTerm σ (Fin 2)) :
    valueSupport t ↔ t = ScopedTerm.fromTerm (0 : Fin 2) a := by
  constructor
  · rintro ⟨b, hb⟩
    exact hb.symm.trans (value_is_a b)
  · intro ht
    refine ⟨true, ?_⟩
    simpa only [value_is_a] using ht.symm

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
