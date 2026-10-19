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
  rfl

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
    cases first <;> decide

/-- Two genuine presentations over one indexed source constellation. -/
def diagram (first : Bool) : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver (presented first)

theorem rayInjective (first : Bool) : DiagramRayInjective (diagram first) := by
  intro p e f _ _
  exact Subsingleton.elim e f

/-- The neutral a ray of the central star is not linked. -/
private theorem aFree (first : Bool) :
    FreePort (diagram first) ⟨(0 : Fin 2), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, centre⟩ : RawStar σ), ?_, by decide⟩
    rfl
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
    cases first <;> rfl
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
  cases first <;> rfl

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
  apply hr (h.vertex.forward (1 : Fin 2))
  exact (show (1 : Nat) =
    (diagram false).diagram.presentation.map.vertex
      (h.vertex.forward (1 : Fin 2)) from hl).symm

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

/-- Counting the selected witness identities gives two. -/
theorem witness_cardinality :
    (Finset.image chosenDiagram (Finset.univ : Finset Bool)).card = 2 := by
  classical
  rw [Finset.card_image_iff.mpr]
  · decide
  · exact chosen_injective.injOn

/-- Collapsing the same candidate family to its residual values gives
    only one member. In particular, these two counts cannot both be
    used silently as the cardinality in the paper's orthogonality. -/
noncomputable def valueSet : Finset (ScopedTerm σ (Fin 2)) := by
  classical
  exact Finset.image value Finset.univ

theorem value_cardinality : valueSet.card = 1 := by
  classical
  have hv : value = fun _ => ScopedTerm.fromTerm (0 : Fin 2) a := by
    funext b
    exact value_is_a b
  simp [valueSet, hv]

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
