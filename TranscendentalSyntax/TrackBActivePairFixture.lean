import TranscendentalSyntax.TrackBWitnessMultiplicity

/-!
# Two genuinely active source components with different colours

Ground pairs (0 ↔ 1) and (2 ↔ 3) use different selected
colour heads. Each connected diagram has an actual link and an
uncoloured neutral output a. No cross-pair duality is presumed;
it is the next source-classification obligation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

def activeSignature : Signature where
  arity := fun _ => 0
  colourable := fun _ => True

def activeColours : Bool → Nat → Prop := fun _ f => f = 0 ∨ f = 1

def activeNeutral : Term activeSignature :=
  .app (.plain 10) Fin.elim0

def activePositiveZero : Term activeSignature :=
  .app (.colour true 0 trivial) Fin.elim0

def activeNegativeZero : Term activeSignature :=
  .app (.colour false 0 trivial) Fin.elim0

def activePositiveOne : Term activeSignature :=
  .app (.colour true 1 trivial) Fin.elim0

def activeNegativeOne : Term activeSignature :=
  .app (.colour false 1 trivial) Fin.elim0

def activePositiveStar (first : Bool) : Star activeSignature 2 :=
  fun i => if i.val = 0 then activeNeutral
    else if first then activePositiveZero else activePositiveOne

def activeNegativeStar (first : Bool) : Star activeSignature 1 :=
  fun _ => if first then activeNegativeZero else activeNegativeOne

/-- The two noninteracting colour pairs have distinct source labels. -/
def activeRaw : RawConstellation activeSignature :=
  fun i => if i = 0 then some ⟨2, activePositiveStar true⟩
    else if i = 1 then some ⟨1, activeNegativeStar true⟩
    else if i = 2 then some ⟨2, activePositiveStar false⟩
    else if i = 3 then some ⟨1, activeNegativeStar false⟩
    else none

private theorem activeDualZero :
    Dual activeColours activePositiveZero activeNegativeZero := by
  refine ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
    (fun x => .var x), ?_⟩
  dsimp [activePositiveZero, activeNegativeZero, Term.rename,
    Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 0 trivial : Head activeSignature))
  funext i
  exact Fin.elim0 i

private theorem activeDualOne :
    Dual activeColours activePositiveOne activeNegativeOne := by
  refine ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl),
    (fun x => .var x), ?_⟩
  dsimp [activePositiveOne, activeNegativeOne, Term.rename,
    Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 1 trivial : Head activeSignature))
  funext i
  exact Fin.elim0 i

def activePositiveRay (first : Bool) :
    IndexedRay activeRaw (if first then 0 else 2) := by
  cases first
  · exact {
      count := 2
      star := activePositiveStar false
      found := by simp [activeRaw]
      index := 1 }
  · exact {
      count := 2
      star := activePositiveStar true
      found := by simp [activeRaw]
      index := 1 }

def activeNegativeRay (first : Bool) :
    IndexedRay activeRaw (if first then 1 else 3) := by
  cases first
  · exact {
      count := 1
      star := activeNegativeStar false
      found := by simp [activeRaw]
      index := 0 }
  · exact {
      count := 1
      star := activeNegativeStar true
      found := by simp [activeRaw]
      index := 0 }

def activeLink (first : Bool) : DependencyEdge activeRaw activeColours := by
  cases first
  · exact {
      source := 2
      target := 3
      left := activePositiveRay false
      right := activeNegativeRay false
      dual := by
        simpa [IndexedRay.value, activePositiveRay, activeNegativeRay,
          activePositiveStar, activeNegativeStar] using activeDualOne }
  · exact {
      source := 0
      target := 1
      left := activePositiveRay true
      right := activeNegativeRay true
      dual := by
        simpa [IndexedRay.value, activePositiveRay, activeNegativeRay,
          activePositiveStar, activeNegativeStar] using activeDualZero }

def activeGraphMap (first : Bool) :
    GraphHomomorphism activeRaw activeColours graph where
  vertex := fun v =>
    if v.val = 0 then (if first then 0 else 2)
    else (if first then 1 else 3)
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
      cases first <;> simp [Occurs, activeRaw]
    · subst v
      cases first <;> simp [Occurs, activeRaw]
  edge := fun _ => activeLink first
  preservesSource := by intro e; cases first <;> rfl
  preservesTarget := by intro e; cases first <;> rfl

def activePresented (first : Bool) :
    PresentedDiagram activeRaw activeColours where
  presentation := ⟨graph, activeGraphMap first⟩
  connected := (diagram true).diagram.connected
  rayLinksSimple := by
    change SimpleRayLinks
      (⟨graph, activeGraphMap first⟩ :
        DiagramPresentation activeRaw activeColours)
    constructor
    · intro e
      have hb := e.isLt
      change e.val < 1 at hb
      have hz : e.val = 0 := by omega
      have he : e = (0 : Fin 1) := Fin.ext hz
      subst e
      cases first <;> decide
    · intro e f h
      have he := e.isLt
      have hf := f.isLt
      change e.val < 1 at he
      change f.val < 1 at hf
      have he0 : e.val = 0 := by omega
      have hf0 : f.val = 0 := by omega
      have hef : e = f := Fin.ext (he0.trans hf0.symm)
      exact False.elim (h hef)


/-- Both diagrams have one actual, selected-colour link and two
distinct source labels, with a neutral free ray left over. -/
def activeDiagram (first : Bool) :
    DiagramOver (quotientOfRaw activeRaw) activeColours :=
  presentedDiagramOver (activePresented first)

theorem activeDiagram_templateSimple (first : Bool) :
    TemplateSimpleRayLinks (activeDiagram first).diagram.presentation := by
  change TemplateSimpleRayLinks
    (⟨graph, activeGraphMap first⟩ :
      DiagramPresentation activeRaw activeColours)
  constructor
  · intro e
    have hb := e.isLt
    change e.val < 1 at hb
    have hz : e.val = 0 := by omega
    have he : e = (0 : Fin 1) := Fin.ext hz
    subst e
    cases first <;> decide
  · intro e f h
    have he := e.isLt
    have hf := f.isLt
    change e.val < 1 at he
    change f.val < 1 at hf
    have he0 : e.val = 0 := by omega
    have hf0 : f.val = 0 := by omega
    exact False.elim (h (Fin.ext (he0.trans hf0.symm)))


/-- Across the two selected colour heads, a positive 0 ray cannot
link to a negative 1 ray. The counterexample is a first-order
source duality obstruction, not a graph construction convention. -/
theorem activeNoCrossZeroOne :
    ¬ Dual activeColours activePositiveZero activeNegativeOne := by
  rintro ⟨_, _, θ, heq⟩
  simp [activePositiveZero, activeNegativeOne, Term.rename,
    Term.subst, Term.opposite, Head.opposite] at heq

theorem activeNoCrossOneZero :
    ¬ Dual activeColours activePositiveOne activeNegativeZero := by
  rintro ⟨_, _, θ, heq⟩
  simp [activePositiveOne, activeNegativeZero, Term.rename,
    Term.subst, Term.opposite, Head.opposite] at heq

/-- The two actively-linked candidates remain distinct as source
diagram quotient classes, even though each source centre leaves
the same uncoloured neutral ray. -/
theorem activePairSourceClassesDistinct :
    sourceDiagramOf (activeDiagram true) ≠
      sourceDiagramOf (activeDiagram false) := by
  intro h
  obtain ⟨iso⟩ : Nonempty (DiagramOverIso
      (activeDiagram true) (activeDiagram false)) :=
    Quotient.exact h
  have hv := iso.starLabel (0 : Fin 2)
  by_cases h0 : (iso.vertex.forward (0 : Fin 2)).val = 0
  · simp [activeDiagram, activePresented, activeGraphMap, h0] at hv
  · have hh : (iso.vertex.forward (0 : Fin 2)).val = 1 := by
      have hb := (iso.vertex.forward (0 : Fin 2)).isLt
      change (iso.vertex.forward (0 : Fin 2)).val < 2 at hb
      omega
    simp [activeDiagram, activePresented, activeGraphMap, h0, hh] at hv


end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
