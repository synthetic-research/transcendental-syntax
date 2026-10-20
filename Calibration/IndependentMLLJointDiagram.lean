import TranscendentalSyntax.IndependentMLLSourceMatching
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Independent MLL computational signature: two-link source diagram gate

This is a concrete, nontrivial *source diagram* rather than two
unrelated source Dual witnesses. Two positive rays of one binary star
are connected by two independently indexed edges to two negative
rays of another binary star, with the edges using distinct ray ports.

The displayed constellation is a calibration of the computational c
signature; it is NOT asserted to be the complete vehicle of an
independently well-formed MLL proof net. The diagram does not furnish
Eng--Seiller 2022 Lemma 4.18 or execution adequacy.

The construction deliberately retains two parallel occurrence edges:
two distinct graph edge identities and four distinct ray ports.
-/

namespace TranscendentalSyntax.IndependentMLL.TwoLinkSourceDiagram

open SourceStellar

private def plusStar : ComputationalStar 2 :=
  { polarity := .positive
    first := ⟨0, .root⟩
    second := ⟨1, .root⟩ }

private def minusStar : ComputationalStar 2 :=
  { polarity := .negative
    first := ⟨0, .root⟩
    second := ⟨1, .root⟩ }

/-- Independent MLL source structure giving *exactly* the two
computational stars below: a single atomic axiom and a cut on the
same two occurrences. Its switching has two parallel links and so
is not an MLL proof net, despite satisfying the local WellFormed
constraints. This is an intentional negative correctness control. -/
def cyclicAxiomCut : ProofStructure 2 :=
  { live := [0, 1]
    label := fun v =>
      if v.val = 0 then .pos 0 else .neg 0
    axioms := [(0, 1)]
    tensors := []
    pars := []
    cuts := [(0, 1)] }

theorem cyclicAxiomCut_wellFormed :
    cyclicAxiomCut.WellFormed = true := by
  decide

/-- The independent Danos--Regnier MLL tree test rejects the
axiom/cut two-edge cycle. -/
theorem cyclicAxiomCut_notCorrectMLL :
    cyclicAxiomCut.CorrectMLL = false := by
  decide

/-- Exact star count and term values agree with the independent
source-to-computational translation, not merely a separately
hand-assembled source signature. -/
theorem cyclicAxiomCut_symbolic :
    cyclicAxiomCut.computationalContent? =
      some [plusStar, minusStar] := by
  decide

/-- Actual objective stellar raw constellation; 0 and 1 are distinct
star occurrence indices, not values to be identified or quotiented. -/
def Φ : RawConstellation computationalSignature :=
  sourceComputationalConstellation [plusStar, minusStar]

private def posRay (i : Fin 2) : IndexedRay Φ 0 where
  count := 2
  star := plusStar.toSource.2
  found := rfl
  index := i

private def negRay (i : Fin 2) : IndexedRay Φ 1 where
  count := 2
  star := minusStar.toSource.2
  found := rfl
  index := i

private theorem dual0 :
    Dual computationalSelected (posRay 0).value (negRay 0).value := by
  exact matching_root_dual (0 : Fin 2)

private theorem dual1 :
    Dual computationalSelected (posRay 1).value (negRay 1).value := by
  exact matching_root_dual (1 : Fin 2)

private def link0 : DependencyEdge Φ computationalSelected where
  source := 0
  target := 1
  left := posRay 0
  right := negRay 0
  dual := dual0

private def link1 : DependencyEdge Φ computationalSelected where
  source := 0
  target := 1
  left := posRay 1
  right := negRay 1
  dual := dual1

/-- Two parallel graph edges but two DIFFERENT rays at each star. -/
private def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source := fun _ => 0
  target := fun _ => 1

private def edgeMap : Fin 2 → DependencyEdge Φ computationalSelected :=
  fun e => if e.val = 0 then link0 else link1

private def graphMap : GraphHomomorphism Φ computationalSelected graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    change Fin 2 at v
    by_cases hv : v.val = 0
    · have h : v = (0 : Fin 2) := Fin.ext hv
      subst v
      rfl
    · have h : v = (1 : Fin 2) := by
        apply Fin.ext
        have hb := v.isLt
        change v.val < 2 at hb
        omega
      subst v
      rfl
  edge := edgeMap
  preservesSource := by
    intro e
    by_cases he : e.val = 0
    · simp [edgeMap, graph, he, link0, link1]
    · simp [edgeMap, graph, he, link0, link1]
  preservesTarget := by
    intro e
    by_cases he : e.val = 0
    · simp [edgeMap, graph, he, link0, link1]
    · simp [edgeMap, graph, he, link0, link1]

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
        have hw := w.isLt
        omega
    rcases split u with rfl | rfl
    · rcases split v with rfl | rfl
      · exact .refl _
      · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · rcases split v with rfl | rfl
      · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .refl _

private def presentation : DiagramPresentation Φ computationalSelected :=
  ⟨graph, graphMap⟩

/-- The parallel graph edges use different *ray positions*, so the
source's simple-ray-link requirement is respected. -/
private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

/-- A genuine two-edge source presentation whose graph is connected. -/
def diagram : PresentedDiagram Φ computationalSelected :=
  { presentation := presentation
    connected := graphConnected
    rayLinksSimple := simple }

/-- The objective, alpha-quotient-relative source diagram object. -/
def δ : DiagramOver (quotientOfRaw Φ) computationalSelected :=
  presentedDiagramOver diagram

/-- Link incidence for the two edges: there are no repeated ray ports.
This is the 2020-style stronger injectivity restriction, NOT a
consequence of the 2022 simple-ray-link predicate. -/
theorem rayInjective : DiagramRayInjective δ := by
  intro p e f he hf
  change Fin 2 at e
  change Fin 2 at f
  by_cases h : e = f
  · exact h
  · have he' : e.val ≠ f.val := by
      intro hv
      exact h (Fin.ext hv)
    have hcases :
        (e = (0 : Fin 2) ∧ f = (1 : Fin 2)) ∨
        (e = (1 : Fin 2) ∧ f = (0 : Fin 2)) := by
      have heBound := e.isLt
      have hfBound := f.isLt
      change e.val < 2 at heBound
      change f.val < 2 at hfBound
      rcases Nat.eq_zero_or_pos e.val with h0 | hp
      · left
        constructor
        · exact Fin.ext h0
        · apply Fin.ext
          omega
      · right
        constructor
        · apply Fin.ext
          omega
        · apply Fin.ext
          omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change
        ((⟨(0 : Fin 2), 0⟩ : RayPort graph) = p ∨
         (⟨(1 : Fin 2), 0⟩ : RayPort graph) = p) at he
      change
        ((⟨(0 : Fin 2), 1⟩ : RayPort graph) = p ∨
         (⟨(1 : Fin 2), 1⟩ : RayPort graph) = p) at hf
      rcases he with h0 | h0 <;> rcases hf with h1 | h1
      all_goals have bad := h0.trans h1.symm
      all_goals cases bad
    · change
        ((⟨(0 : Fin 2), 1⟩ : RayPort graph) = p ∨
         (⟨(1 : Fin 2), 1⟩ : RayPort graph) = p) at he
      change
        ((⟨(0 : Fin 2), 0⟩ : RayPort graph) = p ∨
         (⟨(1 : Fin 2), 0⟩ : RayPort graph) = p) at hf
      rcases he with h1 | h1 <;> rcases hf with h0 | h0
      all_goals have bad := h1.trans h0.symm
      all_goals cases bad


/-- The constructed source diagram belongs to the actual
computational-constellation translation of this independent, locally
well-formed *but switching-incorrect* source structure. -/
theorem cyclicAxiomCut_source :
    cyclicAxiomCut.sourceComputational? = some Φ := by
  simp [ProofStructure.sourceComputational?,
    cyclicAxiomCut_symbolic, Φ]

/-- A SINGLE scoped first-order substitution used for both source
equations, with the two vertex namespaces freshly separated before
unification. It identifies their respective root variables only as
the result of solving the joint diagram, not when reading the stars. -/
private def μ : Fin 2 → Nat →
    ScopedTerm computationalSignature (Fin 2) :=
  fun _ x => .var (0 : Fin 2) x

/-- Both indexed dependency edges' underlying equations hold under
one and the same substitution, rather than two independent
existential ray-level unifiers. -/
theorem jointEquationsSolvable : δ.equationsSolvable := by
  refine ⟨μ, ?_⟩
  intro e
  change Fin 2 at e
  by_cases h : e.val = 0
  · have he : e = (0 : Fin 2) := Fin.ext h
    subst e
    rfl
  · have he : e = (1 : Fin 2) := by
      apply Fin.ext
      have hb := e.isLt
      change e.val < 2 at hb
      omega
    subst e
    rfl

/-- A genuine 2022-correct, occurrence-indexed two-link source diagram.
This says *joint equations are solvable*, not that any chosen execution
output is correct or that the source constellation translates a
well-formed MLL cut redex. -/
theorem correct2022 : δ.correct2022 :=
  jointEquationsSolvable

end TranscendentalSyntax.IndependentMLL.TwoLinkSourceDiagram
