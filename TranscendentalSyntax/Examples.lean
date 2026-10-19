import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.DualitySubstitutionCounterexample

/-!
# Independently grounded source syntax fixtures

The +c() / -c() pattern specialises Example 2.13 to nullary
colours. The one-star graph instantiates Definition 2.16.
-/

namespace TranscendentalSyntax.Examples
open SourceStellar

private def σ : Signature :=
  { arity := fun _ => 0
    colourable := fun f => f = 0 }

private def A : Bool → Nat → Prop := fun _ f => f = 0

private def plus : Term σ :=
  .app (.colour true 0 rfl) Fin.elim0

private def minus : Term σ :=
  .app (.colour false 0 rfl) Fin.elim0

theorem dual_opposite_colours : Dual A plus minus := by
  refine ⟨Or.inl rfl, Or.inl rfl,
    (fun x => Term.var x), ?_⟩
  dsimp [plus, minus, Term.rename, Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 0 rfl : Head σ))
  funext i
  exact Fin.elim0 i

/-- Same-polarity rays cannot satisfy the opposite-head equation,
    irrespective of the substitution (Example 2.13). -/
theorem same_polarity_not_dual : ¬ Dual A plus plus := by
  rintro ⟨_, _, θ, h⟩
  simp [plus, Term.rename, Term.subst, Term.opposite, Head.opposite] at h
  cases h.1

private def singleRay : Star σ 1 :=
  fun _ => plus

private def oneStar : RawStar σ :=
  ⟨1, singleRay⟩

private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some oneStar else none

private def singletonGraph : FiniteMultigraph :=
  { vertexCount := 1
    edgeCount := 0
    source := Fin.elim0
    target := Fin.elim0 }

private def singletonMap :
    GraphHomomorphism Φ A singletonGraph :=
  { vertex := fun _ => 0
    vertexDefined := by
      intro v
      simp [Occurs, Φ]
    edge := Fin.elim0
    preservesSource := by
      intro e
      exact Fin.elim0 e
    preservesTarget := by
      intro e
      exact Fin.elim0 e }

/-- A one-star zero-link graph is a genuine connected, nonempty
    simple-ray-link source diagram without reference to old code. -/
def singletonDiagram : PresentedDiagram Φ A :=
  { presentation :=
      { graph := singletonGraph
        map := singletonMap }
    connected := FiniteMultigraph.singleton_connected
    rayLinksSimple := by
      constructor
      · intro e
        exact Fin.elim0 e
      · intro e f _
        exact Fin.elim0 e }

/-!
## A separating example for Definition 2.16

The source's ray-link graph must be *simple*, not a partial matching.
This two-edge fan shares a ray at its centre while connecting it to
two different ray vertices. Its linking graph is simple and its
occurrence graph is connected, so it is a counterexample to silently
equating simplicity with ray-injectivity.
-/

private def twoRay : Star σ 2 :=
  fun i => if i.val = 0 then plus else minus

private def Ψ : RawConstellation σ :=
  fun _ => some ⟨2, twoRay⟩

private def plusAt (i : Nat) : IndexedRay Ψ i :=
  { count := 2, star := twoRay, found := rfl,
    index := ⟨0, by decide⟩ }

private def minusAt (i : Nat) : IndexedRay Ψ i :=
  { count := 2, star := twoRay, found := rfl,
    index := ⟨1, by decide⟩ }

private def dependencyEdge (i j : Nat) : DependencyEdge Ψ A :=
  { source := i
    target := j
    left := plusAt i
    right := minusAt j
    dual := by
      change Dual A plus minus
      exact dual_opposite_colours }

private def fanGraph : FiniteMultigraph :=
  { vertexCount := 3
    edgeCount := 2
    source := fun _ => ⟨0, by decide⟩
    target := fun e =>
      if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩ }

private def v0 : Fin 3 := ⟨0, by decide⟩
private def v1 : Fin 3 := ⟨1, by decide⟩
private def v2 : Fin 3 := ⟨2, by decide⟩
private def e0 : Fin 2 := ⟨0, by decide⟩
private def e1 : Fin 2 := ⟨1, by decide⟩

private theorem fan_01 :
    FiniteMultigraph.Walk fanGraph v0 v1 := by
  refine .step e0 (Or.inl ⟨rfl, rfl⟩) ?_
  change FiniteMultigraph.Walk fanGraph v1 v1
  exact FiniteMultigraph.Walk.refl (g := fanGraph) v1

private theorem fan_02 :
    FiniteMultigraph.Walk fanGraph v0 v2 := by
  refine .step e1 (Or.inl ⟨rfl, rfl⟩) ?_
  change FiniteMultigraph.Walk fanGraph v2 v2
  exact FiniteMultigraph.Walk.refl (g := fanGraph) v2

private theorem fan_from_center (v : Fin 3) :
    FiniteMultigraph.Walk fanGraph v0 v := by
  by_cases h0 : v.val = 0
  · have hv : v = v0 := Fin.ext h0
    subst v
    exact .refl _
  · by_cases h1 : v.val = 1
    · have hv : v = v1 := Fin.ext h1
      subst v
      exact fan_01
    · have h2 : v.val = 2 := by
        have hb := v.isLt
        omega
      have hv : v = v2 := Fin.ext h2
      subst v
      exact fan_02

private theorem fan_connected : fanGraph.Connected := by
  constructor
  · decide
  · intro u v
    exact FiniteMultigraph.Walk.trans
      (FiniteMultigraph.Walk.symm (fan_from_center u))
      (fan_from_center v)

private def fanMap : GraphHomomorphism Ψ A fanGraph :=
  { vertex := fun v => v.val
    vertexDefined := by
      intro v
      simp [Occurs, Ψ]
    edge := fun e =>
      dependencyEdge (fanGraph.source e).val (fanGraph.target e).val
    preservesSource := by
      intro e
      rfl
    preservesTarget := by
      intro e
      rfl }

private def fanPresentation : DiagramPresentation Ψ A :=
  { graph := fanGraph, map := fanMap }

/-- The source's weaker simple-ray-link condition holds even though the
    left ray is incident to both edges. -/
theorem fan_simple_ray_links :
    SimpleRayLinks fanPresentation := by
  letI : DecidableEq (RayPort fanPresentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

def fanDiagram : PresentedDiagram Ψ A :=
  { presentation := fanPresentation
    connected := fan_connected
    rayLinksSimple := fan_simple_ray_links }

/-- Just the left-endpoint part of the *stronger* injectivity condition.
    Refuting this already refutes occurrence-wise ray injectivity. -/
private def UniqueLeftRay (δ : DiagramPresentation Ψ A) : Prop :=
  ∀ e f, e ≠ f → δ.leftPort e ≠ δ.leftPort f

theorem source_simplicity_does_not_imply_ray_injectivity :
    SimpleRayLinks fanPresentation ∧
      ¬ UniqueLeftRay fanPresentation := by
  constructor
  · exact fan_simple_ray_links
  · intro h
    have hdifferent : e0 ≠ e1 := by decide
    have hsame :
        fanPresentation.leftPort e0 =
        fanPresentation.leftPort e1 := by decide
    exact (h e0 e1 hdifferent) hsame


end TranscendentalSyntax.Examples
