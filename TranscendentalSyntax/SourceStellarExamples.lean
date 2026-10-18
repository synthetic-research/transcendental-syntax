import TranscendentalSyntax.SourceStellarDiagrams

/-!
# Independently grounded source syntax fixtures

The +c() / -c() pattern specialises Example 2.13 to nullary
colours. The one-star graph instantiates Definition 2.16.
-/

namespace TranscendentalSyntax.SourceStellarExamples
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

end TranscendentalSyntax.SourceStellarExamples
