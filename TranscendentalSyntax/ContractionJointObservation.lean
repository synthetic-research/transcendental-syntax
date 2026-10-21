import TranscendentalSyntax.Paper2022ExternalJointCoherence
import TranscendentalSyntax.ContractionStep

/-!
# Track A3: representative-independent, one-step joint actualisation

A2 compares the principal solution constructed by equation fusion with
the principal solution on the *real* ES2022 nondeleting contracted diagram.
A3 must also handle an arbitrary principal representative at each stage.

The observation is a single substitution into an arbitrary external scope,
shared across all occurrence-indexed free rays. These lemmas neither assert
literal equality of scoped terms nor count execution witnesses.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The joint, all-free-occurrence external observation relation of a
chosen principal representative, with a single shared substitution. -/
def DiagramOver.PrincipalProblemSolution.ExternalJoint
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    {W : Type}
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) : Prop :=
  ∃ ξ : Fin δ.diagram.presentation.graph.vertexCount → Nat → ScopedTerm σ W,
    ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ScopedTerm.substAcross ξ (u.actualisation p) = goal p

/-- Different chosen principal solutions of the SAME source problem
induce exactly the same *joint* external observations. The two
factorizations are shared across all source free-ray occurrences. -/
theorem DiagramOver.PrincipalProblemSolution.externalJoint_iff
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    {W : Type}
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) :
    u.ExternalJoint goal ↔ v.ExternalJoint goal := by
  obtain ⟨⟨μ, hμ⟩, ⟨κ, hκ⟩⟩ := u.actualisations_mutual_instances v
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨fun w x => ScopedTerm.substAcross ξ (κ w x), ?_⟩
    intro p
    change ScopedTerm.substAcross
      (fun w x => ScopedTerm.substAcross ξ (κ w x))
      (v.actualisation p) = goal p
    rw [← ScopedTerm.substAcross_comp κ ξ (v.actualisation p)]
    rw [hκ p]
    exact hξ p
  · rintro ⟨ξ, hξ⟩
    refine ⟨fun w x => ScopedTerm.substAcross ξ (μ w x), ?_⟩
    intro p
    change ScopedTerm.substAcross
      (fun w x => ScopedTerm.substAcross ξ (μ w x))
      (u.actualisation p) = goal p
    rw [← ScopedTerm.substAcross_comp μ ξ (u.actualisation p)]
    rw [hμ p]
    exact hξ p

/-- The A2 comparison square is independent of the chosen ORIGINAL
principal solution. No global inverse of the fused scope-back map,
new external quotient, or portwise (non-joint) factorization is used.

The old equation-remainder principal `r`, the real contracted principal
`ν` and the selected-edge principal MGU remain EXPLICIT inputs. -/
theorem DiagramOver.ContractionStep.externalJoint_iff
    {δ : DiagramOver Ψ A}
    (s : δ.ContractionStep)
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) s.edge s.unifier))
    (ν : s.target.PrincipalProblemSolution)
    (old : δ.PrincipalProblemSolution)
    {W : Type}
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) :
    (∃ ξ : Fin s.target.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ W,
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.substAcross ξ
          (ν.actualisation (s.freePortBijection.forward p)) = goal p) ↔
      old.ExternalJoint goal := by
  have hA := δ.paper2022Principal_externalJointBehaviour_iff_source
    s.ready.rayInjective s.ready.prefixOnly s.ready.correct
    s.edge s.unifier r ν goal
  have hB := old.externalJoint_iff
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ s.edge s.unifier r) goal
  exact hA.trans hB.symm

end TranscendentalSyntax.SourceStellar
