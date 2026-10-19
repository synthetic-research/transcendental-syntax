import TranscendentalSyntax.Paper2022TwoStepRepeatedFixture
import TranscendentalSyntax.EquationOrderConfluence

/-!
# Principal joint observations of actual source diagrams

Literal principal substitution outputs depend on representative
orientation. We compare instead the simultaneous output valuations
reachable by ONE common further substitution across free occurrences.
This is the correct same-diagram observation invariant, not a claim
of cross-contracted-diagram equivalence or full stellar execution.
-/

namespace TranscendentalSyntax.SourceStellar

/-- One substitution must realize the WHOLE family of targeted
outputs at once, preserving their shared variables and occurrences. -/
def DiagramOver.PrincipalProblemSolution.JointRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) : Prop :=
  ∃ θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
    ∀ p, ScopedTerm.subst θ (u.actualisation p) = goal p

/-- The complete JOINT output relation is independent of the
principal representation. Both directions compose one and the SAME
substitution over all free-port occurrences, not marginal choices. -/
theorem DiagramOver.PrincipalProblemSolution.jointRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    u.JointRealisable goal ↔ v.JointRealisable goal := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    u.actualisations_mutual_instances v
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨fun w x => ScopedTerm.subst θ (ν w x), ?_⟩
    intro p
    calc
      ScopedTerm.subst
          (fun w x => ScopedTerm.subst θ (ν w x))
          (v.actualisation p) =
        ScopedTerm.subst θ (ScopedTerm.subst ν
          (v.actualisation p)) :=
        (ScopedTerm.subst_comp ν θ _).symm
      _ = ScopedTerm.subst θ (u.actualisation p) :=
        congrArg (ScopedTerm.subst θ) (hν p)
      _ = goal p := hθ p
  · rintro ⟨θ, hθ⟩
    refine ⟨fun w x => ScopedTerm.subst θ (μ w x), ?_⟩
    intro p
    calc
      ScopedTerm.subst
          (fun w x => ScopedTerm.subst θ (μ w x))
          (u.actualisation p) =
        ScopedTerm.subst θ (ScopedTerm.subst μ
          (u.actualisation p)) :=
        (ScopedTerm.subst_comp μ θ _).symm
      _ = ScopedTerm.subst θ (v.actualisation p) :=
        congrArg (ScopedTerm.subst θ) (hμ p)
      _ = goal p := hθ p

/-- Two free ports can be tested with a single common substitution. -/
def DiagramOver.PrincipalProblemSolution.PairRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (a b : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Prop :=
  ∃ θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
    ScopedTerm.subst θ (u.actualisation p) = a ∧
    ScopedTerm.subst θ (u.actualisation q) = b

/-- A single post-substitution suffices to transport BOTH constraints
between principal representatives. -/
theorem DiagramOver.PrincipalProblemSolution.pairRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (a b : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    u.PairRealisable p q a b ↔ v.PairRealisable p q a b := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    u.actualisations_mutual_instances v
  constructor
  · rintro ⟨θ, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.subst θ (ν w x), ?_, ?_⟩
    · calc
        ScopedTerm.subst (fun w x => ScopedTerm.subst θ (ν w x))
            (v.actualisation p) =
          ScopedTerm.subst θ (ScopedTerm.subst ν (v.actualisation p)) :=
          (ScopedTerm.subst_comp ν θ _).symm
        _ = ScopedTerm.subst θ (u.actualisation p) :=
          congrArg (ScopedTerm.subst θ) (hν p)
        _ = a := hp
    · calc
        ScopedTerm.subst (fun w x => ScopedTerm.subst θ (ν w x))
            (v.actualisation q) =
          ScopedTerm.subst θ (ScopedTerm.subst ν (v.actualisation q)) :=
          (ScopedTerm.subst_comp ν θ _).symm
        _ = ScopedTerm.subst θ (u.actualisation q) :=
          congrArg (ScopedTerm.subst θ) (hν q)
        _ = b := hq
  · rintro ⟨θ, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.subst θ (μ w x), ?_, ?_⟩
    · calc
        ScopedTerm.subst (fun w x => ScopedTerm.subst θ (μ w x))
            (u.actualisation p) =
          ScopedTerm.subst θ (ScopedTerm.subst μ (u.actualisation p)) :=
          (ScopedTerm.subst_comp μ θ _).symm
        _ = ScopedTerm.subst θ (v.actualisation p) :=
          congrArg (ScopedTerm.subst θ) (hμ p)
        _ = a := hp
    · calc
        ScopedTerm.subst (fun w x => ScopedTerm.subst θ (μ w x))
            (u.actualisation q) =
          ScopedTerm.subst θ (ScopedTerm.subst μ (u.actualisation q)) :=
          (ScopedTerm.subst_comp μ θ _).symm
        _ = ScopedTerm.subst θ (v.actualisation q) :=
          congrArg (ScopedTerm.subst θ) (hμ q)
        _ = b := hq

end TranscendentalSyntax.SourceStellar
