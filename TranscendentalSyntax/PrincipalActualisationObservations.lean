import TranscendentalSyntax.Actualisation

/-!
# Joint observations of a diagram's actualisation

Two principal solutions of one diagram can actualise a free ray to different
terms (`Calibration.OpenVariablePrincipalRepresentativeFixture`). An
observation compares instead what one further substitution makes of several
free rays together: it fixes targets, in a scope `W`, at some free ports, and
passes when one substitution of the diagram's variables into `W` carries the
actualisation at those ports to the targets.

Whether an observation passes does not depend on the principal solution
(`realisable_iff`): the actualisations of two principal solutions are each an
instance of the other by one substitution (`actualisations_mutual_instances`),
and composing with it carries one witness to the other. Its cases are the
observations of every free port (`jointRealisable_iff`, for `JointRealisable`)
and of two ports (`pairRealisable_iff`, for `PairRealisable`), and the same
with targets in an external scope (`externalJointRealisable_iff`, in
`ExternalGroundJointObservation`, and `externalPairRealisable_iff`, in
`ExternalOpenPairObservations`).

These observations compare the outputs of one diagram. They are not the
behaviours of ES2022 §5, and they say nothing about contracted diagrams or
execution.
-/

namespace TranscendentalSyntax.SourceStellar

/-- **Whether an observation passes does not depend on the principal
solution.** Fix free ports `k` and targets at them in a scope `W`. One
substitution into `W` carries the actualisation of `u` at `k` to the targets
exactly when one carries that of `v`: compose it with the substitution that
carries the actualisation of `v` to that of `u`
(`actualisations_mutual_instances`). -/
theorem DiagramOver.PrincipalProblemSolution.realisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution) {κ W : Type}
    (k : κ → {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (target : κ → ScopedTerm σ W) :
    (∃ η : Fin δ.diagram.presentation.graph.vertexCount → Nat → ScopedTerm σ W,
        ∀ j, ScopedTerm.substAcross η (u.actualisation (k j)) = target j) ↔
      ∃ η : Fin δ.diagram.presentation.graph.vertexCount → Nat → ScopedTerm σ W,
        ∀ j, ScopedTerm.substAcross η (v.actualisation (k j)) = target j := by
  suffices transfer : ∀ u v : δ.PrincipalProblemSolution,
      (∃ η : Fin δ.diagram.presentation.graph.vertexCount → Nat → ScopedTerm σ W,
        ∀ j, ScopedTerm.substAcross η (u.actualisation (k j)) = target j) →
      ∃ η : Fin δ.diagram.presentation.graph.vertexCount → Nat → ScopedTerm σ W,
        ∀ j, ScopedTerm.substAcross η (v.actualisation (k j)) = target j from
    ⟨transfer u v, transfer v u⟩
  rintro u v ⟨η, hη⟩
  obtain ⟨-, ν, hν⟩ := u.actualisations_mutual_instances v
  exact ⟨fun w x => ScopedTerm.substAcross η (ν w x), fun j =>
    (ScopedTerm.substAcross_comp ν η _).symm.trans
      ((congrArg (ScopedTerm.substAcross η) (hν (k j))).trans (hη j))⟩

/-- One substitution realises the whole family of targets at once, one target
at each free port. -/
def DiagramOver.PrincipalProblemSolution.JointRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) : Prop :=
  ∃ θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
    ∀ p, ScopedTerm.subst θ (u.actualisation p) = goal p

/-- Whether a family of targets is jointly realisable does not depend on the
principal solution: `realisable_iff` at every free port. -/
theorem DiagramOver.PrincipalProblemSolution.jointRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    u.JointRealisable goal ↔ v.JointRealisable goal := by
  have h := u.realisable_iff v (fun p => p) goal
  simp only [ScopedTerm.substAcross_sameScope] at h
  exact h

/-- One substitution realises targets at two free ports at once. -/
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

/-- Whether two targets are realisable together does not depend on the
principal solution: `realisable_iff` at the two ports. -/
theorem DiagramOver.PrincipalProblemSolution.pairRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (a b : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    u.PairRealisable p q a b ↔ v.PairRealisable p q a b := by
  have h := u.realisable_iff v (fun c => cond c q p) (fun c => cond c b a)
  simp only [Bool.forall_bool, Bool.cond_false, Bool.cond_true,
    ScopedTerm.substAcross_sameScope] at h
  exact h

end TranscendentalSyntax.SourceStellar
