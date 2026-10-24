import TranscendentalSyntax.Actualisation

/-!
# A discriminating heterogeneous contextual test for open free rays

Two freely observable VARIABLE RAYS need not have literal canonical
principal output names (#74). The correct contextual test asks if ONE
shared substitution, targeting a common external variable scope W, can
assign a specified pair of values to two distinct ORIGINAL free
occurrences.

This file proves a two-variable criterion (independent vs shared
support) for such tests, and proves its independence from chosen principal
representatives. `Calibration.ExternalOpenPairFixture` instantiates it on
the connected, locally ray-injective, correct2022, objective-prefix
two-edge source diagram with repeated leaf-star templates.

This establishes the open-variable OBSERVER TEST. Its preservation by a
contraction step is not stated for this predicate. The step theorem it would
follow from is `DiagramOver.contractEdge_actualisation_instances`
(`ContractionActualisation`): the outputs before and after a step are mutual
instances along the free-port bijection, and the reverse instance goes
through the back map `DiagramOver.contractEdgeBack` (`ContractionScopes`),
which is not an inverse of the forward map; no inverse is needed.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A genuinely simultaneous TWO-port external observation.
The target terms may live in an unrelated variable scope W. A
SINGLE heterogeneous substitution must match BOTH selected real
free-ray occurrences simultaneously. -/
def DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    {W : Type}
    (a b : ScopedTerm σ W) : Prop :=
  ∃ η : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ W,
    ScopedTerm.substAcross η (u.actualisation p) = a ∧
    ScopedTerm.substAcross η (u.actualisation q) = b

/-- Every mathematical principal solution of the SAME source diagram
has precisely the same heterogeneous paired contextual behavior.
The proof has a *single witness across both observations* in both
directions, not independent existential marginal substitutions. -/
theorem DiagramOver.PrincipalProblemSolution.externalPairRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    {W : Type}
    (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b ↔
      v.ExternalPairRealisable p q a b := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    u.actualisations_mutual_instances v
  constructor
  · rintro ⟨η, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (ν w x), ?_, ?_⟩
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (ν w x))
          (v.actualisation p) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst ν (v.actualisation p)) :=
          (ScopedTerm.substAcross_comp ν η _).symm
        _ = ScopedTerm.substAcross η (u.actualisation p) :=
          congrArg (ScopedTerm.substAcross η) (hν p)
        _ = a := hp
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (ν w x))
          (v.actualisation q) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst ν (v.actualisation q)) :=
          (ScopedTerm.substAcross_comp ν η _).symm
        _ = ScopedTerm.substAcross η (u.actualisation q) :=
          congrArg (ScopedTerm.substAcross η) (hν q)
        _ = b := hq
  · rintro ⟨η, hp, hq⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (μ w x), ?_, ?_⟩
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (μ w x))
          (u.actualisation p) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst μ (u.actualisation p)) :=
          (ScopedTerm.substAcross_comp μ η _).symm
        _ = ScopedTerm.substAcross η (v.actualisation p) :=
          congrArg (ScopedTerm.substAcross η) (hμ p)
        _ = a := hp
    · calc
        ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (μ w x))
          (u.actualisation q) =
            ScopedTerm.substAcross η
              (ScopedTerm.subst μ (u.actualisation q)) :=
          (ScopedTerm.substAcross_comp μ η _).symm
        _ = ScopedTerm.substAcross η (v.actualisation q) :=
          congrArg (ScopedTerm.substAcross η) (hμ q)
        _ = b := hq

/-- If two fully coloured principal free-ray outputs are DISTINCT
variable occurrences (v,x) and (w,y), a SINGLE external substitution
can simultaneously assign them ANY requested values a and b.
No assumption about the external scope's size or the signature's
ground constants is needed. -/
theorem DiagramOver.PrincipalProblemSolution.externalPair_all_of_distinct_vars
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (v w : Fin δ.diagram.presentation.graph.vertexCount)
    (x y : Nat)
    (hp : u.actualisation p = ScopedTerm.var v x)
    (hq : u.actualisation q = ScopedTerm.var w y)
    (hne : (v, x) ≠ (w, y))
    {W : Type} (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b := by
  classical
  have hnot : ¬ (w = v ∧ y = x) := by
    intro hh
    exact hne (Prod.ext hh.1.symm hh.2.symm)
  refine ⟨fun z k =>
    if z = v ∧ k = x then a
    else if z = w ∧ k = y then b
    else a, ?_, ?_⟩
  · rw [hp]
    change (if v = v ∧ x = x then a
      else if v = w ∧ x = y then b else a) = a
    simp
  · rw [hq]
    change (if w = v ∧ y = x then a
      else if w = w ∧ y = y then b else a) = b
    simp [hnot]

/-- In contrast, if two actual free-ray outputs share the SAME
variable occurrence, ONE uniform external substitution can only
realize equal targets. This is a checked context that detects
variable sharing, rather than a pair of independent marginal tests. -/
theorem DiagramOver.PrincipalProblemSolution.externalPair_shared_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (v : Fin δ.diagram.presentation.graph.vertexCount) (x : Nat)
    (hp : u.actualisation p = ScopedTerm.var v x)
    (hq : u.actualisation q = ScopedTerm.var v x)
    {W : Type} (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b ↔ a = b := by
  constructor
  · rintro ⟨η, ha, hb⟩
    rw [hp] at ha
    rw [hq] at hb
    exact ha.symm.trans hb
  · intro hab
    refine ⟨fun _ _ => a, ?_, ?_⟩
    · rw [hp]
      rfl
    · rw [hq]
      exact hab

end TranscendentalSyntax.SourceStellar
