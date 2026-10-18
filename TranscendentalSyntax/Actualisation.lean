import TranscendentalSyntax.Fusion
import TranscendentalSyntax.FreeRays

/-!
# Principal-solution actualisation of a source diagram

Eng–Seiller (2022), Definition 2.23. Actualisation takes the
*free ray occurrences* of a correct diagram and applies a principal
solution of its entire occurrence-scoped underlying equation problem.

This module constructs a **witnessed** residual family:
- every residual has an actual diagram-vertex/ray-position identity;
- ray contents retain internal colours (equations alone erase colours);
- the witness of a principal solution is **explicit**, not selected
  through the mere fact that some solution exists;
- no old executable unifier is imported.

The historical notation \`solution(P)\` presupposes an MGU. Our earlier
\`equationsSolvable\` only asserted that an arbitrary solution exists,
so defining actualisation from it by \`Classical.choose\` would be
unjustified. This explicit interface is the mathematically sound
intermediate layer. Quotient-level identity of residual *stars*,
principal unifier existence, and equivalence with diagram fusion
remain open.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The identity substitution on occurrence-scoped variables. -/
def ScopedTerm.identitySubst {σ : Signature} {ι : Type} :
    ι → Nat → ScopedTerm σ ι :=
  fun v x => .var v x

theorem ScopedTerm.subst_identity {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst ScopedTerm.identitySubst t = t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst ScopedTerm.identitySubst (args i)) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- A *principal* solution of the diagram's complete equation problem:
every other solution factors through its substitution. This stronger
predicate must not be confused with merely having some solution. -/
structure DiagramOver.PrincipalProblemSolution
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) where
  substitution :
    Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)
  solves : ∀ e, ScopedEquation.Satisfied substitution
    (δ.underlyingEquation e)
  principal : ∀ η :
      Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
    (∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) →
    ∃ μ :
        Fin δ.diagram.presentation.graph.vertexCount →
          Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

/-- An occurrence-indexed residual ray with its raw presentation
witness and a proof that no diagram edge consumes it. The index is
the *diagram vertex*, not merely the original source-star index. -/
structure DiagramOver.FreeRayWitness
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) where
  port : RayPort δ.diagram.presentation.graph
  ray : IndexedRay δ.raw
    (δ.diagram.presentation.map.vertex port.vertex)
  position_eq : ray.index.val = port.position
  free : FreePort δ port

/-- The fully coloured source ray, renamed into the scope of this
particular diagram-vertex occurrence. -/
def DiagramOver.FreeRayWitness.scopedTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (r : δ.FreeRayWitness) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.fromTerm r.port.vertex r.ray.value

/-- Witness-indexed big-step actualisation: retain *exactly* the
free ray occurrences and apply the principal whole-problem
substitution. No arbitrary orientation or erased colour is used. -/
def DiagramOver.PrincipalProblemSolution.actualiseAt
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution) (r : δ.FreeRayWitness) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.subst u.substitution r.scopedTerm

/-- Every mathematical solution specialises the principal
actualisation by one **common** substitution across *all* free rays.
This is the key universal property of the witnessed residual family. -/
theorem DiagramOver.PrincipalProblemSolution.actualise_factor
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (η : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    ∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ r : δ.FreeRayWitness,
        ScopedTerm.subst μ (u.actualiseAt r) =
          ScopedTerm.subst η r.scopedTerm := by
  obtain ⟨μ, hμ⟩ := u.principal η hη
  refine ⟨μ, ?_⟩
  intro r
  unfold DiagramOver.PrincipalProblemSolution.actualiseAt
  rw [ScopedTerm.subst_comp]
  have hf :
      (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
    funext v x
    exact (hμ v x).symm
  rw [hf]

/-- With no edges to unify, the identity substitution is principal.
This validates the no-link base case of actualisation without a
choice of algorithm or any additional finite-model assumptions. -/
def DiagramOver.PrincipalProblemSolution.ofNoEdges
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0) :
    δ.PrincipalProblemSolution where
  substitution := ScopedTerm.identitySubst
  solves := by
    intro e
    have h : e.val < 0 := by simpa [hzero] using e.isLt
    omega
  principal := by
    intro η _
    refine ⟨η, ?_⟩
    intro v x
    rfl

/-- No-edge diagrams simply reproduce their free ray terms, tagged
by their individual vertex-occurrence scopes. -/
theorem DiagramOver.PrincipalProblemSolution.ofNoEdges_actualise
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0)
    (r : δ.FreeRayWitness) :
    (DiagramOver.PrincipalProblemSolution.ofNoEdges δ hzero).actualiseAt r =
      r.scopedTerm := by
  exact ScopedTerm.subst_identity r.scopedTerm

end TranscendentalSyntax.SourceStellar
