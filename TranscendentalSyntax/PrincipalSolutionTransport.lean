import TranscendentalSyntax.ActualisationTransport

/-!
# Transport of principal equation-family solutions

This module establishes the universal factorization part of
representative invariance without assuming an executable MGU
algorithm. A mathematical equivalence of the solution sets of the
complete source and target equation problems, under the explicit
conjugation of scoped substitutions, suffices to transport an MGU.

The remaining source-specific lemma should derive this equivalence
from DiagramOverIso.equation_correspondence, which already accounts
for independent source-template alpha-renaming, vertex/edge
reindexing and reversal of undirected links.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Principality transports along a proven bijection of solution
spaces. In particular, an arbitrary target solution factors through
the transported principal source solution with ONE COMMON further
substitution, not per residual ray. -/
def ScopedEquation.PrincipalFamilySolution.transport_of_solution_equiv
    {σ : Signature} {V W E F : Type}
    (p : E → ScopedEquation σ V)
    (q : F → ScopedEquation σ W)
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (u : ScopedEquation.PrincipalFamilySolution p)
    (forwardSolves :
      ∀ θ : V → Nat → ScopedTerm σ V,
        (∀ e, ScopedEquation.Satisfied θ (p e)) →
        ∀ e, ScopedEquation.Satisfied
          (ScopedTerm.representativeConjugateSubst f ν θ) (q e))
    (backwardSolves :
      ∀ η : W → Nat → ScopedTerm σ W,
        (∀ e, ScopedEquation.Satisfied η (q e)) →
        ∀ e, ScopedEquation.Satisfied
          (ScopedTerm.representativeConjugateSubst f.symm
            (fun w => (ν (f.backward w)).symm) η) (p e)) :
    ScopedEquation.PrincipalFamilySolution q where
  substitution :=
    ScopedTerm.representativeConjugateSubst f ν u.substitution
  solves := forwardSolves u.substitution u.solves
  principal := by
    intro η hη
    let back : V → Nat → ScopedTerm σ V :=
      ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η
    obtain ⟨μ, hμ⟩ := u.principal back (backwardSolves η hη)
    refine ⟨ScopedTerm.representativeConjugateSubst f ν μ, ?_⟩
    intro w x
    have hback :
        back = fun v y => ScopedTerm.subst μ (u.substitution v y) := by
      funext v y
      exact hμ v y
    calc
      η w x =
          (ScopedTerm.representativeConjugateSubst f ν back) w x := by
            have h := ScopedTerm.conjugateSubst_inverse_right f ν η
            exact (congrFun (congrFun h w) x).symm
      _ = (ScopedTerm.representativeConjugateSubst f ν
            (fun v y => ScopedTerm.subst μ (u.substitution v y))) w x := by
              rw [hback]
      _ = ScopedTerm.subst
            (ScopedTerm.representativeConjugateSubst f ν μ)
            ((ScopedTerm.representativeConjugateSubst f ν
              u.substitution) w x) := by
                exact congrFun (congrFun
                  (ScopedTerm.representativeConjugateSubst_comp
                    f ν u.substitution μ) w) x


/-- The combined representative transform on the two sides of
a single scoped equation. -/
def ScopedEquation.representativeTransport
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (q : ScopedEquation σ V) : ScopedEquation σ W :=
  ⟨ScopedTerm.representativeTransport f ν q.lhs,
   ScopedTerm.representativeTransport f ν q.rhs⟩

/-- Source solutions are carried to solutions of a transformed
equation; both sides of the equation are transported, never erased. -/
theorem ScopedEquation.representativeTransport_satisfied
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V)
    (q : ScopedEquation σ V)
    (h : ScopedEquation.Satisfied θ q) :
    ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedEquation.representativeTransport f ν q) := by
  change ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.lhs) =
    ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.rhs)
  rw [ScopedTerm.subst_representativeConjugate,
    ScopedTerm.subst_representativeConjugate]
  exact congrArg (ScopedTerm.representativeTransport f ν) h

/-- Reflection of equation satisfaction does not require that the
target terms and substitutions have a preferred raw presentation. -/
theorem ScopedEquation.representativeTransport_reflects
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (η : W → Nat → ScopedTerm σ W)
    (q : ScopedEquation σ V)
    (h : ScopedEquation.Satisfied η
      (ScopedEquation.representativeTransport f ν q)) :
    ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η) q := by
  let θ := ScopedTerm.representativeConjugateSubst f.symm
    (fun w => (ν (f.backward w)).symm) η
  have hη : ScopedTerm.representativeConjugateSubst f ν θ = η :=
    ScopedTerm.conjugateSubst_inverse_right f ν η
  have ht : ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedEquation.representativeTransport f ν q) := by
    rw [hη]
    exact h
  change ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.lhs) =
    ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.rhs) at ht
  rw [ScopedTerm.subst_representativeConjugate,
    ScopedTerm.subst_representativeConjugate] at ht
  have hinv := congrArg
    (ScopedTerm.representativeTransport f.symm
      (fun w => (ν (f.backward w)).symm)) ht
  rw [ScopedTerm.representativeTransport_leftInverse,
    ScopedTerm.representativeTransport_leftInverse] at hinv
  exact hinv


/-- An actual diagram-isomorphism transports the entire solution of
the underlying equation family, even when individual undirected edges
are reversed and independently renamed source-star copies are used. -/
theorem DiagramOverIso.solutions_transport_forward
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ (δ.underlyingEquation e)) :
    ∀ e, ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst h.vertex
        (fun v => ρ (δ.diagram.presentation.map.vertex v)) θ)
      (ε.underlyingEquation e) := by
  let ν := fun v => ρ (δ.diagram.presentation.map.vertex v)
  intro e
  let e' := h.edge.backward e
  have hc := h.equation_correspondence ρ hraw e'
  change
    ScopedEquation.representativeTransport h.vertex ν
      (δ.underlyingEquation e') =
        ε.underlyingEquation (h.edge.forward e') ∨
    ScopedEquation.representativeTransport h.vertex ν
      (δ.underlyingEquation e') =
        ⟨(ε.underlyingEquation (h.edge.forward e')).rhs,
         (ε.underlyingEquation (h.edge.forward e')).lhs⟩ at hc
  have hs := ScopedEquation.representativeTransport_satisfied
    h.vertex ν θ (δ.underlyingEquation e') (hθ e')
  rcases hc with hc | hc
  · rw [hc] at hs
    simpa only [e', h.edge.rightInv] using hs
  · rw [hc] at hs
    change ScopedTerm.subst
        (ScopedTerm.representativeConjugateSubst h.vertex ν θ)
        (ε.underlyingEquation (h.edge.forward e')).rhs =
      ScopedTerm.subst
        (ScopedTerm.representativeConjugateSubst h.vertex ν θ)
        (ε.underlyingEquation (h.edge.forward e')).lhs at hs
    have hflip := hs.symm
    simpa [ScopedEquation.Satisfied, e', h.edge.rightInv] using hflip

/-- The converse transports ANY target solution back to the source,
not merely the principal target solution. This establishes a genuine
bijection between the two complete equation-solution spaces. -/
theorem DiagramOverIso.solutions_transport_backward
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (η : Fin ε.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin ε.diagram.presentation.graph.vertexCount))
    (hη : ∀ e, ScopedEquation.Satisfied η (ε.underlyingEquation e)) :
    ∀ e, ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst h.vertex.symm
        (fun w => (ρ (δ.diagram.presentation.map.vertex
          (h.vertex.backward w))).symm) η)
      (δ.underlyingEquation e) := by
  let ν := fun v => ρ (δ.diagram.presentation.map.vertex v)
  intro e
  have hc := h.equation_correspondence ρ hraw e
  change
    ScopedEquation.representativeTransport h.vertex ν
      (δ.underlyingEquation e) =
        ε.underlyingEquation (h.edge.forward e) ∨
    ScopedEquation.representativeTransport h.vertex ν
      (δ.underlyingEquation e) =
        ⟨(ε.underlyingEquation (h.edge.forward e)).rhs,
         (ε.underlyingEquation (h.edge.forward e)).lhs⟩ at hc
  have hs : ScopedEquation.Satisfied η
      (ScopedEquation.representativeTransport h.vertex ν
        (δ.underlyingEquation e)) := by
    rcases hc with hc | hc
    · rw [hc]
      exact hη (h.edge.forward e)
    · rw [hc]
      change ScopedTerm.subst η
          (ε.underlyingEquation (h.edge.forward e)).rhs =
        ScopedTerm.subst η
          (ε.underlyingEquation (h.edge.forward e)).lhs
      exact (hη (h.edge.forward e)).symm
  exact ScopedEquation.representativeTransport_reflects
    h.vertex ν η (δ.underlyingEquation e) hs

/-- A principal solution of the complete source-diagram problem
transports to a PRINCIPAL solution of the complete target-diagram
problem, for any alpha-related raw representatives and any labelled
undirected diagram isomorphism. -/
def DiagramOverIso.principalProblemSolution_transport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution) :
    ε.PrincipalProblemSolution := by
  let p := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    δ.underlyingEquation e
  let q := fun e : Fin ε.diagram.presentation.graph.edgeCount =>
    ε.underlyingEquation e
  let source : ScopedEquation.PrincipalFamilySolution p :=
    { substitution := u.substitution
      solves := u.solves
      principal := u.principal }
  let ν : Fin δ.diagram.presentation.graph.vertexCount →
      VariablePermutation :=
    fun v => ρ (δ.diagram.presentation.map.vertex v)
  let output := ScopedEquation.PrincipalFamilySolution.transport_of_solution_equiv
    p q h.vertex ν source
    (h.solutions_transport_forward ρ hraw)
    (h.solutions_transport_backward ρ hraw)
  exact {
    substitution := output.substitution
    solves := output.solves
    principal := output.principal
  }


/-- Complete positive result: take a principal solution of a source
diagram, transport it along ANY labelled undirected diagram isomorphism
and independent source-star alpha-renamings, then actualise a
corresponding FREE OCCURRENCE ray.

The target's solution is again principal by the preceding theorem,
and its fully coloured residual ray is exactly the alpha/graph
transport of the source's actualised ray.

In particular this covers diagrams with REPEATED source templates,
whose occurrence identity cannot be replaced by a template-ray index.
-/
theorem DiagramOverIso.principalActualiseAt_transport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution)
    (r : δ.FreeRayWitness)
    (s : ε.FreeRayWitness)
    (hp : mapRayPort h.vertex r.port = s.port) :
    (h.principalProblemSolution_transport ρ hraw u).actualiseAt s =
    ScopedTerm.representativeTransport h.vertex
      (fun v => ρ (δ.diagram.presentation.map.vertex v))
      (u.actualiseAt r) := by
  change ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst h.vertex
        (fun v => ρ (δ.diagram.presentation.map.vertex v))
        u.substitution)
      s.scopedTerm =
    ScopedTerm.representativeTransport h.vertex
      (fun v => ρ (δ.diagram.presentation.map.vertex v))
      (ScopedTerm.subst u.substitution r.scopedTerm)
  rw [← h.scopedFreeRayTerm ρ hraw r s hp]
  exact ScopedTerm.subst_representativeConjugate h.vertex
    (fun v => ρ (δ.diagram.presentation.map.vertex v))
    u.substitution r.scopedTerm

end TranscendentalSyntax.SourceStellar
