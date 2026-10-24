import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.EquationInvariance

/-!
# Invariance of actualisation

Actualisation (ES2022 Def 2.23) under diagram isomorphism and α-transport:
occurrence-indexed actualisations transport, and so do principal solutions,
with their universal factorisation.

This module merges `ActualisationTransport`, `PrincipalSolutionTransport` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Occurrence-indexed actualisation under diagram and alpha transport

Eng--Seiller 2022, Defs. 2.21 and 2.23. This module does not identify
the literal source-template IdRays index with occurrence ports. Instead
it proves that fully coloured occurrence rays can be transported under
a labelled diagram isomorphism and independent bijective source-star
renaming, and that substitution/actualisation commute with this
transport.

The resulting equality is at the level of transported, witnessed
substitutions. That a transported principal solution is again principal is
proved in the last section
(`DiagramOverIsomorphism.principalProblemSolution_transport`,
`DiagramOverIsomorphism.principalActualiseAt_transport`). In `Execution`, a
principal solution and its transport give equivalent outputs along the
isomorphism (`DiagramOverIsomorphism.actualisation_outputEquivalent`), so
every presentation of a correct saturated class gives a variant output
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant`).
-/

namespace TranscendentalSyntax.SourceStellar

private theorem indexedRay_value_cast
    {σ : Signature} {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ j) :
    (h.symm ▸ r).value = r.value := by
  cases h
  rfl

private theorem indexedRay_position_cast
    {σ : Signature} {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ j) :
    (h.symm ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- Apply independent occurrence-local alpha-renaming and then
reindex diagram vertices. The source and target scope types may
be different. -/
def ScopedTerm.representativeTransport
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (t : ScopedTerm σ V) : ScopedTerm σ W :=
  ScopedTerm.mapScope f.forward (ScopedTerm.renameLocal ν t)

/-- Conjugate a scoped substitution under the SAME two bijections.
The inverse of the local renaming is essential on input variables. -/
def ScopedTerm.representativeTransportSubst
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V) :
    W → Nat → ScopedTerm σ W :=
  ScopedTerm.transportSubst f
    (fun v x => θ v ((ν v).backward x))

/-- Fully coloured substitution commutes with the joint transport.
This is not a colour-erased equation statement: the head constructors
of the residual terms are unchanged. -/
theorem ScopedTerm.subst_representativeTransport
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst (ScopedTerm.representativeTransportSubst f ν θ)
      (ScopedTerm.representativeTransport f ν t) =
    ScopedTerm.mapScope f.forward (ScopedTerm.subst θ t) := by
  unfold ScopedTerm.representativeTransport
    ScopedTerm.representativeTransportSubst
  rw [ScopedTerm.subst_mapScope, ScopedTerm.subst_renameLocal]

/-- A fully coloured free ray transported across independent alpha
renamings of source templates and a permutation of diagram vertices.
The previously verified scopedRayTerm theorem is for colour-ERASED
equations; this theorem keeps the actual source ray colours. -/
theorem DiagramOverIsomorphism.scopedFreeRayTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (r : δ.FreeRayWitness)
    (s : ε.FreeRayWitness)
    (hp : mapRayPort h.vertex r.port = s.port) :
    ScopedTerm.representativeTransport h.vertex
      (fun v => ρ (δ.diagram.presentation.map.vertex v))
      r.scopedTerm = s.scopedTerm := by
  let v := r.port.vertex
  let w := s.port.vertex
  have hv : h.vertex.forward v = w :=
    congrArg RayPort.vertex hp
  have hpos : r.ray.index.val = s.ray.index.val := by
    calc
      r.ray.index.val = r.port.position := r.position_eq
      _ = s.port.position := congrArg RayPort.position hp
      _ = s.ray.index.val := s.position_eq.symm
  have hidx :
      δ.diagram.presentation.map.vertex v =
      ε.diagram.presentation.map.vertex w := by
    calc
      δ.diagram.presentation.map.vertex v =
        ε.diagram.presentation.map.vertex (h.vertex.forward v) :=
          h.starLabel v
      _ = ε.diagram.presentation.map.vertex w := congrArg _ hv
  let s' : IndexedRay ε.raw
      (δ.diagram.presentation.map.vertex v) :=
    hidx.symm ▸ s.ray
  have hpos' : r.ray.index.val = s'.index.val := by
    change r.ray.index.val = (hidx.symm ▸ s.ray).index.val
    rw [indexedRay_position_cast hidx s.ray]
    exact hpos
  have hval :
      Term.rename
        (ρ (δ.diagram.presentation.map.vertex v)).forward
        r.ray.value = s.ray.value := by
    calc
      Term.rename
          (ρ (δ.diagram.presentation.map.vertex v)).forward
          r.ray.value = s'.value :=
        IndexedRay.value_eq_renamed ρ hraw r.ray s' hpos'
      _ = s.ray.value := indexedRay_value_cast hidx s.ray
  unfold ScopedTerm.representativeTransport
    DiagramOver.FreeRayWitness.scopedTerm
  rw [ScopedTerm.renameLocal_fromTerm,
    ScopedTerm.mapScope_fromTerm, hv, hval]

/-- Occurrence-indexed actualisation of any two explicitly related
solutions is transported exactly, including internal colours.
The target substitution is the conjugate of the source substitution:
this is a concrete, testable condition rather than an assertion
about arbitrary choices of MGUs. -/
theorem DiagramOverIsomorphism.actualiseAt_representativeTransport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution)
    (r : δ.FreeRayWitness)
    (s : ε.FreeRayWitness)
    (hp : mapRayPort h.vertex r.port = s.port)
    (η : Fin ε.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin ε.diagram.presentation.graph.vertexCount))
    (hη : η = ScopedTerm.representativeTransportSubst
        h.vertex
        (fun v => ρ (δ.diagram.presentation.map.vertex v))
        u.substitution) :
    ScopedTerm.subst η s.scopedTerm =
      ScopedTerm.mapScope h.vertex.forward (u.actualiseAt r) := by
  subst η
  rw [← h.scopedFreeRayTerm ρ hraw r s hp]
  exact ScopedTerm.subst_representativeTransport h.vertex
    (fun v => ρ (δ.diagram.presentation.map.vertex v))
    u.substitution r.scopedTerm


/-!
## True conjugation for mathematical principal substitutions

The earlier representativeTransportSubst carries source substitution
outputs only through a graph-scope reindexing, leaving their local
variable names unchanged. This is sufficient for an input-renamed
equation solver but NOT for conjugation of a principal solution under
an isomorphism of the entire variable space.

The following operation conjugates BOTH input and output variables.
-/

/-- Conjugate an entire substitution by the combined bijective
source-local-alpha / graph-vertex-scope reindexing. -/
def ScopedTerm.representativeConjugateSubst
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V) :
    W → Nat → ScopedTerm σ W :=
  fun w x =>
    ScopedTerm.representativeTransport f ν
      (θ (f.backward w) ((ν (f.backward w)).backward x))

/-- Under the TRUE conjugated substitution, substitution commutes
with the *complete* transport, including α-renaming inside output
terms. This is the naturality law required for preserving principal
factorizations. -/
theorem ScopedTerm.subst_representativeConjugate
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν t) =
    ScopedTerm.representativeTransport f ν
      (ScopedTerm.subst θ t) := by
  induction t with
  | var v x =>
      change ScopedTerm.representativeTransport f ν
          (θ (f.backward (f.forward v))
            ((ν (f.backward (f.forward v))).backward
              ((ν v).forward x))) =
        ScopedTerm.representativeTransport f ν (θ v x)
      rw [f.leftInv, (ν v).leftInv]
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (ScopedTerm.representativeConjugateSubst f ν θ)
            (ScopedTerm.representativeTransport f ν (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.representativeTransport f ν
            (ScopedTerm.subst θ (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- No original variable occurrence is lost by changing
representatives: the complete local-alpha / scope transport has
an inverse, with inverse permutations at the reindexed vertices. -/
theorem ScopedTerm.representativeTransport_leftInverse
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (t : ScopedTerm σ V) :
    ScopedTerm.representativeTransport f.symm
      (fun w => (ν (f.backward w)).symm)
      (ScopedTerm.representativeTransport f ν t) = t := by
  induction t with
  | var v x =>
      change ScopedTerm.var (f.backward (f.forward v))
          ((ν (f.backward (f.forward v))).backward
            ((ν v).forward x)) = ScopedTerm.var v x
      rw [f.leftInv, (ν v).leftInv]
  | app head args ih =>
      change ScopedTerm.app head
          (fun i =>
            ScopedTerm.representativeTransport f.symm
              (fun w => (ν (f.backward w)).symm)
              (ScopedTerm.representativeTransport f ν (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Also invertible on target-scoped terms. -/
theorem ScopedTerm.representativeTransport_rightInverse
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (t : ScopedTerm σ W) :
    ScopedTerm.representativeTransport f ν
      (ScopedTerm.representativeTransport f.symm
        (fun w => (ν (f.backward w)).symm) t) = t := by
  induction t with
  | var w x =>
      change ScopedTerm.var (f.forward (f.backward w))
        ((ν (f.backward w)).forward
          ((ν (f.backward w)).backward x)) = ScopedTerm.var w x
      rw [f.rightInv, (ν (f.backward w)).rightInv]
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.representativeTransport f ν
            (ScopedTerm.representativeTransport f.symm
              (fun w => (ν (f.backward w)).symm) (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i


/-- The inverse conjugation restores an arbitrary target substitution,
not merely its evaluation on a selected free ray. -/
theorem ScopedTerm.conjugateSubst_inverse_right
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (η : W → Nat → ScopedTerm σ W) :
    ScopedTerm.representativeConjugateSubst f ν
      (ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η) = η := by
  funext w x
  unfold ScopedTerm.representativeConjugateSubst
  dsimp only [IndexBijection.symm, VariablePermutation.symm]
  simp only [f.rightInv]
  change ScopedTerm.representativeTransport f ν
    (ScopedTerm.representativeTransport f.symm
      (fun z => (ν (f.backward z)).symm)
      (η w ((ν (f.backward w)).forward
        ((ν (f.backward w)).backward x)))) = η w x
  rw [(ν (f.backward w)).rightInv]
  exact ScopedTerm.representativeTransport_rightInverse f ν (η w x)

/-- Dual left-inverse on the original substitution family. -/
theorem ScopedTerm.conjugateSubst_inverse_left
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.representativeConjugateSubst f.symm
      (fun w => (ν (f.backward w)).symm)
      (ScopedTerm.representativeConjugateSubst f ν θ) = θ := by
  funext v x
  unfold ScopedTerm.representativeConjugateSubst
  dsimp only [IndexBijection.symm, VariablePermutation.symm]
  simp only [f.leftInv]
  change ScopedTerm.representativeTransport f.symm
    (fun z => (ν (f.backward z)).symm)
    (ScopedTerm.representativeTransport f ν
      (θ v ((ν v).backward ((ν v).forward x)))) = θ v x
  rw [(ν v).leftInv]
  exact ScopedTerm.representativeTransport_leftInverse f ν (θ v x)

/-- Conjugation is compatible with composition of substitutions.
This equation is the algebraic content of preserving an MGU's
universal factorization, not merely preserving solvability. -/
theorem ScopedTerm.representativeConjugateSubst_comp
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (θ μ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.representativeConjugateSubst f ν
      (fun v x => ScopedTerm.subst μ (θ v x)) =
    (fun w x =>
      ScopedTerm.subst
        (ScopedTerm.representativeConjugateSubst f ν μ)
        ((ScopedTerm.representativeConjugateSubst f ν θ) w x)) := by
  funext w x
  change ScopedTerm.representativeTransport f ν
    (ScopedTerm.subst μ
      (θ (f.backward w) ((ν (f.backward w)).backward x))) =
    ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν μ)
      (ScopedTerm.representativeTransport f ν
        (θ (f.backward w) ((ν (f.backward w)).backward x)))
  exact (ScopedTerm.subst_representativeConjugate f ν μ _).symm

end TranscendentalSyntax.SourceStellar


/-!
## Transport of principal equation-family solutions

This section establishes the universal factorization part of
representative invariance without assuming an executable MGU
algorithm. A mathematical equivalence of the solution sets of the
complete source and target equation problems, under the explicit
conjugation of scoped substitutions, suffices to transport an MGU.

For diagrams, this equivalence is derived from
`DiagramOverIsomorphism.equation_correspondence`, which accounts for
independent source-template alpha-renaming, vertex/edge reindexing and
reversal of undirected links (`DiagramOverIsomorphism.solutions_transport_forward`,
`DiagramOverIsomorphism.solutions_transport_backward`). So a principal
solution transports along every diagram isomorphism
(`DiagramOverIsomorphism.principalProblemSolution_transport`).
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
    (f : IndexBijection V W)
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
    (f : IndexBijection V W)
    (ν : V → VariablePermutation)
    (q : ScopedEquation σ V) : ScopedEquation σ W :=
  ⟨ScopedTerm.representativeTransport f ν q.lhs,
   ScopedTerm.representativeTransport f ν q.rhs⟩

/-- Source solutions are carried to solutions of a transformed
equation; both sides of the equation are transported, never erased. -/
theorem ScopedEquation.representativeTransport_satisfied
    {σ : Signature} {V W : Type}
    (f : IndexBijection V W)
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
    (f : IndexBijection V W)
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
theorem DiagramOverIsomorphism.solutions_transport_forward
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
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
theorem DiagramOverIsomorphism.solutions_transport_backward
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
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
def DiagramOverIsomorphism.principalProblemSolution_transport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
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
theorem DiagramOverIsomorphism.principalActualiseAt_transport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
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
