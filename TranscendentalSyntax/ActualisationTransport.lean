import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.EquationInvariance

/-!
# Occurrence-indexed actualisation under diagram and alpha transport

Eng--Seiller 2022, Defs. 2.21 and 2.23. This module does not identify
the literal source-template IdRays index with occurrence ports. Instead
it proves that fully coloured occurrence rays can be transported under
a labelled diagram isomorphism and independent bijective source-star
renaming, and that substitution/actualisation commute with this
transport.

The resulting equality is at the level of transported, witnessed
principal-substitution candidates. Principality and the complete
quotient-level output equivalence are separate requirements.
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
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (t : ScopedTerm σ V) : ScopedTerm σ W :=
  ScopedTerm.mapScope f.forward (ScopedTerm.renameLocal ν t)

/-- Conjugate a scoped substitution under the SAME two bijections.
The inverse of the local renaming is essential on input variables. -/
def ScopedTerm.representativeTransportSubst
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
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
    (f : IndexIso V W)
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
theorem DiagramOverIso.scopedFreeRayTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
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
theorem DiagramOverIso.actualiseAt_representativeTransport
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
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
    (f : IndexIso V W)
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
    (f : IndexIso V W)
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
    (f : IndexIso V W)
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
    (f : IndexIso V W)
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
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (η : W → Nat → ScopedTerm σ W) :
    ScopedTerm.representativeConjugateSubst f ν
      (ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η) = η := by
  funext w x
  unfold ScopedTerm.representativeConjugateSubst
  dsimp only [IndexIso.symm]
  change ScopedTerm.representativeTransport f ν
    (ScopedTerm.representativeTransport f.symm
      (fun z => (ν (f.backward z)).symm)
      (η (f.forward (f.backward w))
        ((ν (f.backward w)).forward
          ((ν (f.backward w)).backward x)))) = η w x
  rw [f.rightInv, (ν (f.backward w)).rightInv]
  exact ScopedTerm.representativeTransport_rightInverse f ν (η w x)

/-- Dual left-inverse on the original substitution family. -/
theorem ScopedTerm.conjugateSubst_inverse_left
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.representativeConjugateSubst f.symm
      (fun w => (ν (f.backward w)).symm)
      (ScopedTerm.representativeConjugateSubst f ν θ) = θ := by
  funext v x
  unfold ScopedTerm.representativeConjugateSubst
  dsimp only [IndexIso.symm]
  change ScopedTerm.representativeTransport f.symm
    (fun z => (ν (f.backward z)).symm)
    (ScopedTerm.representativeTransport f ν
      (θ (f.backward (f.forward v))
        ((ν (f.backward (f.forward v))).backward
          ((ν v).forward x)))) = θ v x
  rw [f.leftInv, (ν v).leftInv]
  exact ScopedTerm.representativeTransport_leftInverse f ν (θ v x)

/-- Conjugation is compatible with composition of substitutions.
This equation is the algebraic content of preserving an MGU's
universal factorization, not merely preserving solvability. -/
theorem ScopedTerm.representativeConjugateSubst_comp
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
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
