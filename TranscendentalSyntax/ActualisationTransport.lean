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

end TranscendentalSyntax.SourceStellar
