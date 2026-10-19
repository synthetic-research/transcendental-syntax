import TranscendentalSyntax.ContractionReindex
import TranscendentalSyntax.DiagramQuotient

/-!
# A total source-star index allocation for a proposed contraction

Source constellations are Nat-indexed partial families, and their
support may occupy all of Nat. Therefore the hypothesis "pick a
fresh unused Nat index" is *not* a general theorem.

A mathematically explicit alternative renames every old source
index i to i+1, reserving 0 as a fresh index. This does not delete a
star template used by another diagram occurrence. It is a CANDIDATE
for reconstructing a source-labelled contracted diagram, not an
assertion that Eng's thesis §49.33 includes this policy. The
correspondence of whole source diagrams across star-index
renaming is a separate theorem; existing `DiagramOver` quotients do
not quotient source-index permutations.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {A : Bool → Nat → Prop}

/-- The +1 allocation is an explicit bijection between the old
countable index universe and the nonzero new labels. This matters:
we are not assuming that the old constellation has finite support or
contains an unused natural number. -/
def positiveSourceIndexIso :
    IndexIso Nat {i : Nat // i ≠ 0} where
  forward := fun i => ⟨i + 1, by omega⟩
  backward := fun j => j.val - 1
  leftInv := by
    intro i
    simp
  rightInv := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    change i - 1 + 1 = i
    omega

/-- Reindex every template i at i+1, with index zero globally unused. -/
def shiftSourceIndices (Φ : RawConstellation σ) : RawConstellation σ
  | 0 => none
  | n + 1 => Φ n

@[simp] theorem shiftSourceIndices_zero (Φ : RawConstellation σ) :
    shiftSourceIndices Φ 0 = none := rfl

@[simp] theorem shiftSourceIndices_succ
    (Φ : RawConstellation σ) (i : Nat) :
    shiftSourceIndices Φ (i + 1) = Φ i := rfl

theorem shiftSourceIndices_occurs_iff
    (Φ : RawConstellation σ) (i : Nat) :
    Occurs (shiftSourceIndices Φ) (i + 1) ↔ Occurs Φ i := by
  rfl

/-- The same exact indexed ray, with only its *template label* shifted.
Colours, raw terms, ray cardinality and selected position are unchanged. -/
def IndexedRay.shiftSourceIndex
    {Φ : RawConstellation σ} {i : Nat}
    (r : IndexedRay Φ i) :
    IndexedRay (shiftSourceIndices Φ) (i + 1) where
  count := r.count
  star := r.star
  found := r.found
  index := r.index

@[simp] theorem IndexedRay.shiftSourceIndex_value
    {Φ : RawConstellation σ} {i : Nat}
    (r : IndexedRay Φ i) :
    r.shiftSourceIndex.value = r.value := rfl

/-- Dual dependency edges survive a uniform injection of source-star
template indices; the actual ray terms and their duality witness do
not change. -/
def DependencyEdge.shiftSourceIndex
    {Φ : RawConstellation σ}
    (d : DependencyEdge Φ A) :
    DependencyEdge (shiftSourceIndices Φ) A where
  source := d.source + 1
  target := d.target + 1
  left := d.left.shiftSourceIndex
  right := d.right.shiftSourceIndex
  dual := by
    simpa using d.dual

/-- The source-index shift transports an entire pre-existing graph
homomorphism, without changing the underlying diagram graph, its
edge identities, or any endpoint ray position. -/
def GraphHomomorphism.shiftSourceIndex
    {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (h : GraphHomomorphism Φ A g) :
    GraphHomomorphism (shiftSourceIndices Φ) A g where
  vertex := fun v => h.vertex v + 1
  vertexDefined := by
    intro v
    exact h.vertexDefined v
  edge := fun e => (h.edge e).shiftSourceIndex
  preservesSource := by
    intro e
    exact congrArg Nat.succ (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg Nat.succ (h.preservesTarget e)

/-- A full source diagram has a shifted-index presentation with
exactly the same connected graph and exactly the same ray-link graph.
This is transport to a *different source constellation*, not
equality in the existing SourceDiagram quotient. -/
def PresentedDiagram.shiftSourceIndex
    {Φ : RawConstellation σ}
    (δ : PresentedDiagram Φ A) :
    PresentedDiagram (shiftSourceIndices Φ) A where
  presentation := {
    graph := δ.presentation.graph
    map := δ.presentation.map.shiftSourceIndex
  }
  connected := δ.connected
  rayLinksSimple := by
    change SimpleRayLinks δ.presentation
    exact δ.rayLinksSimple

/-- Unconditionally adjoin one fused source star at reserved index 0.
Unlike picking a fresh Nat, this works even for fully-supported
countable constellations and never deletes an old source template. -/
def sourceIndicesWithFusedStar
    (Φ : RawConstellation σ) (fused : RawStar σ) :
    RawConstellation σ
  | 0 => some fused
  | n + 1 => Φ n

@[simp] theorem sourceIndicesWithFusedStar_zero
    (Φ : RawConstellation σ) (fused : RawStar σ) :
    sourceIndicesWithFusedStar Φ fused 0 = some fused := rfl

@[simp] theorem sourceIndicesWithFusedStar_succ
    (Φ : RawConstellation σ) (fused : RawStar σ) (i : Nat) :
    sourceIndicesWithFusedStar Φ fused (i + 1) = Φ i := rfl

/-- The updated template index for each contracted vertex: the new
fused occurrence uses 0 and each unaffected old occurrence retains
its full original source template under the +1 reindexing. -/
def DiagramOver.shiftedContractionVertexLabel
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat
  | .inr _ => 0
  | .inl v => δ.diagram.presentation.map.vertex v.val + 1

/-- Full vertex-domain admissibility without ANY global-fresh-index
assumption: all old stars are still present at their shifted labels,
including arbitrarily many repeated occurrences of a selected
template. A substituted fused star is still an input parameter. -/
theorem DiagramOver.shiftedContractionVertexLabel_defined
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ)
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (sourceIndicesWithFusedStar δ.raw fused)
      (δ.shiftedContractionVertexLabel e₀ v) := by
  cases v with
  | inr u =>
      cases u
      change (some fused).isSome = true
      rfl
  | inl u =>
      change (δ.raw (δ.diagram.presentation.map.vertex u.val)).isSome = true
      exact δ.diagram.presentation.map.vertexDefined u.val

/-- Every Fin-indexed re-enumeration of the contracted graph admits
the same total candidate source-vertex labels. -/
theorem DiagramOver.shiftedFinContractionVertexDefined
    {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (fused : RawStar σ) :
    ∀ v : Fin indices.vertexCount,
      Occurs (sourceIndicesWithFusedStar δ.raw fused)
        (δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward v)) := by
  intro v
  exact δ.shiftedContractionVertexLabel_defined e₀ fused
    (indices.vertex.forward v)

end TranscendentalSyntax.SourceStellar
