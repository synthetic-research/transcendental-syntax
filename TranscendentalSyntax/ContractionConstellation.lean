import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.DiagramQuotient
import TranscendentalSyntax.ContractionOccurrenceStars

/-!
# The constellation of one contraction step

ES2022 Def 2.22 puts the residual diagram over Φ+φ, the old constellation
with the fused star added. This module defines that constellation, with the
fused star at index 0 and the old templates shifted by one, and compares it
with the occurrence-expanded constellation.

This module merges `ContractionFreshIndex`, `ContractionConstellation` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## A total source-star index allocation for a proposed contraction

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
def positiveSourceIndexBijection :
    IndexBijection Nat {i : Nat // i ≠ 0} where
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


/-!
## Eng–Seiller 2022 Def. 2.22: source constellation inclusion, not equality

Eng–Seiller's 2022 Definition 2.22 states that fusion creates a diagram
over D[Φ + φ; A], with the original constellation Φ still present and
a new fused star φ. Our concrete Nat-indexed presentation of that
nondeleting inventory is `sourceIndicesWithFusedStar δ.raw fused`:
source index 0 contains φ; source index i+1 contains old template i.

The occurrence-expanded source constructor from PR #42 is NOT that
same raw family: after the fused star at 0, it also materializes a
separately substituted star for EACH original diagram occurrence,
then preserves every old source template at a disjoint offset.

Here we build a fully explicit source-index embedding from the
nondeleting inventory into the expanded one, preserving every source
star, IndexedRay value and position, and dependency-edge Dual witness.
We also prove that the embedding omits an inhabited indexed star
for EVERY diagram occurrence. This establishes an exact structural
relationship, but does NOT imply equality of dependency graphs,
saturation, execution, or the thesis §49.33 global-deletion rule.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The paper-style nondeleting fused constellation written with
our explicit Nat source-index convention (fused index 0; originals
at i+1). This is a representation of Φ + φ, *not* an assertion
about the thesis's distinct global-deleting index update. -/
def DiagramOver.withFusedStar
    (δ : DiagramOver Ψ A) (fused : RawStar σ) : RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw fused

/-- Canonical inclusion of the 2022 nondeleting source inventory
into the later occurrence-expanded source inventory:
fused 0 ↦ 0, old template (i+1) ↦ (vertexCount+1+i).
The occurrence-specific materialized block at 1..vertexCount is
separate and not in this index map's image. -/
def DiagramOver.nondeletingToExpandedIndex
    (δ : DiagramOver Ψ A) : Nat → Nat
  | 0 => 0
  | i + 1 => δ.diagram.presentation.graph.vertexCount + 1 + i

@[simp] theorem DiagramOver.nondeletingToExpandedIndex_zero
    (δ : DiagramOver Ψ A) :
    δ.nondeletingToExpandedIndex 0 = 0 := rfl

@[simp] theorem DiagramOver.nondeletingToExpandedIndex_succ
    (δ : DiagramOver Ψ A) (i : Nat) :
    δ.nondeletingToExpandedIndex (i + 1) =
      δ.diagram.presentation.graph.vertexCount + 1 + i := rfl

/-- The source-index correspondence is faithful even with infinitely
many old star templates. No fresh unused Nat index is hypothesized. -/
theorem DiagramOver.nondeletingToExpandedIndex_injective
    (δ : DiagramOver Ψ A) :
    Function.Injective δ.nondeletingToExpandedIndex := by
  intro i j hij
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [DiagramOver.nondeletingToExpandedIndex] at hij
          omega
  | succ i =>
      cases j with
      | zero =>
          simp only [DiagramOver.nondeletingToExpandedIndex] at hij
          omega
      | succ j =>
          simp only [DiagramOver.nondeletingToExpandedIndex] at hij
          congr 1
          omega

/-- Source-fidelity equality of the FULL raw indexed star: every
source template retained by the 2022 paper-style Φ+φ inventory is
identically present under our injection into the expanded source. -/
theorem DiagramOver.withFusedStar_embeds
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) (i : Nat) :
    δ.occurrenceExpandedConstellation θ fused
      (δ.nondeletingToExpandedIndex i) =
    δ.withFusedStar fused i := by
  cases i with
  | zero => rfl
  | succ i =>
      change δ.occurrenceExpandedConstellation θ fused
        (δ.diagram.presentation.graph.vertexCount + 1 + i) =
        δ.raw i
      exact δ.occurrenceExpanded_oldTemplate θ fused i

/-- Transport an ACTUAL IndexedRay, with its original ray position
and complete coloured term, across the source-index injection. -/
def IndexedRay.nondeletingToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.withFusedStar fused) i) :
    IndexedRay (δ.occurrenceExpandedConstellation θ fused)
      (δ.nondeletingToExpandedIndex i) where
  count := r.count
  star := r.star
  found := (δ.withFusedStar_embeds θ fused i).trans r.found
  index := r.index

@[simp] theorem IndexedRay.nondeletingToExpanded_value
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.withFusedStar fused) i) :
    (r.nondeletingToExpanded (θ := θ)).value = r.value := rfl

@[simp] theorem IndexedRay.nondeletingToExpanded_position
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.withFusedStar fused) i) :
    (r.nondeletingToExpanded (θ := θ)).index.val = r.index.val := rfl

/-- The embedding also transports a source DEPENDENCY edge and its
Dual proof without altering either endpoint's full coloured term,
finite position, or polarity. This is edge inclusion, not equality
of the two ambient dependency graphs. -/
def DependencyEdge.nondeletingToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ}
    (d : DependencyEdge (δ.withFusedStar fused) A) :
    DependencyEdge (δ.occurrenceExpandedConstellation θ fused) A where
  source := δ.nondeletingToExpandedIndex d.source
  target := δ.nondeletingToExpandedIndex d.target
  left := d.left.nondeletingToExpanded (θ := θ)
  right := d.right.nondeletingToExpanded (θ := θ)
  dual := by simpa using d.dual

/-- Any diagram homomorphism already valid over the paper-style
nondeleting Φ+φ inventory is valid, with the SAME graph and edge
identities, after lifting each source index into the expanded family.
This proves one-way inclusion of diagram representations; it does
NOT prove every diagram over the larger expanded family descends. -/
def GraphHomomorphism.nondeletingToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {g : FiniteMultigraph}
    (h : GraphHomomorphism (δ.withFusedStar fused) A g) :
    GraphHomomorphism (δ.occurrenceExpandedConstellation θ fused) A g where
  vertex := fun v => δ.nondeletingToExpandedIndex (h.vertex v)
  vertexDefined := by
    intro v
    have hv := h.vertexDefined v
    unfold Occurs at hv ⊢
    rw [δ.withFusedStar_embeds θ fused]
    exact hv
  edge := fun e => (h.edge e).nondeletingToExpanded (θ := θ)
  preservesSource := by
    intro e
    exact congrArg δ.nondeletingToExpandedIndex (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg δ.nondeletingToExpandedIndex (h.preservesTarget e)

/-- Full diagrams over the 2022 Φ+φ inventory lift to the expanded
inventory with unchanged finite graph and ray-link simplicity. This
is a strictly one-directional representation embedding, not an
equivalence of executions, saturation, or source fusion rules. -/
def PresentedDiagram.nondeletingToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ}
    (d : PresentedDiagram (δ.withFusedStar fused) A) :
    PresentedDiagram (δ.occurrenceExpandedConstellation θ fused) A where
  presentation := {
    graph := d.presentation.graph
    map := d.presentation.map.nondeletingToExpanded (θ := θ)
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- Every separately materialized old diagram occurrence inhabits
the expanded constellation at its own source index. -/
theorem DiagramOver.expanded_extraOccurrence_present
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    Occurs (δ.occurrenceExpandedConstellation θ fused) (v.val + 1) := by
  change (δ.occurrenceExpandedConstellation θ fused (v.val + 1)).isSome = true
  rw [δ.occurrenceExpanded_oldVertex θ fused v]
  rfl

/-- No extra old-occurrence position is in the image of the
paper-style source-index embedding, independently of the old ambient
source constellation's support or α-equivalence of source stars. -/
theorem DiagramOver.expanded_extraOccurrence_not_from_paper
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    ∀ i : Nat, δ.nondeletingToExpandedIndex i ≠ v.val + 1 := by
  intro i
  cases i with
  | zero =>
      simp
  | succ i =>
      simp only [DiagramOver.nondeletingToExpandedIndex]
      have hv := v.isLt
      omega

/-- Thus the map of source INDEX INVENTORIES is not surjective as
soon as the old diagram has a vertex. The theorem does not claim
different α-equivalence classes of stars or a strict difference of
dependency-edge sets: those are stronger questions. -/
theorem DiagramOver.nondeletingToExpandedIndex_not_surjective
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    ¬ Function.Surjective δ.nondeletingToExpandedIndex := by
  intro h
  obtain ⟨i, hi⟩ := h (v.val + 1)
  exact δ.expanded_extraOccurrence_not_from_paper v i hi

end TranscendentalSyntax.SourceStellar
