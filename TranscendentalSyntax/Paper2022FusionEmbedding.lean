import TranscendentalSyntax.ObjectiveCanonicalResidualDiagram
import TranscendentalSyntax.ContractionFreshIndex

/-!
# Eng–Seiller 2022 Def. 2.22: source constellation inclusion, not equality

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
def DiagramOver.paper2022FusionRaw
    (δ : DiagramOver Ψ A) (fused : RawStar σ) : RawConstellation σ :=
  sourceIndicesWithFusedStar δ.raw fused

/-- Canonical inclusion of the 2022 nondeleting source inventory
into the later occurrence-expanded source inventory:
fused 0 ↦ 0, old template (i+1) ↦ (vertexCount+1+i).
The occurrence-specific materialized block at 1..vertexCount is
separate and not in this index map's image. -/
def DiagramOver.paper2022ToExpandedIndex
    (δ : DiagramOver Ψ A) : Nat → Nat
  | 0 => 0
  | i + 1 => δ.diagram.presentation.graph.vertexCount + 1 + i

@[simp] theorem DiagramOver.paper2022ToExpandedIndex_zero
    (δ : DiagramOver Ψ A) :
    δ.paper2022ToExpandedIndex 0 = 0 := rfl

@[simp] theorem DiagramOver.paper2022ToExpandedIndex_succ
    (δ : DiagramOver Ψ A) (i : Nat) :
    δ.paper2022ToExpandedIndex (i + 1) =
      δ.diagram.presentation.graph.vertexCount + 1 + i := rfl

/-- The source-index correspondence is faithful even with infinitely
many old star templates. No fresh unused Nat index is hypothesized. -/
theorem DiagramOver.paper2022ToExpandedIndex_injective
    (δ : DiagramOver Ψ A) :
    Function.Injective δ.paper2022ToExpandedIndex := by
  intro i j hij
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [DiagramOver.paper2022ToExpandedIndex] at hij
          omega
  | succ i =>
      cases j with
      | zero =>
          simp only [DiagramOver.paper2022ToExpandedIndex] at hij
          omega
      | succ j =>
          simp only [DiagramOver.paper2022ToExpandedIndex] at hij
          congr 1
          omega

/-- Source-fidelity equality of the FULL raw indexed star: every
source template retained by the 2022 paper-style Φ+φ inventory is
identically present under our injection into the expanded source. -/
theorem DiagramOver.paper2022FusionRaw_embeds
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) (i : Nat) :
    δ.occurrenceExpandedConstellation θ fused
      (δ.paper2022ToExpandedIndex i) =
    δ.paper2022FusionRaw fused i := by
  cases i with
  | zero => rfl
  | succ i =>
      change δ.occurrenceExpandedConstellation θ fused
        (δ.diagram.presentation.graph.vertexCount + 1 + i) =
        δ.raw i
      exact δ.occurrenceExpanded_oldTemplate θ fused i

/-- Transport an ACTUAL IndexedRay, with its original ray position
and complete coloured term, across the source-index injection. -/
def IndexedRay.paper2022ToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.paper2022FusionRaw fused) i) :
    IndexedRay (δ.occurrenceExpandedConstellation θ fused)
      (δ.paper2022ToExpandedIndex i) where
  count := r.count
  star := r.star
  found := (δ.paper2022FusionRaw_embeds θ fused i).trans r.found
  index := r.index

@[simp] theorem IndexedRay.paper2022ToExpanded_value
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.paper2022FusionRaw fused) i) :
    (r.paper2022ToExpanded (θ := θ)).value = r.value := rfl

@[simp] theorem IndexedRay.paper2022ToExpanded_position
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {i : Nat}
    (r : IndexedRay (δ.paper2022FusionRaw fused) i) :
    (r.paper2022ToExpanded (θ := θ)).index.val = r.index.val := rfl

/-- The embedding also transports a source DEPENDENCY edge and its
Dual proof without altering either endpoint's full coloured term,
finite position, or polarity. This is edge inclusion, not equality
of the two ambient dependency graphs. -/
def DependencyEdge.paper2022ToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ}
    (d : DependencyEdge (δ.paper2022FusionRaw fused) A) :
    DependencyEdge (δ.occurrenceExpandedConstellation θ fused) A where
  source := δ.paper2022ToExpandedIndex d.source
  target := δ.paper2022ToExpandedIndex d.target
  left := d.left.paper2022ToExpanded (θ := θ)
  right := d.right.paper2022ToExpanded (θ := θ)
  dual := by simpa using d.dual

/-- Any diagram homomorphism already valid over the paper-style
nondeleting Φ+φ inventory is valid, with the SAME graph and edge
identities, after lifting each source index into the expanded family.
This proves one-way inclusion of diagram representations; it does
NOT prove every diagram over the larger expanded family descends. -/
def GraphHomomorphism.paper2022ToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ} {g : FiniteMultigraph}
    (h : GraphHomomorphism (δ.paper2022FusionRaw fused) A g) :
    GraphHomomorphism (δ.occurrenceExpandedConstellation θ fused) A g where
  vertex := fun v => δ.paper2022ToExpandedIndex (h.vertex v)
  vertexDefined := by
    intro v
    have hv := h.vertexDefined v
    unfold Occurs at hv ⊢
    rw [δ.paper2022FusionRaw_embeds θ fused]
    exact hv
  edge := fun e => (h.edge e).paper2022ToExpanded (θ := θ)
  preservesSource := by
    intro e
    exact congrArg δ.paper2022ToExpandedIndex (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg δ.paper2022ToExpandedIndex (h.preservesTarget e)

/-- Full diagrams over the 2022 Φ+φ inventory lift to the expanded
inventory with unchanged finite graph and ray-link simplicity. This
is a strictly one-directional representation embedding, not an
equivalence of executions, saturation, or source fusion rules. -/
def PresentedDiagram.paper2022ToExpanded
    {δ : DiagramOver Ψ A}
    {θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)}
    {fused : RawStar σ}
    (d : PresentedDiagram (δ.paper2022FusionRaw fused) A) :
    PresentedDiagram (δ.occurrenceExpandedConstellation θ fused) A where
  presentation := {
    graph := d.presentation.graph
    map := d.presentation.map.paper2022ToExpanded (θ := θ)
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
    ∀ i : Nat, δ.paper2022ToExpandedIndex i ≠ v.val + 1 := by
  intro i
  cases i with
  | zero =>
      simp
  | succ i =>
      simp only [DiagramOver.paper2022ToExpandedIndex]
      have hv := v.isLt
      omega

/-- Thus the map of source INDEX INVENTORIES is not surjective as
soon as the old diagram has a vertex. The theorem does not claim
different α-equivalence classes of stars or a strict difference of
dependency-edge sets: those are stronger questions. -/
theorem DiagramOver.paper2022ToExpandedIndex_not_surjective
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    ¬ Function.Surjective δ.paper2022ToExpandedIndex := by
  intro h
  obtain ⟨i, hi⟩ := h (v.val + 1)
  exact δ.expanded_extraOccurrence_not_from_paper v i hi

end TranscendentalSyntax.SourceStellar
