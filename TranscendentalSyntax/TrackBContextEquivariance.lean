import TranscendentalSyntax.TrackBSourceContextSwap

/-!
# Track B — arbitrary diagram transport under context source automorphisms

An inventory-preserving source-index map π acts on the actual
dependency multigraph and on any finite connected source diagram:
vertex indices and edge indices of the diagram remain fixed,
while source-template labels are transformed by π. We verify
source-star lookup, ray positions, duality, connectedness and
occurrence-simple link validity.

For the Φ+φ context construction of TrackBSourceContextSwap, the
extended negative-slot involution is such an automorphism for ANY
adjoined star. This is structural equivariance; it is NOT yet a
theorem about saturation, correctness or the Ex output quotient.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A source ray can be relabelled by any permutation-like map
whose action leaves the actual source star lookup unchanged.
No inverse is required just to construct the forward ray. -/
def IndexedRay.relabelAtPreservedSource
    {τ : Signature} {Γ : RawConstellation τ}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    {i : Nat} (r : IndexedRay Γ i) : IndexedRay Γ (π i) where
  count := r.count
  star := r.star
  found := (hp i).trans r.found
  index := r.index

@[simp] theorem IndexedRay.relabelAtPreservedSource_value
    {τ : Signature} {Γ : RawConstellation τ}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    {i : Nat} (r : IndexedRay Γ i) :
    (IndexedRay.relabelAtPreservedSource π hp r).value = r.value := rfl

/-- Transport a real dependency edge (both source indices, both
indexed ray ports and its duality certificate), retaining its
actual equation values. -/
def DependencyEdge.relabelAtPreservedSource
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    (d : DependencyEdge Γ A) : DependencyEdge Γ A where
  source := π d.source
  target := π d.target
  left := IndexedRay.relabelAtPreservedSource π hp d.left
  right := IndexedRay.relabelAtPreservedSource π hp d.right
  dual := by
    simpa only [IndexedRay.relabelAtPreservedSource_value] using d.dual

/-- The complete finite source diagram homomorphism is relabelled.
The underlying graph and its distinct edge occurrences do not
change. The edge's term and ray-position inventory is unchanged. -/
def GraphHomomorphism.relabelAtPreservedSource
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop} {g : FiniteMultigraph}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    (h : GraphHomomorphism Γ A g) : GraphHomomorphism Γ A g where
  vertex := fun v => π (h.vertex v)
  vertexDefined := by
    intro v
    change (Γ (π (h.vertex v))).isSome
    rw [hp]
    exact h.vertexDefined v
  edge := fun e => DependencyEdge.relabelAtPreservedSource π hp (h.edge e)
  preservesSource := by
    intro e
    exact congrArg π (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg π (h.preservesTarget e)

/-- Every actual valid connected and occurrence-simple diagram is
transported into another valid diagram of the *same raw source*.
This holds regardless of the number of graph edges and vertices. -/
def PresentedDiagram.relabelAtPreservedSource
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    (d : PresentedDiagram Γ A) : PresentedDiagram Γ A where
  presentation := {
    graph := d.presentation.graph
    map := GraphHomomorphism.relabelAtPreservedSource π hp
      d.presentation.map
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- The *occurrence*-level ray ports and graph edge inventory are
unchanged by source-index relabelling, not merely equivalent as sets. -/
theorem reindexedDiagram_same_incidence
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hp : ∀ i, Γ (π i) = Γ i)
    (d : PresentedDiagram Γ A)
    (e : Fin d.presentation.graph.edgeCount) :
    (PresentedDiagram.relabelAtPreservedSource π hp d).presentation.leftPort e =
      d.presentation.leftPort e ∧
    (PresentedDiagram.relabelAtPreservedSource π hp d).presentation.rightPort e =
      d.presentation.rightPort e := by
  exact ⟨rfl, rfl⟩

/-- Apply the fully general graph transport to the genuine
nondeleting context inventory, with the new context star fixed.
This acts on ALL valid connected diagrams after context addition,
including those that use the newly adjoined star. -/
def reindexContextDiagram
    (context : RawStar σ)
    (d : PresentedDiagram (sourceIndicesWithFusedStar Φ context) C) :
    PresentedDiagram (sourceIndicesWithFusedStar Φ context) C :=
  PresentedDiagram.relabelAtPreservedSource swapUnderContext
    (swapUnderContext_preserves_raw context) d

/-- For an arbitrary connected diagram over the extended source,
applying the extended swap twice restores every actual source
vertex label, with exactly the same graph and port incidence. -/
theorem reindexContextDiagram_twice_vertex
    (context : RawStar σ)
    (d : PresentedDiagram (sourceIndicesWithFusedStar Φ context) C)
    (v : Fin d.presentation.graph.vertexCount) :
    (reindexContextDiagram context
      (reindexContextDiagram context d)).presentation.map.vertex v =
        d.presentation.map.vertex v := by
  change swapUnderContext (swapUnderContext
    (d.presentation.map.vertex v)) = d.presentation.map.vertex v
  exact swapUnderContext_involutive _

theorem reindexContextDiagram_preserves_incidence
    (context : RawStar σ)
    (d : PresentedDiagram (sourceIndicesWithFusedStar Φ context) C)
    (e : Fin d.presentation.graph.edgeCount) :
    (reindexContextDiagram context d).presentation.leftPort e =
      d.presentation.leftPort e ∧
    (reindexContextDiagram context d).presentation.rightPort e =
      d.presentation.rightPort e := by
  exact reindexedDiagram_same_incidence
    swapUnderContext (swapUnderContext_preserves_raw context) d e

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
