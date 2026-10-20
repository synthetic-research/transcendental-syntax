import TranscendentalSyntax.TrackBTemplateReindexing
import TranscendentalSyntax.ContractionConstellation

/-!
# Track B — source-index symmetry under a nondeleting star context

Eng–Seiller 2022's Φ+φ update is represented here by
sourceIndicesWithFusedStar: new context at 0, old sources at i+1.
For any context star, we prove that the negative source-index swap
extends across this update, and transport real diagram homomorphisms.
This is NOT a theorem about final execution output multiplicity.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

def swapUnderContext : Nat → Nat
  | 0 => 0
  | i + 1 => swapNegativeSource i + 1

@[simp] theorem swapUnderContext_zero : swapUnderContext 0 = 0 := rfl
@[simp] theorem swapUnderContext_succ (i : Nat) :
    swapUnderContext (i + 1) = swapNegativeSource i + 1 := rfl

theorem swapUnderContext_involutive (i : Nat) :
    swapUnderContext (swapUnderContext i) = i := by
  cases i with
  | zero => rfl
  | succ n =>
    change swapNegativeSource (swapNegativeSource n) + 1 = n + 1
    rw [swapNegativeSource_involutive]

/-- The arbitrary newly adjoined context star is fixed at 0. -/
theorem swapUnderContext_preserves_raw
    (context : RawStar σ) (i : Nat) :
    sourceIndicesWithFusedStar Φ context (swapUnderContext i) =
      sourceIndicesWithFusedStar Φ context i := by
  cases i with
  | zero => rfl
  | succ n =>
    change Φ (swapNegativeSource n) = Φ n
    exact swapNegativeSource_preserves_phi n

def IndexedRay.adjoinContext
    {τ : Signature} {Γ : RawConstellation τ}
    {i : Nat} (context : RawStar τ) (r : IndexedRay Γ i) :
    IndexedRay (sourceIndicesWithFusedStar Γ context) (i + 1) where
  count := r.count
  star := r.star
  found := r.found
  index := r.index

@[simp] theorem IndexedRay.adjoinContext_value
    {τ : Signature} {Γ : RawConstellation τ}
    {i : Nat} (context : RawStar τ) (r : IndexedRay Γ i) :
    (IndexedRay.adjoinContext context r).value = r.value := rfl

def DependencyEdge.adjoinContext
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (context : RawStar τ) (d : DependencyEdge Γ A) :
    DependencyEdge (sourceIndicesWithFusedStar Γ context) A where
  source := d.source + 1
  target := d.target + 1
  left := IndexedRay.adjoinContext context d.left
  right := IndexedRay.adjoinContext context d.right
  dual := by simpa only [IndexedRay.adjoinContext_value] using d.dual

/-- Actual graph homomorphisms, including edge identities, embed
    into a source inventory extended with a new context star. -/
def GraphHomomorphism.adjoinContext
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop} {g : FiniteMultigraph}
    (context : RawStar τ) (h : GraphHomomorphism Γ A g) :
    GraphHomomorphism (sourceIndicesWithFusedStar Γ context) A g where
  vertex := fun v => h.vertex v + 1
  vertexDefined := by
    intro v
    exact h.vertexDefined v
  edge := fun e => DependencyEdge.adjoinContext context (h.edge e)
  preservesSource := by
    intro e
    exact congrArg Nat.succ (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg Nat.succ (h.preservesTarget e)

def PresentedDiagram.adjoinContext
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (context : RawStar τ) (d : PresentedDiagram Γ A) :
    PresentedDiagram (sourceIndicesWithFusedStar Γ context) A where
  presentation := {
    graph := d.presentation.graph
    map := GraphHomomorphism.adjoinContext context d.presentation.map
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- The raw-label symmetry of both canonical linked diagrams extends
    across arbitrary adjoined source contexts without changing graph
    vertex indices or creating a new edge. -/
theorem swapUnderContext_carries_canonical_vertices
    (context : RawStar σ) (first : Bool) (v : Fin 2) :
    swapUnderContext ((GraphHomomorphism.adjoinContext context (graphMap first)).vertex v) =
      (GraphHomomorphism.adjoinContext context (graphMap (!first))).vertex v := by
  change swapNegativeSource ((graphMap first).vertex v) + 1 =
    (graphMap (!first)).vertex v + 1
  exact congrArg Nat.succ
    (swapNegativeSource_carries_vertex_labels first v)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
