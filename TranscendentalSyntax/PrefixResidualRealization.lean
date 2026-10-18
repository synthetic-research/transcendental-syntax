import TranscendentalSyntax.ScopedPrefixFusionDual
import TranscendentalSyntax.ContractionResidualEdges

/-!
# Reconstruct residual source edges in the actual 2022 prefix-only fragment

Unlike ColouredResidualCertificate, this certificate requires NO
additional global colour-sensitive substitution. The source's own
underlying equation after fusion is already solved, and if the
surviving rays have opposing coloured prefixes with wholly plain
arguments then source Dual follows from equality of erasures.

Actual source-index membership, the new graph's vertex labels, and
reflecting identified edge ends back to old ports remain explicit.
We do not claim these data are manufactured by every edge contraction.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A residual constellation whose surviving edges inhabit the
paper-used prefix-only ray fragment and have ALREADY EQUAL
underlying terms, without any extra coloured unification rule. -/
structure DiagramOver.PrefixResidualCertificate
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (Φ' : RawConstellation σ) where
  vertexLabel : Fin indices.vertexCount → Nat
  vertexDefined : ∀ v, Occurs Φ' (vertexLabel v)
  selectedRay : (e : Fin indices.edgeCount) → (side : Bool) →
    IndexedRay Φ'
      (vertexLabel
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e))
  prefixRays :
    ∀ e, ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (u v : Fin (σ.arity f) → Term σ),
      (selectedRay e false).value =
        Term.app (.colour pol f hf) u ∧
      (selectedRay e true).value =
        Term.app (.colour (!pol) f hf) v ∧
      (∀ i, PlainTerm (u i)) ∧
      (∀ i, PlainTerm (v i)) ∧
      A pol f ∧ A (!pol) f
  erasedEqual : ∀ e,
    Term.underlying (selectedRay e false).value =
      Term.underlying (selectedRay e true).value
  reflectsOldPort :
    ∀ (e f : Fin indices.edgeCount) (s t : Bool),
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (selectedRay e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (selectedRay f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- The ordinary erased-equation witness suffices to construct
genuine source DUAL edges for the prefix-only fragment. -/
def DiagramOver.PrefixResidualCertificate.toResidualEdgeRealization
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : δ.PrefixResidualCertificate e₀ indices Φ') :
    δ.ResidualEdgeRealization e₀ indices Φ' where
  vertexLabel := c.vertexLabel
  vertexDefined := c.vertexDefined
  selectedRay := c.selectedRay
  duality := by
    intro e
    obtain ⟨pol, f, hf, u, v, hl, hr, hu, hv, hp, hn⟩ :=
      c.prefixRays e
    have heq : Term.underlying (Term.app (.colour pol f hf) u) =
        Term.underlying (Term.app (.colour (!pol) f hf) v) := by
      rw [← hl, ← hr]
      exact c.erasedEqual e
    have hj := prefix_joint_of_erased_equality A pol f hf
      u v hu hv hp hn heq
    rw [hl, hr]
    exact dual_of_jointColouredInstance A _ _ hj
  reflectsOldPort := c.reflectsOldPort

/-- Conditional construction of a real connected residual source
diagram, without postulating a common coloured unifier. -/
def DiagramOver.PrefixResidualCertificate.toPresentedDiagram
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : δ.PrefixResidualCertificate e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    PresentedDiagram Φ' A :=
  c.toResidualEdgeRealization.toPresentedDiagram hi

def DiagramOver.PrefixResidualCertificate.toDiagramOver
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : δ.PrefixResidualCertificate e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    DiagramOver (quotientOfRaw Φ') A :=
  c.toResidualEdgeRealization.toDiagramOver hi

end TranscendentalSyntax.SourceStellar
