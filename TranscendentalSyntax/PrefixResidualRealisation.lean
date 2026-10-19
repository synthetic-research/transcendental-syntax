import TranscendentalSyntax.ScopedPrefixFusionDual
import TranscendentalSyntax.ContractionResidualEdges

/-!
# Reconstruct residual source edges in the actual 2022 prefix-only fragment

Unlike ColouredResidualCertificate, this certificate requires NO
additional global colour-sensitive substitution. The source's remaining erased equations stay SOLVABLE after principal
fusion, not generally equal before the next unification step. When
surviving rays have opposite prefixes and wholly plain arguments,
source Dual follows from erased UNIFIABILITY. This matters when a
remaining edge carries variables not yet solved by the first step.

Actual source-index membership, the new graph's vertex labels, and
reflecting identified edge ends back to old ports remain explicit.
We do not claim these data are manufactured by every edge contraction.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A residual constellation whose surviving edges inhabit the
paper-used prefix-only ray fragment and have jointly UNIFIABLE
underlying terms on each edge, without any extra coloured rule. -/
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
  erasedSolvable : ∀ e, ∃ η : Nat → Term σ,
    Term.subst η (Term.underlying (selectedRay e false).value) =
      Term.subst η (Term.underlying (selectedRay e true).value)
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

/-- Even when erased residual edge terms are not literally equal,
    an ordinary common erased UNIFIER suffices to construct
genuine source DUAL edges for the prefix-only fragment. -/
def DiagramOver.PrefixResidualCertificate.toResidualEdgeRealisation
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : δ.PrefixResidualCertificate e₀ indices Φ') :
    δ.ResidualEdgeRealisation e₀ indices Φ' where
  vertexLabel := c.vertexLabel
  vertexDefined := c.vertexDefined
  selectedRay := c.selectedRay
  duality := by
    intro e
    obtain ⟨pol, f, hf, u, v, hl, hr, hu, hv, hp, hn⟩ :=
      c.prefixRays e
    have hsol : ∃ η : Nat → Term σ,
        Term.subst η (Term.underlying (Term.app (.colour pol f hf) u)) =
        Term.subst η (Term.underlying
          (Term.app (.colour (!pol) f hf) v)) := by
      obtain ⟨η, hη⟩ := c.erasedSolvable e
      refine ⟨η, ?_⟩
      rw [← hl, ← hr]
      exact hη
    rw [hl, hr]
    exact dual_prefix_of_erased_unifiable A pol f hf
      u v hu hv hp hn hsol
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
  c.toResidualEdgeRealisation.toPresentedDiagram hi

def DiagramOver.PrefixResidualCertificate.toDiagramOver
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : δ.PrefixResidualCertificate e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    DiagramOver (quotientOfRaw Φ') A :=
  c.toResidualEdgeRealisation.toDiagramOver hi

end TranscendentalSyntax.SourceStellar
