import TranscendentalSyntax.ContractionResidualEdges
import TranscendentalSyntax.ColouredResidualCompatibility

/-!
# Construct residual source diagrams from one coherent coloured witness

ContractionResidualEdges exposes an HONEST obstacle to reconstructing
a source dependency multigraph: all residual rays must have new
IndexedRay membership, and the resulting pairs must satisfy source
Dual. Erased principal correctness alone does not imply Dual.

This file gives a stronger but transparent SUFFICIENT certificate:
- actual new source labels and indexed ray membership for each end;
- selected-colour membership on the actual residual rays;
- ONE common substitution that makes every left residual source ray
  syntactically equal to the opposite of its right partner;
- reflection of coincidences among new edge-end ports to old ports.

The preceding source-level proof derives each Dual from this common
coloured equation witness. The existing conditional graph assembly
then builds a genuine new PresentedDiagram, including its connected
graph homomorphism and source ray-link simplicity.

The certificate is NOT asserted to follow from Eng's ordinary
colour-erased 2022 correctness or from the thesis §49.37 definition.
-/

namespace TranscendentalSyntax.SourceStellar.ColouredResidualRealisation

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A single common COLOURED solution of the candidate residual
edge family. This is strictly stronger than original correctness and
is not fabricated by reusing independent old Dual witnesses. -/
structure DiagramOver.ColouredResidualCertificate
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
  selectedColourLeft : ∀ e,
    HasSelectedColour A (selectedRay e false).value
  selectedColourRight : ∀ e,
    HasSelectedColour A (selectedRay e true).value
  commonSolution : Nat → Term σ
  colouredEquation : ∀ e,
    Term.subst commonSolution (selectedRay e false).value =
    Term.subst commonSolution
      (Term.opposite (selectedRay e true).value)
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

/-- This is a genuinely source-typed residual graph edge realisation.
No Dual field is assumed; it is PROVED from the single coherent,
colour-sensitive substitution and the selected-colour conditions. -/
def DiagramOver.ColouredResidualCertificate.toResidualEdgeRealisation
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : DiagramOver.ColouredResidualCertificate δ e₀ indices Φ') :
    δ.ResidualEdgeRealisation e₀ indices Φ' where
  vertexLabel := c.vertexLabel
  vertexDefined := c.vertexDefined
  selectedRay := c.selectedRay
  duality := by
    intro e
    exact dual_of_jointColouredInstance A
      (c.selectedRay e false).value
      (c.selectedRay e true).value
      ⟨c.selectedColourLeft e, c.selectedColourRight e,
       c.commonSolution, c.colouredEquation e⟩
  reflectsOldPort := c.reflectsOldPort

/-- A colour-coherent certificate, together with old ray-injectivity,
constructs an actual connected, simple-ray-link source diagram in
the new constellation, not merely a contracted graph carrier. -/
def DiagramOver.ColouredResidualCertificate.toPresentedDiagram
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : DiagramOver.ColouredResidualCertificate δ e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    PresentedDiagram Φ' A :=
  c.toResidualEdgeRealisation.toPresentedDiagram hi

/-- As a final structural step, the newly formed source diagram can
be registered under its actual alpha-quotiented raw constellation. -/
def DiagramOver.ColouredResidualCertificate.toDiagramOver
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (c : DiagramOver.ColouredResidualCertificate δ e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    DiagramOver (quotientOfRaw Φ') A :=
  c.toResidualEdgeRealisation.toDiagramOver hi

end TranscendentalSyntax.SourceStellar.ColouredResidualRealisation
