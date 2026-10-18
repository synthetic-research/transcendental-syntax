import TranscendentalSyntax.ContractionIncidence

/-!
# Ray ports on the contracted graph carrier

A contracted ray port records the *new* graph vertex together with the
specific surviving ray position of an *original diagram occurrence*.
The locality equality is part of the type. This does not identify two
old ports that happen to share one source-star template or ray value.

All surviving ports are carried over, not just the endpoints of
surviving edges, so original free-ray occurrences are retained as
well. This makes the topology-to-ray bridge explicit for both selected
self-loops and non-loop edges. No claim is made yet that the resulting
types have been repacked into Fin-indexed source stars or that the
updated constellation defines a source diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Ray occurrence in the residual graph: an old nonconsumed port
attached to the exact image of its old graph vertex under contraction. -/
structure DiagramOver.ContractedRayPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) where
  vertex : δ.diagram.presentation.graph.ContractedVertices e₀
  original : δ.ResidualPort e₀
  located : vertex =
    δ.diagram.presentation.graph.contractVertex e₀ original.val.vertex

/-- Canonical lift of any surviving occurrence to its new graph vertex,
without discarding occurrence identity or the old position. -/
def DiagramOver.transportResidualPort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) : δ.ContractedRayPort e₀ where
  vertex := δ.diagram.presentation.graph.contractVertex e₀ p.val.vertex
  original := p
  located := rfl

/-- Transporting back to the original nonconsumed port is a bijection;
in particular graph contraction cannot silently merge equal source-star
ray values from distinct old occurrences. -/
def DiagramOver.contractedPortIso
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    IndexIso (δ.ResidualPort e₀) (δ.ContractedRayPort e₀) where
  forward := δ.transportResidualPort e₀
  backward := DiagramOver.ContractedRayPort.original
  leftInv := by intro p; rfl
  rightInv := by
    intro p
    cases p with
    | mk v o h =>
      cases h
      rfl

/-- A surviving edge end is genuinely a port *at the corresponding
new endpoint vertex*, even for an edge that becomes a graph loop. -/
def DiagramOver.contractedEndpointPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) : δ.ContractedRayPort e₀ :=
  δ.transportResidualPort e₀ (δ.residualEndpointPort hi e₀ e side)

theorem DiagramOver.contractedEndpointPort_vertex
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    (δ.contractedEndpointPort hi e₀ e side).vertex =
    if side then
      δ.diagram.presentation.graph.contractedTarget e₀ e
    else
      δ.diagram.presentation.graph.contractedSource e₀ e := by
  cases side <;> rfl

/-- Distinct retained (edge, side) incidences cannot map to an
identical contracted ray port, even if their graph vertices have
been identified by the contraction. -/
theorem DiagramOver.contractedEndpointPort_injective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Function.Injective
      (fun es : δ.diagram.presentation.graph.ContractedEdges e₀ × Bool =>
        δ.contractedEndpointPort hi e₀ es.1 es.2) := by
  intro x y h
  apply δ.residualEndpoint_injective hi e₀
  exact congrArg DiagramOver.ContractedRayPort.original h

/-- The exact residual-edge incidence predicate uses original
edge identities, but it is now attached to a contracted ray port. -/
def DiagramOver.ContractedPortIncident
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) : Prop :=
  ∃ e : δ.diagram.presentation.graph.ContractedEdges e₀,
    PortUsedBy δ p.original.val e.val

/-- The graph contraction leaves the *old occurrence-local* incidence
status unchanged on every surviving ray, including unused rays.
This does not equate the predicate with Eng's dependency-graph degree
formula for free(δ) in thesis §49.21. -/
theorem DiagramOver.contractedPortIncident_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) :
    δ.ContractedPortIncident e₀ p ↔
      PortIncident δ p.original.val := by
  exact δ.residualPortIncident_iff_original e₀ p.original

/-- Every available, originally free ray occurrence remains free as a
contracted port, not just the endpoints of linked rays. -/
theorem DiagramOver.contractedPortFree_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedRayPort e₀) :
    (PortAvailable δ p.original.val ∧
      ¬ δ.ContractedPortIncident e₀ p) ↔
      FreePort δ p.original.val := by
  exact δ.residualPort_free_iff_original e₀ p.original

end TranscendentalSyntax.SourceStellar
