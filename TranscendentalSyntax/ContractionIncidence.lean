import TranscendentalSyntax.ContractionCarrier
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FreeRays

/-!
# Surviving edge-end incidences on the contracted graph carrier

On a ray-injective diagram, all *unselected* edge identities keep their
two original ray ports after removing one selected edge. Each old port
is attached to the image of its original vertex under graph contraction.

The proof is valid for both inter-vertex contraction and the self-loop
case, and retains parallel edges. It does not yet give new ray positions
on the fused source star or reestablish the complete dependency-graph
homomorphism into a modified constellation (Eng's thesis §49.33).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- One ray occurrence that is not an endpoint of the consumed link. -/
abbrev DiagramOver.ResidualPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : RayPort δ.diagram.presentation.graph //
    ¬ PortUsedBy δ p e₀}

/-- Every remaining indexed edge end has a ray occurrence that survives
the selected fusion. Critically, two ends of a graph loop stay distinct. -/
def DiagramOver.residualEndpointPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) : δ.ResidualPort e₀ :=
  ⟨δ.portAtEdgeSide e.val side, by
    intro hconsumed
    exact e.property (hi (δ.portAtEdgeSide e.val side)
      e.val e₀ (δ.portAtEdgeSide_usedBy e.val side)
      hconsumed)⟩

/-- The residual ray port is attached to the correct new graph vertex.
The statement works whether the edge becomes a loop after contraction
or was already a loop before contraction. -/
theorem DiagramOver.residualEndpoint_vertex
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    δ.diagram.presentation.graph.contractVertex e₀
      (δ.residualEndpointPort hi e₀ e side).val.vertex =
    if side then
      δ.diagram.presentation.graph.contractedTarget e₀ e
    else
      δ.diagram.presentation.graph.contractedSource e₀ e := by
  cases side <;>
    rfl

/-- No two different unconsumed edge-end incidences can become the same
surviving original port. Port identity retains the original occurrence
and position even when graph vertices are contracted together. -/
theorem DiagramOver.residualEndpoint_injective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Function.Injective
      (fun es : δ.diagram.presentation.graph.ContractedEdges e₀ × Bool =>
        δ.residualEndpointPort hi e₀ es.1 es.2) := by
  intro x y hxy
  rcases x with ⟨e, s⟩
  rcases y with ⟨f, t⟩
  have hp : δ.portAtEdgeSide e.val s =
      δ.portAtEdgeSide f.val t :=
    congrArg Subtype.val hxy
  have heq : (e.val, s) = (f.val, t) :=
    (δ.incidencePortInjective_of_rayInjective hi) hp
  have hedge : e = f :=
    Subtype.ext (congrArg Prod.fst heq)
  cases hedge
  have hside : s = t := congrArg Prod.snd heq
  cases hside
  rfl

/-- Edge endpoints cannot use either consumed port; any
literal port-preserving reindexing of the contracted graph has this
necessary well-definedness property automatically. -/
theorem DiagramOver.residualEndpoint_ne_consumed
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    ¬ PortUsedBy δ
      (δ.portAtEdgeSide e.val side) e₀ :=
  (δ.residualEndpointPort hi e₀ e side).property

/-- Incidence in the residual graph, measured by old occurrence
ports and the explicitly retained edge identities. The selected edge
is no longer an inhabitant of `ContractedEdges`. -/
def DiagramOver.ResidualPortIncident
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) : Prop :=
  ∃ e : δ.diagram.presentation.graph.ContractedEdges e₀,
    PortUsedBy δ p.val e.val

/-- For an original ray occurrence other than the two consumed ports,
removing the selected edge leaves its link-incidence predicate exactly
unchanged. This does *not* depend on ray-injectivity: a consumed port
has already been ruled out by the residual-port subtype. -/
theorem DiagramOver.residualPortIncident_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) :
    δ.ResidualPortIncident e₀ p ↔ PortIncident δ p.val := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.val, he⟩
  · rintro ⟨e, he⟩
    have hne : e ≠ e₀ := by
      intro heq
      cases heq
      exact p.property he
    exact ⟨⟨e, hne⟩, he⟩

/-- Preservation of **diagram-occurrence** free-ray status on every
surviving old port. This is a partial-result lemma for a future
actualisation proof; it does not identify this local `FreePort` with
the global dependency-graph-degree expression printed in thesis
§49.21, nor provide the new constellation's free-ray family. -/
theorem DiagramOver.residualPort_free_iff_original
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ResidualPort e₀) :
    (PortAvailable δ p.val ∧
      ¬ δ.ResidualPortIncident e₀ p) ↔
      FreePort δ p.val := by
  unfold FreePort
  exact and_congr Iff.rfl
    (not_congr (δ.residualPortIncident_iff_original e₀ p))

end TranscendentalSyntax.SourceStellar
