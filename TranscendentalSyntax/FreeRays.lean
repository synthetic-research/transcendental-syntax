import TranscendentalSyntax.DiagramQuotient

/-!
# Free rays and closedness on the quotient of source diagrams

Eng–Seiller 2022, Notation 2.18 defines free rays as isolated
ray-occurrence vertices of the diagram's ray linking graph.
The definition below counts every star occurrence and ray *position*,
not only distinct ray term values. Its closedness judgment is proved
invariant under independent α-renamings and graph isomorphism and
therefore descends to the combined diagram quotient.

Nothing here asserts the source saturation or execution properties.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The ray port denotes an actual indexed ray of the selected source
    star at the corresponding **diagram occurrence**. This is defined
    directly from the quotient constellation, not a raw representative. -/
def PortAvailable (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph) : Prop :=
  ∃ s : IndexedAlphaStar σ,
    Ψ (δ.diagram.presentation.map.vertex p.vertex) = some s ∧
    p.position < s.1

/-- A ray occurrence is incident to at least one linking edge. The
    edge index is kept: no quotient by raw ray term value occurs. -/
def PortIncident (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph) : Prop :=
  ∃ e : Fin δ.diagram.presentation.graph.edgeCount,
    δ.diagram.presentation.leftPort e = p ∨
    δ.diagram.presentation.rightPort e = p

/-- Notation 2.18: a free ray exists at an actual ray occurrence and
    has no incident ray-link edge. -/
def FreePort (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph) : Prop :=
  PortAvailable δ p ∧ ¬ PortIncident δ p

def HasFreePort (δ : DiagramOver Ψ A) : Prop :=
  ∃ p, FreePort δ p

def DiagramClosed (δ : DiagramOver Ψ A) : Prop :=
  ¬ HasFreePort δ

/-- A graph isomorphism transports valid ray-index bounds, even when
    the two diagrams have different raw star presentations. -/
theorem portAvailable_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (p : RayPort δ.diagram.presentation.graph) :
    PortAvailable δ p ↔
    PortAvailable ε (mapRayPort h.vertex p) := by
  unfold PortAvailable
  change
    (∃ s : IndexedAlphaStar σ,
      Ψ (δ.diagram.presentation.map.vertex p.vertex) = some s ∧
      p.position < s.1) ↔
    (∃ s : IndexedAlphaStar σ,
      Ψ (ε.diagram.presentation.map.vertex (h.vertex.forward p.vertex)) =
        some s ∧ p.position < s.1)
  rw [← h.starLabel p.vertex]

/-- Incidence transports in the forward direction even if a source
    edge is reversed by the undirected graph isomorphism. -/
private theorem portIncident_map_forward
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortIncident δ p) :
    PortIncident ε (mapRayPort h.vertex p) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨hleft, hright⟩ | ⟨hleft, hright⟩ := h.rayLink e
  · rcases he with hl | hr
    · refine ⟨h.edge.forward e, Or.inl ?_⟩
      exact hleft.symm.trans (congrArg (mapRayPort h.vertex) hl)
    · refine ⟨h.edge.forward e, Or.inr ?_⟩
      exact hright.symm.trans (congrArg (mapRayPort h.vertex) hr)
  · rcases he with hl | hr
    · refine ⟨h.edge.forward e, Or.inr ?_⟩
      exact hleft.symm.trans (congrArg (mapRayPort h.vertex) hl)
    · refine ⟨h.edge.forward e, Or.inl ?_⟩
      exact hright.symm.trans (congrArg (mapRayPort h.vertex) hr)

/-- Full equivalence of ray-port incidence across graph isomorphism. -/
theorem portIncident_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (p : RayPort δ.diagram.presentation.graph) :
    PortIncident δ p ↔
    PortIncident ε (mapRayPort h.vertex p) := by
  constructor
  · exact portIncident_map_forward h p
  · intro hp
    have h' := portIncident_map_forward h.symm
      (mapRayPort h.vertex p) hp
    change PortIncident δ
      (mapRayPort h.vertex.symm (mapRayPort h.vertex p)) at h'
    rw [mapRayPort_symm] at h'
    exact h'

theorem freePort_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (p : RayPort δ.diagram.presentation.graph) :
    FreePort δ p ↔
    FreePort ε (mapRayPort h.vertex p) := by
  unfold FreePort
  exact and_congr (portAvailable_iso_iff h p)
    (not_congr (portIncident_iso_iff h p))

theorem hasFreePort_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) :
    HasFreePort δ ↔ HasFreePort ε := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨mapRayPort h.vertex p,
      (freePort_iso_iff h p).mp hp⟩
  · rintro ⟨p, hp⟩
    refine ⟨mapRayPort h.vertex.symm p, ?_⟩
    exact (freePort_iso_iff h.symm p).mp hp

theorem diagramClosed_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) :
    DiagramClosed δ ↔ DiagramClosed ε := by
  exact not_congr (hasFreePort_iso_iff h)

/-- Closedness is an actual property of the canonical source-diagram
    quotient; it does not depend on variable names, edge indices,
    vertex numbering, or choice of raw star representatives. -/
def SourceDiagram.closed (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramClosed
    (by
      intro δ ε h
      obtain ⟨i⟩ := h
      exact propext (diagramClosed_iso_iff i))

theorem sourceDiagram_closed_of (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).closed = DiagramClosed δ := rfl

/-- Any diagram with a genuine ray occurrence and no linking edges
    has a free ray and hence is not closed. This includes isolated
    one-star diagrams with nonempty ray inventories. -/
theorem not_closed_of_no_edges
    (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable δ p)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0) :
    ¬ DiagramClosed δ := by
  intro hclosed
  apply hclosed
  refine ⟨p, hp, ?_⟩
  rintro ⟨e, _⟩
  have hn : e.val < 0 := by
    simpa [hzero] using e.isLt
  omega

end TranscendentalSyntax.SourceStellar
