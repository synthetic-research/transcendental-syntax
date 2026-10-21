import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FreeRays

/-!
# Closed ray-injective diagrams and maximality

A theorem for the **explicitly selected ray-injective subtheory** of
the earlier source-style connected labelled graph calculus. Do not
conflate this theorem with adequacy to the entire 2020/2023 semantics.

The proof has two mathematical stages:
1. A closed subdiagram has no additional incident edges in any
   ray-injective extension (edge-boundary closure).
2. Connectedness propagates this closure to all vertices; the
   inclusion is then a labelled graph isomorphism.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Every endpoint of an actual dependency edge is an available ray
    port in its chosen source constellation class. -/
private theorem available_left (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    PortAvailable δ (δ.diagram.presentation.leftPort e) := by
  let r := (δ.diagram.presentation.map.edge e).left
  refine ⟨⟨r.count, Quotient.mk (alphaSetoid σ r.count) r.star⟩, ?_, ?_⟩
  · change Ψ (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e)) = some _
    have hfound : δ.raw (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e)) = some ⟨r.count, r.star⟩ := by
      rw [← δ.diagram.presentation.map.preservesSource e]
      exact r.found
    have hid := congrArg
      (fun C : Constellation σ => C (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e))) δ.identifies
    apply hid.symm.trans
    simp [quotientOfRaw, hfound, alphaClassOfRaw]
  · exact r.index.isLt

private theorem available_right (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    PortAvailable δ (δ.diagram.presentation.rightPort e) := by
  let r := (δ.diagram.presentation.map.edge e).right
  refine ⟨⟨r.count, Quotient.mk (alphaSetoid σ r.count) r.star⟩, ?_, ?_⟩
  · change Ψ (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.target e)) = some _
    have hfound : δ.raw (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e)) = some ⟨r.count, r.star⟩ := by
      rw [← δ.diagram.presentation.map.preservesTarget e]
      exact r.found
    have hid := congrArg
      (fun C : Constellation σ => C (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e))) δ.identifies
    apply hid.symm.trans
    simp [quotientOfRaw, hfound, alphaClassOfRaw]
  · exact r.index.isLt

/-- Label-preserving embeddings transport the availability of any
    source ray position (regardless of the chosen alpha representative). -/
private theorem available_reflect
    {δ ε : DiagramOver Ψ A} (f : DiagramEmbedding δ ε)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable ε (mapPortBy f.vertex.forward p)) :
    PortAvailable δ p := by
  obtain ⟨s, hs, hn⟩ := hp
  refine ⟨s, ?_, hn⟩
  change Ψ (δ.diagram.presentation.map.vertex p.vertex) = some s
  rw [f.starLabel p.vertex]
  exact hs

private theorem portUsedBy_embedding
    {δ ε : DiagramOver Ψ A} (f : DiagramEmbedding δ ε)
    (p : RayPort δ.diagram.presentation.graph)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hp : PortUsedBy δ p e) :
    PortUsedBy ε (mapPortBy f.vertex.forward p) (f.edge.forward e) := by
  obtain ⟨hl, hr⟩ | ⟨hl, hr⟩ := f.rayLink e
  · rcases hp with hp | hp
    · exact Or.inl (hl.symm.trans (congrArg (mapPortBy f.vertex.forward) hp))
    · exact Or.inr (hr.symm.trans (congrArg (mapPortBy f.vertex.forward) hp))
  · rcases hp with hp | hp
    · exact Or.inr (hl.symm.trans (congrArg (mapPortBy f.vertex.forward) hp))
    · exact Or.inl (hr.symm.trans (congrArg (mapPortBy f.vertex.forward) hp))

/-- A closed diagram has a link at each available port. -/
private theorem closed_used (δ : DiagramOver Ψ A)
    (hc : DiagramClosed δ)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable δ p) :
    ∃ e, PortUsedBy δ p e := by
  classical
  by_cases h : ∃ e, PortUsedBy δ p e
  · exact h
  · exfalso
    apply hc
    exact ⟨p, hp, h⟩

/-- No new edge can touch the old graph: the old ray at the
    contact point is already occupied, and new edge use would
    violate target ray injectivity. -/
private theorem edge_lift_left
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (h : ε.diagram.presentation.graph.source e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  let p : RayPort δ.diagram.presentation.graph :=
    ⟨v, (ε.diagram.presentation.leftPort e).position⟩
  have hport :
      mapPortBy f.vertex.forward p = ε.diagram.presentation.leftPort e := by
    change (⟨f.vertex.forward v, (ε.diagram.presentation.leftPort e).position⟩ :
      RayPort ε.diagram.presentation.graph) =
      ⟨ε.diagram.presentation.graph.source e,
        (ε.diagram.presentation.leftPort e).position⟩
    rw [h]
  have ha : PortAvailable δ p := available_reflect f p
    (hport.symm ▸ available_left ε e)
  obtain ⟨t, ht⟩ := closed_used δ hc p ha
  have ht' := portUsedBy_embedding f p t ht
  have he : PortUsedBy ε (mapPortBy f.vertex.forward p) e :=
    Or.inl hport.symm
  exact ⟨t, hi _ (f.edge.forward t) e ht' he⟩

private theorem edge_lift_right
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (h : ε.diagram.presentation.graph.target e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  let p : RayPort δ.diagram.presentation.graph :=
    ⟨v, (ε.diagram.presentation.rightPort e).position⟩
  have hport :
      mapPortBy f.vertex.forward p = ε.diagram.presentation.rightPort e := by
    change (⟨f.vertex.forward v, (ε.diagram.presentation.rightPort e).position⟩ :
      RayPort ε.diagram.presentation.graph) =
      ⟨ε.diagram.presentation.graph.target e,
        (ε.diagram.presentation.rightPort e).position⟩
    rw [h]
  have ha : PortAvailable δ p := available_reflect f p
    (hport.symm ▸ available_right ε e)
  obtain ⟨t, ht⟩ := closed_used δ hc p ha
  have ht' := portUsedBy_embedding f p t ht
  have he : PortUsedBy ε (mapPortBy f.vertex.forward p) e :=
    Or.inr hport.symm
  exact ⟨t, hi _ (f.edge.forward t) e ht' he⟩


/-- Endpoints of any edge in the image of a diagram embedding
    are themselves in its vertex image. The labelled unoriented
    ray-port equality also preserves this underlying graph incidence. -/
private theorem image_edge_endpoints
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (t : Fin δ.diagram.presentation.graph.edgeCount) :
    (∃ v, f.vertex.forward v =
      ε.diagram.presentation.graph.source (f.edge.forward t)) ∧
    (∃ v, f.vertex.forward v =
      ε.diagram.presentation.graph.target (f.edge.forward t)) := by
  rcases f.rayLink t with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine ⟨⟨δ.diagram.presentation.graph.source t, ?_⟩,
      ⟨δ.diagram.presentation.graph.target t, ?_⟩⟩
    · exact congrArg RayPort.vertex hl
    · exact congrArg RayPort.vertex hr
  · refine ⟨⟨δ.diagram.presentation.graph.target t, ?_⟩,
      ⟨δ.diagram.presentation.graph.source t, ?_⟩⟩
    · exact congrArg RayPort.vertex hr
    · exact congrArg RayPort.vertex hl

/-- The embedding's vertex image is preserved by every step of any
    target graph walk, provided the source is closed and the target
    respects the ray-injective restriction. -/
private theorem image_closed_under_walk
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε)
    {u v : Fin ε.diagram.presentation.graph.vertexCount}
    (w : FiniteMultigraph.Walk ε.diagram.presentation.graph u v) :
    (∃ x, f.vertex.forward x = u) →
    (∃ x, f.vertex.forward x = v) := by
  induction w with
  | refl _ =>
      intro hu
      exact hu
  | step e adjacent tail ih =>
      intro hu
      obtain ⟨x, hx⟩ := hu
      rcases adjacent with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
      · have he : ε.diagram.presentation.graph.source e =
          f.vertex.forward x := hsrc.symm.trans hx.symm
        obtain ⟨t, ht⟩ := edge_lift_left f hc hi x e he
        obtain ⟨_, ⟨y, hy⟩⟩ := image_edge_endpoints f t
        apply ih
        refine ⟨y, hy.trans ?_⟩
        exact (congrArg ε.diagram.presentation.graph.target ht).trans hdst.symm
      · have he : ε.diagram.presentation.graph.target e =
          f.vertex.forward x := hsrc.symm.trans hx.symm
        obtain ⟨t, ht⟩ := edge_lift_right f hc hi x e he
        obtain ⟨⟨y, hy⟩, _⟩ := image_edge_endpoints f t
        apply ih
        refine ⟨y, hy.trans ?_⟩
        exact (congrArg ε.diagram.presentation.graph.source ht).trans hdst.symm

/-- The target graph is connected and nonempty, so every target vertex
    lies in the embedded source's vertex image. -/
private theorem vertex_embedding_surjective
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε) :
    Function.Surjective f.vertex.forward := by
  let root : Fin δ.diagram.presentation.graph.vertexCount :=
    ⟨0, δ.diagram.connected.1⟩
  intro w
  have walk := ε.diagram.connected.2 (f.vertex.forward root) w
  exact image_closed_under_walk f hc hi walk ⟨root, rfl⟩

/-- Every target edge also lies in the embedded edge image:
    its source is an embedded vertex, so ray injectivity
    rules out any additional edge. -/
private theorem edge_embedding_surjective
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε) :
    Function.Surjective f.edge.forward := by
  intro e
  obtain ⟨v, hv⟩ := vertex_embedding_surjective f hc hi
    (ε.diagram.presentation.graph.source e)
  exact edge_lift_left f hc hi v e hv.symm

/-- An injective, surjective map between finite index types has
    a genuine two-sided inverse, not an asserted cardinal equality. -/
private noncomputable def IndexEmbedding.toBijection
    {α β : Type} (f : IndexEmbedding α β)
    (hs : Function.Surjective f.forward) : IndexBijection α β where
  forward := f.forward
  backward := fun y => Classical.choose (hs y)
  leftInv := by
    intro x
    apply f.injective
    exact Classical.choose_spec (hs (f.forward x))
  rightInv := by
    intro y
    exact Classical.choose_spec (hs y)

/-- The structural core: any ray-injective extension of a closed
    diagram is an isomorphism of labelled undirected diagrams. -/
theorem closed_embedding_is_iso
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hc : DiagramClosed δ)
    (hi : DiagramRayInjective ε) :
    Nonempty (DiagramOverIsomorphism δ ε) := by
  let hv := vertex_embedding_surjective f hc hi
  let he := edge_embedding_surjective f hc hi
  exact ⟨{
    vertex := f.vertex.toBijection hv
    edge := f.edge.toBijection he
    starLabel := f.starLabel
    rayLink := f.rayLink
  }⟩

/-- Saturation, defined relative to the ray-injective diagram domain,
    follows from closedness under connected labelled graph extension.
    No global unifier, construction algorithm, or FiniteModel import is
    used. -/
theorem rayInjective_closed_implies_saturated
    (d : RayInjectiveDiagram Ψ A)
    (hc : d.val.closed) :
    RayInjectiveSaturated d := by
  intro e hde
  obtain ⟨δ, ε, hδ, hε, ⟨f⟩⟩ := hde
  have hcδ : DiagramClosed δ := by
    have h : (sourceDiagramOf δ).closed := by
      rw [hδ]
      exact hc
    exact h
  have hiε : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [hε]
      exact e.property
    exact h
  obtain ⟨i⟩ := closed_embedding_is_iso f hcδ hiε
  have hEq : e.val = d.val := by
    calc
      e.val = sourceDiagramOf ε := hε.symm
      _ = sourceDiagramOf δ := (sourceDiagram_eq_of_iso i).symm
      _ = d.val := hδ
  change SourceExtension e.val d.val
  rw [← hEq]
  exact sourceExtension_refl e.val


/-!
## General sealed-boundary graph lemma

The existing `closed_embedding_is_iso` derives completeness of
the old edge image from *closedness*. Here completeness of all
incidences at old vertices is the explicit premise. This also
applies to diagrams that have unused but unmatchable ray ports.

The separate, source-specific obligation is to prove these two
edge-lifting premises from the ambient dependency relation.
-/

/-- If every edge incident to a vertex of the old diagram lies in
the old edge image, connectedness forces an embedding to be an
isomorphism. No assumption of zero free rays is needed. -/
theorem incidence_complete_embedding_is_iso
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (liftLeft : ∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.source e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e)
    (liftRight : ∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.target e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e) :
    Nonempty (DiagramOverIsomorphism δ ε) := by
  have image_walk
      {u v : Fin ε.diagram.presentation.graph.vertexCount}
      (w : FiniteMultigraph.Walk ε.diagram.presentation.graph u v) :
      (∃ x, f.vertex.forward x = u) →
      (∃ x, f.vertex.forward x = v) := by
    induction w with
    | refl _ =>
        intro hu
        exact hu
    | step e adjacent tail ih =>
        intro hu
        obtain ⟨x, hx⟩ := hu
        rcases adjacent with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · have he : ε.diagram.presentation.graph.source e =
              f.vertex.forward x := hsrc.symm.trans hx.symm
          obtain ⟨t, ht⟩ := liftLeft x e he
          obtain ⟨_, ⟨y, hy⟩⟩ := image_edge_endpoints f t
          apply ih
          refine ⟨y, hy.trans ?_⟩
          exact (congrArg ε.diagram.presentation.graph.target ht).trans hdst.symm
        · have he : ε.diagram.presentation.graph.target e =
              f.vertex.forward x := hsrc.symm.trans hx.symm
          obtain ⟨t, ht⟩ := liftRight x e he
          obtain ⟨⟨y, hy⟩, _⟩ := image_edge_endpoints f t
          apply ih
          refine ⟨y, hy.trans ?_⟩
          exact (congrArg ε.diagram.presentation.graph.source ht).trans hdst.symm
  have vertices_surjective : Function.Surjective f.vertex.forward := by
    let root : Fin δ.diagram.presentation.graph.vertexCount :=
      ⟨0, δ.diagram.connected.1⟩
    intro w
    have walk := ε.diagram.connected.2 (f.vertex.forward root) w
    exact image_walk walk ⟨root, rfl⟩
  have edges_surjective : Function.Surjective f.edge.forward := by
    intro e
    obtain ⟨v, hv⟩ :=
      vertices_surjective (ε.diagram.presentation.graph.source e)
    exact liftLeft v e hv.symm
  exact ⟨{
    vertex := f.vertex.toBijection vertices_surjective
    edge := f.edge.toBijection edges_surjective
    starLabel := f.starLabel
    rayLink := f.rayLink
  }⟩


/-- A diagram is sealed at its incidence boundary if every admissible
ray-injective extension has no new edge incident to any old vertex.
The two edge orientations are stated separately. This is a semantic
boundary condition, NOT an unproved assertion about the source Dual
relation or any particular example. -/
def RayInjectiveIncidenceSealed
    (d : RayInjectiveDiagram Ψ A) : Prop :=
  ∀ {δ ε : DiagramOver Ψ A}
    (_hδ : sourceDiagramOf δ = d.val)
    (f : DiagramEmbedding δ ε)
    (_hi : DiagramRayInjective ε),
    (∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.source e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e) ∧
    (∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.target e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e)

/-- A sealed incidence boundary is sufficient for maximality in the
ray-injective source-diagram quotient, even with unused rays.
The remaining example-specific task is a proof of the seal predicate
using the selected ambient constellation's dependency relation. -/
theorem rayInjective_sealed_implies_saturated
    (d : RayInjectiveDiagram Ψ A)
    (hseal : RayInjectiveIncidenceSealed d) :
    RayInjectiveSaturated d := by
  intro e hde
  obtain ⟨δ, ε, hδ, hε, ⟨f⟩⟩ := hde
  have hiε : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [hε]
      exact e.property
    exact h
  obtain ⟨hl, hr⟩ := hseal hδ f hiε
  obtain ⟨i⟩ := incidence_complete_embedding_is_iso f hl hr
  have hEq : e.val = d.val := by
    calc
      e.val = sourceDiagramOf ε := hε.symm
      _ = sourceDiagramOf δ := (sourceDiagram_eq_of_iso i).symm
      _ = d.val := hδ
  change SourceExtension e.val d.val
  rw [← hEq]
  exact sourceExtension_refl e.val


/-!
## Every new edge must cross an unused old occurrence port

This is the converse direction needed for a concrete sealed-frontier
proof: incidence-preserving ray-injective extensions cannot attach
a genuinely new edge to a port already used by an existing edge.
We keep both endpoint orientations explicit.
-/

/-- If an edge of the target has its source in the old vertex image
but is not an old edge, the port through which it attaches was free
in the old diagram. -/
theorem new_left_edge_forces_free_port
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e =
      f.vertex.forward v)
    (hnew : ∀ t, f.edge.forward t ≠ e) :
    FreePort δ ⟨v, (ε.diagram.presentation.leftPort e).position⟩ := by
  let p : RayPort δ.diagram.presentation.graph :=
    ⟨v, (ε.diagram.presentation.leftPort e).position⟩
  have hport : mapPortBy f.vertex.forward p =
      ε.diagram.presentation.leftPort e := by
    change (⟨f.vertex.forward v,
      (ε.diagram.presentation.leftPort e).position⟩ :
      RayPort ε.diagram.presentation.graph) =
      ⟨ε.diagram.presentation.graph.source e,
        (ε.diagram.presentation.leftPort e).position⟩
    rw [hsrc]
  have ha : PortAvailable δ p :=
    available_reflect f p (hport.symm ▸ available_left ε e)
  change PortAvailable δ p ∧ ¬ PortIncident δ p
  refine ⟨ha, ?_⟩
  rintro ⟨t, ht⟩
  have ht' := portUsedBy_embedding f p t ht
  have he' : PortUsedBy ε (mapPortBy f.vertex.forward p) e :=
    Or.inl hport.symm
  exact hnew t (hi _ (f.edge.forward t) e ht' he')

/-- The symmetric source/target-port assertion for the second
orientation of an undirected graph edge. -/
theorem new_right_edge_forces_free_port
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e =
      f.vertex.forward v)
    (hnew : ∀ t, f.edge.forward t ≠ e) :
    FreePort δ ⟨v, (ε.diagram.presentation.rightPort e).position⟩ := by
  let p : RayPort δ.diagram.presentation.graph :=
    ⟨v, (ε.diagram.presentation.rightPort e).position⟩
  have hport : mapPortBy f.vertex.forward p =
      ε.diagram.presentation.rightPort e := by
    change (⟨f.vertex.forward v,
      (ε.diagram.presentation.rightPort e).position⟩ :
      RayPort ε.diagram.presentation.graph) =
      ⟨ε.diagram.presentation.graph.target e,
        (ε.diagram.presentation.rightPort e).position⟩
    rw [hdst]
  have ha : PortAvailable δ p :=
    available_reflect f p (hport.symm ▸ available_right ε e)
  change PortAvailable δ p ∧ ¬ PortIncident δ p
  refine ⟨ha, ?_⟩
  rintro ⟨t, ht⟩
  have ht' := portUsedBy_embedding f p t ht
  have he' : PortUsedBy ε (mapPortBy f.vertex.forward p) e :=
    Or.inr hport.symm
  exact hnew t (hi _ (f.edge.forward t) e ht' he')

end TranscendentalSyntax.SourceStellar
