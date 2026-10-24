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

In the other direction, a free port that some dependency edge can use
rules out saturation: a new occurrence of the star at the edge's other
end, linked there, extends the diagram strictly and keeps it
ray-injective (`not_rayInjectiveSaturated_of_linkable`). So a saturated
ray-injective diagram uses every port that a link could use. Conversely, a
ray-injective diagram with no free port that a dependency edge could link is
saturated (`rayInjectiveSaturated_of_not_linkable`): saturation among
ray-injective diagrams (ES2020 Def 18 with ES2022 Def 2.19) is exactly the
absence of a linkable free port (`DiagramOver.Linkable`,
`rayInjectiveSaturated_iff_not_linkable`, and with `FreePort`,
`rayInjectiveSaturated_iff_freePort_not_linkable`, as a linkable port is
available, `DiagramOver.Linkable.portAvailable`). This concerns maximality only,
not correctness, and decides nothing.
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

/-!
## A new star occurrence at a free port

If a ray-injective diagram has a free port that some dependency edge can use,
it is not saturated among ray-injective diagrams: a new occurrence of the star
at the edge's other end, linked there, gives a ray-injective diagram that
strictly extends it (`not_rayInjectiveSaturated_of_linkable`). So a saturated
ray-injective diagram uses every port that the dependency graph can link.

The construction (`DiagramOver.withLeaf`) needs neither ray-injectivity nor a
free port; `PermissiveSaturation` applies it at an occupied port.
-/

private theorem leaf_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  have := i.isLt
  omega

/-- One more vertex, joined to `v` by one more edge: from `v` to it when `out`
holds, from it to `v` otherwise. -/
def FiniteMultigraph.withLeaf (g : FiniteMultigraph) (v : Fin g.vertexCount) (out : Bool) :
    FiniteMultigraph where
  vertexCount := g.vertexCount + 1
  edgeCount := g.edgeCount + 1
  source := Fin.lastCases (cond out v.castSucc (Fin.last _)) (fun e => (g.source e).castSucc)
  target := Fin.lastCases (cond out (Fin.last _) v.castSucc) (fun e => (g.target e).castSucc)

/-- The new vertex carries the other end's star of the dependency edge `d`, and
the new edge is `d`. -/
def GraphHomomorphism.withLeaf {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (m : GraphHomomorphism Φ A g) (v : Fin g.vertexCount) (out : Bool)
    (d : DependencyEdge Φ A) (hd : cond out d.source d.target = m.vertex v) :
    GraphHomomorphism Φ A (g.withLeaf v out) where
  vertex := Fin.lastCases (cond out d.target d.source) (fun w => m.vertex w)
  vertexDefined := by
    intro w
    refine Fin.lastCases ?_ (fun w => ?_) w
    · cases out
      · simp only [Fin.lastCases_last]
        exact Option.isSome_iff_exists.mpr ⟨_, d.left.found⟩
      · simp only [Fin.lastCases_last]
        exact Option.isSome_iff_exists.mpr ⟨_, d.right.found⟩
    · simpa using m.vertexDefined w
  edge := Fin.lastCases d (fun e => m.edge e)
  preservesSource := by
    intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · cases out
      · simp [FiniteMultigraph.withLeaf]
      · simpa [FiniteMultigraph.withLeaf] using hd
    · simpa [FiniteMultigraph.withLeaf] using m.preservesSource e
  preservesTarget := by
    intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · cases out
      · simpa [FiniteMultigraph.withLeaf] using hd
      · simp [FiniteMultigraph.withLeaf]
    · simpa [FiniteMultigraph.withLeaf] using m.preservesTarget e

private theorem walk_castSucc_leaf {g : FiniteMultigraph} (v : Fin g.vertexCount) (out : Bool)
    {u w : Fin g.vertexCount} (p : g.Walk u w) :
    (g.withLeaf v out).Walk u.castSucc w.castSucc := by
  induction p with
  | refl w => exact .refl _
  | step e adj tail ih =>
      refine .step e.castSucc ?_ ih
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simp [FiniteMultigraph.withLeaf, h1],
          by simp [FiniteMultigraph.withLeaf, h2]⟩
      · exact Or.inr ⟨by simp [FiniteMultigraph.withLeaf, h1],
          by simp [FiniteMultigraph.withLeaf, h2]⟩

/-- The new vertex hangs on `v`, so the graph stays connected. -/
theorem FiniteMultigraph.withLeaf_connected {g : FiniteMultigraph} (v : Fin g.vertexCount)
    (out : Bool) (hc : g.Connected) : (g.withLeaf v out).Connected := by
  have hleaf : (g.withLeaf v out).Walk (Fin.last g.vertexCount) v.castSucc := by
    refine .step (Fin.last g.edgeCount) ?_ (.refl _)
    cases out
    · exact Or.inl ⟨by simp [FiniteMultigraph.withLeaf], by simp [FiniteMultigraph.withLeaf]⟩
    · exact Or.inr ⟨by simp [FiniteMultigraph.withLeaf], by simp [FiniteMultigraph.withLeaf]⟩
  have toV : ∀ x : Fin (g.withLeaf v out).vertexCount, (g.withLeaf v out).Walk x v.castSucc := by
    intro x
    refine Fin.lastCases ?_ (fun x => ?_) x
    · exact hleaf
    · exact walk_castSucc_leaf v out (hc.2 x v)
  exact ⟨Nat.succ_pos _, fun x y => (toV x).trans (toV y).symm⟩

/-- The presentation with the new star occurrence and its link. -/
def DiagramPresentation.withLeaf {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) : DiagramPresentation Φ A :=
  ⟨δ.graph.withLeaf v out, δ.map.withLeaf v out d hd⟩

/-- The old edges keep their dependency edges. -/
theorem GraphHomomorphism.withLeaf_edge_castSucc {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (m : GraphHomomorphism Φ A g) (v : Fin g.vertexCount) (out : Bool)
    (d : DependencyEdge Φ A) (hd : cond out d.source d.target = m.vertex v) (e : Fin g.edgeCount) :
    (m.withLeaf v out d hd).edge e.castSucc = m.edge e := by
  simp [GraphHomomorphism.withLeaf]

/-- The new edge carries `d`. -/
theorem GraphHomomorphism.withLeaf_edge_last {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (m : GraphHomomorphism Φ A g) (v : Fin g.vertexCount) (out : Bool)
    (d : DependencyEdge Φ A) (hd : cond out d.source d.target = m.vertex v) :
    (m.withLeaf v out d hd).edge (Fin.last _) = d := by
  simp [GraphHomomorphism.withLeaf]

private theorem leaf_leftPort_castSucc {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) (e : Fin δ.graph.edgeCount) :
    (δ.withLeaf v out d hd).leftPort e.castSucc =
      ⟨(δ.leftPort e).vertex.castSucc, (δ.leftPort e).position⟩ := by
  show (⟨(δ.graph.withLeaf v out).source e.castSucc,
      ((δ.map.withLeaf v out d hd).edge e.castSucc).left.index.val⟩ : RayPort _) = _
  rw [GraphHomomorphism.withLeaf_edge_castSucc]
  have hs : (δ.graph.withLeaf v out).source e.castSucc = (δ.graph.source e).castSucc := by
    simp [FiniteMultigraph.withLeaf]
  rw [hs]
  rfl

private theorem leaf_rightPort_castSucc {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) (e : Fin δ.graph.edgeCount) :
    (δ.withLeaf v out d hd).rightPort e.castSucc =
      ⟨(δ.rightPort e).vertex.castSucc, (δ.rightPort e).position⟩ := by
  show (⟨(δ.graph.withLeaf v out).target e.castSucc,
      ((δ.map.withLeaf v out d hd).edge e.castSucc).right.index.val⟩ : RayPort _) = _
  rw [GraphHomomorphism.withLeaf_edge_castSucc]
  have ht : (δ.graph.withLeaf v out).target e.castSucc = (δ.graph.target e).castSucc := by
    simp [FiniteMultigraph.withLeaf]
  rw [ht]
  rfl

/-- The new edge's port at its source, and at its target. -/
private theorem leaf_ports_last {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) :
    (δ.withLeaf v out d hd).leftPort (Fin.last _) =
        ⟨cond out v.castSucc (Fin.last _), d.left.index.val⟩ ∧
      (δ.withLeaf v out d hd).rightPort (Fin.last _) =
        ⟨cond out (Fin.last _) v.castSucc, d.right.index.val⟩ := by
  constructor
  · show (⟨(δ.graph.withLeaf v out).source (Fin.last _),
        ((δ.map.withLeaf v out d hd).edge (Fin.last _)).left.index.val⟩ : RayPort _) = _
    rw [GraphHomomorphism.withLeaf_edge_last]
    have hs : (δ.graph.withLeaf v out).source (Fin.last _) = cond out v.castSucc (Fin.last _) := by
      simp [FiniteMultigraph.withLeaf]
    rw [hs]
    rfl
  · show (⟨(δ.graph.withLeaf v out).target (Fin.last _),
        ((δ.map.withLeaf v out d hd).edge (Fin.last _)).right.index.val⟩ : RayPort _) = _
    rw [GraphHomomorphism.withLeaf_edge_last]
    have ht : (δ.graph.withLeaf v out).target (Fin.last _) = cond out (Fin.last _) v.castSucc := by
      simp [FiniteMultigraph.withLeaf]
    rw [ht]
    rfl

private theorem leaf_port_castSucc_inj {g : FiniteMultigraph} (v : Fin g.vertexCount) (out : Bool)
    {p q : RayPort g} (heq : (⟨p.vertex.castSucc, p.position⟩ : RayPort (g.withLeaf v out)) =
      ⟨q.vertex.castSucc, q.position⟩) : p = q := by
  obtain ⟨v, j⟩ := p
  obtain ⟨w, k⟩ := q
  have h1 : v = w := Fin.castSucc_inj.mp (congrArg RayPort.vertex heq)
  have h2 : j = k := congrArg RayPort.position heq
  subst h1 h2
  rfl

/-- One end of the new edge is at the new vertex, the other at `v`. -/
private theorem leaf_new_end {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) :
    ((δ.withLeaf v out d hd).leftPort (Fin.last _)).vertex = Fin.last _ ∨
      ((δ.withLeaf v out d hd).rightPort (Fin.last _)).vertex = Fin.last _ := by
  rw [(leaf_ports_last δ v out d hd).1, (leaf_ports_last δ v out d hd).2]
  cases out
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Ports of old edges stay on old vertices. -/
private theorem leaf_old_ends {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) (e : Fin δ.graph.edgeCount) :
    ((δ.withLeaf v out d hd).leftPort e.castSucc).vertex ≠ Fin.last _ ∧
      ((δ.withLeaf v out d hd).rightPort e.castSucc).vertex ≠ Fin.last _ := by
  rw [leaf_leftPort_castSucc, leaf_rightPort_castSucc]
  exact ⟨leaf_castSucc_ne_last _, leaf_castSucc_ne_last _⟩

/-- The new link is new, so the simple ray-link condition survives. -/
theorem DiagramPresentation.withLeaf_simple {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (v : Fin δ.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ A)
    (hd : cond out d.source d.target = δ.map.vertex v) (hs : SimpleRayLinks δ) :
    SimpleRayLinks (δ.withLeaf v out d hd) := by
  have hends := leaf_ports_last δ v out d hd
  constructor
  · intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · intro h
      have hv := congrArg RayPort.vertex h
      rw [hends.1, hends.2] at hv
      cases out
      · exact leaf_castSucc_ne_last v hv.symm
      · exact leaf_castSucc_ne_last v hv
    · intro h
      rw [leaf_leftPort_castSucc, leaf_rightPort_castSucc] at h
      exact hs.1 e (leaf_port_castSucc_inj v out h)
  · have hnew : ∀ f : Fin δ.graph.edgeCount, ¬ SameUndirectedLink
        ((δ.withLeaf v out d hd).leftPort (Fin.last _))
        ((δ.withLeaf v out d hd).rightPort (Fin.last _))
        ((δ.withLeaf v out d hd).leftPort f.castSucc)
        ((δ.withLeaf v out d hd).rightPort f.castSucc) := by
      intro f hsame
      have hold := leaf_old_ends δ v out d hd f
      rcases leaf_new_end δ v out d hd with hl | hr
      · rcases hsame with ⟨h, _⟩ | ⟨h, _⟩
        · exact hold.1 ((congrArg RayPort.vertex h).symm.trans hl)
        · exact hold.2 ((congrArg RayPort.vertex h).symm.trans hl)
      · rcases hsame with ⟨_, h⟩ | ⟨_, h⟩
        · exact hold.2 ((congrArg RayPort.vertex h).symm.trans hr)
        · exact hold.1 ((congrArg RayPort.vertex h).symm.trans hr)
    intro e f hne hsame
    revert hne hsame
    refine Fin.lastCases ?_ (fun e => ?_) e <;>
      refine Fin.lastCases ?_ (fun f => ?_) f
    · intro hne
      exact absurd rfl hne
    · intro _ hsame
      exact hnew f hsame
    · intro _ hsame
      exact hnew e (SameUndirectedLink.symm hsame)
    · intro hne hsame
      have hef : e ≠ f := fun h => hne (congrArg Fin.castSucc h)
      apply hs.2 e f hef
      rw [leaf_leftPort_castSucc, leaf_rightPort_castSucc,
        leaf_leftPort_castSucc, leaf_rightPort_castSucc] at hsame
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨leaf_port_castSucc_inj v out h1, leaf_port_castSucc_inj v out h2⟩
      · exact Or.inr ⟨leaf_port_castSucc_inj v out h1, leaf_port_castSucc_inj v out h2⟩

/-- The diagram with a new occurrence of a star linked at `v` by `d`, over the
same raw presentation. -/
def DiagramOver.withLeaf (δ : DiagramOver Ψ A) (v : Fin δ.diagram.presentation.graph.vertexCount)
    (out : Bool) (d : DependencyEdge δ.raw A)
    (hd : cond out d.source d.target = δ.diagram.presentation.map.vertex v) : DiagramOver Ψ A where
  raw := δ.raw
  identifies := δ.identifies
  diagram :=
    { presentation := δ.diagram.presentation.withLeaf v out d hd
      connected := FiniteMultigraph.withLeaf_connected v out δ.diagram.connected
      rayLinksSimple := DiagramPresentation.withLeaf_simple _ v out d hd δ.diagram.rayLinksSimple }

/-- The diagram is a labelled subgraph of the one with the new occurrence. -/
def DiagramOver.embedWithLeaf (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) (out : Bool) (d : DependencyEdge δ.raw A)
    (hd : cond out d.source d.target = δ.diagram.presentation.map.vertex v) :
    DiagramEmbedding δ (δ.withLeaf v out d hd) where
  vertex := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  edge := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  starLabel := by
    intro w
    simp [DiagramOver.withLeaf, DiagramPresentation.withLeaf, GraphHomomorphism.withLeaf]
  rayLink := by
    intro e
    exact Or.inl ⟨(leaf_leftPort_castSucc δ.diagram.presentation v out d hd e).symm,
      (leaf_rightPort_castSucc δ.diagram.presentation v out d hd e).symm⟩

private theorem rayPort_eq {g : FiniteMultigraph} {p : RayPort g} {w : Fin g.vertexCount}
    {n : Nat} (hv : p.vertex = w) (hn : p.position = n) : p = ⟨w, n⟩ := by
  cases p
  cases hv
  cases hn
  rfl

/-- If the port the new edge takes at `v` was free, the new diagram is still
ray-injective. -/
theorem DiagramOver.withLeaf_rayInjective (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) (out : Bool) (d : DependencyEdge δ.raw A)
    (hd : cond out d.source d.target = δ.diagram.presentation.map.vertex v)
    (hi : DiagramRayInjective δ)
    (hfree : ¬ PortIncident δ ⟨v, cond out d.left.index.val d.right.index.val⟩) :
    DiagramRayInjective (δ.withLeaf v out d hd) := by
  let P := δ.diagram.presentation
  have hends := leaf_ports_last P v out d hd
  -- A port of an old edge that is also a port of the new edge is the new edge's port at `v`,
  -- which no old edge uses.
  have cross : ∀ (p : RayPort (δ.withLeaf v out d hd).diagram.presentation.graph)
      (f : Fin P.graph.edgeCount),
      PortUsedBy (δ.withLeaf v out d hd) p (Fin.last _) →
      PortUsedBy (δ.withLeaf v out d hd) p f.castSucc → False := by
    intro p f hnew hold
    have hold' : p = ⟨(P.leftPort f).vertex.castSucc, (P.leftPort f).position⟩ ∨
        p = ⟨(P.rightPort f).vertex.castSucc, (P.rightPort f).position⟩ := by
      rcases hold with h | h
      · exact Or.inl (h.symm.trans (leaf_leftPort_castSucc P v out d hd f))
      · exact Or.inr (h.symm.trans (leaf_rightPort_castSucc P v out d hd f))
    have hnew' : p = ⟨cond out v.castSucc (Fin.last _), d.left.index.val⟩ ∨
        p = ⟨cond out (Fin.last _) v.castSucc, d.right.index.val⟩ := by
      rcases hnew with h | h
      · exact Or.inl (h.symm.trans hends.1)
      · exact Or.inr (h.symm.trans hends.2)
    apply hfree
    refine ⟨f, ?_⟩
    cases out
    · rcases hnew' with h | h
      · rcases hold' with h' | h'
        · exact absurd (congrArg RayPort.vertex (h'.symm.trans h)) (leaf_castSucc_ne_last _)
        · exact absurd (congrArg RayPort.vertex (h'.symm.trans h)) (leaf_castSucc_ne_last _)
      · rcases hold' with h' | h'
        · left
          have hv := Fin.castSucc_inj.mp (congrArg RayPort.vertex (h'.symm.trans h))
          have hpos := congrArg RayPort.position (h'.symm.trans h)
          exact rayPort_eq hv hpos
        · right
          have hv := Fin.castSucc_inj.mp (congrArg RayPort.vertex (h'.symm.trans h))
          have hpos := congrArg RayPort.position (h'.symm.trans h)
          exact rayPort_eq hv hpos
    · rcases hnew' with h | h
      · rcases hold' with h' | h'
        · left
          have hv := Fin.castSucc_inj.mp (congrArg RayPort.vertex (h'.symm.trans h))
          have hpos := congrArg RayPort.position (h'.symm.trans h)
          exact rayPort_eq hv hpos
        · right
          have hv := Fin.castSucc_inj.mp (congrArg RayPort.vertex (h'.symm.trans h))
          have hpos := congrArg RayPort.position (h'.symm.trans h)
          exact rayPort_eq hv hpos
      · rcases hold' with h' | h'
        · exact absurd (congrArg RayPort.vertex (h'.symm.trans h)) (leaf_castSucc_ne_last _)
        · exact absurd (congrArg RayPort.vertex (h'.symm.trans h)) (leaf_castSucc_ne_last _)
  intro p e f he hf
  revert he hf
  refine Fin.lastCases ?_ (fun e => ?_) e <;>
    refine Fin.lastCases ?_ (fun f => ?_) f
  · intro _ _
    rfl
  · intro he hf
    exact (cross p f he hf).elim
  · intro he hf
    exact (cross p e hf he).elim
  · intro he hf
    have toOld : ∀ g : Fin P.graph.edgeCount,
        PortUsedBy (δ.withLeaf v out d hd) p g.castSucc →
        ∃ q : RayPort P.graph, p = ⟨q.vertex.castSucc, q.position⟩ ∧ PortUsedBy δ q g := by
      intro g hg
      rcases hg with h | h
      · exact ⟨P.leftPort g, h.symm.trans (leaf_leftPort_castSucc P v out d hd g), Or.inl rfl⟩
      · exact ⟨P.rightPort g, h.symm.trans (leaf_rightPort_castSucc P v out d hd g), Or.inr rfl⟩
    obtain ⟨q, hq, hqe⟩ := toOld e he
    obtain ⟨q', hq', hqf⟩ := toOld f hf
    have hqq : q = q' := leaf_port_castSucc_inj v out (hq.symm.trans hq')
    subst hqq
    exact congrArg Fin.castSucc (hi q e f hqe hqf)

/-- **A free port that a dependency edge can link rules out saturation** among
ray-injective diagrams: a new occurrence of the star at the edge's other end,
linked there, gives a ray-injective diagram that strictly extends it. -/
theorem not_rayInjectiveSaturated_of_linkable (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ)
    (v : Fin δ.diagram.presentation.graph.vertexCount) (out : Bool) (d : DependencyEdge δ.raw A)
    (hd : cond out d.source d.target = δ.diagram.presentation.map.vertex v)
    (hfree : ¬ PortIncident δ ⟨v, cond out d.left.index.val d.right.index.val⟩) :
    ¬ RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A) := by
  intro hsat
  have hi' := δ.withLeaf_rayInjective v out d hd hi hfree
  have hext : RayInjectiveExtension (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A)
      ⟨sourceDiagramOf (δ.withLeaf v out d hd), hi'⟩ :=
    ⟨δ, δ.withLeaf v out d hd, rfl, rfl, ⟨δ.embedWithLeaf v out d hd⟩⟩
  obtain ⟨f⟩ := sourceExtension_all_presentations (hsat _ hext) (δ.withLeaf v out d hd) δ rfl rfl
  exact no_injection_fin_succ _ f.vertex.forward f.vertex.injective

/-! ## Saturation is the absence of a linkable free port -/

/-- A port of `δ` is **linkable** when a dependency edge of `δ`'s raw presentation
has an end at the port's occurrence and ray position, in either orientation
(`out`), as in `not_rayInjectiveSaturated_of_linkable`. -/
def DiagramOver.Linkable (δ : DiagramOver Ψ A) (p : RayPort δ.diagram.presentation.graph) :
    Prop :=
  ∃ (out : Bool) (d : DependencyEdge δ.raw A),
    cond out d.source d.target = δ.diagram.presentation.map.vertex p.vertex ∧
      cond out d.left.index.val d.right.index.val = p.position

/-- A dependency edge of one raw presentation of a constellation gives one of any
other, with the same occurrences and ray positions: the stars only rename their
variables. -/
private theorem dependencyEdge_of_quotient_eq {R R' : RawConstellation σ}
    (h : quotientOfRaw R = quotientOfRaw R') (d : DependencyEdge R A) :
    ∃ d' : DependencyEdge R' A, d'.source = d.source ∧ d'.target = d.target ∧
      d'.left.index.val = d.left.index.val ∧ d'.right.index.val = d.right.index.val := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming R R').mp h
  subst hρ
  exact ⟨d.rename R A ρ, rfl, rfl, rfl, rfl⟩

/-- Linkability is carried by an isomorphism of diagrams. -/
theorem DiagramOver.Linkable.iso {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    {p : RayPort δ.diagram.presentation.graph} (hp : δ.Linkable p) :
    ε.Linkable (mapRayPort h.vertex p) := by
  obtain ⟨out, d, hd, hk⟩ := hp
  obtain ⟨d', hs, ht, hl, hr⟩ :=
    dependencyEdge_of_quotient_eq (δ.identifies.trans ε.identifies.symm) d
  refine ⟨out, d', ?_, ?_⟩
  · show cond out d'.source d'.target =
      ε.diagram.presentation.map.vertex (h.vertex.forward p.vertex)
    rw [hs, ht, ← h.starLabel p.vertex]
    exact hd
  · show cond out d'.left.index.val d'.right.index.val = p.position
    rw [hl, hr]
    exact hk

/-- A port of an old vertex that a new edge of an extension uses is linkable: the
new edge carries a dependency edge with an end there. -/
private theorem linkable_of_extension_edge {δ ε : DiagramOver Ψ A} (f : DiagramEmbedding δ ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount) (out : Bool)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hv : cond out (ε.diagram.presentation.graph.source e)
      (ε.diagram.presentation.graph.target e) = f.vertex.forward v) :
    δ.Linkable ⟨v, cond out (ε.diagram.presentation.map.edge e).left.index.val
      (ε.diagram.presentation.map.edge e).right.index.val⟩ := by
  let d := ε.diagram.presentation.map.edge e
  obtain ⟨d', hs, ht, hl, hr⟩ :=
    dependencyEdge_of_quotient_eq (ε.identifies.trans δ.identifies.symm) d
  refine ⟨out, d', ?_, ?_⟩
  · show cond out d'.source d'.target = δ.diagram.presentation.map.vertex v
    rw [hs, ht, f.starLabel v, ← hv]
    cases out
    · exact ε.diagram.presentation.map.preservesTarget e
    · exact ε.diagram.presentation.map.preservesSource e
  · show cond out d'.left.index.val d'.right.index.val = cond out d.left.index.val d.right.index.val
    rw [hl, hr]

/-- **With no linkable free port, a ray-injective diagram is saturated** among
ray-injective diagrams: a new edge of an extension at an old vertex goes through
a free port of the old diagram (`new_left_edge_forces_free_port`), and the
dependency edge it carries would link that port. -/
theorem rayInjectiveSaturated_of_not_linkable (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ)
    (h : ∀ p, ¬ PortIncident δ p → ¬ δ.Linkable p) :
    RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A) := by
  apply rayInjective_sealed_implies_saturated
  intro δ' ε hδ' f hiε
  obtain ⟨iso⟩ := Quotient.exact hδ'
  have key : ∀ p : RayPort δ'.diagram.presentation.graph,
      ¬ PortIncident δ' p → δ'.Linkable p → False := fun p hfree hlink =>
    h (mapRayPort iso.vertex p) (fun hinc => hfree ((portIncident_iso_iff iso p).mpr hinc))
      (hlink.iso iso)
  constructor
  · intro v e hsrc
    by_cases hold : ∃ t, f.edge.forward t = e
    · exact hold
    · exact (key _ (new_left_edge_forces_free_port f hiε v e hsrc fun t ht => hold ⟨t, ht⟩).2
        (linkable_of_extension_edge f v true e hsrc)).elim
  · intro v e hdst
    by_cases hold : ∃ t, f.edge.forward t = e
    · exact hold
    · exact (key _ (new_right_edge_forces_free_port f hiε v e hdst fun t ht => hold ⟨t, ht⟩).2
        (linkable_of_extension_edge f v false e hdst)).elim

/-- **Saturation is the absence of a linkable free port**, among ray-injective
diagrams (ES2020 Def 18 with ES2022 Def 2.19). -/
theorem rayInjectiveSaturated_iff_not_linkable (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) :
    RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A) ↔
      ∀ p, ¬ PortIncident δ p → ¬ δ.Linkable p :=
  ⟨fun hsat p hfree ⟨out, d, hd, hk⟩ =>
    not_rayInjectiveSaturated_of_linkable δ hi p.vertex out d hd (by rw [hk]; exact hfree) hsat,
   rayInjectiveSaturated_of_not_linkable δ hi⟩


/-- A port is available where the raw presentation has a ray at its occurrence and
position. -/
theorem portAvailable_of_ray (δ : DiagramOver Ψ A) (p : RayPort δ.diagram.presentation.graph)
    (r : IndexedRay δ.raw (δ.diagram.presentation.map.vertex p.vertex))
    (hr : r.index.val = p.position) : PortAvailable δ p := by
  refine ⟨⟨r.count, Quotient.mk (alphaSetoid σ r.count) r.star⟩, ?_, hr ▸ r.index.isLt⟩
  have hid := congrArg (fun C : Constellation σ => C (δ.diagram.presentation.map.vertex p.vertex))
    δ.identifies
  apply hid.symm.trans
  simp [quotientOfRaw, r.found, alphaClassOfRaw]

/-- **A linkable port is available**: the dependency edge's end is a ray there. -/
theorem DiagramOver.Linkable.portAvailable {δ : DiagramOver Ψ A}
    {p : RayPort δ.diagram.presentation.graph} (h : δ.Linkable p) : PortAvailable δ p := by
  obtain ⟨out, d, hd, hk⟩ := h
  cases out with
  | false =>
      exact portAvailable_of_ray δ p
        { count := d.right.count, star := d.right.star, found := hd ▸ d.right.found,
          index := d.right.index } hk
  | true =>
      exact portAvailable_of_ray δ p
        { count := d.left.count, star := d.left.star, found := hd ▸ d.left.found,
          index := d.left.index } hk

/-- **Saturation is the absence of a linkable free port**, phrased with `FreePort`:
a linkable port is available, so it is free exactly when no edge uses it. -/
theorem rayInjectiveSaturated_iff_freePort_not_linkable (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) :
    RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A) ↔
      ∀ p, FreePort δ p → ¬ δ.Linkable p := by
  rw [rayInjectiveSaturated_iff_not_linkable δ hi]
  exact ⟨fun h p hp => h p hp.2, fun h p hni hl => h p ⟨hl.portAvailable, hni⟩ hl⟩

end TranscendentalSyntax.SourceStellar
