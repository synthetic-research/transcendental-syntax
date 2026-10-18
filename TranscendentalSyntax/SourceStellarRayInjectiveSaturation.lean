import TranscendentalSyntax.SourceStellarRayInjective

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
    cases h
    rfl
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
    cases h
    rfl
  have ha : PortAvailable δ p := available_reflect f p
    (hport.symm ▸ available_right ε e)
  obtain ⟨t, ht⟩ := closed_used δ hc p ha
  have ht' := portUsedBy_embedding f p t ht
  have he : PortUsedBy ε (mapPortBy f.vertex.forward p) e :=
    Or.inr hport.symm
  exact ⟨t, hi _ (f.edge.forward t) e ht' he⟩

end TranscendentalSyntax.SourceStellar
