import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.DiagramAdmissibility

/-!
# One-template-link saturation certificate

This is a general source-diagram lemma supporting disconnected,
actively-linked Eng–Seiller 2022 counterexamples.

When every target edge of a template-simple extension has the same
unordered *template ray-port pair* as a chosen embedded old edge,
target template simplicity makes the edge embedding surjective.
Graph connectedness then makes the full embedding an isomorphism.

No ray-injectivity or arbitrary graph-size bound is imposed.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Every target edge in a template-simple diagram must equal the
image of a given embedded edge, if the actual source's permitted
template-ray pair is unique. -/
theorem templateSimple_uniqueEdgeImage
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (t : Fin δ.diagram.presentation.graph.edgeCount)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation)
    (hall : ∀ e : Fin ε.diagram.presentation.graph.edgeCount,
      SameUndirectedLink
        (ε.diagram.presentation.leftTemplatePort (f.edge.forward t))
        (ε.diagram.presentation.rightTemplatePort (f.edge.forward t))
        (ε.diagram.presentation.leftTemplatePort e)
        (ε.diagram.presentation.rightTemplatePort e)) :
    ∀ e : Fin ε.diagram.presentation.graph.edgeCount,
      f.edge.forward t = e := by
  intro e
  by_cases he : f.edge.forward t = e
  · exact he
  · exact False.elim ((ht.2 (f.edge.forward t) e he)
      ((hall e)))

/-- If a template-simple extension has only the embedded old
template-link kind, the old diagram is already maximally complete
inside it: the embedding is a labelled undirected isomorphism.
This is universal in graph size and does not assume the old
diagram has no free rays or is ray-injective. -/
theorem templateSimple_oneLink_embedding_is_iso
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (t : Fin δ.diagram.presentation.graph.edgeCount)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation)
    (hall : ∀ e : Fin ε.diagram.presentation.graph.edgeCount,
      SameUndirectedLink
        (ε.diagram.presentation.leftTemplatePort (f.edge.forward t))
        (ε.diagram.presentation.rightTemplatePort (f.edge.forward t))
        (ε.diagram.presentation.leftTemplatePort e)
        (ε.diagram.presentation.rightTemplatePort e)) :
    Nonempty (DiagramOverIsomorphism δ ε) := by
  have heq := templateSimple_uniqueEdgeImage f t ht hall
  apply incidence_complete_embedding_is_iso f
  · intro v e _
    exact ⟨t, heq e⟩
  · intro v e _
    exact ⟨t, heq e⟩

/-- In a connected graph, a vertex partition that every edge
preserves must be constant on the whole graph. This is the generic
graph-theoretic passage from *no cross-colour dependency edges* to
*no connected diagram can span two colour components*. -/
theorem connected_partition_invariant
    (g : FiniteMultigraph) (hc : g.Connected)
    (P : Fin g.vertexCount → Prop)
    (hedge : ∀ e : Fin g.edgeCount,
      P (g.source e) ↔ P (g.target e))
    (u v : Fin g.vertexCount) : P u ↔ P v := by
  have walk_forward {a b : Fin g.vertexCount}
      (w : g.Walk a b) (ha : P a) : P b := by
    induction w with
    | refl _ => exact ha
    | step e adjacent tail ih =>
        apply ih
        rcases adjacent with h | h
        · have hstart : P (g.source e) := h.1 ▸ ha
          exact h.2.symm ▸ (hedge e).mp hstart
        · have hstart : P (g.target e) := h.1 ▸ ha
          exact h.2.symm ▸ (hedge e).mpr hstart
  constructor
  · intro hu
    exact walk_forward (hc.2 u v) hu
  · intro hv
    exact walk_forward (hc.2 v u) hv


end TranscendentalSyntax.SourceStellar
