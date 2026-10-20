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
    Nonempty (DiagramOverIso δ ε) := by
  have heq := templateSimple_uniqueEdgeImage f t ht hall
  apply incidence_complete_embedding_is_iso f
  · intro v e _
    exact ⟨t, heq e⟩
  · intro v e _
    exact ⟨t, heq e⟩

end TranscendentalSyntax.SourceStellar
