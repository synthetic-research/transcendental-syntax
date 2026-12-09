import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.DiagramGluing

/-!
# Edges on a cycle under embeddings

A map of multigraphs that is injective on edges keeps edges on a cycle, and a gluing embeds each
of its parts so: an edge on a cycle of a part lies on a cycle of the glued graph. This is the
generic step of the paper's proof of Proposition `prop:rig-finite`(2), read contrapositively (see
the source contract), which `StagedExecutionRigidity` uses; here it is proved for any multigraphs
and any gluing.
- **Walks that avoid an edge** (`FiniteMultigraph.AvoidingWalk.map`). A map of multigraphs is here
  a map of vertices with a map of edges that sends each edge to an edge between the images of its
  ends, either way round. It carries a walk that avoids an edge `e₀` to a walk between the images
  of its ends, and when the map is injective on edges, that walk avoids the image of `e₀`.
- **Edges on a cycle** (`FiniteMultigraph.OnCycle.map`). So such a map keeps edges on a cycle: the
  walk that joins the ends of `e₀` without it goes to one that joins the ends of its image without
  the image, the right way round or reversed.
- **The parts of a gluing** (`GluingData.onCycle_embedEdge`). The embedding of a part into the
  glued graph (`GluingData.embed`, `GluingData.embedEdge`) is such a map, injective on edges
  (`GluingData.embedEdge_injective`) and keeping the ends of each edge
  (`GluingData.source_embedEdge`, `GluingData.target_embedEdge`). So an edge on a cycle of a part
  lies on a cycle of the glued graph.

**Source contract.** The paper's proof of Proposition `prop:rig-finite`(2) reads "the copy of
`δ_κ` in it is a connected subgraph of a tree, hence a tree". `GluingData.onCycle_embedEdge` is
its contrapositive for any gluing: a part with an edge on a cycle makes the glued graph have one.
The sources state none of these lemmas.

**Hypotheses.** `AvoidingWalk.map` uses that the map keeps the ends of each edge, up to
orientation, and that it is injective on edges; `OnCycle.map` uses the same. `onCycle_embedEdge`
uses nothing beyond the gluing data: neither the validity of a `Gluing`, nor ray-injectivity,
correctness or saturation of the parts.

**Not claimed.** The converse, that an edge of a part on a cycle of the glued graph lies on a
cycle of the part: a cycle can pass through links and other parts. That isomorphisms of diagrams
keep edges on a cycle: the condition on ends is not derived here from
`DiagramOverIsomorphism.rayLink`.

**Choices.** A map of multigraphs is given by its two functions and the condition on ends, with
no structure of its own, since it is used once. The ends are kept up to orientation, as an edge is
undirected in `FiniteMultigraph.Walk` and `FiniteMultigraph.AvoidingWalk`, so that maps that
reverse edges, as isomorphisms of diagrams may, are of this kind.

**`Classical.choice`.** None. `AvoidingWalk.map` and `OnCycle.map` depend on no axiom, and
`onCycle_embedEdge` on `propext` and `Quot.sound`, through the gluing's definitions and lemmas it
uses.

Scope: general mathematics on the library's finite multigraphs (`FiniteMultigraph`, with loops and
parallel edges) and gluings (`GluingData`). New implementation mathematics, for the paper's
Proposition `prop:rig-finite`(2) (#58 records 7523996610 and 7525354140).
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Maps of multigraphs -/

namespace FiniteMultigraph

variable {g g' : FiniteMultigraph} (fv : Fin g.vertexCount → Fin g'.vertexCount)
  (fe : Fin g.edgeCount → Fin g'.edgeCount)

/-- **A map of multigraphs that is injective on edges carries a walk that avoids an edge to one
that avoids its image.** Each step, along an edge `e ≠ e₀`, goes to a step along `fe e`, which is
not `fe e₀`, between the images of the step's ends. The map sends each edge to an edge between
the images of its ends, either way round. -/
theorem AvoidingWalk.map (hfe : Function.Injective fe)
    (hends : ∀ e, (g'.source (fe e) = fv (g.source e) ∧ g'.target (fe e) = fv (g.target e)) ∨
      (g'.source (fe e) = fv (g.target e) ∧ g'.target (fe e) = fv (g.source e)))
    {e₀ : Fin g.edgeCount} {u w : Fin g.vertexCount} (p : g.AvoidingWalk e₀ u w) :
    g'.AvoidingWalk (fe e₀) (fv u) (fv w) := by
  induction p with
  | refl v => exact .refl _
  | step e he adjacent _ ih =>
      refine .step (fe e) (fun hee => he (hfe hee)) ?_ ih
      rcases hends e with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases adjacent with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(congrArg fv h1).trans hs.symm, (congrArg fv h2).trans ht.symm⟩
      · exact Or.inr ⟨(congrArg fv h1).trans ht.symm, (congrArg fv h2).trans hs.symm⟩
      · exact Or.inr ⟨(congrArg fv h1).trans ht.symm, (congrArg fv h2).trans hs.symm⟩
      · exact Or.inl ⟨(congrArg fv h1).trans hs.symm, (congrArg fv h2).trans ht.symm⟩

/-- **A map of multigraphs that is injective on edges keeps edges on a cycle**: the walk that
joins the ends of `e₀` without it goes to one that joins the ends of `fe e₀` without it
(`AvoidingWalk.map`), the right way round or reversed. -/
theorem OnCycle.map (hfe : Function.Injective fe)
    (hends : ∀ e, (g'.source (fe e) = fv (g.source e) ∧ g'.target (fe e) = fv (g.target e)) ∨
      (g'.source (fe e) = fv (g.target e) ∧ g'.target (fe e) = fv (g.source e)))
    {e₀ : Fin g.edgeCount} (hc : g.OnCycle e₀) : g'.OnCycle (fe e₀) := by
  have p : g'.AvoidingWalk (fe e₀) (fv (g.source e₀)) (fv (g.target e₀)) :=
    AvoidingWalk.map fv fe hfe hends hc
  unfold OnCycle
  rcases hends e₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
    exact p
  · rw [hs, ht]
    exact p.symm

end FiniteMultigraph

/-! ## The parts of a gluing -/

namespace GluingData

variable {σ : Signature} {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop}
  (G : GluingData Φ S₀ S)

/-- **An edge on a cycle of a part lies on a cycle of the glued graph**: the part embeds, its edges
injectively (`GluingData.embedEdge_injective`), each between the images of its ends
(`GluingData.source_embedEdge`, `GluingData.target_embedEdge`), so `FiniteMultigraph.OnCycle.map`
applies. -/
theorem onCycle_embedEdge (i : Fin G.parts) {f : Fin (G.edgeCount i)}
    (hf : (G.part i).presentation.graph.OnCycle f) : G.graph.OnCycle (G.embedEdge i f) :=
  FiniteMultigraph.OnCycle.map (G.embed i) (G.embedEdge i) (G.embedEdge_injective i)
    (fun f' => Or.inl ⟨G.source_embedEdge i f', G.target_embedEdge i f'⟩) hf

end GluingData

end TranscendentalSyntax.SourceStellar
