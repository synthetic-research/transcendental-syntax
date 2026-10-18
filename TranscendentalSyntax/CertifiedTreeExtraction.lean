import TranscendentalSyntax.TreePrefixUpdate

/-!
# Extracting an operational stellar tree certificate from original ray links

Main Study 20 converse milestone for the TREE phase.

A RayTrace.History is obtained from the independently specified graph,
not from the operational generation grammar. It stores the original
parent-child ray positions and local source-template compatibility.

We prove by induction that, if the source diagram is ray-injective and
the root source template resolves, this history compiles to a valid
TreeGeneration.CertifiedTree. The compiled generated diagram is
definitionally represented by the independently reindexed tree of
the trace (up to the proved prefix-update identity).

No global unifier is required. This theorem does NOT install
non-tree links or claim full graph-to-diagram generative completeness.
-/

namespace TranscendentalSyntax
namespace CertifiedTreeExtraction

/-- Every original ray trace can be compiled into an actual checked
    ordered tree-building certificate. The source ray-injectivity premise
    is used only to ensure the selected parent ray remains free. -/
theorem compile_trace {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective source)
    (root : Nat) (hroot : source.instances[0]? = some root)
    {chosen : List (Port × Port)} {order : List Nat}
    (history : RayTrace.History catalog source [0] chosen order) :
    ∃ branches : List TreeGeneration.TreeBranch,
      TreeGeneration.CertifiedTree catalog root branches ∧
      TreeGeneration.realize root branches =
        ReindexedTree.diagram source order chosen := by
  induction history with
  | refl =>
      refine ⟨[], TreeGeneration.CertifiedTree.empty, ?_⟩
      simp [TreeGeneration.realize, Generation.seed,
        ReindexedTree.diagram, FiniteReindexing.instancesInOrder, hroot]
  | append previous p q hparent hfresh hwitness hbound ih =>
      obtain ⟨branches, hcert, hmodel⟩ := ih
      obtain ⟨src, dst, hlink, hs, ht, hcompat⟩ := hwitness
      obtain ⟨idx, hidx⟩ :=
        FiniteReindexing.position_complete _ p.occurrence hparent
      let branch : TreeGeneration.TreeBranch :=
        ⟨⟨idx,p.ray⟩,dst,q.ray⟩
      have hread :=
        FiniteReindexing.position_sound _ p.occurrence idx hidx
      have hlookup := FiniteReindexing.template_at_new_index
        source _ p.occurrence idx src hread hs
      have hsource :
          (TreeGeneration.realize root branches).instances
            [branch.parent.occurrence]? = some src := by
        rw [hmodel]
        simpa [branch, ReindexedTree.diagram] using hlookup
      have hpreFree :=
        TreePrefixFreshness.parent_ray_free catalog source hi
          previous p q hparent hfresh
          (show RayTrace.OriginalPair catalog source p q from
            ⟨src,dst,hlink,hs,ht,hcompat⟩)
      have hfree :
          (TreeGeneration.realize root branches).Free branch.parent := by
        rw [hmodel]
        simpa [branch, ReindexedTree.translatedPort, hidx]
          using hpreFree
      have hcertNext :
          TreeGeneration.CertifiedTree catalog root (branches ++ [branch]) :=
        TreeGeneration.CertifiedTree.append branch src hcert
          hsource hfree hcompat
      have hupdate :=
        TreePrefixUpdate.reindexed_snoc source _ _ p q
          (TraceLinearity.selected_vertices_visited catalog source previous)
          hparent hfresh
      refine ⟨branches ++ [branch], hcertNext, ?_⟩
      rw [TreeGeneration.realize_snoc, hmodel]
      simpa [branch, ReindexedTree.translatedPort, hidx, ht]
        using hupdate.symm

/-- The compiled tree is reachable from the one-star seed in the
    original operational grammar, with the same indexed ray wiring
    as the source trace after occurrence reindexing. -/
theorem trace_operationally_reachable {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective source)
    (root : Nat) (hroot : source.instances[0]? = some root)
    {chosen : List (Port × Port)} {order : List Nat}
    (history : RayTrace.History catalog source [0] chosen order) :
    TreeGeneration.Reachable catalog (Generation.seed root)
      (ReindexedTree.diagram source order chosen) := by
  obtain ⟨branches, hvalid, heq⟩ :=
    compile_trace catalog source hi root hroot history
  rw [← heq]
  exact TreeGeneration.certified_reachable catalog root hvalid

/-- Tree-phase generative completeness for a finite independently presented
    connected, occurrence-index-valid, locally compatible, ray-injective
    source diagram. We construct all witnesses: a root template, a complete
    original ray discovery trace, and a certified operational tree whose
    entire generated diagram is the reindexed original selected tree.

    This theorem does not claim completeness for non-tree links. -/
theorem connected_source_has_certified_tree {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source) :
    ∃ (root : Nat) (order : List Nat)
      (chosen : List (Port × Port))
      (branches : List TreeGeneration.TreeBranch),
      RayTrace.History catalog source [0] chosen order ∧
      order.Nodup ∧
      (∀ v, v < source.instances.length → v ∈ order) ∧
      TreeGeneration.CertifiedTree catalog root branches ∧
      TreeGeneration.realize root branches =
        ReindexedTree.diagram source order chosen := by
  obtain ⟨root, hroot⟩ :
      ∃ root, source.instances[0]? = some root := by
    cases hlist : source.instances with
    | nil =>
        exact False.elim (hconnected.1 hlist)
    | cons root rest =>
        exact ⟨root, by simp [hlist]⟩
  obtain ⟨order, chosen, htrace, hnodup, hbound, hcomplete,
    hchildren, hcount⟩ :=
      RayTrace.exists_complete_trace catalog source
        hvalid hconnected hlocal
  obtain ⟨branches, hcert, heq⟩ :=
    compile_trace catalog source hinjective root hroot htrace
  exact ⟨root, order, chosen, branches, htrace, hnodup,
    hcomplete, hcert, heq⟩

end CertifiedTreeExtraction
end TranscendentalSyntax
