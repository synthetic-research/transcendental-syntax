import TranscendentalSyntax.FiniteModel.DiscoveryInvariants
import TranscendentalSyntax.FiniteModel.UndirectedSemantics

/-!
# Ray-level discovery witnesses for Study 20

A vertex discovery order is insufficient to compile stellar syntax: the
generation step must choose actual ray positions from the source diagram.

This module refines DiscoveryOrder.Growth with an *independent original
ray-pair witness* for every parent/child addition. Links may be serialised
in either orientation. Their source-template addresses must be locally
compatible; no global unifier is assumed.

The core theorem lifts any graph discovery history into a ray-level history
when all original edges are locally compatible. Combined with the previously
proved finite graph discovery theorem, it establishes existence of a
complete, duplicate-free ray-witnessed history.

This remains an original-index history, not a permutation into the
consecutive occurrence indices of TreeGeneration.CertifiedTree.
-/

namespace TranscendentalSyntax
namespace RayDiscovery

/-- A compatible original pair, with parent and child ports in exactly
    the specified occurrences, independent of stored link orientation. -/
def CompatibleAdjacency {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (parent child : Nat) : Prop :=
  ∃ (p q : Port) (parentTemplate childTemplate : Nat),
    p.occurrence = parent ∧ q.occurrence = child ∧
    UndirectedSemantics.PairLinked d p q ∧
    d.instances[parent]? = some parentTemplate ∧
    d.instances[child]? = some childTemplate ∧
    TemplateCompatible catalog
      ⟨parentTemplate, p.ray⟩ ⟨childTemplate, q.ray⟩

/-- Extract both ray positions and their source template indices from
    one arbitrary oriented graph edge, using only local compatibility. -/
theorem adjacency_has_rays {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hlocal : SpanningExtraction.LocallyCompatible catalog d)
    {i j : Nat} (hadj : OccurrenceGraph.Adjacent d i j) :
    CompatibleAdjacency catalog d i j := by
  obtain ⟨edge, he, hor⟩ := hadj
  obtain ⟨src, dst, hs, ht, hcompatible⟩ := hlocal edge he
  rcases hor with hforward | hreverse
  · obtain ⟨hl, hr⟩ := hforward
    refine ⟨edge.left, edge.right, src, dst, hl, hr, ?_, ?_,
      ?_, hcompatible⟩
    · exact ⟨edge, he, Or.inl ⟨rfl, rfl⟩⟩
    · simpa [hl] using hs
    · simpa [hr] using ht
  · obtain ⟨hl, hr⟩ := hreverse
    refine ⟨edge.right, edge.left, dst, src, hr, hl, ?_, ?_,
      ?_, (SpanningExtraction.compatible_symm catalog _ _).mp hcompatible⟩
    · exact ⟨edge, he, Or.inr ⟨rfl, rfl⟩⟩
    · simpa [hr] using ht
    · simpa [hl] using hs

/-- Complete discovery histories, now with explicit source-diagram ray
    ports for every appended vertex. This definition does not mention
    TreeGeneration.StructuralStep or a generated diagram. -/
inductive Growth {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    List Nat → List Nat → Prop where
  | refl (xs : List Nat) : Growth catalog d xs xs
  | append {xs ys : List Nat}
      (earlier : Growth catalog d xs ys)
      (parent child : Nat)
      (hparent : parent ∈ ys)
      (hfresh : child ∉ ys)
      (hwitness : CompatibleAdjacency catalog d parent child)
      (hchild : child < d.instances.length) :
      Growth catalog d xs (ys ++ [child])

/-- Forgetting ray positions recovers exactly the previously verified
    graph-theoretic discovery history. -/
theorem forget {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} (history : Growth catalog d xs ys) :
    DiscoveryOrder.Growth d xs ys := by
  induction history with
  | refl => exact DiscoveryOrder.Growth.refl _
  | append previous parent child hparent hfresh hwitness hchild ih =>
      obtain ⟨p, q, src, dst, hp, hq, hlinked, hs, ht, hc⟩ := hwitness
      obtain ⟨edge, he, hor⟩ := hlinked
      have hadj : OccurrenceGraph.Adjacent d parent child := by
        refine ⟨edge, he, ?_⟩
        rcases hor with hforward | hreverse
        · rcases hforward with ⟨hl, hr⟩
          exact Or.inl ⟨by simpa [hl] using hp, by simpa [hr] using hq⟩
        · rcases hreverse with ⟨hl, hr⟩
          exact Or.inr ⟨by simpa [hl] using hq, by simpa [hr] using hp⟩
      exact DiscoveryOrder.Growth.append ih parent child
        hparent hfresh hadj hchild

/-- Every vertex-based history admits actual original ray-link witnesses
    provided *each* source link is independently compatible. -/
theorem lift {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hlocal : SpanningExtraction.LocallyCompatible catalog d)
    {xs ys : List Nat} (history : DiscoveryOrder.Growth d xs ys) :
    Growth catalog d xs ys := by
  induction history with
  | refl => exact Growth.refl _
  | append previous parent child hparent hfresh hadj hchild ih =>
      exact Growth.append ih parent child hparent hfresh
        (adjacency_has_rays catalog d hlocal hadj) hchild

/-- Full ray-witnessed finite discovery without demanding a common
    unifier for the source diagram. Each original occurrence is included
    once, and every discovered index is valid. -/
theorem exists_complete_ray_order {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hconnected : OccurrenceGraph.Connected d)
    (hlocal : SpanningExtraction.LocallyCompatible catalog d) :
    ∃ order : List Nat,
      Growth catalog d [0] order ∧
      order.Nodup ∧
      (∀ v ∈ order, v < d.instances.length) ∧
      (∀ v, v < d.instances.length → v ∈ order) := by
  obtain ⟨order, history, hn, hb, hc⟩ :=
    DiscoveryOrder.exists_complete_nodup_order d hvalid hconnected
  exact ⟨order, lift catalog d hlocal history, hn, hb, hc⟩

end RayDiscovery
end TranscendentalSyntax
