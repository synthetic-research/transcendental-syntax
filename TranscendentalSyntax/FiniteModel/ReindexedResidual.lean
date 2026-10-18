import TranscendentalSyntax.FiniteModel.ResidualCorrespondence

/-!
# Study 21 — Residual transport across finite occurrence reindexing

The previous Study 21 milestone related the reindexed source to a generated
diagram using their equal occurrence inventories and undirected incidence.
Here we relate the *original* source occurrence identities to their positions
in the discovery order. The hypotheses on source indices and completeness
rule out silently using the fallback index of `translatedPort`.

This file preserves instantiated residual rays for **each explicitly given
solution family**, not canonical MGUs or abstract execution multiplicities.
-/

namespace TranscendentalSyntax
namespace ReindexedResidual

open ResidualCorrespondence

/-- Read a source substitution family at the original occurrence occupying
    each new discovery index. The fallback applies only to non-discovery
    indices; all theorems below work at certified positions. -/
def pushSolution {Symbol : Type}
    (order : List Nat) (ρ : Nat → Nat → Term Symbol) :
    Nat → Nat → Term Symbol :=
  fun new => ρ ((order[new]?).getD 0)

/-- Actual source ports represented in the discovery list cannot be
    identified by the translated-port map. -/
theorem translatedPort_injective_on_order
    (order : List Nat) (a b : Port)
    (ha : a.occurrence ∈ order) (hb : b.occurrence ∈ order)
    (heq : ReindexedTree.translatedPort order a =
      ReindexedTree.translatedPort order b) : a = b := by
  obtain ⟨i, hi⟩ :=
    FiniteReindexing.position_complete order a.occurrence ha
  obtain ⟨j, hj⟩ :=
    FiniteReindexing.position_complete order b.occurrence hb
  exact ReindexedLinearity.movePort_injective order
    a b (ReindexedTree.translatedPort order a)
    (ReindexedTree.translatedPort order b)
    (ReindexedTree.successful_move order a ⟨i, hi⟩)
    (ReindexedTree.successful_move order b ⟨j, hj⟩)
    heq

/-- An in-bounds source ray is occupied if and only if its translated
    port is occupied in the fully reindexed source. This uses **all**
    source links, not the tree-only intermediate construction. -/
theorem used_iff_reindexed
    (source : OccurrenceDiagram) (order : List Nat)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (p : Port) (hp : p.occurrence < source.instances.length) :
    source.Used p ↔
      (FullSourceReindexing.diagram source order).Used
        (ReindexedTree.translatedPort order p) := by
  have hporder : p.occurrence ∈ order :=
    hcomplete p.occurrence hp
  constructor
  · rintro ⟨edge, he, hor⟩
    have hm : FullSourceReindexing.translateLink order edge ∈
        (FullSourceReindexing.diagram source order).wiring := by
      exact List.mem_map.mpr ⟨edge, he, rfl⟩
    refine ⟨FullSourceReindexing.translateLink order edge, hm, ?_⟩
    rcases hor with hl | hr
    · exact Or.inl (by
        simpa [FullSourceReindexing.translateLink] using
          congrArg (ReindexedTree.translatedPort order) hl)
    · exact Or.inr (by
        simpa [FullSourceReindexing.translateLink] using
          congrArg (ReindexedTree.translatedPort order) hr)
  · rintro ⟨edge, he, hor⟩
    have hm : edge ∈ source.wiring.map
        (FullSourceReindexing.translateLink order) := by
      simpa [FullSourceReindexing.diagram] using he
    obtain ⟨original, ho, heq⟩ := List.mem_map.mp hm
    subst edge
    obtain ⟨hleft, hright⟩ := hvalid original ho
    rcases hor with hl | hr
    · have hport : original.left = p :=
        translatedPort_injective_on_order order original.left p
          (hcomplete _ hleft) hporder
          (by simpa [FullSourceReindexing.translateLink] using hl)
      exact ⟨original, ho, Or.inl hport⟩
    · have hport : original.right = p :=
        translatedPort_injective_on_order order original.right p
          (hcomplete _ hright) hporder
          (by simpa [FullSourceReindexing.translateLink] using hr)
      exact ⟨original, ho, Or.inr hport⟩

/-- A particular free port stays free in both directions. -/
theorem free_iff_reindexed
    (source : OccurrenceDiagram) (order : List Nat)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (p : Port) (hp : p.occurrence < source.instances.length) :
    source.Free p ↔
      (FullSourceReindexing.diagram source order).Free
        (ReindexedTree.translatedPort order p) :=
  not_congr (used_iff_reindexed source order hvalid hcomplete p hp)

/-- A source solution instantiates a particular surviving ray exactly as
    its pushed-forward solution does at the reindexed port. -/
theorem free_ray_iff_reindexed {Symbol : Type}
    (catalog : List (Star Symbol))
    (source : OccurrenceDiagram) (order : List Nat)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order)
    (ρ : Nat → Nat → Term Symbol)
    (p : Port) (hp : p.occurrence < source.instances.length)
    (r : Ray Symbol) :
    FreeRayAt catalog source ρ p r ↔
      FreeRayAt catalog
        (FullSourceReindexing.diagram source order)
        (pushSolution order ρ)
        (ReindexedTree.translatedPort order p) r := by
  obtain ⟨i, hi⟩ := FiniteReindexing.position_complete order
    p.occurrence (hcomplete p.occurrence hp)
  obtain ⟨template, ht⟩ :=
    CorrectnessReindexing.source_template_defined source p.occurrence hp
  have hray := CorrectnessReindexing.ray_transport
    catalog source order p template i hi ht
  have hread := FiniteReindexing.position_sound order p.occurrence i hi
  have hfree := free_iff_reindexed source order hvalid hcomplete p hp
  have hsubst :
      pushSolution order ρ
        (ReindexedTree.translatedPort order p).occurrence =
          ρ p.occurrence := by
    simp [pushSolution, ReindexedTree.translatedPort, hi, hread]
  constructor
  · rintro ⟨hf, raw, hraw, hresult⟩
    refine ⟨hfree.mp hf, raw, ?_, ?_⟩
    · simpa [ReindexedTree.translatedPort, hi] using hray.trans hraw
    · simpa only [hsubst] using hresult
  · rintro ⟨hf, raw, hraw, hresult⟩
    refine ⟨hfree.mpr hf, raw, ?_, ?_⟩
    · have hnew :
        occurrenceRay catalog
          (FullSourceReindexing.diagram source order)
          ⟨i, p.ray⟩ = some raw := by
        simpa [ReindexedTree.translatedPort, hi] using hraw
      exact hray.symm.trans hnew
    · simpa only [hsubst] using hresult

/-- Certified generation preserves each source free-ray observation
    after the explicit occurrence renaming, for **every** supplied
    substitution family, independently of whether it solves the links. -/
theorem finite_source_generated_free_rays {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence) :
    ∃ (cert : TreeGeneration.SpanningCertificate Symbol)
      (order : List Nat),
      cert.templates = catalog ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram ∧
      (∀ (ρ : Nat → Nat → Term Symbol) (p : Port),
        p.occurrence < source.instances.length →
        ∀ r : Ray Symbol,
          FreeRayAt catalog source ρ p r ↔
            FreeRayAt catalog cert.diagram (pushSolution order ρ)
              (ReindexedTree.translatedPort order p) r) := by
  obtain ⟨cert, order, hcatalog, _, hcomplete, hequiv, hreachable⟩ :=
    Study20Completeness.finite_connected_diagram_generates
      catalog source hconnected hvalid hlocal hinjective hbetween
  refine ⟨cert, order, hcatalog, hreachable, ?_⟩
  intro ρ p hp r
  exact (free_ray_iff_reindexed catalog source order
    hvalid hcomplete ρ p hp r).trans
    (ResidualCorrespondence.free_ray_iff catalog hequiv
      (pushSolution order ρ) (ReindexedTree.translatedPort order p) r)

end ReindexedResidual
end TranscendentalSyntax
