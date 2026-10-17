import TranscendentalSyntax.GraphRenaming

/-!
# Conditional semantic transport under occurrence renaming

A graph relabeling is not sufficient for stellar semantics: each indexed
occurrence has a source template, and each occurrence has its own local
substitution environment.

This module states an *explicit* relationship between two already
existing diagrams: source templates agree at renamed occurrences,
their wiring is related by a uniform injective relabeling, and a left
inverse is available to pull back local substitutions.

The resulting theorem shows that jointly consistent interaction
equations are invariant under the complete correspondence.

The existence of such a correspondence for any arbitrary connected
diagram and a canonical tree-generated presentation is still open.
-/

namespace TranscendentalSyntax
namespace SemanticRenaming

/-- A renaming between two already supplied diagrams. The entire link list
    must be the transported list, with no extra edges introduced. -/
structure Correspondence (d e : OccurrenceDiagram) : Prop where
  labels : GraphRenaming.LabelEmbedding
  templates : ∀ i, e.instances[labels.forward i]? = d.instances[i]?
  wiring : e.wiring =
    d.wiring.map (GraphRenaming.renameLink labels.forward)

/-- Source-template rays are preserved when the positional inventory
    agrees at corresponding occurrence indices. -/
theorem ray_transport {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Correspondence d e)
    (p : Port) :
    occurrenceRay catalog e (GraphRenaming.renamePort h.labels.forward p) =
      occurrenceRay catalog d p := by
  simp only [occurrenceRay, GraphRenaming.renamePort]
  rw [h.templates p.occurrence]

theorem correct_forward {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Correspondence d e)
    (hd : JointlyCorrect catalog d) :
    JointlyCorrect catalog e := by
  obtain ⟨ρ, hρ⟩ := hd
  refine ⟨fun i x => ρ (h.labels.backward i) x, ?_⟩
  intro edge he
  have hm : edge ∈ d.wiring.map
      (GraphRenaming.renameLink h.labels.forward) := by
    rw [h.wiring] at he
    exact he
  obtain ⟨old, hold, hEq⟩ := List.mem_map.mp hm
  subst edge
  obtain ⟨ra, rb, hl, hr, hc, hp, hu⟩ := hρ old hold
  refine ⟨ra, rb, ?_, ?_, hc, hp, ?_⟩
  · simpa [GraphRenaming.renameLink] using
      (ray_transport catalog h old.left).symm.trans hl
  · simpa [GraphRenaming.renameLink] using
      (ray_transport catalog h old.right).symm.trans hr
  · simpa [GraphRenaming.renameLink, GraphRenaming.renamePort,
      h.labels.inverse] using hu

theorem correct_backward {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Correspondence d e)
    (he : JointlyCorrect catalog e) :
    JointlyCorrect catalog d := by
  obtain ⟨ρ, hρ⟩ := he
  refine ⟨fun i x => ρ (h.labels.forward i) x, ?_⟩
  intro old hold
  have hm : GraphRenaming.renameLink h.labels.forward old ∈ e.wiring := by
    rw [h.wiring]
    exact List.mem_map.mpr ⟨old, hold, rfl⟩
  obtain ⟨ra, rb, hl, hr, hc, hp, hu⟩ :=
    hρ (GraphRenaming.renameLink h.labels.forward old) hm
  refine ⟨ra, rb, ?_, ?_, hc, hp, ?_⟩
  · simpa [GraphRenaming.renameLink] using
      (ray_transport catalog h old.left).symm.trans hl
  · simpa [GraphRenaming.renameLink] using
      (ray_transport catalog h old.right).symm.trans hr
  · simpa [GraphRenaming.renameLink, GraphRenaming.renamePort] using hu

/-- Joint correctness, including the occurrence-scoped substitutions, is
    invariant under an explicitly exhibited semantic correspondence. -/
theorem correct_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Correspondence d e) :
    JointlyCorrect catalog d ↔ JointlyCorrect catalog e :=
  ⟨correct_forward catalog h, correct_backward catalog h⟩

end SemanticRenaming
end TranscendentalSyntax
