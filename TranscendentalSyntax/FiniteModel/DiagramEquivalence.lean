import TranscendentalSyntax.FiniteModel.TreeSizes

/-!
# Extensional equivalence under link ordering (Studies 20, 44)

Abstract connected graphs do not intrinsically order their edges. Our
current executable diagram representation stores a list of links, so
the general generation converse must compare diagrams modulo edge order.

Here `SameLinks` is an *independently defined* equivalence: the two
diagrams have the same occurrence inventory and the same membership
predicate for links. We prove that it preserves connected walks, global
correctness, structural frontier and structural saturation.

This equivalence is deliberately *extensional*, not multiset-aware:
two repeated identical links are identified. It is suitable only
under ray-injectivity, where exact duplicate links are inadmissible.
A separate representation is required for quantitative witness counts.
-/

namespace TranscendentalSyntax

namespace DiagramEquivalence

structure SameLinks (d e : OccurrenceDiagram) : Prop where
  sameInstances : d.instances = e.instances
  sameMembers : ∀ link, link ∈ d.wiring ↔ link ∈ e.wiring

theorem used_iff {d e : OccurrenceDiagram}
    (h : SameLinks d e) (p : Port) :
    d.Used p ↔ e.Used p := by
  constructor
  · rintro ⟨link, hl, hp⟩
    exact ⟨link, (h.sameMembers link).mp hl, hp⟩
  · rintro ⟨link, hl, hp⟩
    exact ⟨link, (h.sameMembers link).mpr hl, hp⟩

theorem free_iff {d e : OccurrenceDiagram}
    (h : SameLinks d e) (p : Port) :
    d.Free p ↔ e.Free p := by
  exact not_congr (used_iff h p)

theorem ray_eq {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : SameLinks d e) (p : Port) :
    occurrenceRay templates d p = occurrenceRay templates e p := by
  simp [occurrenceRay, h.sameInstances]

theorem correct_iff {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : SameLinks d e) :
    JointlyCorrect templates d ↔ JointlyCorrect templates e := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ, ?_⟩
    intro link hl
    simpa [ray_eq templates h link.left, ray_eq templates h link.right]
      using hρ link ((h.sameMembers link).mpr hl)
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ, ?_⟩
    intro link hl
    simpa [ray_eq templates h link.left, ray_eq templates h link.right]
      using hρ link ((h.sameMembers link).mp hl)

theorem frontier_iff {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : SameLinks d e) :
    HasFrontier templates d ↔ HasFrontier templates e := by
  constructor
  · rintro ⟨p, partner, source, hs, hf, hc⟩
    exact ⟨p, partner, source, by simpa [h.sameInstances] using hs,
      (free_iff h p).mp hf, hc⟩
  · rintro ⟨p, partner, source, hs, hf, hc⟩
    exact ⟨p, partner, source, by simpa [h.sameInstances] using hs,
      (free_iff h p).mpr hf, hc⟩

theorem saturated_iff {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : SameLinks d e) :
    StructurallySaturated templates d ↔
      StructurallySaturated templates e := by
  rw [saturated_iff_no_frontier templates d,
      saturated_iff_no_frontier templates e]
  exact not_congr (frontier_iff templates h)

private theorem walk_transport {d e : OccurrenceDiagram}
    (hm : ∀ link, link ∈ d.wiring → link ∈ e.wiring)
    {i j : Nat} (w : OccurrenceGraph.Walk d i j) :
    OccurrenceGraph.Walk e i j := by
  induction w with
  | refl i => exact OccurrenceGraph.Walk.refl i
  | cons i j k adjacency _ ih =>
      obtain ⟨link, hl, endpoints⟩ := adjacency
      exact OccurrenceGraph.Walk.cons i j k
        ⟨link, hm link hl, endpoints⟩ ih

theorem walk_iff {d e : OccurrenceDiagram}
    (h : SameLinks d e) (i j : Nat) :
    OccurrenceGraph.Walk d i j ↔ OccurrenceGraph.Walk e i j := by
  constructor
  · exact walk_transport (fun link hl => (h.sameMembers link).mp hl)
  · exact walk_transport (fun link hl => (h.sameMembers link).mpr hl)

theorem connected_iff {d e : OccurrenceDiagram}
    (h : SameLinks d e) :
    OccurrenceGraph.Connected d ↔ OccurrenceGraph.Connected e := by
  constructor
  · rintro ⟨hne, hw⟩
    constructor
    · simpa [← h.sameInstances] using hne
    · intro i hi
      exact (walk_iff h 0 i).mp (hw i (by simpa [← h.sameInstances] using hi))
  · rintro ⟨hne, hw⟩
    constructor
    · simpa [h.sameInstances] using hne
    · intro i hi
      exact (walk_iff h 0 i).mpr (hw i (by simpa [h.sameInstances] using hi))

end DiagramEquivalence
end TranscendentalSyntax
