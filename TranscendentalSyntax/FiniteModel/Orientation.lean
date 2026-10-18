import TranscendentalSyntax.FiniteModel.DiagramEquivalence

/-!
# Link orientation is not mathematical direction

The occurrence graph used in Study 20 is undirected even though the
serialised `Link` has fields `left` and `right`. A spanning-tree
traversal may therefore encounter an edge in the reverse order.

We prove that reversing *all* links preserves graph walks,
global correctness, and structural saturation. More granular edge
flipping can be built from this symmetry and list decomposition.

This does not normalise occurrence numbers or prove certificate existence.
-/

namespace TranscendentalSyntax
namespace Orientation

def swapLink (link : Link) : Link :=
  ⟨link.right, link.left⟩

def flipAll (d : OccurrenceDiagram) : OccurrenceDiagram :=
  { d with wiring := d.wiring.map swapLink }

@[simp] theorem swapLink_swapLink (link : Link) :
    swapLink (swapLink link) = link := by
  cases link
  rfl

@[simp] theorem flipAll_flipAll (d : OccurrenceDiagram) :
    flipAll (flipAll d) = d := by
  cases d with
  | mk instances wiring =>
      simp [flipAll, List.map_map, Function.comp_def, swapLink_swapLink]

theorem used_flip_iff (d : OccurrenceDiagram) (p : Port) :
    (flipAll d).Used p ↔ d.Used p := by
  constructor
  · rintro ⟨edge, he, hp⟩
    obtain ⟨old, hm, heq⟩ : ∃ old, old ∈ d.wiring ∧
        swapLink old = edge := by
      simpa [flipAll] using (List.mem_map.mp he)
    subst edge
    refine ⟨old, hm, ?_⟩
    rcases hp with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro ⟨edge, he, hp⟩
    refine ⟨swapLink edge, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨edge, he, rfl⟩
    · rcases hp with h | h
      · exact Or.inr h
      · exact Or.inl h

theorem frontier_flip_iff {Symbol : Type}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) :
    HasFrontier templates (flipAll d) ↔ HasFrontier templates d := by
  constructor
  · rintro ⟨p, partner, source, hs, hf, hc⟩
    exact ⟨p, partner, source, hs,
      fun hused => hf ((used_flip_iff d p).mpr hused), hc⟩
  · rintro ⟨p, partner, source, hs, hf, hc⟩
    exact ⟨p, partner, source, hs,
      fun hused => hf ((used_flip_iff d p).mp hused), hc⟩

theorem saturated_flip_iff {Symbol : Type}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) :
    StructurallySaturated templates (flipAll d) ↔
      StructurallySaturated templates d := by
  rw [saturated_iff_no_frontier templates (flipAll d),
      saturated_iff_no_frontier templates d]
  exact not_congr (frontier_flip_iff templates d)

private theorem correct_flip_forward {Symbol : Type}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : JointlyCorrect templates d) :
    JointlyCorrect templates (flipAll d) := by
  obtain ⟨ρ, valid⟩ := h
  refine ⟨ρ, ?_⟩
  intro edge he
  obtain ⟨old, hm, heq⟩ : ∃ old, old ∈ d.wiring ∧
      swapLink old = edge := by
    simpa [flipAll] using (List.mem_map.mp he)
  subst edge
  obtain ⟨ra, rb, hra, hrb, hc, hp, hu⟩ := valid old hm
  refine ⟨rb, ra, ?_, ?_, hc.symm, hp.symm, hu.symm⟩
  · simpa [flipAll, swapLink, occurrenceRay] using hrb
  · simpa [flipAll, swapLink, occurrenceRay] using hra

theorem correct_flip_iff {Symbol : Type}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) :
    JointlyCorrect templates (flipAll d) ↔
      JointlyCorrect templates d := by
  constructor
  · intro h
    have hh := correct_flip_forward templates (flipAll d) h
    simpa using hh
  · exact correct_flip_forward templates d

private theorem adjacent_flip_forward (d : OccurrenceDiagram)
    {i j : Nat} (h : OccurrenceGraph.Adjacent d i j) :
    OccurrenceGraph.Adjacent (flipAll d) i j := by
  obtain ⟨edge, he, endpoints⟩ := h
  refine ⟨swapLink edge, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨edge, he, rfl⟩
  · rcases endpoints with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

private theorem walk_flip_forward (d : OccurrenceDiagram)
    {i j : Nat} (h : OccurrenceGraph.Walk d i j) :
    OccurrenceGraph.Walk (flipAll d) i j := by
  induction h with
  | refl i => exact OccurrenceGraph.Walk.refl i
  | cons i j k adj _ ih =>
      exact OccurrenceGraph.Walk.cons i j k
        (adjacent_flip_forward d adj) ih

theorem walk_flip_iff (d : OccurrenceDiagram) (i j : Nat) :
    OccurrenceGraph.Walk (flipAll d) i j ↔
      OccurrenceGraph.Walk d i j := by
  constructor
  · intro h
    have hh := walk_flip_forward (flipAll d) h
    simpa using hh
  · exact walk_flip_forward d

theorem connected_flip_iff (d : OccurrenceDiagram) :
    OccurrenceGraph.Connected (flipAll d) ↔
      OccurrenceGraph.Connected d := by
  constructor
  · rintro ⟨hne, hw⟩
    exact ⟨hne, fun i hi => (walk_flip_iff d 0 i).mp (hw i hi)⟩
  · rintro ⟨hne, hw⟩
    exact ⟨hne, fun i hi => (walk_flip_iff d 0 i).mpr (hw i hi)⟩

end Orientation
end TranscendentalSyntax
