import TranscendentalSyntax.FullSourceReindexing

/-!
# Extensional equivalence of a complete generated stellar diagram

The full source diagram is reindexed independently from its original
source links. The operational construction installs a selected tree and
then a reverse-ordered list of unselected source chords.

We prove two-sided undirected link incidence, allowing every individual
edge to be reversed and both link lists to have unrelated orderings.
This establishes actual diagram equivalence in UndirectedSemantics,
rather than merely the existence of a spanning certificate.
-/

namespace TranscendentalSyntax
namespace GeneratedIncidence

open FullSourceReindexing

theorem sameEnds_trans {a b c : Link}
    (h₁ : SameEnds a b) (h₂ : SameEnds b c) :
    SameEnds a c := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  · exact Or.inr ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  · exact Or.inr ⟨h₁.1.trans h₂.2, h₁.2.trans h₂.1⟩
  · exact Or.inl ⟨h₁.1.trans h₂.2, h₁.2.trans h₂.1⟩

theorem sameEnds_from_linked (d : OccurrenceDiagram)
    (p q : Port) (h : UndirectedSemantics.PairLinked d p q) :
    ∃ e ∈ d.wiring, SameEnds ⟨p,q⟩ e := by
  obtain ⟨e,he,hor⟩ := h
  refine ⟨e,he,?_⟩
  rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl ⟨hl.symm,hr.symm⟩
  · exact Or.inr ⟨hr.symm,hl.symm⟩

theorem linked_of_sameEnds (d : OccurrenceDiagram)
    (p q : Port) (e : Link) (he : e ∈ d.wiring)
    (h : SameEnds ⟨p,q⟩ e) :
    UndirectedSemantics.PairLinked d p q := by
  refine ⟨e,he,?_⟩
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl ⟨hl.symm,hr.symm⟩
  · exact Or.inr ⟨hr.symm,hl.symm⟩

/-- If link lists mutually cover each other's undirected edge pairs,
    incidence is identical. The occurrence inventories are independent. -/
theorem equivalence_from_coverage (d e : OccurrenceDiagram)
    (hinventory : d.instances = e.instances)
    (forward : ∀ x ∈ d.wiring,
      ∃ y ∈ e.wiring, SameEnds x y)
    (backward : ∀ y ∈ e.wiring,
      ∃ x ∈ d.wiring, SameEnds y x) :
    UndirectedSemantics.Equivalent d e := by
  refine ⟨hinventory, ?_⟩
  intro p q
  constructor
  · intro hd
    obtain ⟨x,hx,hpx⟩ := sameEnds_from_linked d p q hd
    obtain ⟨y,hy,hxy⟩ := forward x hx
    exact linked_of_sameEnds e p q y hy (sameEnds_trans hpx hxy)
  · intro he
    obtain ⟨y,hy,hpy⟩ := sameEnds_from_linked e p q he
    obtain ⟨x,hx,hyx⟩ := backward y hy
    exact linked_of_sameEnds d p q x hx (sameEnds_trans hpy hyx)

/-- Every reindexed original link occurs among the generated tree or
    certified chords, modulo a possible reversal of its endpoints. -/
theorem original_to_assembled
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port)) :
    ∀ e ∈ (FullSourceReindexing.diagram source order).wiring,
      ∃ f ∈ (FullSourceReindexing.assembled source order chosen).wiring,
        SameEnds e f := by
  intro e he
  have hm : e ∈ source.wiring.map (translateLink order) := by
    simpa [FullSourceReindexing.diagram] using he
  obtain ⟨original,horiginal,heq⟩ := List.mem_map.mp hm
  subst e
  classical
  by_cases hsel : ChordSelection.Selected chosen original
  · obtain ⟨pair,hpair,hcorr⟩ := hsel
    refine ⟨ReindexedTree.translatedLink order pair, ?_, ?_⟩
    · rw [FullSourceReindexing.assembled_wiring]
      exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨pair,hpair,rfl⟩))
    · have h := sameEnds_translate order original
        ⟨pair.1,pair.2⟩ hcorr
      simpa [translateLink, ReindexedTree.translatedLink] using h
  · have hcandidate :=
      ChordCoverage.unselected_mem_candidates source order chosen
        original horiginal hsel
    refine ⟨translateLink order original, ?_, sameEnds_refl _⟩
    rw [FullSourceReindexing.assembled_wiring]
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr
      ⟨ChordCertification.translate order original, hcandidate,
        (FullSourceReindexing.translate_chord order original).symm⟩

/-- Every edge of the generated tree-and-chord construction originates
    in the fully reindexed source, again allowing independent flips. -/
theorem assembled_to_original {Symbol : Type}
    (catalog : List (Star Symbol))
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order) :
    ∀ f ∈ (FullSourceReindexing.assembled source order chosen).wiring,
      ∃ e ∈ (FullSourceReindexing.diagram source order).wiring,
        SameEnds f e := by
  intro f hf
  rw [FullSourceReindexing.assembled_wiring] at hf
  rcases List.mem_append.mp hf with htree | hchord
  · obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp htree
    subst f
    obtain ⟨original,horiginal,hsame⟩ :=
      FullSourceReindexing.tree_link_from_original catalog source
        htrace pair hpair
    exact ⟨translateLink order original,
      (by simp [FullSourceReindexing.diagram]
          exact List.mem_map.mpr ⟨original,horiginal,rfl⟩),
      hsame⟩
  · obtain ⟨c,hc,heq⟩ := List.mem_map.mp hchord
    subst f
    obtain ⟨original,horiginal,hnot,hcEq⟩ :=
      ChordCoverage.candidate_is_unselected source order chosen c hc
    have heq : Link.mk c.first c.second =
        translateLink order original := by
      rw [hcEq]
      exact FullSourceReindexing.translate_chord order original
    refine ⟨translateLink order original, ?_, ?_⟩
    · simp [FullSourceReindexing.diagram]
      exact List.mem_map.mpr ⟨original,horiginal,rfl⟩
    · rw [heq]
      exact sameEnds_refl _

/-- The generated diagram and the complete independently reindexed
    source diagram are equal under unordered/unoriented ray incidence. -/
theorem assembled_equivalent {Symbol : Type}
    (catalog : List (Star Symbol))
    (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog source [0] chosen order) :
    UndirectedSemantics.Equivalent
      (FullSourceReindexing.diagram source order)
      (FullSourceReindexing.assembled source order chosen) := by
  exact equivalence_from_coverage _ _
    (FullSourceReindexing.assembled_instances source order chosen).symm
    (original_to_assembled source order chosen)
    (assembled_to_original catalog source order chosen htrace)

end GeneratedIncidence
end TranscendentalSyntax
