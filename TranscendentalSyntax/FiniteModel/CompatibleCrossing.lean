import TranscendentalSyntax.FiniteModel.SpanningExtraction

/-!
# Compatible crossing edges for well-formed stellar diagrams

A connected graph's frontier edge is not automatically a legal stellar
interaction: its template rays must be compatible. This hypothesis is
*link-local*, not a global unification condition. Joint correctness
implies local compatibility, but the converse is not assumed.

Combining this with the independent connected-graph cut lemma yields
a compatible, oriented crossing link from any explored set that
contains the root but misses a vertex. This is the branch-selection
step of Study 20's spanning-tree construction.

This still does not produce the finite sequence of branches or transport
its occurrence indices to the consecutive order of the generation grammar.
-/

namespace TranscendentalSyntax
namespace SpanningExtraction

/-- Local source-template compatibility is symmetric when both occurrences
    may use independent substitutions. -/
theorem compatible_symm {Symbol : Type}
    (catalog : List (Star Symbol)) (a b : Port) :
    TemplateCompatible catalog a b ↔ TemplateCompatible catalog b a := by
  constructor
  · rintro ⟨ra, rb, ρ, σ, ha, hb, hc, hp, he⟩
    exact ⟨rb, ra, σ, ρ, hb, ha, hc.symm, Ne.symm hp, he.symm⟩
  · rintro ⟨ra, rb, ρ, σ, ha, hb, hc, hp, he⟩
    exact ⟨rb, ra, σ, ρ, hb, ha, hc.symm, Ne.symm hp, he.symm⟩

/-- Every linked pair of rays in a jointly correct occurrence diagram
    admits a compatible source-template pair. -/
theorem compatible_link {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hc : JointlyCorrect catalog d)
    (edge : Link) (he : edge ∈ d.wiring) :
    ∃ source target,
      d.instances[edge.left.occurrence]? = some source ∧
      d.instances[edge.right.occurrence]? = some target ∧
      TemplateCompatible catalog
        ⟨source, edge.left.ray⟩ ⟨target, edge.right.ray⟩ := by
  obtain ⟨ρ, hρ⟩ := hc
  obtain ⟨ra, rb, hra, hrb, hcolor, hpol, hterm⟩ := hρ edge he
  cases hsource : d.instances[edge.left.occurrence]? with
  | none =>
      simp [occurrenceRay, hsource] at hra
  | some source =>
      cases htarget : d.instances[edge.right.occurrence]? with
      | none =>
          simp [occurrenceRay, htarget] at hrb
      | some target =>
          refine ⟨source, target, rfl, rfl, ?_⟩
          refine ⟨ra, rb, ρ edge.left.occurrence,
            ρ edge.right.occurrence, ?_, ?_,
            hcolor, hpol, hterm⟩
          · simpa [occurrenceRay, hsource] using hra
          · simpa [occurrenceRay, htarget] using hrb

/-- Every selected link admits compatible source-template rays
    under independent local substitutions. Unlike joint correctness,
    each edge can choose its own matching substitution. -/
def LocallyCompatible {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ∀ edge ∈ d.wiring, ∃ source target,
    d.instances[edge.left.occurrence]? = some source ∧
    d.instances[edge.right.occurrence]? = some target ∧
    TemplateCompatible catalog
      ⟨source, edge.left.ray⟩ ⟨target, edge.right.ray⟩

theorem jointlyCorrect_implies_local {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : JointlyCorrect catalog d) :
    LocallyCompatible catalog d := by
  intro edge he
  exact compatible_link catalog d h edge he

/-- Local compatibility suffices for selecting a tree edge across every
    proper explored/unexplored cut of a connected, index-valid diagram.
    We make no assumption about global unification of all its links. -/
theorem locallyCompatible_crossing
    {Symbol : Type} (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (visited : Nat → Prop)
    (hconnected : OccurrenceGraph.Connected d)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hlocal : LocallyCompatible catalog d)
    (hroot : visited 0)
    (target : Nat) (htarget : target < d.instances.length)
    (hmiss : ¬ visited target) :
    ∃ (parent child : Port) (parentTemplate childTemplate : Nat),
      visited parent.occurrence ∧ ¬ visited child.occurrence ∧
      parent.occurrence < d.instances.length ∧
      child.occurrence < d.instances.length ∧
      d.instances[parent.occurrence]? = some parentTemplate ∧
      d.instances[child.occurrence]? = some childTemplate ∧
      TemplateCompatible catalog
        ⟨parentTemplate, parent.ray⟩
        ⟨childTemplate, child.ray⟩ := by
  obtain ⟨i, j, hi, hj, hbi, hbj, hadj⟩ :=
    valid_crossing_edge d visited hconnected hvalid hroot
      target htarget hmiss
  obtain ⟨edge, he, hor⟩ := hadj
  obtain ⟨src, dst, hs, ht, hcompat⟩ := hlocal edge he
  rcases hor with hforward | hreverse
  · rcases hforward with ⟨hp, hq⟩
    refine ⟨edge.left, edge.right, src, dst, ?_, ?_, ?_, ?_,
      hs, ht, hcompat⟩
    · simpa [hp] using hi
    · simpa [hq] using hj
    · simpa [hp] using hbi
    · simpa [hq] using hbj
  · rcases hreverse with ⟨hp, hq⟩
    refine ⟨edge.right, edge.left, dst, src, ?_, ?_, ?_, ?_,
      ht, hs, (compatible_symm catalog _ _).mp hcompat⟩
    · simpa [hq] using hi
    · simpa [hp] using hj
    · simpa [hq] using hbi
    · simpa [hp] using hbj

/-- Joint correctness is a sufficient but unnecessary hypothesis
    for the structural discovery theorem above. -/
theorem compatible_crossing
    {Symbol : Type} (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (visited : Nat → Prop)
    (hconnected : OccurrenceGraph.Connected d)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hcorrect : JointlyCorrect catalog d)
    (hroot : visited 0)
    (target : Nat) (htarget : target < d.instances.length)
    (hmiss : ¬ visited target) :
    ∃ (parent child : Port) (parentTemplate childTemplate : Nat),
      visited parent.occurrence ∧ ¬ visited child.occurrence ∧
      parent.occurrence < d.instances.length ∧
      child.occurrence < d.instances.length ∧
      d.instances[parent.occurrence]? = some parentTemplate ∧
      d.instances[child.occurrence]? = some childTemplate ∧
      TemplateCompatible catalog
        ⟨parentTemplate, parent.ray⟩
        ⟨childTemplate, child.ray⟩ := by
  exact locallyCompatible_crossing catalog d visited
    hconnected hvalid (jointlyCorrect_implies_local catalog d hcorrect)
    hroot target htarget hmiss

end SpanningExtraction
end TranscendentalSyntax
