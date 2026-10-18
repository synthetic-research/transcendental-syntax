import TranscendentalSyntax.FiniteModel.PositionProperties

/-!
# Source ray-injectivity prevents reusing a discovery port

A graph-level discovery can choose ray pairs that are linked in an
independently supplied original diagram. To compile it into legal stellar
external steps we must show that a later selected link cannot consume a
ray already used by an earlier tree link.

This module proves the key source-level fact: in a ray-injective diagram,
an original edge whose endpoints are inside the explored set is
port-disjoint from an original edge with an endpoint outside that set.

This argument does not assume global unification correctness, a tree
certificate, or a particular occurrence reindexing.
-/

namespace TranscendentalSyntax
namespace SourceFreshness

/-- Disjointness of indexed link endpoints is symmetric. -/
theorem disjoint_symm (a b : Link) (h : Link.Disjoint a b) :
    Link.Disjoint b a := by
  obtain ⟨hll, hlr, hrl, hrr⟩ := h
  exact ⟨Ne.symm hll, Ne.symm hrl, Ne.symm hlr, Ne.symm hrr⟩

/-- Pairwise ray-injectivity makes two source links either literally
    identical or disjoint in all four ray positions. -/
theorem equal_or_disjoint
    (edges : List Link) (hpair : edges.Pairwise Link.Disjoint)
    (a b : Link) (ha : a ∈ edges) (hb : b ∈ edges) :
    a = b ∨ Link.Disjoint a b := by
  induction edges with
  | nil => cases ha
  | cons first rest ih =>
      cases hpair with
      | cons head tail =>
          rcases List.mem_cons.mp ha with hfirst | hrest
          · subst a
            rcases List.mem_cons.mp hb with hsame | htail
            · exact Or.inl hsame.symm
            · exact Or.inr (head b htail)
          · rcases List.mem_cons.mp hb with hsame | htailB
            · subst b
              exact Or.inr (disjoint_symm first a (head a hrest))
            · exact ih tail hrest htailB

/-- An old source edge whose endpoints are already explored cannot
    be the same as a new edge having an unexplored endpoint. -/
theorem fresh_edge_disjoint
    (d : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective d)
    (visited : Nat → Prop)
    (old next : Link)
    (hold : old ∈ d.wiring) (hnext : next ∈ d.wiring)
    (hinsideLeft : visited old.left.occurrence)
    (hinsideRight : visited old.right.occurrence)
    (houtside : ¬ visited next.left.occurrence ∨
                ¬ visited next.right.occurrence) :
    Link.Disjoint old next := by
  rcases equal_or_disjoint d.wiring hinjective.1 old next
      hold hnext with heq | hdisjoint
  · subst next
    rcases houtside with h | h
    · exact False.elim (h hinsideLeft)
    · exact False.elim (h hinsideRight)
  · exact hdisjoint

/-- A link found at an unexplored child cannot reuse either ray of
    an earlier edge entirely among already discovered occurrences. -/
theorem selected_parent_not_old_endpoint
    (d : OccurrenceDiagram)
    (hinjective : OccurrenceLinearity.RayInjective d)
    (visited : Nat → Prop)
    (old next : Link)
    (hold : old ∈ d.wiring) (hnext : next ∈ d.wiring)
    (hinsideLeft : visited old.left.occurrence)
    (hinsideRight : visited old.right.occurrence)
    (houtside : ¬ visited next.left.occurrence ∨
                ¬ visited next.right.occurrence) :
    old.left ≠ next.left ∧ old.left ≠ next.right ∧
    old.right ≠ next.left ∧ old.right ≠ next.right :=
  fresh_edge_disjoint d hinjective visited old next hold hnext
    hinsideLeft hinsideRight houtside

end SourceFreshness
end TranscendentalSyntax
