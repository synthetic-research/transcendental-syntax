import TranscendentalSyntax.FiniteModel.CertifiedTreeExtraction

/-!
# Separating spanning-tree links from remaining source chords

A tree trace selects one existing undirected source ray pair per newly
discovered occurrence. The remaining source links are the chords.

Selection is defined up to link orientation, not by list position. An
unselected source link is provably port-disjoint from every selected
tree pair when the original diagram is occurrence-wise ray-injective.

No spanning-certificate or target-diagram freshness is assumed.
-/

namespace TranscendentalSyntax
namespace ChordSelection

def Corresponds (e : Link) (pair : Port × Port) : Prop :=
  (e.left = pair.1 ∧ e.right = pair.2) ∨
  (e.left = pair.2 ∧ e.right = pair.1)

def Selected (chosen : List (Port × Port)) (e : Link) : Prop :=
  ∃ pair ∈ chosen, Corresponds e pair

noncomputable def Remaining (source : OccurrenceDiagram) (chosen : List (Port × Port)) :
    List Link := by
  classical
  exact source.wiring.filter (fun e => !decide (Selected chosen e))

theorem corresponds_symm (e : Link) (p q : Port) :
    Corresponds e (p,q) ↔ Corresponds e (q,p) := by
  constructor <;> intro h <;> rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

theorem remaining_mem_iff
    (source : OccurrenceDiagram) (chosen : List (Port × Port))
    (e : Link) :
    e ∈ Remaining source chosen ↔
      e ∈ source.wiring ∧ ¬ Selected chosen e := by
  classical
  simp [Remaining]

theorem pair_selected {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (htrace : RayTrace.History catalog source xs chosen ys)
    (pair : Port × Port) (hpair : pair ∈ chosen) :
    ∃ e ∈ source.wiring, Corresponds e pair := by
  obtain ⟨src,dst,hlink,hs,ht,hc⟩ :=
    RayTrace.selected_in_original catalog source htrace pair hpair
  obtain ⟨e,he,hends⟩ := hlink
  exact ⟨e,he,hends⟩

/-- For every unselected original link, the two source ports of each
    chosen tree edge are all distinct from the chord's endpoints. -/
theorem remaining_separated_from_tree {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective source)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (history : RayTrace.History catalog source xs chosen ys)
    (edge : Link) (he : edge ∈ Remaining source chosen)
    (pair : Port × Port) (hp : pair ∈ chosen) :
    TraceLinearity.Separated pair (edge.left,edge.right) := by
  obtain ⟨heSource, heNot⟩ :=
    (remaining_mem_iff source chosen edge).mp he
  obtain ⟨old, hold, hor⟩ :=
    pair_selected catalog source history pair hp
  rcases SourceFreshness.equal_or_disjoint source.wiring
      hi.1 old edge hold heSource with hequal | hdis
  · subst edge
    exact False.elim (heNot ⟨pair,hp,hor⟩)
  · rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · change pair.1 ≠ edge.left ∧ pair.1 ≠ edge.right ∧
          pair.2 ≠ edge.left ∧ pair.2 ≠ edge.right
      rw [← hl, ← hr]
      exact hdis
    · change pair.1 ≠ edge.left ∧ pair.1 ≠ edge.right ∧
          pair.2 ≠ edge.left ∧ pair.2 ≠ edge.right
      rw [← hr, ← hl]
      obtain ⟨hll,hlr,hrl,hrr⟩ := hdis
      exact ⟨hrl,hrr,hll,hlr⟩

/-- A remaining chord is a source link and has not been selected
    as an undirected tree link. -/
theorem remaining_not_selected
    (source : OccurrenceDiagram) (chosen : List (Port × Port))
    (e : Link) (he : e ∈ Remaining source chosen) :
    e ∈ source.wiring ∧ ¬ Selected chosen e :=
  (remaining_mem_iff source chosen e).mp he

end ChordSelection
end TranscendentalSyntax
