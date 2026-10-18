import TranscendentalSyntax.FiniteModel.DiagramEquivalence

/-!
# Unordered, unoriented finite interaction diagrams (Study 20)

A stellar interaction graph has unordered, undirected links even when its
serialisation is a list of oriented pairs. We formalise an equivalence
directly from undirected endpoint incidence, *without* asking for an
edge-list permutation or a uniform reversal of all links.

The resulting preservation of saturation and global correctness handles
any collection of independent edge reversals and any edge ordering.

The relation is extensional: it does not preserve repeated identical
links as quantitative witnesses. Using it for concrete diagrams requires
the separately stated ray-injectivity invariant.
-/

namespace TranscendentalSyntax
namespace UndirectedSemantics

/-- Two ray positions are connected, independently of stored orientation. -/
def PairLinked (d : OccurrenceDiagram) (p q : Port) : Prop :=
  ∃ link ∈ d.wiring,
    (link.left = p ∧ link.right = q) ∨
    (link.left = q ∧ link.right = p)

/-- Equivalence of independently supplied finite link graphs, up to
    arbitrary link ordering and independently flipped orientations. -/
structure Equivalent (d e : OccurrenceDiagram) : Prop where
  templates : d.instances = e.instances
  incidence : ∀ p q, PairLinked d p q ↔ PairLinked e p q

theorem linked_symm (d : OccurrenceDiagram) (p q : Port) :
    PairLinked d p q ↔ PairLinked d q p := by
  constructor
  · rintro ⟨link, hl, hor⟩
    rcases hor with hleft | hright
    · exact ⟨link, hl, Or.inr hleft⟩
    · exact ⟨link, hl, Or.inl hright⟩
  · rintro ⟨link, hl, hor⟩
    rcases hor with hleft | hright
    · exact ⟨link, hl, Or.inr hleft⟩
    · exact ⟨link, hl, Or.inl hright⟩

theorem used_iff_linked (d : OccurrenceDiagram) (p : Port) :
    d.Used p ↔ ∃ q, PairLinked d p q := by
  constructor
  · rintro ⟨link, hl, hor⟩
    rcases hor with h | h
    · exact ⟨link.right, link, hl, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨link.left, link, hl, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨q, link, hl, hor⟩
    rcases hor with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨link, hl, Or.inl h⟩
    · exact ⟨link, hl, Or.inr h⟩

theorem used_iff {d e : OccurrenceDiagram} (h : Equivalent d e)
    (p : Port) : d.Used p ↔ e.Used p := by
  rw [used_iff_linked, used_iff_linked]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, (h.incidence p q).mp hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, (h.incidence p q).mpr hq⟩

theorem free_iff {d e : OccurrenceDiagram} (h : Equivalent d e)
    (p : Port) : d.Free p ↔ e.Free p :=
  not_congr (used_iff h p)

theorem frontier_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Equivalent d e) :
    HasFrontier catalog d ↔ HasFrontier catalog e := by
  constructor
  · rintro ⟨p, q, t, ht, hf, hc⟩
    exact ⟨p, q, t, by simpa [← h.templates] using ht,
      (free_iff h p).mp hf, hc⟩
  · rintro ⟨p, q, t, ht, hf, hc⟩
    exact ⟨p, q, t, by simpa [h.templates] using ht,
      (free_iff h p).mpr hf, hc⟩

theorem saturated_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Equivalent d e) :
    StructurallySaturated catalog d ↔ StructurallySaturated catalog e := by
  rw [saturated_iff_no_frontier catalog d,
      saturated_iff_no_frontier catalog e]
  exact not_congr (frontier_iff catalog h)

/-- Global satisfaction of one oriented link under occurrence-local
    substitutions, separated out to simplify orientation transport. -/
def Satisfies {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) (p q : Port) : Prop :=
  ∃ ra rb,
    occurrenceRay catalog d p = some ra ∧
    occurrenceRay catalog d q = some rb ∧
    ra.color = rb.color ∧ ra.positive ≠ rb.positive ∧
    Term.subst (ρ p.occurrence) ra.address =
      Term.subst (ρ q.occurrence) rb.address

theorem satisfies_symm {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) (p q : Port) :
    Satisfies catalog d ρ p q ↔ Satisfies catalog d ρ q p := by
  constructor
  · rintro ⟨ra, rb, ha, hb, hc, hp, he⟩
    exact ⟨rb, ra, hb, ha, hc.symm, Ne.symm hp, he.symm⟩
  · rintro ⟨ra, rb, ha, hb, hc, hp, he⟩
    exact ⟨rb, ra, hb, ha, hc.symm, Ne.symm hp, he.symm⟩

theorem satisfies_transport {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Equivalent d e)
    (ρ : Nat → Nat → Term Symbol) (p q : Port) :
    Satisfies catalog d ρ p q ↔ Satisfies catalog e ρ p q := by
  unfold Satisfies
  simp only [occurrenceRay, h.templates]

theorem correct_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : Equivalent d e) :
    JointlyCorrect catalog d ↔ JointlyCorrect catalog e := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ, ?_⟩
    intro edge he
    have hp : PairLinked d edge.left edge.right :=
      (h.incidence edge.left edge.right).mpr
        ⟨edge, he, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨link, hm, hor⟩ := hp
    have hs : Satisfies catalog d ρ link.left link.right := hρ link hm
    have ht : Satisfies catalog d ρ edge.left edge.right := by
      rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa [hl, hr] using hs
      · simpa [hl, hr] using (satisfies_symm catalog d ρ _ _).mp hs
    exact (satisfies_transport catalog h ρ edge.left edge.right).mp ht
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ, ?_⟩
    intro edge he
    have hp : PairLinked e edge.left edge.right :=
      (h.incidence edge.left edge.right).mp
        ⟨edge, he, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨link, hm, hor⟩ := hp
    have hs : Satisfies catalog e ρ link.left link.right := hρ link hm
    have ht : Satisfies catalog e ρ edge.left edge.right := by
      rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa [hl, hr] using hs
      · simpa [hl, hr] using (satisfies_symm catalog e ρ _ _).mp hs
    exact (satisfies_transport catalog h ρ edge.left edge.right).mpr ht

end UndirectedSemantics
end TranscendentalSyntax
