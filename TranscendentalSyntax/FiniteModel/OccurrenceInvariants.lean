import TranscendentalSyntax.FiniteModel.SemanticRenaming

/-!
# Structural invariant: the current grammar never creates same-occurrence links

The abstract occurrence graph's `Connected` predicate does not forbid
self-links. However, our `StructuralStep` grammar only permits internal
links between *distinct* occurrences and external links involving one
fresh occurrence.

We prove that every generated diagram retains this invariant, and
provide a connected diagram which violates it.

This is a scope/counterexample test of OUR Lean fragment, not a claim
that Eng's original calculus has or lacks such an extension rule.
-/

namespace TranscendentalSyntax
namespace OccurrenceInvariants

def NoSelfLinks (d : OccurrenceDiagram) : Prop :=
  ∀ edge ∈ d.wiring, edge.left.occurrence ≠ edge.right.occurrence

theorem seed_noSelfLinks (source : Nat) :
    NoSelfLinks (Generation.seed source) := by
  intro edge he
  cases he

private theorem source_in_bounds (d : OccurrenceDiagram)
    (p : Port) (source : Nat)
    (h : d.instances[p.occurrence]? = some source) :
    p.occurrence < d.instances.length := by
  by_cases hb : p.occurrence < d.instances.length
  · exact hb
  · have hn : d.instances[p.occurrence]? = none := by
      simp [List.getElem?_eq_none, hb]
    rw [hn] at h
    cases h

private theorem external_noSelfLinks
    (d : OccurrenceDiagram) (p : Port)
    (template ray source : Nat)
    (hs : d.instances[p.occurrence]? = some source)
    (hi : NoSelfLinks d) :
    NoSelfLinks (d.extendExternal p template ray) := by
  intro edge he
  have hmem : edge ∈ d.wiring ∨
      edge = ⟨p, ⟨d.instances.length, ray⟩⟩ := by
    simpa [OccurrenceDiagram.extendExternal] using he
  rcases hmem with hm | heq
  · exact hi edge hm
  · subst edge
    exact Nat.ne_of_lt (source_in_bounds d p source hs)

private theorem internal_noSelfLinks
    (d : OccurrenceDiagram) (p q : Port)
    (hdifferent : p.occurrence ≠ q.occurrence)
    (hi : NoSelfLinks d) :
    NoSelfLinks (d.extendInternal p q) := by
  intro edge he
  have hmem : edge ∈ d.wiring ∨ edge = ⟨p,q⟩ := by
    simpa [OccurrenceDiagram.extendInternal] using he
  rcases hmem with hm | heq
  · exact hi edge hm
  · subst edge
    exact hdifferent

theorem noSelfLinks_step {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram}
    (step : StructuralStep catalog d e)
    (h : NoSelfLinks d) : NoSelfLinks e := by
  cases step with
  | external p partner source hs _ _ =>
      exact external_noSelfLinks _ p partner.occurrence partner.ray source hs h
  | internal p q _ _ _ _ hdifferent _ _ _ =>
      exact internal_noSelfLinks _ p q hdifferent h

theorem noSelfLinks_reachable {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat)
    {d : OccurrenceDiagram}
    (h : TreeGeneration.Reachable catalog (Generation.seed source) d) :
    NoSelfLinks d := by
  induction h with
  | refl => exact seed_noSelfLinks source
  | snoc _ step ih => exact noSelfLinks_step catalog step ih

/-- A one-vertex graph with a link between two ports of that vertex is
    walk-connected, even though our grammar cannot generate it. -/
private def sameOccurrence : OccurrenceDiagram :=
  { instances := [0], wiring := [⟨⟨0,0⟩,⟨0,1⟩⟩] }

theorem sameOccurrence_connected :
    OccurrenceGraph.Connected sameOccurrence := by
  constructor
  · decide
  · intro i hi
    have hlen : i < 1 := by simpa [sameOccurrence] using hi
    have hieq : i = 0 := by omega
    subst i
    exact OccurrenceGraph.Walk.refl 0

theorem sameOccurrence_notNoSelfLinks :
    ¬ NoSelfLinks sameOccurrence := by
  intro h
  have contradiction := h ⟨⟨0,0⟩,⟨0,1⟩⟩ (by simp [sameOccurrence])
  exact contradiction rfl

theorem connected_not_sufficient_for_generation {Symbol : Type}
    (catalog : List (Star Symbol)) :
    ¬ TreeGeneration.Reachable catalog
      (Generation.seed 0) sameOccurrence := by
  intro hr
  exact sameOccurrence_notNoSelfLinks
    (noSelfLinks_reachable catalog 0 hr)

end OccurrenceInvariants
end TranscendentalSyntax
