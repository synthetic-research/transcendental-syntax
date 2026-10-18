import TranscendentalSyntax.FiniteModel.SourceFreshness

/-!
# The selected discovery tree does not consume any ray twice

The original input diagram has a one-link-per-ray condition. A new
discovery edge connects a visited parent to an unvisited child. Every
earlier selected tree edge has both endpoints at visited vertices.

Consequently the chosen source ray pairs are pairwise disjoint. This
formalises the specific port-freshness invariant required when compiling
the complete ray trace into the operational stellar tree grammar.

This is a statement about the ORIGINAL linked ports; actual construction
of the reindexed CertifiedTree remains a distinct theorem.
-/

namespace TranscendentalSyntax
namespace TraceLinearity

def Separated (a b : Port × Port) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧
  a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- Both vertices of every earlier selected edge have already been visited. -/
theorem selected_vertices_visited {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : RayTrace.History catalog d xs chosen ys) :
    ∀ pair ∈ chosen,
      pair.1.occurrence ∈ ys ∧ pair.2.occurrence ∈ ys := by
  induction h with
  | refl =>
      intro pair hp
      cases hp
  | append previous p q hparent hfresh hwitness hbound ih =>
      intro pair hp
      rcases List.mem_append.mp hp with hold | hnew
      · obtain ⟨hl,hr⟩ := ih pair hold
        exact ⟨List.mem_append.mpr (Or.inl hl),
               List.mem_append.mpr (Or.inl hr)⟩
      · have heq : pair = (p,q) := by simpa using hnew
        subst pair
        exact ⟨List.mem_append.mpr (Or.inl hparent),
               List.mem_append.mpr (Or.inr (by simp))⟩

private theorem pairwise_snoc
    (xs : List (Port × Port)) (newPair : Port × Port)
    (h : xs.Pairwise Separated)
    (hsep : ∀ old ∈ xs, Separated old newPair) :
    (xs ++ [newPair]).Pairwise Separated := by
  induction xs with
  | nil => simp
  | cons first tail ih =>
      cases h with
      | cons head rest =>
          apply List.Pairwise.cons
          · intro pair hp
            rcases List.mem_append.mp hp with htail | hnew
            · exact head pair htail
            · have heq : pair = newPair := by simpa using hnew
              subst pair
              exact hsep first (by simp)
          · apply ih rest
            intro pair hp
            exact hsep pair (by simp [hp])

/-- An old selected pair entirely inside the explored set is port-disjoint
    from a newly discovered source pair whose child is unexplored. -/
theorem separated_of_fresh_child
    (d : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective d)
    (visited : Nat → Prop)
    (a b p q : Port)
    (hold : UndirectedSemantics.PairLinked d a b)
    (hnew : UndirectedSemantics.PairLinked d p q)
    (ha : visited a.occurrence)
    (hb : visited b.occurrence)
    (hq : ¬ visited q.occurrence) :
    Separated (a,b) (p,q) := by
  obtain ⟨old, hOld, hOldEnds⟩ := hold
  obtain ⟨next, hNext, hNextEnds⟩ := hnew
  have hinsideLeft : visited old.left.occurrence := by
    rcases hOldEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simpa [hl] using ha
    · simpa [hl] using hb
  have hinsideRight : visited old.right.occurrence := by
    rcases hOldEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simpa [hr] using hb
    · simpa [hr] using ha
  have houtside : ¬ visited next.left.occurrence ∨
      ¬ visited next.right.occurrence := by
    rcases hNextEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inr (by simpa [hr] using hq)
    · exact Or.inl (by simpa [hl] using hq)
  have hdisjoint := SourceFreshness.fresh_edge_disjoint
    d hi visited old next hOld hNext
    hinsideLeft hinsideRight houtside
  have oldA : a = old.left ∨ a = old.right := by
    rcases hOldEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl hl.symm
    · exact Or.inr hr.symm
  have oldB : b = old.left ∨ b = old.right := by
    rcases hOldEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inr hr.symm
    · exact Or.inl hl.symm
  have newP : p = next.left ∨ p = next.right := by
    rcases hNextEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl hl.symm
    · exact Or.inr hr.symm
  have newQ : q = next.left ∨ q = next.right := by
    rcases hNextEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inr hr.symm
    · exact Or.inl hl.symm
  have hneq (x y : Port)
      (hx : x = old.left ∨ x = old.right)
      (hy : y = next.left ∨ y = next.right) : x ≠ y := by
    obtain ⟨hll,hlr,hrl,hrr⟩ := hdisjoint
    rcases hx with hxl | hxr
    · rcases hy with hyl | hyr
      · simpa [hxl,hyl] using hll
      · simpa [hxl,hyr] using hlr
    · rcases hy with hyl | hyr
      · simpa [hxr,hyl] using hrl
      · simpa [hxr,hyr] using hrr
  exact ⟨hneq a p oldA newP, hneq a q oldA newQ,
    hneq b p oldB newP, hneq b q oldB newQ⟩

/-- Every pair of distinct selected discovery edges uses distinct ray
    occurrences. No global unifier or generation certificate is needed. -/
theorem trace_pairwise {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective d)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : RayTrace.History catalog d xs chosen ys) :
    chosen.Pairwise Separated := by
  induction h with
  | refl => simp
  | append previous p q hparent hfresh hwitness hbound ih =>
      apply pairwise_snoc _ (p,q) ih
      intro old hold
      obtain ⟨ha,hb⟩ :=
        selected_vertices_visited catalog d previous old hold
      obtain ⟨source,target,hnew,_,_,_⟩ := hwitness
      obtain ⟨sourceOld,targetOld,holdLink,_,_,_⟩ :=
        RayTrace.selected_in_original catalog d previous old hold
      exact separated_of_fresh_child d hi
        (fun i => i ∈ _)
        old.1 old.2 p q holdLink hnew ha hb hfresh

end TraceLinearity
end TranscendentalSyntax
