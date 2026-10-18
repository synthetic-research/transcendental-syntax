import TranscendentalSyntax.FiniteModel.WitnessSchedule

/-!
# Study 21 — Permutation invariance of compiled finite unification

A permutation of chord-installation order changes only the order of
compiled equations, never the solution space. In particular, a
principal unifier remains principal after the equations are permuted.

This is useful because two certified structural histories may lead to
different deterministic solver traces while representing the same
mathematical constraints.
-/

namespace TranscendentalSyntax
namespace PermutedUnification

open FiniteUnification

variable {Symbol : Type}

/-- Equation-list permutation does not change the substitutions that
    solve every finite equation. -/
theorem solves_perm (eqs fs : List (Equation Symbol))
    (h : eqs.Perm fs) (ρ : Nat → Term Symbol) :
    Solves eqs ρ ↔ Solves fs ρ := by
  constructor
  · intro hs equation he
    exact hs equation (h.mem_iff.mpr he)
  · intro hs equation he
    exact hs equation (h.mem_iff.mp he)

/-- Most-generality depends only on the solution space, never on the
    ordering in which equations are presented to the unifier. -/
theorem principal_perm (eqs fs : List (Equation Symbol))
    (h : eqs.Perm fs) (μ : Nat → Term Symbol) :
    Principal eqs μ ↔ Principal fs μ := by
  constructor
  · rintro ⟨hs,hp⟩
    refine ⟨(solves_perm eqs fs h μ).mp hs,?_⟩
    intro ρ hρ
    exact hp ρ ((solves_perm eqs fs h ρ).mpr hρ)
  · rintro ⟨hs,hp⟩
    refine ⟨(solves_perm eqs fs h μ).mpr hs,?_⟩
    intro ρ hρ
    exact hp ρ ((solves_perm eqs fs h ρ).mp hρ)

/-- With the same occurrence inventory, reordering links simply
    permutes the occurrence-scoped equations compiled from them. -/
theorem constraints_perm
    (catalog : List (Star Symbol))
    (d e : OccurrenceDiagram)
    (hinstances : d.instances = e.instances)
    (hwiring : d.wiring.Perm e.wiring) :
    (ScopedUnification.constraints catalog d).Perm
      (ScopedUnification.constraints catalog e) := by
  have hequations :
      ScopedUnification.equationAt catalog d =
      ScopedUnification.equationAt catalog e := by
    funext edge
    simp [ScopedUnification.equationAt, occurrenceRay, hinstances]
  unfold ScopedUnification.constraints
  rw [hequations]
  exact hwiring.map _

/-- The canonical equation systems of any two chord schedules are
    permutations, preserving equation multiplicities. -/
theorem chord_constraints_perm
    (catalog : List (Star Symbol))
    (start : OccurrenceDiagram) (cs ds : List TreeGeneration.Chord)
    (h : cs.Perm ds) :
    (ScopedUnification.constraints catalog
      (TreeGeneration.installChords start cs)).Perm
    (ScopedUnification.constraints catalog
      (TreeGeneration.installChords start ds)) := by
  apply constraints_perm catalog
  · rw [ChordOrderInvariance.installChords_instances,
      ChordOrderInvariance.installChords_instances]
  · exact ChordOrderInvariance.permuted_chords_same_wiring
      start cs ds h

end PermutedUnification
end TranscendentalSyntax
