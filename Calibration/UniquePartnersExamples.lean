import Calibration.PreExecutionCounterexample
import TranscendentalSyntax.PartialExecutionNormalisation

/-!
# Normalisation from unique partners, with a loop

A calibration of `PartialExecutionNormalisation` (#135, gate 5) on the one star
`Φ = [+b(X), −b(X)]`, with `B = {±b}`. Its two rays are each other's partners
(`loop_uniquePartners`): `+b(X)` is dual to `−b(X)`, and no ray is dual to itself
(`not_dual_self`). Its links only rename (`loop_renamingLinked`), and its support is
bounded (`loop_supportBelow`). So `Φ` is normalising for `B` (`loop_normalising`), by
`RawConstellation.UniquePartners.normalising`: the star's component is the star
itself, and its diagram is one vertex with a loop, an edge joining the star's two
rays. Correct diagrams may have such cycles; the equation `b(X) = b(X′)` of the loop
is solved by identifying `X` with `X′`.

`RenamingSeparationExamples` derives H2 the same way for a constellation whose
components are paths (`normalising_of_uniquePartners`).
-/

namespace TranscendentalSyntax.SourceStellar.UniquePartnersExamples

open PreExecutionCounterexample

/-- `[+b(X), −b(X)]`. -/
def starLoop : Star σ 2 := fun j => if j.val = 0 then colB true (.var 0) else colB false (.var 0)

/-- `Φ = [+b(X), −b(X)]`. -/
def Φloop : RawConstellation σ := fun i => if i = 0 then some ⟨2, starLoop⟩ else none

/-- The colour `b`, with either polarity. -/
abbrev Sb : Bool → Nat → Prop := fun _ f => f = 3

/-- The rays of `Φ`: `+b(X)` and `−b(X)`, at star `0`. -/
private theorem loop_ray_cases {i : Nat} (r : IndexedRay Φloop i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = colB true (.var 0)) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = colB false (.var 0)) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φloop 0 = some ⟨2, starLoop⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φloop 0 :=
      { count := 2, star := starLoop, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, hz, ?_⟩
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
    · refine .inr ⟨rfl, by omega, ?_⟩
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
  · have hn : Φloop i = none := by simp [Φloop, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

/-- `+b(X)`. -/
def posB : IndexedRay Φloop 0 := { count := 2, star := starLoop, found := rfl, index := 0 }

/-- `−b(X)`. -/
def negB : IndexedRay Φloop 0 := { count := 2, star := starLoop, found := rfl, index := 1 }

/-- **`Φ` has bounded support**: its one star is at `0`. -/
theorem loop_supportBelow : Φloop.SupportBelow 1 := by
  intro i hi
  by_cases h0 : i = 0
  · omega
  · have hn : Φloop i = none := by simp [Φloop, h0]
    rw [hn] at hi
    cases hi

/-- **The two rays are each other's partners.** -/
theorem loop_uniquePartners : Φloop.UniquePartners Sb := by
  intro i r _
  rcases loop_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · refine ⟨0, negB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases loop_ray_cases s' with ⟨-, -, h'⟩ | ⟨hj, hk, -⟩
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim
      · exact ⟨hj, hk⟩
  · refine ⟨0, posB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases loop_ray_cases s' with ⟨hj, hk, -⟩ | ⟨-, -, h'⟩
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim

/-- **The links only rename**: once colours are erased, both rays are `b(X)`. -/
theorem loop_renamingLinked : Φloop.RenamingLinked Sb := by
  intro i j s s' _
  refine ⟨VariablePermutation.identity, ?_⟩
  have hu : ∀ {k : Nat} (r : IndexedRay Φloop k),
      Term.underlying r.value = .app (.plain 3) (fun _ => .var 0) := by
    intro k r
    rcases loop_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> rfl
  rw [hu s', hu s]
  exact (Term.rename_id _).symm

/-- **`Φ` is normalising for `B`** (H2): its star lies in the diagram of its
component, one vertex with a loop. -/
theorem loop_normalising : Φloop.Normalising Sb :=
  loop_uniquePartners.normalising loop_supportBelow loop_renamingLinked

end TranscendentalSyntax.SourceStellar.UniquePartnersExamples
