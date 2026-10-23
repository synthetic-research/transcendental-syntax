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
rays. Correct diagrams may have such cycles. Both ends of the loop are rays of one
star at one vertex, so they share the one scoped variable `X`, and the loop's
equation `b(X) = b(X)` holds already; a link between two vertices would instead
identify two scoped variables.

Beside the loop, a star with no ray coloured in `B` is its own component, one vertex
with no edge: in `Φmixed = [+b(X), −b(X)] + [+a(Y)]` both stars lie in correct
saturated classes for `B` (`mixed_normalising`), so the theorem covers unlinked stars
as well as loops.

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

/-! ## A star with no ray for `B` beside the loop -/

/-- `[+a(Y)]`: a star with no ray coloured in `B`. -/
def starA : Star σ 1 := fun _ => colA true (.var 0)

/-- `Φ = [+b(X), −b(X)] + [+a(Y)]`. -/
def Φmixed : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starLoop⟩ else if i = 1 then some ⟨1, starA⟩ else none

/-- The rays of `Φmixed`: the loop's two rays at star `0`, and `+a(Y)` at star `1`. -/
private theorem mixed_ray_cases {i : Nat} (r : IndexedRay Φmixed i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = colB true (.var 0)) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = colB false (.var 0)) ∨
      (i = 1 ∧ r.value = colA true (.var 0)) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φmixed 0 = some ⟨2, starLoop⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φmixed 0 :=
      { count := 2, star := starLoop, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, hz, ?_⟩
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
    · refine .inr (.inl ⟨rfl, by omega, ?_⟩)
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φmixed 1 = some ⟨1, starA⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hb : r.index.val < 1 := by omega
      let s : IndexedRay Φmixed 1 :=
        { count := 1, star := starA, found := hs, index := ⟨r.index.val, hb⟩ }
      rw [IndexedRay.value_eq_of_position r s rfl]
      exact .inr (.inr ⟨rfl, rfl⟩)
    · have hn : Φmixed i = none := by simp [Φmixed, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- `+b(X)` in `Φmixed`. -/
def mixedPosB : IndexedRay Φmixed 0 :=
  { count := 2, star := starLoop, found := rfl, index := 0 }

/-- `−b(X)` in `Φmixed`. -/
def mixedNegB : IndexedRay Φmixed 0 :=
  { count := 2, star := starLoop, found := rfl, index := 1 }

/-- `a` is not selected by `B`. -/
private theorem not_selected_a (p : Bool) : ¬ HasSelectedColour Sb (colA p (.var 0)) := by
  rintro (hc | ⟨_, hc⟩)
  · change (2 : Nat) = 3 at hc
    omega
  · exact hc

/-- **`Φmixed` has bounded support**: its stars are at `0` and `1`. -/
theorem mixed_supportBelow : Φmixed.SupportBelow 2 := by
  intro i hi
  by_cases h0 : i = 0
  · omega
  · by_cases h1 : i = 1
    · omega
    · have hn : Φmixed i = none := by simp [Φmixed, h0, h1]
      rw [hn] at hi
      cases hi

/-- **The loop's two rays are each other's partners**, and `+a(Y)` has no colour in
`B`, so it needs none. -/
theorem mixed_uniquePartners : Φmixed.UniquePartners Sb := by
  intro i r hr
  rcases mixed_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · refine ⟨0, mixedNegB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases mixed_ray_cases s' with ⟨-, -, h'⟩ | ⟨hj, hk, -⟩ | ⟨-, h'⟩
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_selected_a true hd.2.1).elim
  · refine ⟨0, mixedPosB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases mixed_ray_cases s' with ⟨hj, hk, -⟩ | ⟨-, -, h'⟩ | ⟨-, h'⟩
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim
      · rw [h'] at hd
        exact (not_selected_a true hd.2.1).elim
  · rw [h] at hr
    exact (not_selected_a true hr).elim

/-- **The links only rename**: only the loop's rays are linked for `B`, and once colours
are erased both are `b(X)`. -/
theorem mixed_renamingLinked : Φmixed.RenamingLinked Sb := by
  intro i j s s' hd
  refine ⟨VariablePermutation.identity, ?_⟩
  have hu : ∀ {k : Nat} (r : IndexedRay Φmixed k), HasSelectedColour Sb r.value →
      Term.underlying r.value = .app (.plain 3) (fun _ => .var 0) := by
    intro k r hr
    rcases mixed_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · rw [h]
      rfl
    · rw [h]
      rfl
    · rw [h] at hr
      exact (not_selected_a true hr).elim
  rw [hu s' hd.2.1, hu s hd.1]
  exact (Term.rename_id _).symm

/-- **`Φmixed` is normalising for `B`** (H2): the loop's star lies in its one-vertex
loop, and `[+a(Y)]`, with no ray for `B`, in its own one-vertex class with no edge. -/
theorem mixed_normalising : Φmixed.Normalising Sb :=
  mixed_uniquePartners.normalising mixed_supportBelow mixed_renamingLinked

end TranscendentalSyntax.SourceStellar.UniquePartnersExamples
