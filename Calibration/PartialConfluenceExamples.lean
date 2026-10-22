import Calibration.PartialContractionExamples
import TranscendentalSyntax.PartialExecutionSets

/-!
# Partial execution and confluence on a path, as sets of entries

A calibration of `PartialExecutionSets` (#135, gate 5) on #187's constellation
`Φ = [+a(X), +b(Y)] + [−b(0)] + [−a(Z)]`, with `A = {±a}` and `B = {±b}`:
- **the hypotheses hold**: `Φ` is objective
  (`PartialContractionExamples.path_objective`), the selections are closed under
  `op` and disjoint, `Φ` is separated (`path_separated`), as star `0` has `X` in
  `+a(X)` and `Y` in `+b(Y)`, and it is normalising for both selections
  (`path_normalising`): the path `[−b(0)] — [+a(X), +b(Y)] — [−a(Z)]` has a vertex
  at every star (`path_vertex`), each in a correct saturated part for `A` and for
  `B` (`RawConstellation.Normalising.of_contractionHypotheses`);
- so Lemma 3.17 with `Φ′ = ∅` holds as sets (`path_lemma`), and Thm 3.18 too
  (`path_confluence`): `Ex_B(Ex_A(Φ))`, `Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have the
  same entries;
- **the empty star is one of them**: the path uses every ray, so it is closed
  (`path_closed`), and the entry of its class is the empty star `[]`
  (`rayInjectiveExecution_ofClosed`), an entry of `Ex_{A∪B}(Φ)`, so of
  `Ex_B(Ex_A(Φ))` and `Ex_A(Ex_B(Φ))` (`empty_entry`), whose stars are not
  computed here.
-/

namespace TranscendentalSyntax.SourceStellar.PartialConfluenceExamples

open PreExecutionCounterexample PartialContractionExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The hypotheses -/

/-- The rays of `Φ`: `+a(X)` and `+b(Y)` at star `0`, `−b(0)` at star `1` and
`−a(Z)` at star `2`. -/
private theorem ray_cases {i : Nat} (r : IndexedRay Φpath i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = colA true (.var 0)) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = colB true (.var 1)) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = colB false zero) ∨
      (i = 2 ∧ r.index.val = 0 ∧ r.value = colA false (.var 0)) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φpath 0 = some ⟨2, starSep⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φpath 0 :=
      { count := 2, star := starSep, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, hz, ?_⟩
      change starSep ⟨r.index.val, hb⟩ = _
      simp only [starSep, hz]
      rfl
    · refine .inr (.inl ⟨rfl, by omega, ?_⟩)
      change starSep ⟨r.index.val, hb⟩ = _
      simp only [starSep, hz]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φpath 1 = some ⟨1, starB⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hz : r.index.val = 0 := by omega
      let s : IndexedRay Φpath 1 := { count := 1, star := starB, found := hs, index := 0 }
      refine .inr (.inr (.inl ⟨rfl, hz, ?_⟩))
      rw [IndexedRay.value_eq_of_position r s hz]
      rfl
    · by_cases h2 : i = 2
      · subst i
        have hs : Φpath 2 = some ⟨1, starNegA⟩ := rfl
        have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hz : r.index.val = 0 := by omega
        let s : IndexedRay Φpath 2 := { count := 1, star := starNegA, found := hs, index := 0 }
        refine .inr (.inr (.inr ⟨rfl, hz, ?_⟩))
        rw [IndexedRay.value_eq_of_position r s hz]
        rfl
      · have hn : Φpath i = none := by simp [Φpath, h0, h1, h2]
        have hf := r.found
        rw [hn] at hf
        cases hf

/-- **`Φ` is separated** (H1): the only star with a ray of each colour is star `0`,
with `X` in `+a(X)` and `Y` in `+b(Y)`. -/
theorem path_separated : Φpath.Separated SA Sb := by
  intro i r s x hA hB hr hs
  rcases ray_cases r with
    ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩
  · rw [hrv] at hr
    obtain ⟨_, hx⟩ := hr
    change 0 = x at hx
    subst hx
    rcases ray_cases s with ⟨-, -, hsv⟩ | ⟨-, -, hsv⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · rw [hsv] at hB
      rcases hB with hb | ⟨_, hb⟩
      · change 2 = 3 at hb
        omega
      · exact hb
    · rw [hsv] at hs
      obtain ⟨_, hx⟩ := hs
      change 1 = 0 at hx
      omega
    · omega
    · omega
  · rw [hrv] at hA
    rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · exact ha
  · rw [hrv] at hA
    rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · obtain ⟨i, _⟩ := ha
      exact Fin.elim0 i
  · rcases ray_cases s with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, hsv⟩
    · omega
    · omega
    · omega
    · rw [hsv] at hB
      rcases hB with hb | ⟨_, hb⟩
      · change 2 = 3 at hb
        omega
      · exact hb

/-- **The path has a vertex at every star**: vertex `v` is at star `v`. -/
theorem path_vertex (o : Φpath.Occurrence) :
    ∃ v, pathPresented.presentation.map.vertex v = o.val := by
  have ho := o.property
  have hlt : o.val < 3 := by
    by_cases h0 : o.val = 0
    · omega
    by_cases h1 : o.val = 1
    · omega
    by_cases h2 : o.val = 2
    · omega
    have hn : Φpath o.val = none := by simp [Φpath, h0, h1, h2]
    rw [hn] at ho
    cases ho
  exact ⟨⟨o.val, hlt⟩, rfl⟩

/-- **`Φ` is normalising for both selections** (H2), through the path's parts
(`path_hypotheses`). -/
theorem path_normalising : Φpath.Normalising SA ∧ Φpath.Normalising Sb :=
  ⟨RawConstellation.Normalising.of_contractionHypotheses_swap path_hypotheses path_vertex,
    RawConstellation.Normalising.of_contractionHypotheses path_hypotheses path_vertex⟩

/-! ## Lemma 3.17 and Thm 3.18, as sets -/

/-- **Lemma 3.17 with `Φ′ = ∅`, as sets**: `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)`
have the same entries. -/
theorem path_lemma :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φpath Sb)
        (fun p f => SA p f ∨ Sb p f) =
      rayInjectiveExecutionEntries hMGU Φpath (fun p f => SA p f ∨ Sb p f) :=
  rayInjectiveExecutionEntries_expansion hMGU path_objective (fun _ _ h => h) (fun _ _ h => h)
    path_hypotheses.disjoint path_separated.renamesSelected path_normalising.2

/-- **Thm 3.18, as sets**: `Ex_B(Ex_A(Φ))`, `Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have
the same entries. -/
theorem path_confluence :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φpath SA) Sb =
        rayInjectiveExecutionEntries hMGU Φpath (fun p f => SA p f ∨ Sb p f) ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φpath Sb) SA =
        rayInjectiveExecutionEntries hMGU Φpath (fun p f => SA p f ∨ Sb p f) :=
  rayInjectiveExecutionEntries_confluence hMGU path_objective (fun _ _ h => h) (fun _ _ h => h)
    path_hypotheses.disjoint path_separated.renamesSelected (RawConstellation.Separated.renamesSelected path_separated.symm)
    path_normalising.1 path_normalising.2

/-! ## The empty star -/

/-- Every ray of `Φ` is at a port of the path that an edge uses. -/
private theorem incident {i : Nat} (r : IndexedRay Φpath i) (v : Fin 3) (hv : i = v.val) :
    PortIncident (presentedDiagramOver pathPresented) ⟨v, r.index.val⟩ := by
  rcases ray_cases r with ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ <;>
    rw [hk]
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inr rfl⟩
  · obtain rfl : v = 2 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inr rfl⟩

/-- **The path is closed**: it uses every ray. -/
theorem path_closed : DiagramClosed (presentedDiagramOver pathPresented) := by
  rintro ⟨p, hp, hinc⟩
  obtain ⟨r, hr⟩ := (presentedDiagramOver pathPresented).rawRayAtAvailablePort p hp
  apply hinc
  have h := incident r p.vertex rfl
  rw [hr] at h
  exact h

/-- **The empty star is an entry of `Ex_B(Ex_A(Φ))` and of `Ex_A(Ex_B(Φ))`**: it is
the entry of the path's class in `Ex_{A∪B}(Φ)`. -/
theorem empty_entry :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φpath SA) Sb
        UnorderedAlphaStar.empty ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φpath Sb) SA
        UnorderedAlphaStar.empty := by
  have h : rayInjectiveExecutionEntries hMGU Φpath (fun p f => SA p f ∨ Sb p f)
      UnorderedAlphaStar.empty :=
    ⟨RayInjectiveCorrectSaturatedDiagram.ofClosed _ PartialContractionExamples.path_rayInjective
      path_closed path_correct,
      rayInjectiveExecution_ofClosed hMGU _ PartialContractionExamples.path_rayInjective
        path_closed path_correct⟩
  exact ⟨Eq.mpr (congrFun (path_confluence hMGU).1 _) h,
    Eq.mpr (congrFun (path_confluence hMGU).2 _) h⟩

end TranscendentalSyntax.SourceStellar.PartialConfluenceExamples
