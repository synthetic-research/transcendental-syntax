import Calibration.PartialContractionExamples
import TranscendentalSyntax.PartialExecutionNormalisation
import TranscendentalSyntax.PartialExecutionSets

/-!
# Semantic separation without separation

A calibration of `PartialExecutionRenaming` (#135, gate 5): a constellation where
separation (H1) fails but semantic separation (H1′) and normalisation (H2) hold, so
the repaired partial execution covers a case that H1 excluded. The constellation is
`Φ = [+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, with `A = {±a}` and `B = {±b}`:
- **H1 fails** (`shared_not_separated`): `X` is in `+a(X)` and in `+b(X)`.
- **H1′ holds both ways** (`renamesSelected_ab`, `renamesSelected_ba`), by the local
  condition (`RawConstellation.RenamingLinked.renamesSelected`): the links for `B`
  join `b(X)` and `b(Y)` once colours are erased, and those for `A` join `a(X)` and
  `a(Z)`, so every link only renames (`renamingLinked_b`, `renamingLinked_a`); and
  every ray has one variable (`atMostOneVariable`).
- **H2 holds for both selections** (`normalising`), through the path
  `[−b(Y)] — [+a(X), +b(X)] — [−a(Z)]` (`sharedPath`), which is ray-injective,
  correct and saturated for `A ∪ B` (`sharedPath_hypotheses`) and has a vertex at
  every star (`sharedPath_vertex`). `Φ` is objective (`shared_objective`), and the
  selections are closed under `op` and disjoint.
- **H2 again, from unique partners** (`normalising_of_uniquePartners`): every ray
  with a colour in `A` or in `B` has exactly one partner (`uniquePartners_a`,
  `uniquePartners_b`), the support is bounded (`shared_supportBelow`) and the links
  only rename, so `RawConstellation.UniquePartners.normalising` gives H2 without
  building the path.
- **So #191's theorems apply**: Lemma 3.17 with `Φ′ = ∅` as sets
  (`shared_lemma`) and Thm 3.18 as sets (`shared_confluence`). The path uses every
  ray, so it is closed (`sharedPath_closed`), and the empty star, its entry, is an
  entry of `Ex_B(Ex_A(Φ))` and of `Ex_A(Ex_B(Φ))` (`empty_entry`).

Executing for `B` matches `X` with `Y`, which renames `X` without instantiating
it, so the free ray `+a(X)` is only renamed. H1 asks more: that `X` occur in no
ray for `B` at all.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, with
`Φ′ = ∅`, in #184's fragment. The stars of the executions are not computed.
-/

namespace TranscendentalSyntax.SourceStellar.RenamingSeparationExamples

open PreExecutionCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The constellation -/

/-- `[−b(Y)]`. -/
def starNegB : Star σ 1 := fun _ => colB false (.var 0)

/-- `Φ = [+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`. -/
def Φshared : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starAB⟩ else if i = 1 then some ⟨1, starNegB⟩
  else if i = 2 then some ⟨1, PartialContractionExamples.starNegA⟩ else none

/-- The colour `b`, with either polarity (#187's `PartialContractionExamples.Sb`). -/
abbrev Sb : Bool → Nat → Prop := PartialContractionExamples.Sb

/-- The rays of `Φ`, each with the variable `0`: `+a(X)` and `+b(X)` at star `0`,
`−b(Y)` at star `1` and `−a(Z)` at star `2`. -/
private theorem shared_ray_cases {i : Nat} (r : IndexedRay Φshared i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = colA true (.var 0)) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = colB true (.var 0)) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = colB false (.var 0)) ∨
      (i = 2 ∧ r.index.val = 0 ∧ r.value = colA false (.var 0)) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φshared 0 = some ⟨2, starAB⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φshared 0 :=
      { count := 2, star := starAB, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, hz, ?_⟩
      change starAB ⟨r.index.val, hb⟩ = _
      simp only [starAB, hz]
      rfl
    · refine .inr (.inl ⟨rfl, by omega, ?_⟩)
      change starAB ⟨r.index.val, hb⟩ = _
      simp only [starAB, hz]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φshared 1 = some ⟨1, starNegB⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hz : r.index.val = 0 := by omega
      let s : IndexedRay Φshared 1 := { count := 1, star := starNegB, found := hs, index := 0 }
      refine .inr (.inr (.inl ⟨rfl, hz, ?_⟩))
      rw [IndexedRay.value_eq_of_position r s hz]
      rfl
    · by_cases h2 : i = 2
      · subst i
        have hs : Φshared 2 = some ⟨1, PartialContractionExamples.starNegA⟩ := rfl
        have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hz : r.index.val = 0 := by omega
        let s : IndexedRay Φshared 2 :=
          { count := 1, star := PartialContractionExamples.starNegA, found := hs, index := 0 }
        refine .inr (.inr (.inr ⟨rfl, hz, ?_⟩))
        rw [IndexedRay.value_eq_of_position r s hz]
        rfl
      · have hn : Φshared i = none := by simp [Φshared, h0, h1, h2]
        have hf := r.found
        rw [hn] at hf
        cases hf

/-- **`Φ` is objective**: every ray is a colour applied to a variable. -/
theorem shared_objective : Φshared.Objective := by
  intro i r
  rcases shared_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact .inr ⟨true, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨true, 3, Or.inr (Or.inl rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨false, 3, Or.inr (Or.inl rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨false, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩

/-! ## The hypotheses -/

/-- `+a(X)`. -/
def sharedA : IndexedRay Φshared 0 := { count := 2, star := starAB, found := rfl, index := 0 }

/-- `+b(X)`. -/
def sharedB : IndexedRay Φshared 0 := { count := 2, star := starAB, found := rfl, index := 1 }

/-- `−b(Y)`. -/
def negB : IndexedRay Φshared 1 := { count := 1, star := starNegB, found := rfl, index := 0 }

/-- `−a(Z)`. -/
def negA : IndexedRay Φshared 2 :=
  { count := 1, star := PartialContractionExamples.starNegA, found := rfl, index := 0 }

/-- **`Φ` is not separated** (H1 fails): `X` is in `+a(X)` and in `+b(X)`. -/
theorem shared_not_separated : ¬ Φshared.Separated SA Sb :=
  fun h => h sharedA sharedB 0 (.inl rfl) (.inl rfl) ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨0, by decide⟩, rfl⟩

/-- Once colours are erased, a ray of `Φ` with a colour in `S` is `f(X)`, for the
one colour `f` that `S` selects, whatever its polarity. -/
private theorem underlying_of_selected {S : Bool → Nat → Prop} {f : Nat}
    (hS : ∀ p g, S p g → g = f) {k : Nat} (r : IndexedRay Φshared k)
    (hr : HasSelectedColour S r.value) :
    Term.underlying r.value = .app (.plain f) (fun _ => .var 0) := by
  rcases shared_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hr ⊢ <;>
    rcases hr with hc | ⟨_, hc⟩
  · rw [← hS _ _ hc]
    rfl
  · exact hc.elim
  · rw [← hS _ _ hc]
    rfl
  · exact hc.elim
  · rw [← hS _ _ hc]
    rfl
  · exact hc.elim
  · rw [← hS _ _ hc]
    rfl
  · exact hc.elim

/-- Rays with equal colour-erased terms are linked by the identity. -/
private theorem renamingLinked_of_underlying {S : Bool → Nat → Prop} {f : Nat}
    (h : ∀ {k : Nat} (r : IndexedRay Φshared k), HasSelectedColour S r.value →
      Term.underlying r.value = .app (.plain f) (fun _ => .var 0)) :
    Φshared.RenamingLinked S := by
  intro i j s s' hd
  refine ⟨VariablePermutation.identity, ?_⟩
  rw [h s' hd.2.1, h s hd.1]
  exact (Term.rename_id _).symm

/-- **The links for `B` only rename**: they join `b(X)` with `b(Y)`. -/
theorem renamingLinked_b : Φshared.RenamingLinked Sb :=
  renamingLinked_of_underlying (underlying_of_selected (fun _ _ h => h))

/-- **The links for `A` only rename**: they join `a(X)` with `a(Z)`. -/
theorem renamingLinked_a : Φshared.RenamingLinked SA :=
  renamingLinked_of_underlying (underlying_of_selected (fun _ _ h => h))

/-- **Every ray of `Φ` has one variable.** -/
theorem atMostOneVariable (S : Bool → Nat → Prop) : Φshared.SelectedAtMostOneVariable S := by
  intro i r _ x y hx hy
  have key : ∀ z, r.value.HasVar z → z = 0 := by
    intro z hz
    rcases shared_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hz <;>
      obtain ⟨_, hz⟩ := hz <;> exact hz.symm
  rw [key x hx, key y hy]

/-- **Semantic separation holds** (H1′) for `A` against `B`, although H1 fails. -/
theorem renamesSelected_ab : Φshared.RenamesSelected SA Sb :=
  renamingLinked_b.renamesSelected (atMostOneVariable SA)

/-- **And for `B` against `A`.** -/
theorem renamesSelected_ba : Φshared.RenamesSelected Sb SA :=
  renamingLinked_a.renamesSelected (atMostOneVariable Sb)

/-! ## The path, and normalisation -/

/-- The link `+b(X)`, `−b(Y)`. -/
def linkB : DependencyEdge Φshared (fun p f => SA p f ∨ Sb p f) where
  source := 0
  target := 1
  left := sharedB
  right := negB
  dual := ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => .var 0, rfl⟩

/-- The link `+a(X)`, `−a(Z)`. -/
def linkA : DependencyEdge Φshared (fun p f => SA p f ∨ Sb p f) where
  source := 0
  target := 2
  left := sharedA
  right := negA
  dual := ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

private theorem fin3_cases (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · by_cases h1 : w.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (by show w.val = 2; omega)))

private theorem pathGraph_connected : PartialContractionExamples.pathGraph.Connected := by
  have h0 : ∀ v : Fin 3, PartialContractionExamples.pathGraph.Walk (0 : Fin 3) v := by
    intro v
    rcases fin3_cases v with rfl | rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (h0 u).symm.trans (h0 v)⟩

/-- **The path** `[−b(Y)] — [+a(X), +b(X)] — [−a(Z)]` for `A ∪ B`: vertices `0`, `1`
and `2` at the three stars, the `b`-link as edge `0` and the `a`-link as edge `1`. -/
def sharedPath : PresentedDiagram Φshared (fun p f => SA p f ∨ Sb p f) where
  presentation :=
    { graph := PartialContractionExamples.pathGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin3_cases v with rfl | rfl | rfl <;> rfl
          edge := fun e => if e.val = 0 then linkB else linkA
          preservesSource := fun e => by
            rcases fin2_cases e with rfl | rfl <;> rfl
          preservesTarget := fun e => by
            rcases fin2_cases e with rfl | rfl <;> rfl } }
  connected := pathGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      rcases fin2_cases e with rfl | rfl <;> decide
    · intro e f hne
      rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases f with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne

/-- **The path is ray-injective**: its two edges use four different ports. -/
theorem sharedPath_rayInjective : DiagramRayInjective (presentedDiagramOver sharedPath) := by
  intro p e f he hf
  rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases f with rfl | rfl
  · rfl
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rfl

/-- **The path is correct**: sending every variable to `X` at vertex `0` solves
`b(X) = b(Y)` and `a(X) = a(Z)`. -/
theorem sharedPath_correct : (presentedDiagramOver sharedPath).correct2022 := by
  refine ⟨fun _ _ => .var (0 : Fin 3) 0, fun e => ?_⟩
  rcases fin2_cases e with rfl | rfl <;> rfl

/-- Every ray of `Φ` is at a port of the path that an edge uses. -/
private theorem incident {i : Nat} (r : IndexedRay Φshared i) (v : Fin 3) (hv : i = v.val) :
    PortIncident (presentedDiagramOver sharedPath) ⟨v, r.index.val⟩ := by
  rcases shared_ray_cases r with ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ <;> rw [hk]
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inr rfl⟩
  · obtain rfl : v = 2 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inr rfl⟩

/-- **The path is saturated**: it uses every ray, so no free port can be linked. -/
theorem sharedPath_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver sharedPath),
      sharedPath_rayInjective⟩ :
        RayInjectiveDiagram (quotientOfRaw Φshared) (fun p f => SA p f ∨ Sb p f)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hinc ⟨out, d, hd, hk⟩
  apply hinc
  cases out with
  | true =>
      have hk' : d.left.index.val = k := hk
      rw [← hk']
      exact incident d.left v hd
  | false =>
      have hk' : d.right.index.val = k := hk
      rw [← hk']
      exact incident d.right v hd

/-- **The path satisfies the hypotheses of the contraction**, for `A = {±a}` and
`B = {±b}`. -/
theorem sharedPath_hypotheses : ContractionHypotheses (A := SA) (B := Sb) sharedPath where
  rayInjective := sharedPath_rayInjective
  correct := sharedPath_correct
  saturated := sharedPath_saturated
  objective := shared_objective
  opClosedA := fun _ _ h => h
  opClosedB := fun _ _ h => h
  disjoint := fun _ f ha hb => by
    change f = 2 at ha
    change f = 3 at hb
    omega

/-- **The path has a vertex at every star**: vertex `v` is at star `v`. -/
theorem sharedPath_vertex (o : Φshared.Occurrence) :
    ∃ v, sharedPath.presentation.map.vertex v = o.val := by
  have ho := o.property
  have hlt : o.val < 3 := by
    by_cases h0 : o.val = 0
    · omega
    by_cases h1 : o.val = 1
    · omega
    by_cases h2 : o.val = 2
    · omega
    have hn : Φshared o.val = none := by simp [Φshared, h0, h1, h2]
    rw [hn] at ho
    cases ho
  exact ⟨⟨o.val, hlt⟩, rfl⟩

/-- **`Φ` is normalising for both selections** (H2), through the path's parts. -/
theorem normalising : Φshared.Normalising SA ∧ Φshared.Normalising Sb :=
  ⟨RawConstellation.Normalising.of_contractionHypotheses_swap sharedPath_hypotheses
      sharedPath_vertex,
    RawConstellation.Normalising.of_contractionHypotheses sharedPath_hypotheses sharedPath_vertex⟩

/-! ## Lemma 3.17 and Thm 3.18, as sets -/

/-- **Lemma 3.17 with `Φ′ = ∅`, as sets**, for a constellation that H1 excludes:
`Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same entries. -/
theorem shared_lemma :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φshared Sb)
        (fun p f => SA p f ∨ Sb p f) =
      rayInjectiveExecutionEntries hMGU Φshared (fun p f => SA p f ∨ Sb p f) :=
  rayInjectiveExecutionEntries_expansion hMGU shared_objective (fun _ _ h => h) (fun _ _ h => h)
    sharedPath_hypotheses.disjoint renamesSelected_ab normalising.2

/-- **Thm 3.18, as sets**, for a constellation that H1 excludes: `Ex_B(Ex_A(Φ))`,
`Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have the same entries. -/
theorem shared_confluence :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φshared SA) Sb =
        rayInjectiveExecutionEntries hMGU Φshared (fun p f => SA p f ∨ Sb p f) ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φshared Sb) SA =
        rayInjectiveExecutionEntries hMGU Φshared (fun p f => SA p f ∨ Sb p f) :=
  rayInjectiveExecutionEntries_confluence hMGU shared_objective (fun _ _ h => h) (fun _ _ h => h)
    sharedPath_hypotheses.disjoint renamesSelected_ab renamesSelected_ba normalising.1
    normalising.2

/-! ## The empty star -/

/-- **The path is closed**: it uses every ray. -/
theorem sharedPath_closed : DiagramClosed (presentedDiagramOver sharedPath) := by
  rintro ⟨p, hp, hinc⟩
  obtain ⟨r, hr⟩ := (presentedDiagramOver sharedPath).rawRayAtAvailablePort p hp
  apply hinc
  have h := incident r p.vertex rfl
  rw [hr] at h
  exact h

/-- **The empty star is an entry of `Ex_B(Ex_A(Φ))` and of `Ex_A(Ex_B(Φ))`**: it is
the entry of the path's class in `Ex_{A∪B}(Φ)`. -/
theorem empty_entry :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φshared SA) Sb
        UnorderedAlphaStar.empty ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φshared Sb) SA
        UnorderedAlphaStar.empty := by
  have h : rayInjectiveExecutionEntries hMGU Φshared (fun p f => SA p f ∨ Sb p f)
      UnorderedAlphaStar.empty :=
    ⟨RayInjectiveCorrectSaturatedDiagram.ofClosed _ sharedPath_rayInjective
      sharedPath_closed sharedPath_correct,
      rayInjectiveExecution_ofClosed hMGU _ sharedPath_rayInjective sharedPath_closed
        sharedPath_correct⟩
  exact ⟨Eq.mpr (congrFun (shared_confluence hMGU).1 _) h,
    Eq.mpr (congrFun (shared_confluence hMGU).2 _) h⟩

/-! ## Normalisation from unique partners -/

/-- **`Φ` has bounded support**: its stars are at `0`, `1` and `2`. -/
theorem shared_supportBelow : Φshared.SupportBelow 3 := by
  intro i hi
  by_cases hlt : i < 3
  · exact hlt
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have hn : Φshared i = none := by simp [Φshared, h0, h1, h2]
    rw [hn] at hi
    cases hi

/-- `a` is not selected by `B`. -/
private theorem not_selected_a_b (p : Bool) : ¬ HasSelectedColour Sb (colA p (.var 0)) := by
  rintro (hc | ⟨_, hc⟩)
  · change (2 : Nat) = 3 at hc
    omega
  · exact hc

/-- `b` is not selected by `A`. -/
private theorem not_selected_b_a (p : Bool) : ¬ HasSelectedColour SA (colB p (.var 0)) := by
  rintro (hc | ⟨_, hc⟩)
  · change (3 : Nat) = 2 at hc
    omega
  · exact hc

/-- **Every ray with a colour in `B` has one partner**: `+b(X)` and `−b(Y)` are each
other's, and no ray is dual to itself (`not_dual_self`). -/
theorem uniquePartners_b : Φshared.UniquePartners Sb := by
  intro i r hr
  rcases shared_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hr
  · exact (not_selected_a_b true hr).elim
  · refine ⟨1, negB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases shared_ray_cases s' with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨hj, hk, -⟩ | ⟨-, -, h'⟩
      · rw [h'] at hd
        exact (not_selected_a_b true hd.2.1).elim
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_selected_a_b false hd.2.1).elim
  · refine ⟨0, sharedB, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases shared_ray_cases s' with ⟨-, -, h'⟩ | ⟨hj, hk, -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
      · rw [h'] at hd
        exact (not_selected_a_b true hd.2.1).elim
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_dual_self Sb _ hd).elim
      · rw [h'] at hd
        exact (not_selected_a_b false hd.2.1).elim
  · exact (not_selected_a_b false hr).elim

/-- **Every ray with a colour in `A` has one partner**: `+a(X)` and `−a(Z)`. -/
theorem uniquePartners_a : Φshared.UniquePartners SA := by
  intro i r hr
  rcases shared_ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hr
  · refine ⟨2, negA, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases shared_ray_cases s' with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨hj, hk, -⟩
      · rw [h'] at hd
        exact (not_dual_self SA _ hd).elim
      · rw [h'] at hd
        exact (not_selected_b_a true hd.2.1).elim
      · rw [h'] at hd
        exact (not_selected_b_a false hd.2.1).elim
      · exact ⟨hj, hk⟩
  · exact (not_selected_b_a true hr).elim
  · exact (not_selected_b_a false hr).elim
  · refine ⟨0, sharedA, ?_, fun j' s' hd => ?_⟩
    · rw [h]
      exact ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
    · rw [h] at hd
      rcases shared_ray_cases s' with ⟨hj, hk, -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
      · exact ⟨hj, hk⟩
      · rw [h'] at hd
        exact (not_selected_b_a true hd.2.1).elim
      · rw [h'] at hd
        exact (not_selected_b_a false hd.2.1).elim
      · rw [h'] at hd
        exact (not_dual_self SA _ hd).elim

/-- **H2 for both selections, again**, now from unique partners and renaming links
(`RawConstellation.UniquePartners.normalising`), without building the path: each
star lies in the diagram of its component. -/
theorem normalising_of_uniquePartners : Φshared.Normalising SA ∧ Φshared.Normalising Sb :=
  ⟨uniquePartners_a.normalising shared_supportBelow renamingLinked_a,
    uniquePartners_b.normalising shared_supportBelow renamingLinked_b⟩

end TranscendentalSyntax.SourceStellar.RenamingSeparationExamples
