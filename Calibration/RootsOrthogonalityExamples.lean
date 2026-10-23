import Calibration.OneVariableExamples
import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.RootsOrthogonality

/-!
# Behaviours for `⊥^R` distinguish presentations

A calibration of `RootsOrthogonality` (#135, comment 6361655605: `⊥^R` kept as printed,
on presentations). It uses #209's three-star path (`OneVariableExamples`),
`[a(X), +d(X)] + [−d(X), −e(X)] + [+e(X), f(X)]` with `{±d, ±e}`, split into its two outer
stars and its middle one.

- **The execution of the path has one entry**, `[a(X), f(X)]` (`path_entries`). Every
  link has an end at an outer star, which has one ray in `{±d, ±e}` (`path_leaf`), so by
  #207's criterion the one component is a tree (`path_tree`), and every correct saturated
  class is the path's (`path_class_eq`), whose entry #209 computed.
- **Two presentations of one constellation** (`Ψa_Ψb_quotient`):
  `Ψa = [a(X), +d(X)] + [+e(X), f(X)]` and `Ψb = [a(X), +d(X)] + [+e(Y), f(Y)]`. Beside
  the test `T = [−d(X), −e(X)]`, `Ψa ⊎ T` is the path itself (`Ψa_union`), and `Ψb ⊎ T`
  presents the same constellation as the path (`Ψb_union_quotient`), so its execution has
  the same one entry (`Ψb_union_entries`).
- **Their roots differ**: `[a(X), f(X)]` for `Ψa ⊎ T` (`Ψa_union_roots`), and
  `[a(X), f(Y)]` for `Ψb ⊎ T` (`Ψb_union_roots`), which are not variants
  (`starAF_ne_starAFY`). So `Ψa ⊥^R T` (`Ψa_orthogonalRoots`) but not `Ψb ⊥^R T`
  (`Ψb_not_orthogonalRoots`).
- **So the behaviour `{T}^⊥` for `⊥^R` contains `Ψa` and not `Ψb`**
  (`rootsBehaviour_distinguishes`), although they present one constellation. For `⊥^1`,
  both are orthogonal to `T` (`orthogonalOne_both`), as #218's invariance under
  presentations requires.
- **Counting classes, the same** (#223's review). `Ψa ⊥^R T` counting classes
  (`Ψa_orthogonalRootsClasses`): the path's one correct saturated class has the roots as
  its entry. Not `Ψb ⊥^R T` (`Ψb_not_orthogonalRootsClasses`), since counting classes
  implies the reading on sets. So the behaviour `{T}^⊥` for `⊥^R` counting classes also
  contains `Ψa` and not `Ψb` (`rootsClassesBehaviour_distinguishes`). For `⊥^1` counting
  classes, both are orthogonal to `T` (`orthogonalOneClasses_both`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, with `⊥^R`
read on sets of entries and counting classes, as printed.
-/

namespace TranscendentalSyntax.SourceStellar.RootsOrthogonalityExamples

open OneVariableExamples

/-! ## The path's execution -/

section Path

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

private theorem fin_two (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

/-- A plain symbol applied to a variable has no selected colour. -/
private theorem not_selected_plain {S : Bool → Nat → Prop} (f x : Nat) :
    ¬ HasSelectedColour S (Term.app (σ := σ) (.plain f) (fun _ => .var x)) := by
  rintro ⟨_, h⟩
  exact h

/-- **The outer stars have one ray in `{±d, ±e}`**: `+d(X)` at `0`, and `+e(X)` at `2`. -/
theorem path_atMostOneSelected {i : Nat} (hi : i = 0 ∨ i = 2) :
    Φ.AtMostOneSelected Sel i := by
  intro r s hr hs
  obtain ⟨-, hrn, hrv⟩ := ray_cases r
  obtain ⟨-, hsn, hsv⟩ := ray_cases s
  rcases hi with rfl | rfl
  · have hr1 : r.index.val = 1 := by
      rcases (show r.index.val = 0 ∨ r.index.val = 1 by omega) with h | h
      · rw [hrv, h] at hr
        exact absurd hr (not_selected_plain 0 0)
      · exact h
    have hs1 : s.index.val = 1 := by
      rcases (show s.index.val = 0 ∨ s.index.val = 1 by omega) with h | h
      · rw [hsv, h] at hs
        exact absurd hs (not_selected_plain 0 0)
      · exact h
    rw [hr1, hs1]
  · have hr0 : r.index.val = 0 := by
      rcases (show r.index.val = 0 ∨ r.index.val = 1 by omega) with h | h
      · exact h
      · rw [hrv, h] at hr
        exact absurd hr (not_selected_plain 1 0)
    have hs0 : s.index.val = 0 := by
      rcases (show s.index.val = 0 ∨ s.index.val = 1 by omega) with h | h
      · exact h
      · rw [hsv, h] at hs
        exact absurd hs (not_selected_plain 1 0)
    rw [hr0, hs0]

/-- **Every link has an end at an outer star**, which has one ray in `{±d, ±e}`. -/
theorem path_leaf (d : DependencyEdge Φ Sel) :
    Φ.AtMostOneSelected Sel d.source ∨ Φ.AtMostOneSelected Sel d.target := by
  have hk := linkKind_of_dual d.dual
  unfold LinkKind at hk
  rcases hk with ⟨h1, -, -, -⟩ | ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩ | ⟨h1, -, -, -⟩
  · exact .inl (path_atMostOneSelected (.inl h1))
  · exact .inr (path_atMostOneSelected (.inl h2))
  · exact .inr (path_atMostOneSelected (.inr h2))
  · exact .inl (path_atMostOneSelected (.inr h1))

/-- **The path's component is a tree**, by #207's criterion. -/
theorem path_tree (o : Φ.Occurrence) : Φ.TreeComponent Sel 3 o.val :=
  DependencyAcyclic.treeComponent
    (RawConstellation.UniquePartners.dependencyAcyclic path_uniquePartners path_leaf) 3 o.val

/-- **Every correct saturated class of the path is the path's** (#207): every star is
in the one component, whose class is `pathClass`. -/
theorem path_class_eq (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) Sel) :
    d = pathClass := by
  obtain ⟨o, rfl⟩ := Φ.exists_eq_componentClass path_supportBelow path_uniquePartners
    path_equalLinked.renamingLinked path_tree d
  have hmem : o.val ∈ Φ.component Sel 3 0 := by
    have ho : o.val < 3 := path_supportBelow o.val o.property
    rcases (show o.val = 0 ∨ o.val = 1 ∨ o.val = 2 by omega) with h | h | h <;> rw [h]
    · exact zero_mem
    · exact one_mem
    · exact two_mem
  exact ((Φ.componentClass_eq_iff path_supportBelow path_uniquePartners
    path_equalLinked.renamingLinked path_tree ⟨0, path_zero⟩ o).mpr
      (Φ.mem_component.mp hmem).2.2).symm

/-- **The path's execution has the one entry `[a(X), f(X)]`.** -/
theorem path_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU Φ Sel s ↔ s = Quotient.mk _ ⟨2, starAF⟩ := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [path_class_eq d]
    exact path_entry hMGU
  · rintro rfl
    exact ⟨pathClass, path_entry hMGU⟩

end Path

/-! ## Two presentations, and a test -/

section Presentations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- The variable `Y`. -/
def Y : Term σ := .var 1

/-- **`Ψa = [a(X), +d(X)] + [+e(X), f(X)]`**, the path's outer stars. -/
def Ψa : RawConstellation σ := fun i => if i = 0 then Φ 0 else if i = 1 then Φ 2 else none

/-- `[+e(Y), f(Y)]`. -/
def starEY : RawStar σ :=
  ⟨2, fun j => if j.val = 0 then .app (.colour true 3 (Or.inr rfl)) (fun _ => Y)
    else .app (.plain 1) (fun _ => Y)⟩

/-- **`Ψb = [a(X), +d(X)] + [+e(Y), f(Y)]`.** -/
def Ψb : RawConstellation σ := fun i => if i = 0 then Φ 0 else if i = 1 then some starEY else none

/-- **The test `T = [−d(X), −e(X)]`**, the path's middle star. -/
def T : RawConstellation σ := fun i => if i = 0 then Φ 1 else none

/-- **`Ψa` and `Ψb` present one constellation**: their second stars, `[+e(X), f(X)]` and
`[+e(Y), f(Y)]`, are one star up to renaming its variable. -/
theorem Ψa_Ψb_quotient : quotientOfRaw Ψa = quotientOfRaw Ψb := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(0, 1)]
    (fun p hp q hq => by
      simp only [List.mem_singleton] at hp hq
      subst hp hq
      exact ⟨fun _ => rfl, fun _ => rfl⟩)
  have h01 : ρ.forward 0 = 1 := hρ (0, 1) (List.mem_singleton.mpr rfl)
  have halpha : alphaClassOfRaw (⟨2, fun j => ray 2 j.val⟩ : RawStar σ) =
      alphaClassOfRaw starEY := by
    refine congrArg (Sigma.mk 2) (Quotient.sound ⟨ρ, ?_⟩)
    funext j
    rcases fin_two j with rfl | rfl
    · change Term.app (.colour true 3 (Or.inr rfl)) (fun _ => Term.var (ρ.forward 0)) =
        Term.app (.colour true 3 (Or.inr rfl)) (fun _ => Y)
      rw [h01]
      rfl
    · change Term.app (.plain 1) (fun _ => Term.var (ρ.forward 0)) =
        Term.app (.plain 1) (fun _ => Y)
      rw [h01]
      rfl
  funext i
  match i with
  | 0 => rfl
  | 1 => exact congrArg some halpha
  | _ + 2 => rfl

/-- Beyond `2`, a union with the test has no star. -/
private theorem union_none {Ψ : RawConstellation σ} (hΨ : ∀ i, 2 ≤ i → Ψ i = none) {k : Nat}
    (hk : 3 ≤ k) : Ψ.disjointUnion T k = none := by
  unfold RawConstellation.disjointUnion
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ↓reduceIte]
    exact hΨ (k / 2) (by omega)
  · simp only [hpar, ↓reduceIte]
    have : k / 2 ≠ 0 := by omega
    simp [T, this]

private theorem Ψa_none (i : Nat) (hi : 2 ≤ i) : Ψa i = none := by
  simp [Ψa, show i ≠ 0 by omega, show i ≠ 1 by omega]

private theorem Ψb_none (i : Nat) (hi : 2 ≤ i) : Ψb i = none := by
  simp [Ψb, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- **`Ψa ⊎ T` is the path itself.** -/
theorem Ψa_union : Ψa.disjointUnion T = Φ := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
      rw [union_none Ψa_none (by omega)]
      simp [Φ]

/-- **`Ψb ⊎ T` presents the same constellation as the path.** -/
theorem Ψb_union_quotient : quotientOfRaw (Ψb.disjointUnion T) = quotientOfRaw Φ := by
  rw [← Ψa_union]
  funext k
  unfold quotientOfRaw RawConstellation.disjointUnion
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    exact (congrFun Ψa_Ψb_quotient (k / 2)).symm
  · simp only [hk, ↓reduceIte]

/-- The execution's entries depend only on the constellation presented. -/
private theorem entries_congr {R R' : RawConstellation σ} (h : quotientOfRaw R = quotientOfRaw R') :
    rayInjectiveExecutionEntries hMGU R Sel = rayInjectiveExecutionEntries hMGU R' Sel := by
  unfold rayInjectiveExecutionEntries
  rw [h]

/-- **So `Ψb ⊎ T`'s execution has the path's entries.** -/
theorem Ψb_union_entries :
    rayInjectiveExecutionEntries hMGU (Ψb.disjointUnion T) Sel =
      rayInjectiveExecutionEntries hMGU Φ Sel :=
  entries_congr hMGU Ψb_union_quotient

/-- `Ψb ⊎ T` has its stars below `3`. -/
theorem Ψb_union_supportBelow : (Ψb.disjointUnion T).SupportBelow 3 := by
  intro k hk
  rcases Nat.lt_or_ge k 3 with h | h
  · exact h
  · rw [union_none Ψb_none h] at hk
    simp at hk

/-- **The roots of `Ψa ⊎ T`**: `[a(X), f(X)]`. -/
theorem Ψa_union_roots : (Ψa.disjointUnion T).roots 3 = Quotient.mk _ ⟨2, starAF⟩ := by
  rw [Ψa_union]
  have hrays : Φ.rootRays 3 = [plainX 0, plainX 1] := rfl
  unfold RawConstellation.roots
  rw [hrays]
  refine congrArg (Quotient.mk _) (congrArg (Sigma.mk 2) (funext fun j => ?_))
  rcases fin_two j with rfl | rfl <;> rfl

/-- `[a(X), f(Y)]`. -/
def starAFY : Star σ 2 := fun j => if j.val = 0 then plainX 0 else .app (.plain 1) (fun _ => Y)

/-- **The roots of `Ψb ⊎ T`**: `[a(X), f(Y)]`. -/
theorem Ψb_union_roots : (Ψb.disjointUnion T).roots 3 = Quotient.mk _ ⟨2, starAFY⟩ := by
  have hrays : (Ψb.disjointUnion T).rootRays 3 = [plainX 0, .app (.plain 1) (fun _ => Y)] := rfl
  unfold RawConstellation.roots
  rw [hrays]
  refine congrArg (Quotient.mk _) (congrArg (Sigma.mk 2) (funext fun j => ?_))
  rcases fin_two j with rfl | rfl <;> rfl

/-- **`[a(X), f(X)]` and `[a(X), f(Y)]` are not variants**: the first shares its variable
between its two rays, the second does not. -/
theorem starAF_ne_starAFY :
    (Quotient.mk _ ⟨2, starAF⟩ : UnorderedAlphaStar σ) ≠ Quotient.mk _ ⟨2, starAFY⟩ := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ 0
  have h1 := hρ 1
  change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) = starAFY (π.forward 0) at h0
  change Term.app (.plain 1) (fun _ => Term.var (ρ.forward 0)) = starAFY (π.forward 1) at h1
  have hne : π.forward 0 ≠ π.forward 1 := by
    intro he
    have := congrArg π.backward he
    rw [π.leftInv, π.leftInv] at this
    exact absurd this (by decide)
  rcases fin_two (π.forward 0) with ha | ha <;> rcases fin_two (π.forward 1) with hb | hb
  · exact hne (ha.trans hb.symm)
  · rw [ha] at h0
    rw [hb] at h1
    change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) =
      Term.app (.plain 0) (fun _ => Term.var 0) at h0
    change Term.app (.plain 1) (fun _ => Term.var (ρ.forward 0)) =
      Term.app (.plain 1) (fun _ => Term.var 1) at h1
    injection h0 with _ h0a
    injection h1 with _ h1a
    have e0 := congrFun h0a ⟨0, by decide⟩
    have e1 := congrFun h1a ⟨0, by decide⟩
    injection e0 with e0
    injection e1 with e1
    exact absurd (e0.symm.trans e1) (by decide)
  · rw [ha] at h0
    change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) =
      Term.app (.plain 1) (fun _ => Term.var 1) at h0
    injection h0 with hh
    injection hh with hh
    exact absurd hh (by decide)
  · exact hne (ha.trans hb.symm)

/-- **`Ψa ⊥^R T`**: `Ψa ⊎ T` is the path, whose one entry is its roots `[a(X), f(X)]`. -/
theorem Ψa_orthogonalRoots : OrthogonalRoots hMGU Sel Ψa T := by
  refine ⟨3, ?_, fun s => ?_⟩
  · rw [Ψa_union]
    exact path_supportBelow
  · rw [Ψa_union_roots, Ψa_union]
    exact path_entries hMGU s

/-- **Not `Ψb ⊥^R T`**: `Ψb ⊎ T` has the one entry `[a(X), f(X)]`, but its roots are
`[a(X), f(Y)]`. -/
theorem Ψb_not_orthogonalRoots : ¬ OrthogonalRoots hMGU Sel Ψb T := by
  rintro ⟨N, hN, h⟩
  have hentry : rayInjectiveExecutionEntries hMGU (Ψb.disjointUnion T) Sel
      (Quotient.mk _ ⟨2, starAF⟩) := by
    rw [Ψb_union_entries hMGU]
    exact (path_entries hMGU _).mpr rfl
  have heq := (h _).mp hentry
  rw [RawConstellation.roots_eq_of_supportBelow hN Ψb_union_supportBelow, Ψb_union_roots] at heq
  exact starAF_ne_starAFY heq

/-- **The behaviour `{T}^⊥` for `⊥^R`.** -/
def rootsBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalRoots hMGU Sel) (fun Ψ => Ψ = T)

/-- **A behaviour for `⊥^R` distinguishes two presentations of one constellation**:
`{T}^⊥` contains `Ψa` and not `Ψb`, by the symmetry of `⊥^R`. -/
theorem rootsBehaviour_distinguishes :
    PreBehaviour.IsBehaviour (OrthogonalRoots hMGU Sel) (rootsBehaviour hMGU) ∧
      quotientOfRaw Ψa = quotientOfRaw Ψb ∧ rootsBehaviour hMGU Ψa ∧
        ¬ rootsBehaviour hMGU Ψb := by
  refine ⟨⟨_, rfl⟩, Ψa_Ψb_quotient, fun Ψ hΨ => ?_, fun h => ?_⟩
  · subst hΨ
    exact (orthogonalRoots_comm hMGU Sel _ Ψa).mpr (Ψa_orthogonalRoots hMGU)
  · exact Ψb_not_orthogonalRoots hMGU ((orthogonalRoots_comm hMGU Sel T Ψb).mp (h T rfl))

/-- **For `⊥^1` both are orthogonal to `T`**: the two unions have the same one entry. -/
theorem orthogonalOne_both : OrthogonalOne hMGU Sel Ψa T ∧ OrthogonalOne hMGU Sel Ψb T := by
  refine ⟨⟨Quotient.mk _ ⟨2, starAF⟩, fun s => ?_⟩, ⟨Quotient.mk _ ⟨2, starAF⟩, fun s => ?_⟩⟩
  · rw [Ψa_union]
    exact path_entries hMGU s
  · rw [Ψb_union_entries hMGU]
    exact path_entries hMGU s

/-! ### Counting classes -/

/-- **`Ψa ⊥^R T`, counting classes**: `Ψa ⊎ T` is the path, whose one correct saturated
class is the path's, and that class's entry `[a(X), f(X)]` is the roots. -/
theorem Ψa_orthogonalRootsClasses : OrthogonalRootsClasses hMGU Sel Ψa T := by
  refine ⟨3, ?_, ?_⟩
  · rw [Ψa_union]
    exact path_supportBelow
  · rw [Ψa_union_roots, Ψa_union]
    exact ⟨pathClass, path_class_eq, path_entry hMGU⟩

/-- **Not `Ψb ⊥^R T`, counting classes**: counting classes implies the reading on sets,
which fails. -/
theorem Ψb_not_orthogonalRootsClasses : ¬ OrthogonalRootsClasses hMGU Sel Ψb T :=
  fun h => Ψb_not_orthogonalRoots hMGU (OrthogonalRootsClasses.orthogonalRoots hMGU Sel h)

/-- **The behaviour `{T}^⊥` for `⊥^R`, counting classes.** -/
def rootsClassesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalRootsClasses hMGU Sel) (fun Ψ => Ψ = T)

/-- **Counting classes, a behaviour for `⊥^R` still distinguishes the two presentations**:
`{T}^⊥` contains `Ψa` and not `Ψb`, by the symmetry of `⊥^R` counting classes. -/
theorem rootsClassesBehaviour_distinguishes :
    PreBehaviour.IsBehaviour (OrthogonalRootsClasses hMGU Sel) (rootsClassesBehaviour hMGU) ∧
      quotientOfRaw Ψa = quotientOfRaw Ψb ∧ rootsClassesBehaviour hMGU Ψa ∧
        ¬ rootsClassesBehaviour hMGU Ψb := by
  refine ⟨⟨_, rfl⟩, Ψa_Ψb_quotient, fun Ψ hΨ => ?_, fun h => ?_⟩
  · subst hΨ
    exact (orthogonalRootsClasses_comm hMGU Sel _ Ψa).mpr (Ψa_orthogonalRootsClasses hMGU)
  · exact Ψb_not_orthogonalRootsClasses hMGU
      ((orthogonalRootsClasses_comm hMGU Sel T Ψb).mp (h T rfl))

/-- **For `⊥^1` counting classes, both are orthogonal to `T`**: both unions present the
path, whose one correct saturated class is the path's. -/
theorem orthogonalOneClasses_both :
    OrthogonalOneClasses Sel Ψa T ∧ OrthogonalOneClasses Sel Ψb T := by
  have hpath : Φ.SingleClass Sel := ⟨pathClass, path_class_eq⟩
  refine ⟨?_, ?_⟩
  · unfold OrthogonalOneClasses
    rw [Ψa_union]
    exact hpath
  · unfold OrthogonalOneClasses RawConstellation.SingleClass
    rw [Ψb_union_quotient]
    exact hpath

end Presentations

end TranscendentalSyntax.SourceStellar.RootsOrthogonalityExamples
