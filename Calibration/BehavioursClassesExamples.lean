import TranscendentalSyntax.Behaviours
import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.ProofStructureTestClasses
import TranscendentalSyntax.ProofStructureTestUnion

/-!
# Behaviours counting classes: Lemma 5.12 fails

A calibration of `Behaviours` (ES2022 Lemma 5.12; #30, #135), counting correct saturated
classes, as thesis §69.4's readings of `⊥^fin` and `⊥^1` do (`OrthogonalFinClasses`,
`OrthogonalOneClasses`). The signature has two colours, `c` and `d`, with no argument, and
every colour is selected (`S`), for the execution and for the orthogonality. The
constellation is `Φ = [+c, +d] + [−c]` and the test `Φ′ = [−c, −d]`.

- **`Φ ⊎ Φ′` has infinitely many classes.** The 2-cycle, `[+c, +d]` once and `[−c, −d]` once
  linked through both rays (`cycleDiagram`), is ray-injective, correct, closed and saturated
  (`cycle_rayInjective`, `cycle_correct`, `cycle_closed`, `cycle_saturated`), and its link by
  `c` lies on a cycle (`cycle_onCycle`). As for #207's loop (`CyclicCoversExamples`), its
  covers along that link are pairwise different classes (`cycleCover`,
  `cycleCover_injective`). The cover with `k + 1` levels has `k + 1` copies of each star:
  each copy of the link by `d` stays in its level, and each copy of the link by `c` arrives
  at the next level, cyclically, which makes one cycle through `2(k + 1)` stars, linked
  alternately by `c` and `d`. Each cover is closed (`cycleCover_closed`). So `Φ` is
  orthogonal to `Φ′` neither for `⊥^fin` nor for `⊥^1`, counting classes
  (`not_orthogonalFinClasses`, `not_orthogonalOneClasses`).
- **`Ex(Φ)` is `[+d]`.** For `{±c}`, each ray of `Φ` with a colour in `{±c}` has one partner,
  and each link has an end at `[−c]`, which has one ray. So by #207's criterion `Φ` has one
  class for `{±c}` (`Φ_singleClass_Sc`). `{±c}` and every colour give the same links on `Φ`
  (`Φ_sameLinks`), so `Φ` has one class for every colour too (`Φ_singleClass`): `[+c, +d]`
  linked to `[−c]` by `c` (`pairClass`). Its one free ray, `+d`, is ground, so its entry is
  `[+d]` (`pairClass_entry`). So `Ex(Φ)` has the one entry `[+d]` (`execution_entries`) and
  presents `Ψ = [+d]`, multiplicities included (`execution_presentationEquivalent`).
- **`Ex(Φ) ⊎ Φ′` has one class.** The same criterion, for `{±d}`, gives `[+d] ⊎ [−c, −d]` one
  class, and so one for every colour (`unionΨ_singleClass`, `Ψ_orthogonalOneClasses`).
  Equivalent presentations have corresponding classes, so `Ex(Φ)` is orthogonal to `Φ′` for
  `⊥^1` and `⊥^fin`, counting classes (`execution_orthogonalOneClasses`,
  `execution_orthogonalFinClasses`). That class, `[+d]` linked to `[−c, −d]` by `d`
  (`minusClass`), has the entry `[−c]` (`minusClass_entry`), so `Ex(Ex(Φ) ⊎ Φ′)` presents
  `[−c]` (`executedUnion_presentationEquivalent`). Executing `Φ` first uses up `+c` against
  `Φ`'s own `[−c]`, which breaks the cycle with the test.
- **So ES2022's Lemma 5.12 fails counting classes**, for `⊥^fin` and for `⊥^1`: the behaviour
  `{Φ′}^⊥` contains `Ex(Φ)` but not `Φ` (`finClasses_lemma5_12_fails`,
  `oneClasses_lemma5_12_fails`). `BehavioursExamples.sharedRay_lemma5_12_fails` refutes the
  lemma on sets of entries, with #194's fixture. The same two orthogonalities are those that
  `SharedRayCounterexample` compares for this fixture, for Lemma 5.2 with multiplicities:
  `Φ ⊥ Φ′` fails and `Ex(Φ) ⊥ Φ′` holds.
- **On sets of entries the test does not separate them.** Every class of `Φ ⊎ Φ′` is closed
  (`union_closed`), so `Ex(Φ ⊎ Φ′)` has the one entry `[]` (`union_entry`), and `Φ` and
  `Ex(Φ)` are both orthogonal to `Φ′` for `⊥^1` and `⊥^fin` read on sets
  (`orthogonal_entries`).
- **The thesis's analogue is not refuted.** Thesis §69.31 assumes that no ray is shared with
  any test (§64.7), and `+c` is shared: it can be linked both to the `[−c]` of `Φ` and to the
  test's `[−c, −d]` (`shared_ray`), as #194's `+c` is (`Behaviours`). §64.7 is not formalised
  here: `shared_ray` gives the two links in the library's dependency graph, and that they make
  `+c` a shared ray in §64.7's sense is a reading of §64.7, not a theorem.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, which only
`Ex(Φ)` and the entries use. Classes are counted up to diagram isomorphism. ES2022's
Lemma 5.12, which states no premise on shared rays, is refuted for these two readings that
count classes; `⊥^R` is not considered here.
-/

namespace TranscendentalSyntax.SourceStellar.BehavioursClassesExamples

/-! ## The constellations -/

/-- Two colours, `c` (`0`) and `d` (`1`), with no argument. -/
def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0 ∨ f = 1

/-- `0` and `1` are the colours. -/
theorem colourable_fin (f : Fin 2) : σ.colourable f.val := by
  have := f.isLt
  show f.val = 0 ∨ f.val = 1
  omega

/-- The colour `f`, `c` (`0`) or `d` (`1`), with the polarity `p` (`true` for `+`). -/
def ray (f : Fin 2) (p : Bool) : Term σ := .app (.colour p f.val (colourable_fin f)) Fin.elim0

/-- `[±c, ±d]`, with one polarity `p`: the colour `i` at the position `i`. -/
def pair (p : Bool) : RawStar σ := ⟨2, fun i => ray i p⟩

/-- `[±c]` or `[±d]`. -/
def single (f : Fin 2) (p : Bool) : RawStar σ := ⟨1, fun _ => ray f p⟩

/-- `Φ = [+c, +d] + [−c]`. -/
def Φ : RawConstellation σ := RawConstellation.ofList [pair true, single 0 false]

/-- The test `Φ′ = [−c, −d]`. -/
def Φ' : RawConstellation σ := RawConstellation.ofList [pair false]

/-- `Ψ = [+d]`, which presents `Ex(Φ)` (`execution_presentationEquivalent`). -/
def Ψ : RawConstellation σ := RawConstellation.ofList [single 1 true]

/-- Every colour, with either polarity: here `c` and `d`. -/
def S : Bool → Nat → Prop := fun _ _ => True

/-- `{±c}`. -/
def Sc : Bool → Nat → Prop := fun _ f => f = 0

/-- `{±d}`. -/
def Sd : Bool → Nat → Prop := fun _ f => f = 1

/-! ## Rays and links -/

/-- A colour applied to nothing has a selected colour exactly when its colour and
polarity are selected. -/
theorem hasSelectedColour_ray {B : Bool → Nat → Prop} (f : Fin 2) (p : Bool) :
    HasSelectedColour B (ray f p) ↔ B p f.val :=
  ⟨fun h => h.elim id fun ⟨i, _⟩ => Fin.elim0 i, Or.inl⟩

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Two of these rays are dual exactly when they are one selected colour with opposite
polarities.** -/
theorem dual_ray_iff {B : Bool → Nat → Prop} {f g : Fin 2} {p q : Bool} :
    Dual B (ray f p) (ray g q) ↔ B p f.val ∧ B q g.val ∧ f = g ∧ p = !q := by
  constructor
  · rintro ⟨hf, hg, θ, hθ⟩
    have hh := congrArg headOf hθ
    change some (Head.colour p f.val (colourable_fin f)) =
      some (Head.colour (!q) g.val (colourable_fin g)) at hh
    injection hh with hh
    injection hh with hp hfg
    exact ⟨(hasSelectedColour_ray f p).mp hf, (hasSelectedColour_ray g q).mp hg, Fin.ext hfg, hp⟩
  · rintro ⟨hf, hg, rfl, rfl⟩
    exact ⟨Or.inl hf, Or.inl hg, fun _ => .var 0,
      congrArg (Term.app (.colour (!q) f.val (colourable_fin f))) (funext fun i => Fin.elim0 i)⟩

/-- **A term with a selected colour is one of these rays**: no symbol has an argument. -/
theorem eq_ray_of_hasSelectedColour {B : Bool → Nat → Prop} :
    ∀ {t : Term σ}, HasSelectedColour B t → ∃ f p, t = ray f p
  | .var _, h => h.elim
  | .app (.plain _) _, ⟨i, _⟩ => Fin.elim0 i
  | .app (.colour p f hf) args, _ => by
      have hlt : f < 2 := by
        rcases hf with h | h <;> omega
      refine ⟨⟨f, hlt⟩, p, ?_⟩
      exact congrArg (Term.app (.colour p f hf)) (funext fun i => Fin.elim0 i)

/-- **Linked rays have one colour-erased term**, in any constellation over `σ`: one colour,
with no argument. -/
theorem equalLinked (R : RawConstellation σ) (B : Bool → Nat → Prop) : R.EqualLinked B := by
  intro i j s s' hd
  obtain ⟨f, p, hf⟩ := eq_ray_of_hasSelectedColour hd.1
  obtain ⟨g, q, hg⟩ := eq_ray_of_hasSelectedColour hd.2.1
  rw [hf, hg] at hd ⊢
  obtain ⟨-, -, rfl, -⟩ := dual_ray_iff.mp hd
  rfl

/-- **So links rename**, by the identity, in any constellation over `σ`; every diagram over it
is then correct (#199, `RawConstellation.RenamingLinked.diagramsCorrect`). -/
theorem renamingLinked (R : RawConstellation σ) (B : Bool → Nat → Prop) : R.RenamingLinked B :=
  @RawConstellation.EqualLinked.renamingLinked _ _ _ (@equalLinked R B)

/-- These rays have no variable. -/
theorem ray_noVar (f : Fin 2) (p : Bool) (x : Nat) : ¬ (ray f p).HasVar x :=
  fun ⟨i, _⟩ => Fin.elim0 i

/-- The ray at a star and a position. -/
def rayAt {R : RawConstellation σ} {i : Nat} {s : RawStar σ} (hs : R i = some s) (j : Nat)
    (hj : j < s.1) : IndexedRay R i :=
  ⟨s.1, s.2, hs, ⟨j, hj⟩⟩

/-- A ray at a known star is one of its rays, at its position. -/
theorem value_of_found {R : RawConstellation σ} {i : Nat} {s : RawStar σ} (hs : R i = some s)
    (r : IndexedRay R i) : ∃ h : r.index.val < s.1, r.value = s.2 ⟨r.index.val, h⟩ := by
  have hc : r.count = s.1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have h : r.index.val < s.1 := hc ▸ r.index.isLt
  exact ⟨h, IndexedRay.value_eq_of_position r (rayAt hs r.index.val h) rfl⟩

/-- The rays of `[±c, ±d]`: the colour `c` at `0` and `d` at `1`. -/
theorem pair_value {R : RawConstellation σ} {i : Nat} {p : Bool} (hs : R i = some (pair p))
    (r : IndexedRay R i) :
    (r.index.val = 0 ∧ r.value = ray 0 p) ∨ (r.index.val = 1 ∧ r.value = ray 1 p) := by
  obtain ⟨h, hv⟩ := value_of_found hs r
  have h2 : r.index.val < 2 := h
  rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h0 | h1
  · exact .inl ⟨h0, hv.trans (congrArg (ray · p) (Fin.ext h0))⟩
  · exact .inr ⟨h1, hv.trans (congrArg (ray · p) (Fin.ext h1))⟩

/-- The ray of `[±c]` or `[±d]`. -/
theorem single_value {R : RawConstellation σ} {i : Nat} {f : Fin 2} {p : Bool}
    (hs : R i = some (single f p)) (r : IndexedRay R i) : r.index.val = 0 ∧ r.value = ray f p := by
  obtain ⟨h, hv⟩ := value_of_found hs r
  have h1 : r.index.val < 1 := h
  exact ⟨by omega, hv⟩

/-- **A star with one ray has at most one ray for any selection.** -/
theorem atMostOneSelected_single {R : RawConstellation σ} {B : Bool → Nat → Prop} {i : Nat}
    {f : Fin 2} {p : Bool} (hs : R i = some (single f p)) : R.AtMostOneSelected B i :=
  fun r s _ _ => ((single_value hs r).1).trans ((single_value hs s).1).symm

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- A diagram whose links share no end is ray-injective. -/
private theorem rayInjective_of_ends {Ψ₀ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ₀ A)
    (h : ∀ e f, (δ.diagram.presentation.leftPort e = δ.diagram.presentation.leftPort f ∨
      δ.diagram.presentation.leftPort e = δ.diagram.presentation.rightPort f ∨
      δ.diagram.presentation.rightPort e = δ.diagram.presentation.leftPort f ∨
      δ.diagram.presentation.rightPort e = δ.diagram.presentation.rightPort f) → e = f) :
    DiagramRayInjective δ := by
  intro p e f he hf
  apply h
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Or.inl (he.trans hf.symm)
  · exact Or.inr (Or.inl (he.trans hf.symm))
  · exact Or.inr (Or.inr (Or.inl (he.trans hf.symm)))
  · exact Or.inr (Or.inr (Or.inr (he.trans hf.symm)))

/-! ## One link between two stars -/

section OneLink

/-- One edge between two vertices. -/
def pairGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source _ := 0
  target _ := 1

/-- **A link from the star at `0` to the star at `1`, as a diagram**: each star once. -/
def linkDiagram {R : RawConstellation σ} (h0 : (R 0).isSome) (h1 : (R 1).isSome)
    (d : DependencyEdge R S) (hs : d.source = 0) (ht : d.target = 1) : PresentedDiagram R S where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin2_cases v with rfl | rfl
            · exact h0
            · exact h1
          edge := fun _ => d
          preservesSource := fun _ => hs
          preservesTarget := fun _ => ht } }
  connected := ⟨Nat.zero_lt_two, fun u v => by
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := ⟨fun _ h => Nat.zero_ne_one (congrArg (fun q => q.vertex.val) h),
    fun e f hef => absurd (Fin.ext (by
      have he := e.isLt
      have hf := f.isLt
      change e.val < 1 at he
      change f.val < 1 at hf
      omega)) hef⟩

variable {R : RawConstellation σ} {h0 : (R 0).isSome} {h1 : (R 1).isSome}
  {d : DependencyEdge R S} {hs : d.source = 0} {ht : d.target = 1}

/-- **A one-link diagram is ray-injective**: it has one link. -/
theorem linkDiagram_rayInjective :
    DiagramRayInjective (presentedDiagramOver (linkDiagram h0 h1 d hs ht)) :=
  fun _ e f _ _ => Fin.ext (by
    have he := e.isLt
    have hf := f.isLt
    change e.val < 1 at he
    change f.val < 1 at hf
    omega)

/-- **A one-link diagram is saturated** (#185's criterion) when every link of `R` joins the
two rays its link joins: the only linkable ports are then the ends of its link. -/
theorem linkDiagram_saturated {a b : Nat}
    (hends : ∀ d' : DependencyEdge R S,
      (d'.source = 0 ∧ d'.left.index.val = a ∧ d'.target = 1 ∧ d'.right.index.val = b) ∨
        (d'.source = 1 ∧ d'.left.index.val = b ∧ d'.target = 0 ∧ d'.right.index.val = a))
    (ha : d.left.index.val = a) (hb : d.right.index.val = b) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (linkDiagram h0 h1 d hs ht)),
      linkDiagram_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d', hd, hk⟩
  apply hfree
  have hv : cond out d'.source d'.target = v.val := hd
  have hk' : cond out d'.left.index.val d'.right.index.val = k := hk
  rcases hends d' with ⟨hs', hl, ht', hr⟩ | ⟨hs', hl, ht', hr⟩ <;> cases out <;>
    simp only [cond] at hv hk'
  · obtain rfl : v = ⟨1, Nat.one_lt_two⟩ := Fin.ext (show v.val = 1 by omega)
    exact ⟨⟨0, Nat.zero_lt_one⟩,
      Or.inr (congrArg (RayPort.mk _) (show d.right.index.val = k by omega))⟩
  · obtain rfl : v = ⟨0, Nat.zero_lt_two⟩ := Fin.ext (show v.val = 0 by omega)
    exact ⟨⟨0, Nat.zero_lt_one⟩,
      Or.inl (congrArg (RayPort.mk _) (show d.left.index.val = k by omega))⟩
  · obtain rfl : v = ⟨0, Nat.zero_lt_two⟩ := Fin.ext (show v.val = 0 by omega)
    exact ⟨⟨0, Nat.zero_lt_one⟩,
      Or.inl (congrArg (RayPort.mk _) (show d.left.index.val = k by omega))⟩
  · obtain rfl : v = ⟨1, Nat.one_lt_two⟩ := Fin.ext (show v.val = 1 by omega)
    exact ⟨⟨0, Nat.zero_lt_one⟩,
      Or.inr (congrArg (RayPort.mk _) (show d.right.index.val = k by omega))⟩

end OneLink

/-- **A constellation with one class executes to the one star of its entry**, up to
presentation, multiplicities included. -/
theorem presentationEquivalent_ofList_of_class
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R : RawConstellation σ} {A : Bool → Nat → Prop}
    {D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A} (hD : ∀ d, d = D)
    {s : RawStar σ} (hs : rayInjectiveExecution hMGU D = Quotient.mk _ s) :
    (rayInjectiveExecutionRaw hMGU R A).PresentationEquivalent (RawConstellation.ofList [s]) := by
  have h := rayInjectiveExecutionRaw_presentationEquivalent_of hMGU (code := fun _ => 0)
    (fun d d' _ => (hD d).trans (hD d').symm) (star := fun _ => s) fun d => by rw [hD d, hs]
  have hfam : RawConstellation.ofFamily
      (fun _ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A => 0)
      (fun _ => s) = RawConstellation.ofList [s] := by
    funext k
    unfold RawConstellation.ofFamily
    by_cases hk : k = 0
    · subst hk
      rw [dite_eq_left ⟨D, rfl⟩]
      rfl
    · rw [dite_eq_right (fun ⟨_, h⟩ => hk h.symm)]
      exact (List.getElem?_eq_none (by simp; omega)).symm
  rw [hfam] at h
  exact h

/-! ## `Φ ⊎ Φ′`: a correct saturated class for every even cycle -/

section Cycle

/-- `Φ ⊎ Φ′`: `[+c, +d]` at `0` and `[−c]` at `2` from `Φ`, and `[−c, −d]` at `1` from
`Φ′`. -/
abbrev union : RawConstellation σ := Φ.disjointUnion Φ'

theorem union_zero : union 0 = some (pair true) := rfl

theorem union_one : union 1 = some (pair false) := rfl

theorem union_two : union 2 = some (single 0 false) := rfl

/-- The link of the colour `f` from `[+c, +d]` to `[−c, −d]`, for every colour. -/
def cycleLink (f : Fin 2) : DependencyEdge union S where
  source := 0
  target := 1
  left := rayAt union_zero f.val f.isLt
  right := rayAt union_one f.val f.isLt
  dual := dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩

/-- The link of `+c` from `[+c, +d]` to the `[−c]` of `Φ`, for every colour. -/
def sharedLink : DependencyEdge union S where
  source := 0
  target := 2
  left := rayAt union_zero 0 (by decide)
  right := rayAt union_two 0 Nat.zero_lt_one
  dual := dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩

/-- Two vertices joined by two edges. -/
def cycleGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source _ := 0
  target _ := 1

/-- **The 2-cycle**: `[+c, +d]` once and `[−c, −d]` once, linked through both rays, by `c`
(the edge `0`) and by `d` (the edge `1`). -/
def cycleDiagram : PresentedDiagram union S where
  presentation :=
    { graph := cycleGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by rcases fin2_cases v with rfl | rfl <;> rfl
          edge := fun e => cycleLink e
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨by decide, fun u v => by
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := ⟨by decide, by decide⟩

/-- **The 2-cycle is ray-injective**: its two links share no end. -/
theorem cycle_rayInjective : DiagramRayInjective (presentedDiagramOver cycleDiagram) :=
  rayInjective_of_ends _ (by decide)

/-- **The 2-cycle is correct**: linked rays have one colour-erased term (`equalLinked`). -/
theorem cycle_correct : (presentedDiagramOver cycleDiagram).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect (@renamingLinked union S) cycleDiagram

/-- The rays of `[+c, +d]` and `[−c, −d]` are at the positions `0` and `1`. -/
private theorem cycle_position {v : Fin 2} (r : IndexedRay union v.val) : r.index.val < 2 := by
  rcases fin2_cases v with rfl | rfl
  · exact (value_of_found union_zero r).1
  · exact (value_of_found union_one r).1

/-- **Each port of the 2-cycle is at a link.** -/
private theorem cycle_portIncident (v : Fin 2) {k : Nat} (hk : k < 2) :
    PortIncident (presentedDiagramOver cycleDiagram) ⟨v, k⟩ := by
  rcases fin2_cases v with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨⟨0, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by decide⟩, Or.inr rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inr rfl⟩

/-- **The 2-cycle is closed**: every ray of its two stars is linked. -/
theorem cycle_closed : DiagramClosed (presentedDiagramOver cycleDiagram) := by
  rintro ⟨⟨v, k⟩, havail, hfree⟩
  obtain ⟨r, hr⟩ := (presentedDiagramOver cycleDiagram).rawRayAtAvailablePort ⟨v, k⟩ havail
  have hk : r.index.val = k := hr
  exact hfree (cycle_portIncident v (hk ▸ cycle_position r))

/-- **The 2-cycle is saturated** (#185's criterion): every port is at a link, so no free
port is linkable. -/
theorem cycle_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver cycleDiagram),
      cycle_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw union) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, hd, hk⟩
  apply hfree
  have hlt : k < 2 := by
    have hk' : cond out d.left.index.val d.right.index.val = k := hk
    rw [← hk']
    cases out
    · exact cycle_position (d.right.castOcc hd)
    · exact cycle_position (d.left.castOcc hd)
  exact cycle_portIncident v hlt

/-- The link by `c`. -/
def cycleEdge : Fin cycleDiagram.presentation.graph.edgeCount := ⟨0, by decide⟩

/-- **The link by `c` lies on a cycle**: the link by `d` joins its two ends. -/
theorem cycle_onCycle : cycleDiagram.presentation.graph.OnCycle cycleEdge :=
  .step ⟨1, by decide⟩ (by decide) (Or.inl ⟨rfl, rfl⟩) (.refl _)

/-- The class of the cover of the 2-cycle with `k + 1` levels: a cycle through `k + 1`
copies of each star, linked alternately by `c` and `d`. -/
abbrev cycleCover (k : Nat) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw union) S :=
  RayInjectiveCorrectSaturatedDiagram.cyclicCover (presentedDiagramOver cycleDiagram)
    cycle_rayInjective cycle_saturated cycle_correct cycleEdge cycle_onCycle k

/-- **The covers are pairwise different classes**: an isomorphism keeps the number of
vertices. -/
theorem cycleCover_injective : Function.Injective cycleCover :=
  RayInjectiveCorrectSaturatedDiagram.cyclicCover_injective _ _ _ _ _ _

/-- **Each cover is closed**: a port of a cover is free exactly when its base port in the
2-cycle is, and the 2-cycle has none. -/
theorem cycleCover_closed (k : Nat) :
    DiagramClosed ((presentedDiagramOver cycleDiagram).cyclicCover cycleEdge cycle_onCycle k) :=
  fun ⟨p, hp⟩ => cycle_closed ⟨_,
    ((presentedDiagramOver cycleDiagram).cyclicCover_freePort_iff cycleEdge cycle_onCycle k p).mp
      hp⟩

/-- **`Φ ⊎ Φ′` has infinitely many correct saturated classes**, every colour selected: the
covers of the 2-cycle lie in no list. -/
theorem union_not_finiteClasses : ¬ union.FiniteClasses S :=
  RawConstellation.not_finiteClasses_of_onCycle (presentedDiagramOver cycleDiagram)
    cycle_rayInjective cycle_saturated cycle_correct cycleEdge cycle_onCycle

/-- **The ray `+c` of `Φ` is shared**: in `Φ ⊎ Φ′`, it can be linked both to the `[−c]` of
`Φ` (at `2`) and to the `[−c, −d]` of `Φ′` (at `1`). Read as printed, thesis §64.7 counts
such a ray as shared; §64.7 itself is not formalised. -/
theorem shared_ray :
    (∃ d : DependencyEdge union S, d.source = 0 ∧ d.left.index.val = 0 ∧ d.target = 2) ∧
      ∃ d : DependencyEdge union S, d.source = 0 ∧ d.left.index.val = 0 ∧ d.target = 1 :=
  ⟨⟨sharedLink, rfl, rfl, rfl⟩, ⟨cycleLink 0, rfl, rfl, rfl⟩⟩

end Cycle

/-! ## `Ex(Φ)`: one class, whose entry is `[+d]` -/

section Execution

theorem Φ_zero : Φ 0 = some (pair true) := rfl

theorem Φ_one : Φ 1 = some (single 0 false) := rfl

theorem Φ_none {i : Nat} (hi : 2 ≤ i) : Φ i = none :=
  List.getElem?_eq_none (by simp; omega)

/-- **The rays of `Φ`**: `+c` and `+d` at `0`, and `−c` at `1`. -/
theorem Φ_ray {i : Nat} (r : IndexedRay Φ i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = ray 0 true) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = ray 1 true) ∨
        (i = 1 ∧ r.index.val = 0 ∧ r.value = ray 0 false) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · rcases pair_value Φ_zero r with ⟨h, hv⟩ | ⟨h, hv⟩
    · exact .inl ⟨rfl, h, hv⟩
    · exact .inr (.inl ⟨rfl, h, hv⟩)
  · exact .inr (.inr ⟨rfl, single_value Φ_one r⟩)
  · have hf := r.found
    rw [Φ_none hi] at hf
    cases hf

/-- **Bounded support**: the stars are at `0` and `1`. -/
theorem Φ_supportBelow : Φ.SupportBelow 2 := fun i hi =>
  Nat.lt_of_not_le fun h => absurd hi (by rw [Φ_none h]; decide)

/-- **`{±c}` and every colour give the same links on `Φ`**: `Φ` has no `−d`. -/
theorem Φ_sameLinks : Φ.SameLinks Sc S := by
  intro i j r s
  rcases Φ_ray r with ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases Φ_ray s with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;>
    rw [hr, hs, dual_ray_iff, dual_ray_iff] <;> simp [Sc, S]

/-- **Every ray of `Φ` with a colour in `{±c}` has one partner**: `+c` and `−c`. -/
theorem Φ_uniquePartners : Φ.UniquePartners Sc := by
  intro i r hsel
  rcases Φ_ray r with ⟨rfl, -, hr⟩ | ⟨rfl, -, hr⟩ | ⟨rfl, -, hr⟩
  · refine ⟨1, rayAt Φ_one 0 Nat.zero_lt_one, ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [hr] at hd'
      rcases Φ_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;> rw [hs] at hd' <;>
        obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd'
      · exact absurd hp (by decide)
      · exact absurd hf (by decide)
      · exact ⟨rfl, h⟩
  · rw [hr] at hsel
    exact absurd ((hasSelectedColour_ray _ _).mp hsel) (by decide : ¬ ((1 : Fin 2).val = 0))
  · refine ⟨0, rayAt Φ_zero 0 (by decide), ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [hr] at hd'
      rcases Φ_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;> rw [hs] at hd' <;>
        obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd'
      · exact ⟨rfl, h⟩
      · exact absurd hf (by decide)
      · exact absurd hp (by decide)

/-- **Every link of `Φ` for `{±c}` has an end at `[−c]`**, which has one ray. -/
theorem Φ_leaf (d : DependencyEdge Φ Sc) :
    Φ.AtMostOneSelected Sc d.source ∨ Φ.AtMostOneSelected Sc d.target := by
  have hd := d.dual
  rcases Φ_ray d.left with ⟨hl, -, hlv⟩ | ⟨hl, -, hlv⟩ | ⟨hl, -, hlv⟩ <;>
    rcases Φ_ray d.right with ⟨hr, -, hrv⟩ | ⟨hr, -, hrv⟩ | ⟨hr, -, hrv⟩ <;>
    rw [hlv, hrv] at hd <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hf (by decide)
    | exact .inr (by rw [hr]; exact atMostOneSelected_single Φ_one)
    | exact .inl (by rw [hl]; exact atMostOneSelected_single Φ_one)

/-- **`Φ` has one correct saturated class for `{±c}`**: its one component is a tree (#207's
criterion), and `[+c, +d]` reaches `[−c]`. -/
theorem Φ_singleClass_Sc : Φ.SingleClass Sc := by
  refine Φ.singleClass_of_reach Φ_supportBelow Φ_uniquePartners (@renamingLinked Φ Sc)
    (fun o => (Φ_uniquePartners.dependencyAcyclic Φ_leaf).treeComponent 2 o.val) ⟨0, rfl⟩ ?_
  rintro ⟨j, hj⟩
  rcases (by have := Φ_supportBelow j hj; omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact .refl
  · exact .tail .refl ⟨rayAt Φ_zero 0 (by decide), rayAt Φ_one 0 Nat.zero_lt_one,
      dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **So it has one for every colour**: the classes for the two selections correspond. -/
theorem Φ_singleClass : Φ.SingleClass S :=
  RawConstellation.SingleClass.of_classBijection
    (RayInjectiveCorrectSaturatedDiagram.reselectBijection Φ_sameLinks) Φ_singleClass_Sc

/-- `+c` of `[+c, +d]` linked to `[−c]`, for every colour. -/
def pairLink : DependencyEdge Φ S where
  source := 0
  target := 1
  left := rayAt Φ_zero 0 (by decide)
  right := rayAt Φ_one 0 Nat.zero_lt_one
  dual := dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩

/-- **`[+c, +d]` linked to `[−c]` by `c`**, as a diagram. -/
def pairDiagram : PresentedDiagram Φ S := linkDiagram rfl rfl pairLink rfl rfl

theorem pair_rayInjective : DiagramRayInjective (presentedDiagramOver pairDiagram) :=
  linkDiagram_rayInjective

/-- **The pair is correct** (`equalLinked`). -/
theorem pair_correct : (presentedDiagramOver pairDiagram).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect (@renamingLinked Φ S) pairDiagram

/-- **A link of `Φ` for every colour joins `+c` and `−c`**, in either orientation. -/
theorem Φ_link_ends (d : DependencyEdge Φ S) :
    (d.source = 0 ∧ d.left.index.val = 0 ∧ d.target = 1 ∧ d.right.index.val = 0) ∨
      (d.source = 1 ∧ d.left.index.val = 0 ∧ d.target = 0 ∧ d.right.index.val = 0) := by
  have hd := d.dual
  rcases Φ_ray d.left with ⟨hl, hl', hlv⟩ | ⟨hl, hl', hlv⟩ | ⟨hl, hl', hlv⟩ <;>
    rcases Φ_ray d.right with ⟨hr, hr', hrv⟩ | ⟨hr, hr', hrv⟩ | ⟨hr, hr', hrv⟩ <;>
    rw [hlv, hrv] at hd <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hf (by decide)
    | exact .inl ⟨hl, hl', hr, hr'⟩
    | exact .inr ⟨hl, hl', hr, hr'⟩

/-- **The pair is saturated** (#185's criterion): the only linkable ports are `+c` and `−c`,
which are linked, and `+d` has no partner. -/
theorem pair_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver pairDiagram),
      pair_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φ) S) :=
  linkDiagram_saturated Φ_link_ends rfl rfl

/-- `+d` of `[+c, +d]`. -/
def portD : RayPort (presentedDiagramOver pairDiagram).diagram.presentation.graph :=
  ⟨⟨0, by decide⟩, 1⟩

/-- **The pair's one free port is `+d`.** -/
theorem pair_freePort_iff
    (p : RayPort (presentedDiagramOver pairDiagram).diagram.presentation.graph) :
    FreePort (presentedDiagramOver pairDiagram) p ↔ p = portD := by
  constructor
  · rintro ⟨havail, hfree⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver pairDiagram).rawRayAtAvailablePort p havail
    obtain ⟨v, k⟩ := p
    have hk : r.index.val = k := hr
    rcases Φ_ray r with ⟨hi, h0, -⟩ | ⟨hi, h1, -⟩ | ⟨hi, h0, -⟩
    · obtain rfl : v = ⟨0, by decide⟩ := Fin.ext hi
      obtain rfl : k = 0 := hk ▸ h0
      exact (hfree ⟨⟨0, by decide⟩, Or.inl rfl⟩).elim
    · obtain rfl : v = ⟨0, by decide⟩ := Fin.ext hi
      obtain rfl : k = 1 := hk ▸ h1
      rfl
    · obtain rfl : v = ⟨1, by decide⟩ := Fin.ext hi
      obtain rfl : k = 0 := hk ▸ h0
      exact (hfree ⟨⟨0, by decide⟩, Or.inr rfl⟩).elim
  · rintro rfl
    refine ⟨portAvailable_of_ray _ _ (rayAt Φ_zero 1 (by decide)) rfl, ?_⟩
    rintro ⟨e, h⟩
    revert h
    revert e
    decide

/-- The pair's free ports, in order: `+d`. -/
def pairOrder :
    IndexBijection (Fin 1) {p // FreePort (presentedDiagramOver pairDiagram) p} where
  forward _ := ⟨portD, (pair_freePort_iff _).mpr rfl⟩
  backward _ := 0
  leftInv i := Fin.ext (by have := i.isLt; omega)
  rightInv p := Subtype.ext ((pair_freePort_iff p.val).mp p.property).symm

/-- **The class of `[+c, +d]` linked to `[−c]`**, for every colour. -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver pairDiagram), pair_rayInjective⟩, pair_saturated,
    pair_correct⟩

/-- **Every correct saturated class of `Φ` is the pair's.** -/
theorem Φ_class_eq (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S) :
    d = pairClass := by
  obtain ⟨d₀, hd₀⟩ := Φ_singleClass
  exact (hd₀ d).trans (hd₀ pairClass).symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The pair's entry is `[+d]`**: its one free ray, which is ground. -/
theorem pairClass_entry :
    rayInjectiveExecution hMGU pairClass = Quotient.mk _ (single 1 true) :=
  rayInjectiveExecution_ground_eq hMGU (presentedDiagramOver pairDiagram) rfl
    (fun _ => ray 1 true) (fun _ => ray_noVar 1 true) pairOrder fun i =>
      (presentedDiagramOver pairDiagram).freeRayValue_eq (pairOrder.forward i)
        (rayAt Φ_zero 1 (by decide)) rfl

/-- **`Ex(Φ)` has the one entry `[+d]`**, read on sets of entries. -/
theorem execution_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU Φ S s ↔ s = Quotient.mk _ (single 1 true) := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [Φ_class_eq d]
    exact pairClass_entry hMGU
  · rintro rfl
    exact ⟨pairClass, pairClass_entry hMGU⟩

/-- **`Ex(Φ)` is `[+d]`, up to presentation**, multiplicities included: `Φ` has one class,
whose entry is `[+d]`. -/
theorem execution_presentationEquivalent :
    (rayInjectiveExecutionRaw hMGU Φ S).PresentationEquivalent Ψ :=
  presentationEquivalent_ofList_of_class hMGU Φ_class_eq (pairClass_entry hMGU)

end Execution

/-! ## `Ex(Φ) ⊎ Φ′`: one class -/

section Executed

/-- `Ψ ⊎ Φ′`, that is `[+d] + [−c, −d]`: `[+d]` at `0` and `[−c, −d]` at `1`. It presents
`Ex(Φ) ⊎ Φ′`. -/
abbrev unionΨ : RawConstellation σ := Ψ.disjointUnion Φ'

theorem unionΨ_zero : unionΨ 0 = some (single 1 true) := rfl

theorem unionΨ_one : unionΨ 1 = some (pair false) := rfl

theorem unionΨ_none {i : Nat} (hi : 2 ≤ i) : unionΨ i = none := by
  unfold unionΨ RawConstellation.disjointUnion
  split
  · exact List.getElem?_eq_none (by simp; omega)
  · exact List.getElem?_eq_none (by simp; omega)

/-- **The rays of `[+d] + [−c, −d]`**: `+d` at `0`, and `−c` and `−d` at `1`. -/
theorem unionΨ_ray {i : Nat} (r : IndexedRay unionΨ i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = ray 1 true) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = ray 0 false) ∨
        (i = 1 ∧ r.index.val = 1 ∧ r.value = ray 1 false) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · exact .inl ⟨rfl, single_value unionΨ_zero r⟩
  · rcases pair_value unionΨ_one r with ⟨h, hv⟩ | ⟨h, hv⟩
    · exact .inr (.inl ⟨rfl, h, hv⟩)
    · exact .inr (.inr ⟨rfl, h, hv⟩)
  · have hf := r.found
    rw [unionΨ_none hi] at hf
    cases hf

/-- **Bounded support**: the stars are at `0` and `1`. -/
theorem unionΨ_supportBelow : unionΨ.SupportBelow 2 := fun i hi =>
  Nat.lt_of_not_le fun h => absurd hi (by rw [unionΨ_none h]; decide)

/-- **`{±d}` and every colour give the same links on `[+d] + [−c, −d]`**: it has no `+c`. -/
theorem unionΨ_sameLinks : unionΨ.SameLinks Sd S := by
  intro i j r s
  rcases unionΨ_ray r with ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases unionΨ_ray s with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;>
    rw [hr, hs, dual_ray_iff, dual_ray_iff] <;> simp [Sd, S]

/-- **Every ray of `[+d] + [−c, −d]` with a colour in `{±d}` has one partner**: `+d` and
`−d`. -/
theorem unionΨ_uniquePartners : unionΨ.UniquePartners Sd := by
  intro i r hsel
  rcases unionΨ_ray r with ⟨rfl, -, hr⟩ | ⟨rfl, -, hr⟩ | ⟨rfl, -, hr⟩
  · refine ⟨1, rayAt unionΨ_one 1 (by decide), ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [hr] at hd'
      rcases unionΨ_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;>
        rw [hs] at hd' <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd'
      · exact absurd hp (by decide)
      · exact absurd hf (by decide)
      · exact ⟨rfl, h⟩
  · rw [hr] at hsel
    exact absurd ((hasSelectedColour_ray _ _).mp hsel) (by decide : ¬ ((0 : Fin 2).val = 1))
  · refine ⟨0, rayAt unionΨ_zero 0 Nat.zero_lt_one, ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [hr] at hd'
      rcases unionΨ_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;>
        rw [hs] at hd' <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd'
      · exact ⟨rfl, h⟩
      · exact absurd hf (by decide)
      · exact absurd hp (by decide)

/-- **Every link of `[+d] + [−c, −d]` for `{±d}` has an end at `[+d]`**, which has one
ray. -/
theorem unionΨ_leaf (d : DependencyEdge unionΨ Sd) :
    unionΨ.AtMostOneSelected Sd d.source ∨ unionΨ.AtMostOneSelected Sd d.target := by
  have hd := d.dual
  rcases unionΨ_ray d.left with ⟨hl, -, hlv⟩ | ⟨hl, -, hlv⟩ | ⟨hl, -, hlv⟩ <;>
    rcases unionΨ_ray d.right with ⟨hr, -, hrv⟩ | ⟨hr, -, hrv⟩ | ⟨hr, -, hrv⟩ <;>
    rw [hlv, hrv] at hd <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hf (by decide)
    | exact .inl (by rw [hl]; exact atMostOneSelected_single unionΨ_zero)
    | exact .inr (by rw [hr]; exact atMostOneSelected_single unionΨ_zero)

/-- **`[+d] + [−c, −d]` has one correct saturated class for `{±d}`**: its one component is a
tree (#207's criterion), and `[+d]` reaches `[−c, −d]`. -/
theorem unionΨ_singleClass_Sd : unionΨ.SingleClass Sd := by
  refine unionΨ.singleClass_of_reach unionΨ_supportBelow unionΨ_uniquePartners
    (@renamingLinked unionΨ Sd)
    (fun o => (unionΨ_uniquePartners.dependencyAcyclic unionΨ_leaf).treeComponent 2 o.val)
    ⟨0, rfl⟩ ?_
  rintro ⟨j, hj⟩
  rcases (by have := unionΨ_supportBelow j hj; omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact .refl
  · exact .tail .refl ⟨rayAt unionΨ_zero 0 Nat.zero_lt_one, rayAt unionΨ_one 1 (by decide),
      dual_ray_iff.mpr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **So `[+d] ⊎ [−c, −d]` has one correct saturated class for every colour**: the classes
for the two selections correspond. -/
theorem unionΨ_singleClass : unionΨ.SingleClass S :=
  RawConstellation.SingleClass.of_classBijection
    (RayInjectiveCorrectSaturatedDiagram.reselectBijection unionΨ_sameLinks) unionΨ_singleClass_Sd


/-- `+d` of `[+d]` linked to `−d` of `[−c, −d]`, for every colour. -/
def minusLink : DependencyEdge unionΨ S where
  source := 0
  target := 1
  left := rayAt unionΨ_zero 0 Nat.zero_lt_one
  right := rayAt unionΨ_one 1 (by decide)
  dual := dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩

/-- **`[+d]` linked to `[−c, −d]` by `d`**, as a diagram. -/
def minusDiagram : PresentedDiagram unionΨ S := linkDiagram rfl rfl minusLink rfl rfl

theorem minus_rayInjective : DiagramRayInjective (presentedDiagramOver minusDiagram) :=
  linkDiagram_rayInjective

/-- **It is correct** (`equalLinked`). -/
theorem minus_correct : (presentedDiagramOver minusDiagram).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect (@renamingLinked unionΨ S) minusDiagram

/-- **A link of `[+d] + [−c, −d]` for every colour joins `+d` and `−d`**, in either
orientation. -/
theorem unionΨ_link_ends (d : DependencyEdge unionΨ S) :
    (d.source = 0 ∧ d.left.index.val = 0 ∧ d.target = 1 ∧ d.right.index.val = 1) ∨
      (d.source = 1 ∧ d.left.index.val = 1 ∧ d.target = 0 ∧ d.right.index.val = 0) := by
  have hd := d.dual
  rcases unionΨ_ray d.left with ⟨hl, hl', hlv⟩ | ⟨hl, hl', hlv⟩ | ⟨hl, hl', hlv⟩ <;>
    rcases unionΨ_ray d.right with ⟨hr, hr', hrv⟩ | ⟨hr, hr', hrv⟩ | ⟨hr, hr', hrv⟩ <;>
    rw [hlv, hrv] at hd <;> obtain ⟨-, -, hf, hp⟩ := dual_ray_iff.mp hd
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hf (by decide)
    | exact .inl ⟨hl, hl', hr, hr'⟩
    | exact .inr ⟨hl, hl', hr, hr'⟩

/-- **It is saturated** (#185's criterion): the only linkable ports are `+d` and `−d`, which
are linked, and `−c` has no partner. -/
theorem minus_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver minusDiagram),
      minus_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw unionΨ) S) :=
  linkDiagram_saturated unionΨ_link_ends rfl rfl

/-- `−c` of `[−c, −d]`. -/
def portMinusC : RayPort (presentedDiagramOver minusDiagram).diagram.presentation.graph :=
  ⟨⟨1, by decide⟩, 0⟩

/-- **Its one free port is `−c`.** -/
theorem minus_freePort_iff
    (p : RayPort (presentedDiagramOver minusDiagram).diagram.presentation.graph) :
    FreePort (presentedDiagramOver minusDiagram) p ↔ p = portMinusC := by
  constructor
  · rintro ⟨havail, hfree⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver minusDiagram).rawRayAtAvailablePort p havail
    obtain ⟨v, k⟩ := p
    have hk : r.index.val = k := hr
    rcases unionΨ_ray r with ⟨hi, h0, -⟩ | ⟨hi, h0, -⟩ | ⟨hi, h1, -⟩
    · obtain rfl : v = ⟨0, by decide⟩ := Fin.ext hi
      obtain rfl : k = 0 := hk ▸ h0
      exact (hfree ⟨⟨0, by decide⟩, Or.inl rfl⟩).elim
    · obtain rfl : v = ⟨1, by decide⟩ := Fin.ext hi
      obtain rfl : k = 0 := hk ▸ h0
      rfl
    · obtain rfl : v = ⟨1, by decide⟩ := Fin.ext hi
      obtain rfl : k = 1 := hk ▸ h1
      exact (hfree ⟨⟨0, by decide⟩, Or.inr rfl⟩).elim
  · rintro rfl
    refine ⟨portAvailable_of_ray _ _ (rayAt unionΨ_one 0 (by decide)) rfl, ?_⟩
    rintro ⟨e, h⟩
    revert h
    revert e
    decide

/-- Its free ports, in order: `−c`. -/
def minusOrder :
    IndexBijection (Fin 1) {p // FreePort (presentedDiagramOver minusDiagram) p} where
  forward _ := ⟨portMinusC, (minus_freePort_iff _).mpr rfl⟩
  backward _ := 0
  leftInv i := Fin.ext (by have := i.isLt; omega)
  rightInv p := Subtype.ext ((minus_freePort_iff p.val).mp p.property).symm

/-- **The class of `[+d]` linked to `[−c, −d]`**, for every colour. -/
def minusClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw unionΨ) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver minusDiagram), minus_rayInjective⟩, minus_saturated,
    minus_correct⟩

/-- **Every correct saturated class of `[+d] + [−c, −d]` is that one.** -/
theorem unionΨ_class_eq (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw unionΨ) S) :
    d = minusClass := by
  obtain ⟨d₀, hd₀⟩ := unionΨ_singleClass
  exact (hd₀ d).trans (hd₀ minusClass).symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Its entry is `[−c]`**: its one free ray, which is ground. -/
theorem minusClass_entry :
    rayInjectiveExecution hMGU minusClass = Quotient.mk _ (single 0 false) :=
  rayInjectiveExecution_ground_eq hMGU (presentedDiagramOver minusDiagram) rfl
    (fun _ => ray 0 false) (fun _ => ray_noVar 0 false) minusOrder fun i =>
      (presentedDiagramOver minusDiagram).freeRayValue_eq (minusOrder.forward i)
        (rayAt unionΨ_one 0 (by decide)) rfl

/-- **`Ex(Ex(Φ) ⊎ Φ′)` is `[−c]`, up to presentation**, multiplicities included:
`Ex(Φ) ⊎ Φ′` presents `[+d] + [−c, −d]`, whose one class has the entry `[−c]`. -/
theorem executedUnion_presentationEquivalent :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ')
      S).PresentationEquivalent (RawConstellation.ofList [single 0 false]) := by
  obtain ⟨e⟩ := execution_presentationEquivalent hMGU
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := S)
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Φ'))
  obtain ⟨e₂⟩ := presentationEquivalent_ofList_of_class hMGU unionΨ_class_eq
    (minusClass_entry hMGU)
  exact ⟨e₁.trans e₂⟩

end Executed

/-! ## ES2022 Lemma 5.12 fails counting classes -/

section Lemma512

/-- **`Φ` is not orthogonal to `[−c, −d]` for `⊥^fin` counting classes** (thesis §69.4's
reading), every colour selected: `Φ ⊎ Φ′` has infinitely many correct saturated classes. -/
theorem not_orthogonalFinClasses : ¬ OrthogonalFinClasses S Φ Φ' :=
  union_not_finiteClasses

/-- **Nor for `⊥^1` counting classes**: one class would be finitely many. -/
theorem not_orthogonalOneClasses : ¬ OrthogonalOneClasses S Φ Φ' :=
  fun h => union_not_finiteClasses (RawConstellation.SingleClass.finiteClasses h)

/-- **`[+d]` is orthogonal to `[−c, −d]` for `⊥^1` counting classes**: `[+d] ⊎ [−c, −d]` has
exactly one correct saturated class. -/
theorem Ψ_orthogonalOneClasses : OrthogonalOneClasses S Ψ Φ' :=
  unionΨ_singleClass

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`Ex(Φ)` is orthogonal to `[−c, −d]` for `⊥^1` counting classes**, on the ray-injective
execution under `hMGU`: `Ex(Φ)` presents `[+d]`, and equivalent presentations have
corresponding classes. -/
theorem execution_orthogonalOneClasses :
    OrthogonalOneClasses S (rayInjectiveExecutionRaw hMGU Φ S) Φ' := by
  obtain ⟨e⟩ := execution_presentationEquivalent hMGU
  exact RawConstellation.SingleClass.of_presentationEquiv
    (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl Φ')) unionΨ_singleClass

/-- **And for `⊥^fin` counting classes.** -/
theorem execution_orthogonalFinClasses :
    OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU Φ S) Φ' :=
  RawConstellation.SingleClass.finiteClasses (execution_orthogonalOneClasses hMGU)

/-- **The behaviour `{[−c, −d]}^⊥` for `⊥^fin` counting classes**, every colour selected:
the constellations whose union with `[−c, −d]` has finitely many correct saturated
classes. -/
def finClassesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalFinClasses S) (fun Ψ' => Ψ' = Φ')

/-- **The behaviour `{[−c, −d]}^⊥` for `⊥^1` counting classes**: the constellations whose
union with `[−c, −d]` has exactly one correct saturated class. -/
def oneClassesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalOneClasses S) (fun Ψ' => Ψ' = Φ')

/-- **ES2022 Lemma 5.12 fails for `⊥^fin` counting classes**, on the ray-injective execution
under `hMGU`: `{[−c, −d]}^⊥` is a behaviour, and it contains `Ex(Φ)` but not
`Φ = [+c, +d] + [−c]`. -/
theorem finClasses_lemma5_12_fails :
    PreBehaviour.IsBehaviour (OrthogonalFinClasses S) finClassesBehaviour ∧
      ¬ finClassesBehaviour Φ ∧ finClassesBehaviour (rayInjectiveExecutionRaw hMGU Φ S) := by
  refine ⟨⟨_, rfl⟩, fun h => not_orthogonalFinClasses
    ((orthogonalFinClasses_comm S Φ' Φ).mp (h Φ' rfl)), ?_⟩
  rintro _ rfl
  exact (orthogonalFinClasses_comm S _ Φ').mp (execution_orthogonalFinClasses hMGU)

/-- **ES2022 Lemma 5.12 fails for `⊥^1` counting classes**, on the ray-injective execution
under `hMGU`: `{[−c, −d]}^⊥` is a behaviour, and it contains `Ex(Φ)` but not `Φ`. -/
theorem oneClasses_lemma5_12_fails :
    PreBehaviour.IsBehaviour (OrthogonalOneClasses S) oneClassesBehaviour ∧
      ¬ oneClassesBehaviour Φ ∧ oneClassesBehaviour (rayInjectiveExecutionRaw hMGU Φ S) := by
  refine ⟨⟨_, rfl⟩, fun h => not_orthogonalOneClasses
    ((orthogonalOneClasses_comm S Φ' Φ).mp (h Φ' rfl)), ?_⟩
  rintro _ rfl
  exact (orthogonalOneClasses_comm S _ Φ').mp (execution_orthogonalOneClasses hMGU)

end Lemma512

/-! ## On sets of entries, nothing fails -/

section Entries

theorem union_none {i : Nat} (hi : 3 ≤ i) : union i = none := by
  unfold union RawConstellation.disjointUnion
  split
  · exact List.getElem?_eq_none (by simp; omega)
  · exact List.getElem?_eq_none (by simp; omega)

/-- **Every ray of `Φ ⊎ Φ′` can be linked**: those of `[+c, +d]` and `[−c, −d]` to each
other, and that of `[−c]` to `+c`. -/
private theorem union_linkable {i : Nat} (r : IndexedRay union i) :
    ∃ (out : Bool) (d : DependencyEdge union S), cond out d.source d.target = i ∧
      cond out d.left.index.val d.right.index.val = r.index.val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · exact ⟨true, cycleLink ⟨r.index.val, (value_of_found union_zero r).1⟩, rfl, rfl⟩
  · exact ⟨false, cycleLink ⟨r.index.val, (value_of_found union_one r).1⟩, rfl, rfl⟩
  · exact ⟨false, sharedLink, rfl, (single_value union_two r).1.symm⟩
  · have hf := r.found
    rw [union_none hi] at hf
    cases hf

/-- **Every class of `Φ ⊎ Φ′` is closed**: a free port would be linkable, against
saturation. -/
theorem union_closed (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw union) S) :
    DiagramClosed (presentedDiagramOver D.onRaw) := by
  rintro ⟨p, havail, hfree⟩
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  apply hsat p hfree
  obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
  obtain ⟨out, d, hd, hk⟩ := union_linkable r
  exact ⟨out, d, hd, hk.trans hr⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **So every entry of `Ex(Φ ⊎ Φ′)` is `[]`.** -/
theorem union_entry (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw union) S) :
    rayInjectiveExecution hMGU D = UnorderedAlphaStar.empty := by
  have hD : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective (union_closed D) D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  exact (congrArg (rayInjectiveExecution hMGU) hD).trans
    (rayInjectiveExecution_ofClosed hMGU _ _ _ _)

/-- **On sets of entries, `Φ` and `Ex(Φ)` are both orthogonal to `[−c, −d]`**, for `⊥^1`
and `⊥^fin` (ES2022 Def 5.1 read on sets), on the ray-injective execution under `hMGU`:
`Ex(Φ ⊎ Φ′)` has the one entry `[]`, and `Ex(Ex(Φ) ⊎ Φ′)` one entry, from its one class.
So this fixture refutes Lemma 5.12 only counting classes. -/
theorem orthogonal_entries :
    OrthogonalOne hMGU S Φ Φ' ∧ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ' ∧
      OrthogonalFin hMGU S Φ Φ' ∧ OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ' :=
  have hΦ : OrthogonalOne hMGU S Φ Φ' :=
    ⟨UnorderedAlphaStar.empty, fun _ => ⟨fun ⟨D, hD⟩ => hD ▸ union_entry hMGU D,
      fun hs => ⟨cycleCover 0, hs ▸ union_entry hMGU _⟩⟩⟩
  ⟨hΦ, OrthogonalOneClasses.orthogonalOne hMGU S (execution_orthogonalOneClasses hMGU),
    let ⟨s, hs⟩ := hΦ
    ⟨[s], fun s' h => List.mem_singleton.mpr ((hs s').mp h)⟩,
    OrthogonalFinClasses.orthogonalFin hMGU S (execution_orthogonalFinClasses hMGU)⟩

end Entries

end TranscendentalSyntax.SourceStellar.BehavioursClassesExamples
