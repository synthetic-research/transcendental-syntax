import Calibration.PartialContractionExamples
import TranscendentalSyntax.PartialExecutionSets

/-!
# Entries with free output sharing a variable

A calibration of `PartialExecutionEntries` (#188), `PartialExecutionRoundTrip` (#190)
and `PartialExecutionSets` (#191) (#135, gate 5) with free rays that share a
variable through a part for `B`, as #190's review asked. The constellation is
`Φ = [+b(X), c(X)] + [−b(Y), d(Y), +a(W)] + [−a(V), e(V)]`, with `c`, `d` and `e`
plain, `A = {±a}` and `B = {±b}`:
- **The hypotheses hold.** `Φ` is objective (`free_objective`), and the selections
  are closed under `op` and disjoint. `Φ` is separated (`free_separated`): the only
  star with a ray of each colour has `Y` in `−b(Y)` and `W` in `+a(W)`. It is
  normalising for both selections (`free_normalising`), through the path
  `[+b(X), c(X)] — [−b(Y), d(Y), +a(W)] — [−a(V), e(V)]` (`freePresented`), which has
  a vertex at every star (`free_vertex`) and satisfies the hypotheses of the
  contraction (`free_hypotheses`). It is ray-injective, correct by the principal
  solution `Y ↦ X`, `V ↦ W` (`principal`), and saturated, as its free rays are plain
  (`free_saturated`).
- **Its entry is `[c(X), d(X), e(Z)]`** (`free_entry`), computed from that solution.
  The free ports are those of `c(X)`, `d(Y)` and `e(V)` (`freePort_iff`), and the
  output is `[c(X), d(X), e(W)]`, whose first two rays, from different stars, share
  `X` through the `b`-link (`output_equivalent`). The entry is not
  `[c(X), d(Y), e(Z)]` (`sharedStar_ne_unshared`), so it records the sharing.
- **The first stage, computed directly.** For `B` alone, the `B`-pair
  `[+b(X), c(X)] — [−b(Y), d(Y), +a(W)]` (`pairPresented`) is ray-injective, correct
  by its own principal solution `Y ↦ X` (`pairPrincipal`), and saturated, as none of
  its free rays `c(X)`, `d(Y)`, `+a(W)` has a colour in `B` (`pair_saturated`). Its
  entry is `[c(X), d(X), +a(Z)]` (`pair_entry`), not `[c(X), d(Y), +a(Z)]`
  (`pairStar_ne_unshared`): the sharing is already in the star of `Ex_B(Φ)`. That
  star, at the class's occurrence, is this entry up to α and reindexing
  (`executedPair_star`, through `rayInjectiveExecutionRaw_starAt`). Likewise
  `[−a(V), e(V)]` alone is a class for `B` (`singleAEClass`), whose star in
  `Ex_B(Φ)` is `[−a(V), e(V)]` (`executedSingle_star`). None of this goes through
  #188 or #190.
- **The contraction keeps it.** The path's one link, the edge between its parts for
  `B`, is the `a`-link (`free_linkAt`). So its contraction over `Ex_B(Φ)` has an edge
  from the part of the `B`-pair to that of `[−a(V), e(V)]`, at the ports of `+a(W)`
  and `−a(V)` (`contraction_edge`). The contraction numbers the rays of the
  `B`-pair's star of `Ex_B(Φ)` through a chosen isomorphism onto the part and the
  output variant along it (`DiagramOverIsomorphism.outputVariantMap`), and the edge
  ends there at the ray from `+a(W)`. Its class has the entry `[c(X), d(X), e(Z)]`
  too (`contraction_entry`), by #188's equal entries and #190's round trip: the
  shared `X` survives the star of `Ex_B(Φ)` and its expansion.
- **So it is an entry of both orders of execution**, `Ex_B(Ex_A(Φ))` and
  `Ex_A(Ex_B(Φ))` (`shared_entry`), by #191's
  `rayInjectiveExecutionEntries_confluence`.

Not computed here: the stars of the two orders of execution, which depend on chosen
variants and representatives; and the censuses. Of `Ex_B(Φ)`, the stars at the two
classes above are computed, up to α and reindexing, but not that they are all of
its occurrences: by hand, a saturated diagram for `B` uses both `b`-rays or neither,
so those are its only classes, and `Ex_B(Φ)` is `[c(X), d(X), +a(W)] + [−a(V), e(V)]`.
By hand too, every ray with a colour has exactly one partner, so a saturated
ray-injective diagram for `A ∪ B` uses each of them, the path's class is the only
correct saturated class for `A ∪ B`, and `[c(X), d(X), e(Z)]` is the only entry of
`Ex_{A∪B}(Φ)`. Neither census is formalised.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), under
`hMGU`, with `Φ′ = ∅`, in #184's fragment under H1 and H2. Entries are stars up to
α and reindexing (`UnorderedAlphaStar`).
-/

namespace TranscendentalSyntax.SourceStellar.PartialEntriesExamples

open PreExecutionCounterexample PartialContractionExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The constellation -/

/-- `c(t)`, the plain unary symbol `5`. -/
def symC (t : Term σ) : Term σ := .app (.plain 5) (fun _ => t)

/-- `d(t)`, the plain unary symbol `6`. -/
def symD (t : Term σ) : Term σ := .app (.plain 6) (fun _ => t)

/-- `e(t)`, the plain unary symbol `7`. -/
def symE (t : Term σ) : Term σ := .app (.plain 7) (fun _ => t)

/-- `[+b(X), c(X)]`. -/
def starBC : Star σ 2 := fun j => if j.val = 0 then colB true (.var 0) else symC (.var 0)

/-- `[−b(Y), d(Y), +a(W)]`. -/
def starBDA : Star σ 3 := fun j =>
  if j.val = 0 then colB false (.var 0) else if j.val = 1 then symD (.var 0)
  else colA true (.var 1)

/-- `[−a(V), e(V)]`. -/
def starAE : Star σ 2 := fun j => if j.val = 0 then colA false (.var 0) else symE (.var 0)

/-- `Φ = [+b(X), c(X)] + [−b(Y), d(Y), +a(W)] + [−a(V), e(V)]`. -/
def Φfree : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starBC⟩ else if i = 1 then some ⟨3, starBDA⟩
  else if i = 2 then some ⟨2, starAE⟩ else none

/-- The rays of `Φ`: `+b(X)` and `c(X)` at star `0`, `−b(Y)`, `d(Y)` and `+a(W)` at
star `1`, and `−a(V)` and `e(V)` at star `2`. -/
private theorem ray_cases {i : Nat} (r : IndexedRay Φfree i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = colB true (.var 0)) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = symC (.var 0)) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = colB false (.var 0)) ∨
      (i = 1 ∧ r.index.val = 1 ∧ r.value = symD (.var 0)) ∨
      (i = 1 ∧ r.index.val = 2 ∧ r.value = colA true (.var 1)) ∨
      (i = 2 ∧ r.index.val = 0 ∧ r.value = colA false (.var 0)) ∨
      (i = 2 ∧ r.index.val = 1 ∧ r.value = symE (.var 0)) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φfree 0 = some ⟨2, starBC⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φfree 0 :=
      { count := 2, star := starBC, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, hz, ?_⟩
      change starBC ⟨r.index.val, hb⟩ = _
      simp only [starBC, hz]
      rfl
    · refine .inr (.inl ⟨rfl, by omega, ?_⟩)
      change starBC ⟨r.index.val, hb⟩ = _
      simp only [starBC, hz]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φfree 1 = some ⟨3, starBDA⟩ := rfl
      have hc : r.count = 3 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hb : r.index.val < 3 := by omega
      let s : IndexedRay Φfree 1 :=
        { count := 3, star := starBDA, found := hs, index := ⟨r.index.val, hb⟩ }
      rw [IndexedRay.value_eq_of_position r s rfl]
      by_cases hz : r.index.val = 0
      · refine .inr (.inr (.inl ⟨rfl, hz, ?_⟩))
        change starBDA ⟨r.index.val, hb⟩ = _
        simp only [starBDA, hz]
        rfl
      · by_cases h1' : r.index.val = 1
        · refine .inr (.inr (.inr (.inl ⟨rfl, h1', ?_⟩)))
          change starBDA ⟨r.index.val, hb⟩ = _
          simp only [starBDA, h1']
          rfl
        · refine .inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, ?_⟩))))
          change starBDA ⟨r.index.val, hb⟩ = _
          simp only [starBDA, hz, h1']
          rfl
    · by_cases h2 : i = 2
      · subst i
        have hs : Φfree 2 = some ⟨2, starAE⟩ := rfl
        have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hb : r.index.val < 2 := by omega
        let s : IndexedRay Φfree 2 :=
          { count := 2, star := starAE, found := hs, index := ⟨r.index.val, hb⟩ }
        rw [IndexedRay.value_eq_of_position r s rfl]
        by_cases hz : r.index.val = 0
        · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hz, ?_⟩)))))
          change starAE ⟨r.index.val, hb⟩ = _
          simp only [starAE, hz]
          rfl
        · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by omega, ?_⟩)))))
          change starAE ⟨r.index.val, hb⟩ = _
          simp only [starAE, hz]
          rfl
      · have hn : Φfree i = none := by simp [Φfree, h0, h1, h2]
        have hf := r.found
        rw [hn] at hf
        cases hf

/-! ## The hypotheses -/

/-- A plain unary symbol applied to a variable is plain. -/
private theorem plain_sym (f : Nat) (x : Nat) :
    PlainTerm (.app (.plain f) (fun _ => .var x) : Term σ) :=
  PlainTerm.app f _ fun _ => .var x

/-- **`Φ` is objective**: each ray is a colour applied to a variable, or plain. -/
theorem free_objective : Φfree.Objective := by
  intro i r
  rcases ray_cases r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
    ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact .inr ⟨true, 3, Or.inr (Or.inl rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inl (plain_sym 5 0)
  · exact .inr ⟨false, 3, Or.inr (Or.inl rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inl (plain_sym 6 0)
  · exact .inr ⟨true, 2, Or.inl rfl, fun _ => .var 1, rfl, fun _ => .var 1⟩
  · exact .inr ⟨false, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inl (plain_sym 7 0)

/-- A plain ray has no selected colour. -/
private theorem not_selected_sym {S : Bool → Nat → Prop} (f x : Nat) :
    ¬ HasSelectedColour S (.app (.plain f) (fun _ => .var x) : Term σ) := by
  rintro ⟨_, h⟩
  exact h

/-- **`Φ` is separated** (H1): the only star with a ray of each colour is star `1`,
with `Y` in `−b(Y)` and `W` in `+a(W)`. -/
theorem free_separated : Φfree.Separated SA Sb := by
  intro i r s x hA hB hr hs
  rcases ray_cases r with ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ |
    ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ | ⟨rfl, -, hrv⟩ <;> rw [hrv] at hA
  · rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · exact ha
  · exact not_selected_sym 5 0 hA
  · rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · exact ha
  · exact not_selected_sym 6 0 hA
  · rw [hrv] at hr
    obtain ⟨_, hx⟩ := hr
    change 1 = x at hx
    subst hx
    rcases ray_cases s with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, hsv⟩ | ⟨-, -, hsv⟩ |
      ⟨-, -, hsv⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · omega
    · omega
    · rw [hsv] at hs
      obtain ⟨_, hx⟩ := hs
      change 0 = 1 at hx
      omega
    · rw [hsv] at hB
      exact not_selected_sym 6 0 hB
    · rw [hsv] at hB
      rcases hB with hb | ⟨_, hb⟩
      · change 2 = 3 at hb
        omega
      · exact hb
    · omega
    · omega
  · rcases ray_cases s with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ |
      ⟨h, -, -⟩ | ⟨-, -, hsv⟩ | ⟨-, -, hsv⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hsv] at hB
      rcases hB with hb | ⟨_, hb⟩
      · change 2 = 3 at hb
        omega
      · exact hb
    · rw [hsv] at hB
      exact not_selected_sym 7 0 hB
  · exact not_selected_sym 7 0 hA

/-! ## The path -/

/-- `+b(X)`. -/
def posB : IndexedRay Φfree 0 := { count := 2, star := starBC, found := rfl, index := 0 }

/-- `−b(Y)`. -/
def negB : IndexedRay Φfree 1 := { count := 3, star := starBDA, found := rfl, index := 0 }

/-- `+a(W)`. -/
def posA : IndexedRay Φfree 1 := { count := 3, star := starBDA, found := rfl, index := 2 }

/-- `−a(V)`. -/
def negA : IndexedRay Φfree 2 := { count := 2, star := starAE, found := rfl, index := 0 }

/-- The link `+b(X)`, `−b(Y)`. -/
def linkB : DependencyEdge Φfree (fun p f => SA p f ∨ Sb p f) where
  source := 0
  target := 1
  left := posB
  right := negB
  dual := ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => .var 0, rfl⟩

/-- The link `+a(W)`, `−a(V)`. -/
def linkA : DependencyEdge Φfree (fun p f => SA p f ∨ Sb p f) where
  source := 1
  target := 2
  left := posA
  right := negA
  dual := ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩

/-- Edge `0` from vertex `0` to vertex `1`, edge `1` from vertex `1` to vertex `2`. -/
def freeGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun e => if e.val = 0 then 1 else 2

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

private theorem fin_three_cases (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · by_cases h1 : w.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (by show w.val = 2; omega)))

private theorem freeGraph_connected : freeGraph.Connected := by
  have h0 : ∀ v : Fin 3, freeGraph.Walk (0 : Fin 3) v := by
    intro v
    rcases fin_three_cases v with rfl | rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩)
        (.step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _))
  exact ⟨by decide, fun u v => (h0 u).symm.trans (h0 v)⟩

/-- **The path** `[+b(X), c(X)] — [−b(Y), d(Y), +a(W)] — [−a(V), e(V)]` for `A ∪ B`:
vertex `v` at star `v`, the `b`-link as edge `0` and the `a`-link as edge `1`. -/
def freePresented : PresentedDiagram Φfree (fun p f => SA p f ∨ Sb p f) where
  presentation :=
    { graph := freeGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_three_cases v with rfl | rfl | rfl <;> rfl
          edge := fun e => if e.val = 0 then linkB else linkA
          preservesSource := fun e => by
            rcases fin_two_cases e with rfl | rfl <;> rfl
          preservesTarget := fun e => by
            rcases fin_two_cases e with rfl | rfl <;> rfl } }
  connected := freeGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      rcases fin_two_cases e with rfl | rfl <;> decide
    · intro e f hne
      rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne

/-- **The path is ray-injective**: its two edges use four different ports. -/
theorem free_rayInjective : DiagramRayInjective (presentedDiagramOver freePresented) := by
  intro p e f he hf
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
  · rfl
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rfl


private instance : NeZero (presentedDiagramOver freePresented).diagram.presentation.graph.vertexCount :=
  ⟨by decide⟩

private instance : NeZero (presentedDiagramOver freePresented).diagram.presentation.graph.edgeCount :=
  ⟨by decide⟩

/-! ## Its principal solution -/

/-- The equation of the `b`-link is `b(X₀) = b(Y₁)`. -/
private theorem satisfied_b (η : Fin 3 → Nat → ScopedTerm σ (Fin 3)) :
    ScopedEquation.Satisfied η
        ((presentedDiagramOver freePresented).underlyingEquation (0 : Fin 2)) ↔
      η 0 0 = η 1 0 := by
  constructor
  · intro h
    exact congrFun (eq_of_heq (ScopedTerm.app.inj h).2) (0 : Fin 1)
  · intro h
    change ScopedTerm.app (.plain 3) (fun _ => η 0 0) = ScopedTerm.app (.plain 3) (fun _ => η 1 0)
    rw [h]

/-- The equation of the `a`-link is `a(W₁) = a(V₂)`. -/
private theorem satisfied_a (η : Fin 3 → Nat → ScopedTerm σ (Fin 3)) :
    ScopedEquation.Satisfied η
        ((presentedDiagramOver freePresented).underlyingEquation (1 : Fin 2)) ↔
      η 1 1 = η 2 0 := by
  constructor
  · intro h
    exact congrFun (eq_of_heq (ScopedTerm.app.inj h).2) (0 : Fin 1)
  · intro h
    change ScopedTerm.app (.plain 2) (fun _ => η 1 1) = ScopedTerm.app (.plain 2) (fun _ => η 2 0)
    rw [h]

/-- The unifier `Y₁ ↦ X₀`, `V₂ ↦ W₁`, every other variable kept. -/
def unifier : Fin 3 → Nat → ScopedTerm σ (Fin 3) := fun v x =>
  if v.val = 1 ∧ x = 0 then .var 0 0 else if v.val = 2 ∧ x = 0 then .var 1 1 else .var v x

/-- **`Y₁ ↦ X₀`, `V₂ ↦ W₁` is a principal solution**: every solution identifies `X₀`
with `Y₁` and `W₁` with `V₂`, and so factors through it. -/
def principal : (presentedDiagramOver freePresented).PrincipalProblemSolution where
  substitution := unifier
  solves := fun e => by
    rcases fin_two_cases e with rfl | rfl
    · exact (satisfied_b unifier).mpr rfl
    · exact (satisfied_a unifier).mpr rfl
  principal := by
    intro η hη
    have hb := (satisfied_b η).mp (hη 0)
    have ha := (satisfied_a η).mp (hη 1)
    refine ⟨η, fun v x => ?_⟩
    rcases fin_three_cases v with rfl | rfl | rfl
    · rfl
    · by_cases hx : x = 0
      · subst hx
        exact hb.symm
      · change η 1 x = ScopedTerm.subst η
          (if (1 : Fin 3).val = 1 ∧ x = 0 then .var 0 0
            else if (1 : Fin 3).val = 2 ∧ x = 0 then .var 1 1 else .var 1 x)
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hx)]
        rfl
    · by_cases hx : x = 0
      · subst hx
        exact ha.symm
      · change η 2 x = ScopedTerm.subst η
          (if (2 : Fin 3).val = 1 ∧ x = 0 then .var 0 0
            else if (2 : Fin 3).val = 2 ∧ x = 0 then .var 1 1 else .var 2 x)
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hx),
          ite_eq_right_iff.mpr (fun h => absurd h.2 hx)]
        rfl

/-- **The path is correct.** -/
theorem free_correct : (presentedDiagramOver freePresented).correct2022 :=
  ⟨principal.substitution, principal.solves⟩

/-! ## Its free rays -/

/-- The ports of `c(X)`, `d(Y)` and `e(V)`. -/
def FreeKind (p : RayPort (presentedDiagramOver freePresented).diagram.presentation.graph) : Prop :=
  p = ⟨0, 1⟩ ∨ p = ⟨1, 1⟩ ∨ p = ⟨2, 1⟩

/-- Every ray of `Φ` at a vertex of the path is at a port that an edge uses, or is
`c(X)`, `d(Y)` or `e(V)`, with no selected colour. -/
private theorem incident_or_free {i : Nat} (r : IndexedRay Φfree i) (v : Fin 3)
    (hv : i = v.val) :
    PortIncident (presentedDiagramOver freePresented) ⟨v, r.index.val⟩ ∨
      (FreeKind ⟨v, r.index.val⟩ ∧
        ∀ S : Bool → Nat → Prop, ¬ HasSelectedColour S r.value) := by
  rcases ray_cases r with ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ |
    ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ <;> rw [hk]
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(0 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact .inr ⟨.inl rfl, fun S => hr ▸ not_selected_sym 5 0⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(0 : Fin 2), Or.inr rfl⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact .inr ⟨.inr (.inl rfl), fun S => hr ▸ not_selected_sym 6 0⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(1 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 2 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(1 : Fin 2), Or.inr rfl⟩
  · obtain rfl : v = 2 := Fin.ext (hv.symm.trans h)
    exact .inr ⟨.inr (.inr rfl), fun S => hr ▸ not_selected_sym 7 0⟩

/-- **The path is saturated**: its free rays are plain, so no free port can be
linked (`rayInjectiveSaturated_of_not_linkable`). -/
theorem free_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver freePresented),
      free_rayInjective⟩ :
        RayInjectiveDiagram (quotientOfRaw Φfree) (fun p f => SA p f ∨ Sb p f)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hinc ⟨out, d, hd, hk⟩
  cases out with
  | true =>
      have hk' : d.left.index.val = k := hk
      rw [← hk'] at hinc
      rcases incident_or_free d.left v hd with h | ⟨-, h⟩
      · exact hinc h
      · exact h _ d.dual.1
  | false =>
      have hk' : d.right.index.val = k := hk
      rw [← hk'] at hinc
      rcases incident_or_free d.right v hd with h | ⟨-, h⟩
      · exact hinc h
      · exact h _ d.dual.2.1

/-- **The path satisfies the hypotheses of the contraction**, for `A = {±a}` and
`B = {±b}`. -/
theorem free_hypotheses : ContractionHypotheses (A := SA) (B := Sb) freePresented where
  rayInjective := free_rayInjective
  correct := free_correct
  saturated := free_saturated
  objective := free_objective
  opClosedA := fun _ _ h => h
  opClosedB := fun _ _ h => h
  disjoint := fun _ f ha hb => by
    change f = 2 at ha
    change f = 3 at hb
    omega

/-- **The path has a vertex at every star**: vertex `v` is at star `v`. -/
theorem free_vertex (o : Φfree.Occurrence) :
    ∃ v, freePresented.presentation.map.vertex v = o.val := by
  have ho := o.property
  have hlt : o.val < 3 := by
    by_cases h0 : o.val = 0
    · omega
    by_cases h1 : o.val = 1
    · omega
    by_cases h2 : o.val = 2
    · omega
    have hn : Φfree o.val = none := by simp [Φfree, h0, h1, h2]
    rw [hn] at ho
    cases ho
  exact ⟨⟨o.val, hlt⟩, rfl⟩

/-- **`Φ` is normalising for both selections** (H2), through the path's parts. -/
theorem free_normalising : Φfree.Normalising SA ∧ Φfree.Normalising Sb :=
  ⟨RawConstellation.Normalising.of_contractionHypotheses_swap free_hypotheses free_vertex,
    RawConstellation.Normalising.of_contractionHypotheses free_hypotheses free_vertex⟩

/-! ## Its entry -/

/-- **The free ports are those of `c(X)`, `d(Y)` and `e(V)`.** -/
theorem freePort_iff (p : RayPort (presentedDiagramOver freePresented).diagram.presentation.graph) :
    FreePort (presentedDiagramOver freePresented) p ↔ FreeKind p := by
  constructor
  · rintro ⟨hp, hinc⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver freePresented).rawRayAtAvailablePort p hp
    rcases incident_or_free r p.vertex rfl with h | ⟨h, -⟩
    · rw [hr] at h
      exact absurd h hinc
    · rw [hr] at h
      exact h
  · have hnot : ∀ q, (∀ e : Fin 2,
        (presentedDiagramOver freePresented).diagram.presentation.leftPort e ≠ q ∧
          (presentedDiagramOver freePresented).diagram.presentation.rightPort e ≠ q) →
        ¬ PortIncident (presentedDiagramOver freePresented) q := by
      rintro q hq ⟨e, he | he⟩
      · exact (hq e).1 he
      · exact (hq e).2 he
    rintro (rfl | rfl | rfl)
    · refine ⟨⟨alphaClassOfRaw (⟨2, starBC⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (1 : Nat) < 2
        decide
      · intro e
        rcases fin_two_cases e with rfl | rfl <;> decide
    · refine ⟨⟨alphaClassOfRaw (⟨3, starBDA⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (1 : Nat) < 3
        decide
      · intro e
        rcases fin_two_cases e with rfl | rfl <;> decide
    · refine ⟨⟨alphaClassOfRaw (⟨2, starAE⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (1 : Nat) < 2
        decide
      · intro e
        rcases fin_two_cases e with rfl | rfl <;> decide

/-- `c(X)`, free at vertex `0`. -/
def freeC : (presentedDiagramOver freePresented).FreeRayWitness where
  port := ⟨0, 1⟩
  ray := { count := 2, star := starBC, found := rfl, index := 1 }
  position_eq := rfl
  free := (freePort_iff _).mpr (.inl rfl)

/-- `d(Y)`, free at vertex `1`. -/
def freeD : (presentedDiagramOver freePresented).FreeRayWitness where
  port := ⟨1, 1⟩
  ray := { count := 3, star := starBDA, found := rfl, index := 1 }
  position_eq := rfl
  free := (freePort_iff _).mpr (.inr (.inl rfl))

/-- `e(V)`, free at vertex `2`. -/
def freeE : (presentedDiagramOver freePresented).FreeRayWitness where
  port := ⟨2, 1⟩
  ray := { count := 2, star := starAE, found := rfl, index := 1 }
  position_eq := rfl
  free := (freePort_iff _).mpr (.inr (.inr rfl))

/-- `c(X)` actualises to `c(X₀)`. -/
private theorem output_C (p : {p // FreePort (presentedDiagramOver freePresented) p})
    (hp : p.val = ⟨0, 1⟩) :
    principal.actualisation p = .app (.plain 5) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨0, 1⟩ at hp
  subst hp
  exact principal.actualisation_witness freeC

/-- `d(Y)` actualises to `d(X₀)`: the `b`-link sends `Y₁` to `X₀`. -/
private theorem output_D (p : {p // FreePort (presentedDiagramOver freePresented) p})
    (hp : p.val = ⟨1, 1⟩) :
    principal.actualisation p = .app (.plain 6) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨1, 1⟩ at hp
  subst hp
  exact principal.actualisation_witness freeD

/-- `e(V)` actualises to `e(W₁)`: the `a`-link sends `V₂` to `W₁`. -/
private theorem output_E (p : {p // FreePort (presentedDiagramOver freePresented) p})
    (hp : p.val = ⟨2, 1⟩) :
    principal.actualisation p = .app (.plain 7) (fun _ => .var 1 1) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨2, 1⟩ at hp
  subst hp
  exact principal.actualisation_witness freeE

/-- The free ports, one at each vertex. -/
def portBijection :
    IndexBijection {p // FreePort (presentedDiagramOver freePresented) p} (Fin 3) where
  forward := fun p => p.val.vertex
  backward := fun k => ⟨⟨k, 1⟩, (freePort_iff _).mpr (by
    rcases fin_three_cases k with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl))⟩
  leftInv := by
    rintro ⟨q, hq⟩
    rcases (freePort_iff q).mp hq with rfl | rfl | rfl <;> rfl
  rightInv := fun _ => rfl

/-- `[c(X), d(X), e(Z)]` in one scope: `X` is variable `0` and `Z` variable `1`. -/
def sharedOutput : Fin 3 → ScopedTerm σ (Fin 1) := fun k =>
  if k.val = 0 then .app (.plain 5) (fun _ => .var 0 0)
  else if k.val = 1 then .app (.plain 6) (fun _ => .var 0 0)
  else .app (.plain 7) (fun _ => .var 0 1)

/-- **The path's output is `[c(X), d(X), e(Z)]`**, up to mutual instances: `X₀` goes
to `X` and `W₁` to `Z`, and back. -/
theorem output_equivalent : OutputEquivalent principal.actualisation sharedOutput := by
  refine ⟨portBijection, ⟨fun v _ => if v.val = 1 then .var 0 1 else .var 0 0, fun p => ?_⟩,
    ⟨fun _ x => if x = 1 then .var 1 1 else .var 0 0, fun k => ?_⟩⟩
  · obtain ⟨q, hq⟩ := p
    rcases (freePort_iff q).mp hq with rfl | rfl | rfl
    · rw [output_C ⟨_, hq⟩ rfl]
      rfl
    · rw [output_D ⟨_, hq⟩ rfl]
      rfl
    · rw [output_E ⟨_, hq⟩ rfl]
      rfl
  · rcases fin_three_cases k with rfl | rfl | rfl
    · rw [output_C (portBijection.backward 0) rfl]
      rfl
    · rw [output_D (portBijection.backward 1) rfl]
      rfl
    · rw [output_E (portBijection.backward 2) rfl]
      rfl

/-- The path's class. -/
def freeClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φfree) (fun p f => SA p f ∨ Sb p f) :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver freePresented), free_rayInjective⟩, free_saturated,
    free_correct⟩

/-- The star `[c(X), d(X), e(Z)]`: `c(X)` and `d(X)` share `X`. -/
def sharedStar : RawStar σ :=
  ⟨3, fun j => if j.val = 0 then symC (.var 0) else if j.val = 1 then symD (.var 0)
    else symE (.var 1)⟩

/-- The star `[c(X), d(Y), e(Z)]`, which shares no variable. -/
def unsharedStar : RawStar σ :=
  ⟨3, fun j => if j.val = 0 then symC (.var 0) else if j.val = 1 then symD (.var 1)
    else symE (.var 2)⟩

/-- Reifying `sharedOutput` gives `sharedStar`. -/
private theorem sharedOutput_star :
    outputRawStar (IndexBijection.identity (Fin 3)) (ScopeCode.forFin 1) sharedOutput =
      sharedStar :=
  congrArg (Sigma.mk 3) (funext fun j => by
    rcases fin_three_cases j with rfl | rfl | rfl <;> rfl)

/-- **The entry of the path's class is `[c(X), d(X), e(Z)]`**, up to α and
reindexing, whatever hypothesis supplies the principal unifiers. -/
theorem free_entry : rayInjectiveExecution hMGU freeClass = Quotient.mk _ sharedStar := by
  rw [rayInjectiveExecution_eq hMGU (d := freeClass)
    ⟨presentedDiagramOver freePresented, rfl, principal⟩]
  apply Quotient.sound
  have h := output_equivalent.variant.outputRawStar_variant
    (presentedDiagramOver freePresented).freePortOrder (IndexBijection.identity (Fin 3))
    (ScopeCode.forFin _) (ScopeCode.forFin 1)
  rw [sharedOutput_star] at h
  exact h

/-- In `[c(X), d(Y), e(Z)]`, the only ray with head `c` is ray `0`, and so on. -/
private theorem unshared_head {f x : Nat} {k : Fin 3}
    (h : (.app (.plain f) (fun _ => .var x) : Term σ) = unsharedStar.2 k) :
    (f = 5 ∧ k = 0 ∧ x = 0) ∨ (f = 6 ∧ k = 1 ∧ x = 1) ∨ (f = 7 ∧ k = 2 ∧ x = 2) := by
  rcases fin_three_cases k with rfl | rfl | rfl
  · change Term.app (.plain f) _ = Term.app (.plain 5) (fun _ => .var 0) at h
    injection h with hh hargs
    injection hh with hf
    subst hf
    have hx := congrFun (eq_of_heq hargs) (0 : Fin 1)
    injection hx with hx
    exact .inl ⟨rfl, rfl, hx⟩
  · change Term.app (.plain f) _ = Term.app (.plain 6) (fun _ => .var 1) at h
    injection h with hh hargs
    injection hh with hf
    subst hf
    have hx := congrFun (eq_of_heq hargs) (0 : Fin 1)
    injection hx with hx
    exact .inr (.inl ⟨rfl, rfl, hx⟩)
  · change Term.app (.plain f) _ = Term.app (.plain 7) (fun _ => .var 2) at h
    injection h with hh hargs
    injection hh with hf
    subst hf
    have hx := congrFun (eq_of_heq hargs) (0 : Fin 1)
    injection hx with hx
    exact .inr (.inr ⟨rfl, rfl, hx⟩)

/-- **The entry shares a variable**: `[c(X), d(X), e(Z)]` is not `[c(X), d(Y), e(Z)]`
up to α and reindexing. A renaming sends `c(X)` to `c(X)` and `d(X)` to `d(Y)`, so `X`
to `X` and to `Y`. -/
theorem sharedStar_ne_unshared :
    (Quotient.mk _ sharedStar : UnorderedAlphaStar σ) ≠ Quotient.mk _ unsharedStar := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ (0 : Fin 3)
  have h1 := hρ (1 : Fin 3)
  change Term.app (.plain 5) (fun _ => .var (ρ.forward 0)) =
    unsharedStar.2 (π.forward (0 : Fin 3)) at h0
  change Term.app (.plain 6) (fun _ => .var (ρ.forward 0)) =
    unsharedStar.2 (π.forward (1 : Fin 3)) at h1
  rcases unshared_head h0 with ⟨-, -, hx⟩ | ⟨h5, -, -⟩ | ⟨h5, -, -⟩
  · rcases unshared_head h1 with ⟨h6, -, -⟩ | ⟨-, -, hy⟩ | ⟨h6, -, -⟩
    · omega
    · omega
    · omega
  · omega
  · omega

/-! ## The first stage, computed directly -/

/-- The link `+b(X)`, `−b(Y)`, for `B` alone. -/
def linkBOnly : DependencyEdge Φfree Sb where
  source := 0
  target := 1
  left := posB
  right := negB
  dual := ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- One edge, from vertex `0` to vertex `1`. -/
def pairGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem fin_one_eq (e : Fin 1) : e = 0 := Fin.ext (by have := e.isLt; omega)

private theorem pairGraph_connected : pairGraph.Connected := by
  have h0 : ∀ v : Fin 2, pairGraph.Walk (0 : Fin 2) v := by
    intro v
    rcases fin_two_cases v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (h0 u).symm.trans (h0 v)⟩

/-- **The `B`-pair** `[+b(X), c(X)] — [−b(Y), d(Y), +a(W)]`, for `B` alone: vertex `v`
at star `v`, and the `b`-link as its one edge. -/
def pairPresented : PresentedDiagram Φfree Sb where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_two_cases v with rfl | rfl <;> rfl
          edge := fun _ => linkBOnly
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := pairGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      obtain rfl := fin_one_eq e
      decide
    · intro e f hne
      exact absurd ((fin_one_eq e).trans (fin_one_eq f).symm) hne

/-- **The `B`-pair is ray-injective**: it has one edge. -/
theorem pair_rayInjective : DiagramRayInjective (presentedDiagramOver pairPresented) :=
  fun _ e f _ _ => (fin_one_eq e).trans (fin_one_eq f).symm

private instance : NeZero (presentedDiagramOver pairPresented).diagram.presentation.graph.vertexCount :=
  ⟨by decide⟩

private instance : NeZero (presentedDiagramOver pairPresented).diagram.presentation.graph.edgeCount :=
  ⟨by decide⟩

/-- The equation of the `b`-link is `b(X₀) = b(Y₁)`. -/
private theorem pair_satisfied (η : Fin 2 → Nat → ScopedTerm σ (Fin 2)) :
    ScopedEquation.Satisfied η
        ((presentedDiagramOver pairPresented).underlyingEquation (0 : Fin 1)) ↔
      η 0 0 = η 1 0 := by
  constructor
  · intro h
    exact congrFun (eq_of_heq (ScopedTerm.app.inj h).2) (0 : Fin 1)
  · intro h
    change ScopedTerm.app (.plain 3) (fun _ => η 0 0) = ScopedTerm.app (.plain 3) (fun _ => η 1 0)
    rw [h]

/-- The unifier `Y₁ ↦ X₀`, every other variable kept. -/
def pairUnifier : Fin 2 → Nat → ScopedTerm σ (Fin 2) := fun v x =>
  if v.val = 1 ∧ x = 0 then .var 0 0 else .var v x

/-- **`Y₁ ↦ X₀` is a principal solution of the `B`-pair**: every solution identifies
`X₀` with `Y₁`, and so factors through it. -/
def pairPrincipal : (presentedDiagramOver pairPresented).PrincipalProblemSolution where
  substitution := pairUnifier
  solves := fun e => by
    obtain rfl := fin_one_eq e
    exact (pair_satisfied pairUnifier).mpr rfl
  principal := by
    intro η hη
    have hb := (pair_satisfied η).mp (hη 0)
    refine ⟨η, fun v x => ?_⟩
    rcases fin_two_cases v with rfl | rfl
    · rfl
    · by_cases hx : x = 0
      · subst hx
        exact hb.symm
      · change η 1 x = ScopedTerm.subst η
          (if (1 : Fin 2).val = 1 ∧ x = 0 then .var 0 0 else .var 1 x)
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hx)]
        rfl

/-- **The `B`-pair is correct.** -/
theorem pair_correct : (presentedDiagramOver pairPresented).correct2022 :=
  ⟨pairPrincipal.substitution, pairPrincipal.solves⟩

/-- The ports of `c(X)`, `d(Y)` and `+a(W)`. -/
def PairFreeKind (p : RayPort (presentedDiagramOver pairPresented).diagram.presentation.graph) :
    Prop :=
  p = ⟨0, 1⟩ ∨ p = ⟨1, 1⟩ ∨ p = ⟨1, 2⟩

/-- Every ray of `Φ` at a vertex of the `B`-pair is at the port of its edge, or is
`c(X)`, `d(Y)` or `+a(W)`, with no colour in `B`. -/
private theorem pair_incident_or_free {i : Nat} (r : IndexedRay Φfree i) (v : Fin 2)
    (hv : i = v.val) :
    PortIncident (presentedDiagramOver pairPresented) ⟨v, r.index.val⟩ ∨
      (PairFreeKind ⟨v, r.index.val⟩ ∧ ¬ HasSelectedColour Sb r.value) := by
  have hlt := v.isLt
  change v.val < 2 at hlt
  rcases ray_cases r with ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ |
    ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ | ⟨h, hk, hr⟩ <;> rw [hk]
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(0 : Fin 1), Or.inl rfl⟩
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact .inr ⟨.inl rfl, hr ▸ not_selected_sym 5 0⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact .inl ⟨(0 : Fin 1), Or.inr rfl⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact .inr ⟨.inr (.inl rfl), hr ▸ not_selected_sym 6 0⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    refine .inr ⟨.inr (.inr rfl), ?_⟩
    rw [hr]
    rintro (hb | ⟨_, hb⟩)
    · change (2 : Nat) = 3 at hb
      omega
    · exact hb
  · omega
  · omega

/-- **The `B`-pair is saturated for `B`**: its free rays have no colour in `B`, so no
free port can be linked (`rayInjectiveSaturated_of_not_linkable`). -/
theorem pair_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver pairPresented),
      pair_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φfree) Sb) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hinc ⟨out, d, hd, hk⟩
  cases out with
  | true =>
      have hk' : d.left.index.val = k := hk
      rw [← hk'] at hinc
      rcases pair_incident_or_free d.left v hd with h | ⟨-, h⟩
      · exact hinc h
      · exact h d.dual.1
  | false =>
      have hk' : d.right.index.val = k := hk
      rw [← hk'] at hinc
      rcases pair_incident_or_free d.right v hd with h | ⟨-, h⟩
      · exact hinc h
      · exact h d.dual.2.1

/-- The `B`-pair's class, a star of `Ex_B(Φ)`. -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φfree) Sb :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver pairPresented), pair_rayInjective⟩, pair_saturated,
    pair_correct⟩

/-- **The free ports of the `B`-pair are those of `c(X)`, `d(Y)` and `+a(W)`.** -/
theorem pairFreePort_iff
    (p : RayPort (presentedDiagramOver pairPresented).diagram.presentation.graph) :
    FreePort (presentedDiagramOver pairPresented) p ↔ PairFreeKind p := by
  constructor
  · rintro ⟨hp, hinc⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver pairPresented).rawRayAtAvailablePort p hp
    rcases pair_incident_or_free r p.vertex rfl with h | ⟨h, -⟩
    · rw [hr] at h
      exact absurd h hinc
    · rw [hr] at h
      exact h
  · have hnot : ∀ q, (∀ e : Fin 1,
        (presentedDiagramOver pairPresented).diagram.presentation.leftPort e ≠ q ∧
          (presentedDiagramOver pairPresented).diagram.presentation.rightPort e ≠ q) →
        ¬ PortIncident (presentedDiagramOver pairPresented) q := by
      rintro q hq ⟨e, he | he⟩
      · exact (hq e).1 he
      · exact (hq e).2 he
    rintro (rfl | rfl | rfl)
    · refine ⟨⟨alphaClassOfRaw (⟨2, starBC⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (1 : Nat) < 2
        decide
      · intro e
        obtain rfl := fin_one_eq e
        decide
    · refine ⟨⟨alphaClassOfRaw (⟨3, starBDA⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (1 : Nat) < 3
        decide
      · intro e
        obtain rfl := fin_one_eq e
        decide
    · refine ⟨⟨alphaClassOfRaw (⟨3, starBDA⟩ : RawStar σ), rfl, ?_⟩, hnot _ ?_⟩
      · change (2 : Nat) < 3
        decide
      · intro e
        obtain rfl := fin_one_eq e
        decide

/-- `c(X)`, free at vertex `0` of the `B`-pair. -/
def pairFreeC : (presentedDiagramOver pairPresented).FreeRayWitness where
  port := ⟨0, 1⟩
  ray := { count := 2, star := starBC, found := rfl, index := 1 }
  position_eq := rfl
  free := (pairFreePort_iff _).mpr (.inl rfl)

/-- `d(Y)`, free at vertex `1` of the `B`-pair. -/
def pairFreeD : (presentedDiagramOver pairPresented).FreeRayWitness where
  port := ⟨1, 1⟩
  ray := { count := 3, star := starBDA, found := rfl, index := 1 }
  position_eq := rfl
  free := (pairFreePort_iff _).mpr (.inr (.inl rfl))

/-- `+a(W)`, free at vertex `1` of the `B`-pair. -/
def pairFreeA : (presentedDiagramOver pairPresented).FreeRayWitness where
  port := ⟨1, 2⟩
  ray := { count := 3, star := starBDA, found := rfl, index := 2 }
  position_eq := rfl
  free := (pairFreePort_iff _).mpr (.inr (.inr rfl))

/-- `c(X)` actualises to `c(X₀)`. -/
private theorem pair_output_C (p : {p // FreePort (presentedDiagramOver pairPresented) p})
    (hp : p.val = ⟨0, 1⟩) :
    pairPrincipal.actualisation p = .app (.plain 5) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨0, 1⟩ at hp
  subst hp
  exact pairPrincipal.actualisation_witness pairFreeC

/-- `d(Y)` actualises to `d(X₀)`: the `b`-link sends `Y₁` to `X₀`. -/
private theorem pair_output_D (p : {p // FreePort (presentedDiagramOver pairPresented) p})
    (hp : p.val = ⟨1, 1⟩) :
    pairPrincipal.actualisation p = .app (.plain 6) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨1, 1⟩ at hp
  subst hp
  exact pairPrincipal.actualisation_witness pairFreeD

/-- `+a(W)` actualises to `+a(W₁)`. -/
private theorem pair_output_A (p : {p // FreePort (presentedDiagramOver pairPresented) p})
    (hp : p.val = ⟨1, 2⟩) :
    pairPrincipal.actualisation p = .app (.colour true 2 (Or.inl rfl)) (fun _ => .var 1 1) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨1, 2⟩ at hp
  subst hp
  exact pairPrincipal.actualisation_witness pairFreeA

/-- The free ports of the `B`-pair: `c(X)` first, then `d(Y)`, then `+a(W)`. -/
def pairPort (k : Fin 3) : RayPort (presentedDiagramOver pairPresented).diagram.presentation.graph :=
  if k.val = 0 then ⟨0, 1⟩ else if k.val = 1 then ⟨1, 1⟩ else ⟨1, 2⟩

/-- The free ports of the `B`-pair, numbered by `pairPort`. -/
def pairPortBijection :
    IndexBijection {p // FreePort (presentedDiagramOver pairPresented) p} (Fin 3) where
  forward := fun p => if p.val = ⟨0, 1⟩ then 0 else if p.val = ⟨1, 1⟩ then 1 else 2
  backward := fun k => ⟨pairPort k, (pairFreePort_iff _).mpr (by
    rcases fin_three_cases k with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl))⟩
  leftInv := by
    rintro ⟨q, hq⟩
    rcases (pairFreePort_iff q).mp hq with rfl | rfl | rfl <;> rfl
  rightInv := fun k => by
    rcases fin_three_cases k with rfl | rfl | rfl <;> rfl

/-- `[c(X), d(X), +a(Z)]` in one scope: `X` is variable `0` and `Z` variable `1`. -/
def pairOutput : Fin 3 → ScopedTerm σ (Fin 1) := fun k =>
  if k.val = 0 then .app (.plain 5) (fun _ => .var 0 0)
  else if k.val = 1 then .app (.plain 6) (fun _ => .var 0 0)
  else .app (.colour true 2 (Or.inl rfl)) (fun _ => .var 0 1)

/-- **The `B`-pair's output is `[c(X), d(X), +a(Z)]`**, up to mutual instances: `X₀`
goes to `X` and `W₁` to `Z`, and back. -/
theorem pair_output_equivalent : OutputEquivalent pairPrincipal.actualisation pairOutput := by
  refine ⟨pairPortBijection, ⟨fun v _ => if v.val = 1 then .var 0 1 else .var 0 0, fun p => ?_⟩,
    ⟨fun _ x => if x = 1 then .var 1 1 else .var 0 0, fun k => ?_⟩⟩
  · obtain ⟨q, hq⟩ := p
    rcases (pairFreePort_iff q).mp hq with rfl | rfl | rfl
    · rw [pair_output_C ⟨_, hq⟩ rfl]
      rfl
    · rw [pair_output_D ⟨_, hq⟩ rfl]
      rfl
    · rw [pair_output_A ⟨_, hq⟩ rfl]
      rfl
  · rcases fin_three_cases k with rfl | rfl | rfl
    · rw [pair_output_C (pairPortBijection.backward 0) rfl]
      rfl
    · rw [pair_output_D (pairPortBijection.backward 1) rfl]
      rfl
    · rw [pair_output_A (pairPortBijection.backward 2) rfl]
      rfl

/-- The star `[c(X), d(X), +a(Z)]`: `c(X)` and `d(X)` share `X`. -/
def pairStar : RawStar σ :=
  ⟨3, fun j => if j.val = 0 then symC (.var 0) else if j.val = 1 then symD (.var 0)
    else colA true (.var 1)⟩

/-- The star `[c(X), d(Y), +a(Z)]`, which shares no variable. -/
def pairUnsharedStar : RawStar σ :=
  ⟨3, fun j => if j.val = 0 then symC (.var 0) else if j.val = 1 then symD (.var 1)
    else colA true (.var 2)⟩

/-- Reifying `pairOutput` gives `pairStar`. -/
private theorem pairOutput_star :
    outputRawStar (IndexBijection.identity (Fin 3)) (ScopeCode.forFin 1) pairOutput = pairStar :=
  congrArg (Sigma.mk 3) (funext fun j => by
    rcases fin_three_cases j with rfl | rfl | rfl <;> rfl)

/-- **The entry of the `B`-pair's class is `[c(X), d(X), +a(Z)]`**, up to α and
reindexing, whatever hypothesis supplies the principal unifiers: the `b`-link's
`Y ↦ X` already makes `c` and `d` share `X`. -/
theorem pair_entry : rayInjectiveExecution hMGU pairClass = Quotient.mk _ pairStar := by
  rw [rayInjectiveExecution_eq hMGU (d := pairClass)
    ⟨presentedDiagramOver pairPresented, rfl, pairPrincipal⟩]
  apply Quotient.sound
  have h := pair_output_equivalent.variant.outputRawStar_variant
    (presentedDiagramOver pairPresented).freePortOrder (IndexBijection.identity (Fin 3))
    (ScopeCode.forFin _) (ScopeCode.forFin 1)
  rw [pairOutput_star] at h
  exact h

/-- In `[c(X), d(Y), +a(Z)]`, the only plain ray with head `c` is ray `0`, and so on. -/
private theorem pair_unshared_head {f x : Nat} {k : Fin 3}
    (h : (.app (.plain f) (fun _ => .var x) : Term σ) = pairUnsharedStar.2 k) :
    (f = 5 ∧ k = 0 ∧ x = 0) ∨ (f = 6 ∧ k = 1 ∧ x = 1) := by
  rcases fin_three_cases k with rfl | rfl | rfl
  · change Term.app (.plain f) _ = Term.app (.plain 5) (fun _ => .var 0) at h
    injection h with hh hargs
    injection hh with hf
    subst hf
    have hx := congrFun (eq_of_heq hargs) (0 : Fin 1)
    injection hx with hx
    exact .inl ⟨rfl, rfl, hx⟩
  · change Term.app (.plain f) _ = Term.app (.plain 6) (fun _ => .var 1) at h
    injection h with hh hargs
    injection hh with hf
    subst hf
    have hx := congrFun (eq_of_heq hargs) (0 : Fin 1)
    injection hx with hx
    exact .inr ⟨rfl, rfl, hx⟩
  · change Term.app (.plain f) _ = Term.app (.colour true 2 (Or.inl rfl)) (fun _ => .var 2) at h
    injection h with hh
    cases hh

/-- **The `B`-pair's entry shares a variable**: `[c(X), d(X), +a(Z)]` is not
`[c(X), d(Y), +a(Z)]` up to α and reindexing. A renaming sends `c(X)` to `c(X)` and
`d(X)` to `d(Y)`, so `X` to `X` and to `Y`. -/
theorem pairStar_ne_unshared :
    (Quotient.mk _ pairStar : UnorderedAlphaStar σ) ≠ Quotient.mk _ pairUnsharedStar := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ (0 : Fin 3)
  have h1 := hρ (1 : Fin 3)
  change Term.app (.plain 5) (fun _ => .var (ρ.forward 0)) =
    pairUnsharedStar.2 (π.forward (0 : Fin 3)) at h0
  change Term.app (.plain 6) (fun _ => .var (ρ.forward 0)) =
    pairUnsharedStar.2 (π.forward (1 : Fin 3)) at h1
  rcases pair_unshared_head h0 with ⟨-, -, hx⟩ | ⟨h5, -, -⟩
  · rcases pair_unshared_head h1 with ⟨h6, -, -⟩ | ⟨-, -, hy⟩
    · omega
    · omega
  · omega

/-- **The star of `Ex_B(Φ)` at the `B`-pair's class is `[c(X), d(X), +a(Z)]`**, up to α
and reindexing: the star at an occurrence of the execution is its class's entry
(`rayInjectiveExecutionRaw_starAt`). -/
theorem executedPair_star :
    (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φfree Sb).starAt
        ((rayInjectiveExecutionRaw_occurrences hMGU).backward pairClass)) :
        UnorderedAlphaStar σ) =
      Quotient.mk _ pairStar :=
  (rayInjectiveExecutionRaw_starAt hMGU _).trans
    ((congrArg (rayInjectiveExecution hMGU)
      ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv pairClass)).trans (pair_entry hMGU))

/-- One vertex, no edge. -/
def singleGraph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0

/-- **`[−a(V), e(V)]` alone**, for `B`: neither of its rays has a colour in `B`. -/
def singleAE : PresentedDiagram Φfree Sb where
  presentation :=
    { graph := singleGraph
      map :=
        { vertex := fun _ => 2
          vertexDefined := fun _ => by rfl
          edge := Fin.elim0
          preservesSource := fun e => e.elim0
          preservesTarget := fun e => e.elim0 } }
  connected := ⟨by decide, fun u v => by
    obtain rfl := fin_one_eq u
    obtain rfl := fin_one_eq v
    exact .refl _⟩
  rayLinksSimple := ⟨fun e => e.elim0, fun e => e.elim0⟩

private instance : NeZero (presentedDiagramOver singleAE).diagram.presentation.graph.vertexCount :=
  ⟨by decide⟩

/-- **`[−a(V), e(V)]` alone is ray-injective**: it has no edge. -/
theorem singleAE_rayInjective : DiagramRayInjective (presentedDiagramOver singleAE) :=
  fun _ e => e.elim0

/-- Its principal solution keeps every variable (`ofNoEdges`). -/
def singleAEPrincipal : (presentedDiagramOver singleAE).PrincipalProblemSolution :=
  DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl

/-- **`[−a(V), e(V)]` alone is correct.** -/
theorem singleAE_correct : (presentedDiagramOver singleAE).correct2022 :=
  ⟨singleAEPrincipal.substitution, singleAEPrincipal.solves⟩

/-- The rays of `[−a(V), e(V)]` have no colour in `B`. -/
private theorem starAE_not_selected {i : Nat} (r : IndexedRay Φfree i) (hi : i = 2) :
    ¬ HasSelectedColour Sb r.value := by
  rcases ray_cases r with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ |
    ⟨h, -, -⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hr]
    rintro (hb | ⟨_, hb⟩)
    · change (2 : Nat) = 3 at hb
      omega
    · exact hb
  · exact hr ▸ not_selected_sym 7 0

/-- **`[−a(V), e(V)]` alone is saturated for `B`**: no ray of it can be linked for `B`
(`rayInjectiveSaturated_of_not_linkable`). -/
theorem singleAE_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver singleAE),
      singleAE_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φfree) Sb) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ - ⟨out, d, hd, -⟩
  cases out with
  | true => exact starAE_not_selected d.left hd d.dual.1
  | false => exact starAE_not_selected d.right hd d.dual.2.1

/-- The class of `[−a(V), e(V)]` alone, a star of `Ex_B(Φ)`. -/
def singleAEClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φfree) Sb :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver singleAE), singleAE_rayInjective⟩,
    singleAE_saturated, singleAE_correct⟩

/-- **Its free ports are its two rays.** -/
theorem singleAEFreePort_iff
    (p : RayPort (presentedDiagramOver singleAE).diagram.presentation.graph) :
    FreePort (presentedDiagramOver singleAE) p ↔ p = ⟨0, 0⟩ ∨ p = ⟨0, 1⟩ := by
  constructor
  · rintro ⟨⟨s, hs, hlt⟩, -⟩
    obtain ⟨v, k⟩ := p
    obtain rfl := fin_one_eq v
    have hs' : some (alphaClassOfRaw (⟨2, starAE⟩ : RawStar σ)) = some s := hs
    obtain rfl := Option.some.inj hs'
    change k < 2 at hlt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · have hnot : ∀ q, ¬ PortIncident (presentedDiagramOver singleAE) q :=
      fun _ ⟨e, _⟩ => e.elim0
    rintro (rfl | rfl)
    · exact ⟨⟨alphaClassOfRaw (⟨2, starAE⟩ : RawStar σ), rfl, by
        change (0 : Nat) < 2
        decide⟩, hnot _⟩
    · exact ⟨⟨alphaClassOfRaw (⟨2, starAE⟩ : RawStar σ), rfl, by
        change (1 : Nat) < 2
        decide⟩, hnot _⟩

/-- `−a(V)`, free in `[−a(V), e(V)]` alone. -/
def singleFreeA : (presentedDiagramOver singleAE).FreeRayWitness where
  port := ⟨0, 0⟩
  ray := { count := 2, star := starAE, found := rfl, index := 0 }
  position_eq := rfl
  free := (singleAEFreePort_iff _).mpr (.inl rfl)

/-- `e(V)`, free in `[−a(V), e(V)]` alone. -/
def singleFreeE : (presentedDiagramOver singleAE).FreeRayWitness where
  port := ⟨0, 1⟩
  ray := { count := 2, star := starAE, found := rfl, index := 1 }
  position_eq := rfl
  free := (singleAEFreePort_iff _).mpr (.inr rfl)

/-- `−a(V)` actualises to itself. -/
private theorem single_output_A (p : {p // FreePort (presentedDiagramOver singleAE) p})
    (hp : p.val = ⟨0, 0⟩) :
    singleAEPrincipal.actualisation p =
      .app (.colour false 2 (Or.inl rfl)) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨0, 0⟩ at hp
  subst hp
  exact (singleAEPrincipal.actualisation_witness singleFreeA).trans
    (DiagramOver.PrincipalProblemSolution.ofNoEdges_actualise _ rfl singleFreeA)

/-- `e(V)` actualises to itself. -/
private theorem single_output_E (p : {p // FreePort (presentedDiagramOver singleAE) p})
    (hp : p.val = ⟨0, 1⟩) :
    singleAEPrincipal.actualisation p = .app (.plain 7) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  change q = ⟨0, 1⟩ at hp
  subst hp
  exact (singleAEPrincipal.actualisation_witness singleFreeE).trans
    (DiagramOver.PrincipalProblemSolution.ofNoEdges_actualise _ rfl singleFreeE)

/-- The free ports of `[−a(V), e(V)]` alone, by position. -/
def singlePortBijection :
    IndexBijection {p // FreePort (presentedDiagramOver singleAE) p} (Fin 2) where
  forward := fun p => if p.val = ⟨0, 0⟩ then 0 else 1
  backward := fun k => ⟨⟨0, k.val⟩, (singleAEFreePort_iff _).mpr (by
    rcases fin_two_cases k with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl)⟩
  leftInv := by
    rintro ⟨q, hq⟩
    rcases (singleAEFreePort_iff q).mp hq with rfl | rfl <;> rfl
  rightInv := fun k => by
    rcases fin_two_cases k with rfl | rfl <;> rfl

/-- `[−a(X), e(X)]` in one scope. -/
def singleOutput : Fin 2 → ScopedTerm σ (Fin 1) := fun k =>
  if k.val = 0 then .app (.colour false 2 (Or.inl rfl)) (fun _ => .var 0 0)
  else .app (.plain 7) (fun _ => .var 0 0)

/-- **Its output is `[−a(V), e(V)]` itself**, up to mutual instances. -/
theorem single_output_equivalent :
    OutputEquivalent singleAEPrincipal.actualisation singleOutput := by
  refine ⟨singlePortBijection, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
    ⟨fun _ x => .var 0 x, fun k => ?_⟩⟩
  · obtain ⟨q, hq⟩ := p
    rcases (singleAEFreePort_iff q).mp hq with rfl | rfl
    · rw [single_output_A ⟨_, hq⟩ rfl]
      rfl
    · rw [single_output_E ⟨_, hq⟩ rfl]
      rfl
  · rcases fin_two_cases k with rfl | rfl
    · rw [single_output_A (singlePortBijection.backward 0) rfl]
      rfl
    · rw [single_output_E (singlePortBijection.backward 1) rfl]
      rfl

/-- Reifying `singleOutput` gives `[−a(V), e(V)]`. -/
private theorem singleOutput_star :
    outputRawStar (IndexBijection.identity (Fin 2)) (ScopeCode.forFin 1) singleOutput =
      ⟨2, starAE⟩ :=
  congrArg (Sigma.mk 2) (funext fun j => by
    rcases fin_two_cases j with rfl | rfl <;> rfl)

/-- **The entry of `[−a(V), e(V)]` alone is `[−a(V), e(V)]`**, up to α and
reindexing. -/
theorem singleAE_entry :
    rayInjectiveExecution hMGU singleAEClass = Quotient.mk _ (⟨2, starAE⟩ : RawStar σ) := by
  rw [rayInjectiveExecution_eq hMGU (d := singleAEClass)
    ⟨presentedDiagramOver singleAE, rfl, singleAEPrincipal⟩]
  apply Quotient.sound
  have h := single_output_equivalent.variant.outputRawStar_variant
    (presentedDiagramOver singleAE).freePortOrder (IndexBijection.identity (Fin 2))
    (ScopeCode.forFin _) (ScopeCode.forFin 1)
  rw [singleOutput_star] at h
  exact h

/-- **So the star of `Ex_B(Φ)` at that class is `[−a(V), e(V)]`**, up to α and
reindexing. -/
theorem executedSingle_star :
    (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φfree Sb).starAt
        ((rayInjectiveExecutionRaw_occurrences hMGU).backward singleAEClass)) :
        UnorderedAlphaStar σ) =
      Quotient.mk _ (⟨2, starAE⟩ : RawStar σ) :=
  (rayInjectiveExecutionRaw_starAt hMGU _).trans
    ((congrArg (rayInjectiveExecution hMGU)
      ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv singleAEClass)).trans
        (singleAE_entry hMGU))

/-! ## The contraction and both orders -/

/-- **The class of the path's contraction over `Ex_B(Φ)` has the same entry,
`[c(X), d(X), e(Z)]`**: the expansion keeps entries (#188), and the expansion of the
contraction is the path (#190). The contraction numbers the ports of its part of
two stars through a chosen isomorphism, and its star of `Ex_B(Φ)`, a variant of
`[c(X), d(X), +a(W)]`, through the output variant along it. -/
theorem contraction_entry :
    rayInjectiveExecution hMGU (presentedClass hMGU (contraction hMGU free_hypotheses)
        (contraction_rayInjective hMGU free_hypotheses) (contraction_correct hMGU free_hypotheses)
        (contraction_saturated hMGU free_hypotheses)) =
      Quotient.mk _ sharedStar :=
  (rayInjectiveExecution_expansion hMGU _ _ _ _
      (expandedDiagram_saturated hMGU _ _ free_objective (fun _ _ h => h) (fun _ _ h => h)
        free_hypotheses.disjoint free_separated.renamesSelected free_normalising.2
        (contraction_saturated hMGU free_hypotheses))).trans
    ((congrArg (rayInjectiveExecution hMGU)
      (Subtype.ext (Subtype.ext (sourceDiagramOf_expandedDiagram_contraction hMGU
        free_hypotheses)))).trans (free_entry hMGU))

/-- The `b`-link is an edge for `B`. -/
private theorem partEdge_b : (presentedDiagramOver freePresented).PartEdge Sb 0 :=
  ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- The `a`-link is not: `+a(W)` has no colour in `B`. -/
private theorem not_partEdge_a : ¬ (presentedDiagramOver freePresented).PartEdge Sb 1 := by
  rintro ⟨h, -, -⟩
  rcases h with h | ⟨_, h⟩
  · change (2 : Nat) = 3 at h
    omega
  · exact h

private theorem links_eq : (presentedDiagramOver freePresented).links Sb = [1] := by
  show FiniteMultigraph.linkList _ _ = _
  unfold FiniteMultigraph.linkList
  rw [show List.finRange (presentedDiagramOver freePresented).diagram.presentation.graph.edgeCount =
    [0, 1] from rfl]
  simp [partEdge_b, not_partEdge_a]

/-- **The one link is the `a`-link**, edge `1`. -/
theorem free_linkAt (j : Fin ((presentedDiagramOver freePresented).links Sb).length) :
    (presentedDiagramOver freePresented).linkAt Sb j = 1 := by
  have h : (presentedDiagramOver freePresented).linkAt Sb j ∈
      (presentedDiagramOver freePresented).links Sb :=
    (((presentedDiagramOver freePresented).linkNumbering Sb).forward j).property
  exact List.mem_singleton.mp
    (Eq.mp (congrArg (fun l => (presentedDiagramOver freePresented).linkAt Sb j ∈ l) links_eq) h)

/-- **The contraction's edge goes from the part of the `B`-pair to that of
`[−a(V), e(V)]`, at the ports of `+a(W)` and `−a(V)`** (`portOrigin_linkEnd`): of the
three rays of the `B`-pair's star of `Ex_B(Φ)`, a variant of `[c(X), d(X), +a(W)]`
whose positions the contraction numbers through a chosen isomorphism, the edge uses
the one from `+a(W)`. -/
theorem contraction_edge (j : Fin ((presentedDiagramOver freePresented).links Sb).length) :
    (contraction hMGU free_hypotheses).presentation.graph.source j =
        (presentedDiagramOver freePresented).partOf Sb 1 ∧
      (contraction hMGU free_hypotheses).presentation.graph.target j =
        (presentedDiagramOver freePresented).partOf Sb 2 ∧
      portOrigin hMGU free_hypotheses (linkEndPart j true)
          (linkEndPos hMGU free_hypotheses j true).val = ⟨⟨1, by decide⟩, 2⟩ ∧
      portOrigin hMGU free_hypotheses (linkEndPart j false)
          (linkEndPos hMGU free_hypotheses j false).val = ⟨⟨2, by decide⟩, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (presentedDiagramOver freePresented).partOf Sb
      (freePresented.presentation.graph.source
        ((presentedDiagramOver freePresented).linkAt Sb j)) = _
    rw [free_linkAt]
    rfl
  · show (presentedDiagramOver freePresented).partOf Sb
      (freePresented.presentation.graph.target
        ((presentedDiagramOver freePresented).linkAt Sb j)) = _
    rw [free_linkAt]
    rfl
  · refine (portOrigin_linkEnd hMGU free_hypotheses j true).trans ?_
    show freePresented.presentation.leftPort ((presentedDiagramOver freePresented).linkAt Sb j) = _
    rw [free_linkAt]
    rfl
  · refine (portOrigin_linkEnd hMGU free_hypotheses j false).trans ?_
    show freePresented.presentation.rightPort ((presentedDiagramOver freePresented).linkAt Sb j) = _
    rw [free_linkAt]
    rfl

/-- **`[c(X), d(X), e(Z)]` is an entry of `Ex_B(Ex_A(Φ))` and of `Ex_A(Ex_B(Φ))`**: it
is the entry of the path's class in `Ex_{A∪B}(Φ)`
(`rayInjectiveExecutionEntries_confluence`). -/
theorem shared_entry :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φfree SA) Sb
        (Quotient.mk _ sharedStar) ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φfree Sb) SA
        (Quotient.mk _ sharedStar) := by
  have hconf := rayInjectiveExecutionEntries_confluence hMGU free_objective (fun _ _ h => h)
    (fun _ _ h => h) free_hypotheses.disjoint free_separated.renamesSelected
    (RawConstellation.Separated.renamesSelected free_separated.symm) free_normalising.1 free_normalising.2
  have h : rayInjectiveExecutionEntries hMGU Φfree (fun p f => SA p f ∨ Sb p f)
      (Quotient.mk _ sharedStar) :=
    ⟨freeClass, free_entry hMGU⟩
  exact ⟨Eq.mpr (congrFun hconf.1 _) h, Eq.mpr (congrFun hconf.2 _) h⟩

end TranscendentalSyntax.SourceStellar.PartialEntriesExamples
