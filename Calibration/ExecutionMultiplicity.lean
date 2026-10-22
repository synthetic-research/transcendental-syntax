import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.ExecutionConstellation

/-!
# Thesis §52.3: one output, counted twice

Eng's thesis §52.3 (p. 259) prints
`AEx([X, +c(X)] + [−c(X)] + [−c(X)]) = [X] + [X]`: two different diagrams
produce the same star, and the execution keeps both. This module proves it
for the ray-injective execution (`RayInjectiveCorrectSaturatedDiagram`):
- the constellation has exactly two correct saturated classes, one through
  each `[−c(X)]` (`rayInjectiveSaturated_iff`, `classesBijectionBool`);
- they are distinct classes, since diagrams keep the constellation indices of
  their stars (`distinctDiagramClasses`);
- each has a presentation, with its principal unifier given explicitly
  (`presentation_exists`);
- each has output `[X]`, up to a variant (one shared renaming and reindexing,
  `OutputVariant`), whatever presentation is chosen (`output_variant_X`);
- so both entries of the execution are the star `[X]`
  (`rayInjectiveExecution_eq_X`);
- swapping the two `[−c(X)]` occurrences (`swapNegatives`) is an equivalence of
  the constellation with itself, and the correspondence of classes it gives
  exchanges the two classes, which keep the entry `[X]`
  (`swap_exchanges_classes`): the execution is a family indexed by classes, not
  a set of entries;
- the execution as a constellation is `[X] + [X]`: two occurrences, each with
  the star `[X]` (`printed_example_constellation`), and it is equivalent to the
  printed `[X] + [X]` itself (`execution_equivalent_printed`);
- the execution uses up the colour `c`: the constellation has a link for it, and
  the execution has none (`execution_uses_colour`,
  `rayInjectiveExecutionRaw_no_dependencyEdge`);
- executing again changes nothing: the execution, executed again, is still the
  printed `[X] + [X]` (`execution_idempotent_printed`,
  `rayInjectiveExecutionRaw_idempotent`).

So the multiplicity comes from the indices 1 and 2 of the two equal stars, not
from their values. The census adapts the one #67 proved for the ground
constellation `[a, +c] + [−c] + [−c]` to the printed example, whose rays carry
the variable `X`: representatives of the constellation then differ by
renaming, and the principal unifier is not the identity.

Scope: ray-injective diagrams (ES2020 Def 18, thesis §49.16), as in
`Execution`. The template-simple reading of ES2022 Def 2.16 is calibrated
separately (#135).
-/

namespace TranscendentalSyntax.SourceStellar.ExecutionMultiplicity

/-! ## The constellation -/

/-- One unary symbol `c`, which is a colour. -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0

/-- The colour `c` is selected, with either polarity. -/
def C : Bool → Nat → Prop := fun _ f => f = 0

/-- The variable `X`. -/
def X : Term σ := .var 0

/-- `+c(X)`. -/
def plus : Term σ := .app (.colour true 0 rfl) (fun _ => X)

/-- `−c(X)`. -/
def minus : Term σ := .app (.colour false 0 rfl) (fun _ => X)

/-- `[X, +c(X)]`. -/
def centre : Star σ 2 := fun i => if i.val = 0 then X else plus

/-- `[−c(X)]`. -/
def negative : Star σ 1 := fun _ => minus

/-- The printed constellation: `[X, +c(X)]` at index 0, and `[−c(X)]` at both
indices 1 and 2. -/
def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨2, centre⟩
    else if i = 1 ∨ i = 2 then some ⟨1, negative⟩
    else none

private theorem plus_dual_minus : Dual C plus minus := by
  refine ⟨Or.inl rfl, Or.inl rfl, (fun _ => .var 0), ?_⟩
  change Term.app (Head.colour true 0 rfl : Head σ)
      (fun _ => Term.subst (fun _ => .var 0) (Term.rename (fun x => 2 * x) X)) =
    Term.app (Head.colour true 0 rfl : Head σ)
      (fun _ => Term.subst (fun _ => .var 0)
        (Term.opposite (Term.rename (fun x => 2 * x + 1) X)))
  rfl

/-! ## The two one-edge diagrams -/

def positiveAt : IndexedRay Φ 0 where
  count := 2
  star := centre
  found := by simp [Φ]
  index := 1

def negativeAtOne : IndexedRay Φ 1 where
  count := 1
  star := negative
  found := by simp [Φ]
  index := 0

def negativeAtTwo : IndexedRay Φ 2 where
  count := 1
  star := negative
  found := by simp [Φ]
  index := 0

/-- The link from `+c(X)` to the `[−c(X)]` at index 1 (`first`) or 2. -/
def link (first : Bool) : DependencyEdge Φ C :=
  if first then
    { source := 0
      target := 1
      left := positiveAt
      right := negativeAtOne
      dual := by
        simpa [IndexedRay.value, positiveAt, negativeAtOne, centre, negative]
          using plus_dual_minus }
  else
    { source := 0
      target := 2
      left := positiveAt
      right := negativeAtTwo
      dual := by
        simpa [IndexedRay.value, positiveAt, negativeAtTwo, centre, negative]
          using plus_dual_minus }

private theorem fin_one_eq_zero (e : Fin 1) : e = 0 :=
  Fin.ext (by show e.val = 0; have := e.isLt; omega)

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by omega))

def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem graph_connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    rcases fin_two_cases u with hu | hu <;> rcases fin_two_cases v with hv | hv
    all_goals subst u; subst v
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _

def graphMap (first : Bool) : GraphHomomorphism Φ C graph where
  vertex := fun v => if v.val = 0 then 0 else if first then 1 else 2
  vertexDefined := by
    intro v
    rcases fin_two_cases v with hv | hv
    · subst v
      simp [Occurs, Φ]
    · subst v
      cases first <;> simp [Occurs, Φ]
  edge := fun _ => link first
  preservesSource := by
    intro e
    cases first <;> rfl
  preservesTarget := by
    intro e
    cases first <;> rfl

def presented (first : Bool) : PresentedDiagram Φ C where
  presentation := ⟨graph, graphMap first⟩
  connected := graph_connected
  rayLinksSimple := by
    change SimpleRayLinks (⟨graph, graphMap first⟩ : DiagramPresentation Φ C)
    constructor
    · intro e
      have he : e = (0 : Fin 1) := fin_one_eq_zero e
      subst e
      cases first <;> decide
    · intro e f h
      exact False.elim (h (Fin.ext (by
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega)))

/-- The one-edge diagram through the `[−c(X)]` at index 1 (`first`) or 2. -/
def diagram (first : Bool) : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver (presented first)

theorem rayInjective (first : Bool) : DiagramRayInjective (diagram first) := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  change e.val < 1 at he
  change f.val < 1 at hf
  omega

/-! ## Correctness and the output -/

/-- The ray `X` of `[X, +c(X)]` is not linked. -/
theorem xFree (first : Bool) : FreePort (diagram first) ⟨(0 : Fin 2), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, centre⟩ : RawStar σ), ?_, ?_⟩
    · rfl
    · change (0 : Nat) < 2
      decide
  · rintro ⟨e, he⟩
    have hn : ∀ e : Fin (diagram first).diagram.presentation.graph.edgeCount,
        (diagram first).diagram.presentation.leftPort e ≠ ⟨(0 : Fin 2), 0⟩ ∧
        (diagram first).diagram.presentation.rightPort e ≠ ⟨(0 : Fin 2), 0⟩ := by
      cases first <;> decide
    rcases he with he | he
    · exact (hn e).1 he
    · exact (hn e).2 he

/-- `X` is the only free ray. -/
theorem onlyFree (first : Bool)
    (p : RayPort (diagram first).diagram.presentation.graph)
    (hp : FreePort (diagram first) p) : p = ⟨(0 : Fin 2), 0⟩ := by
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  rcases p with ⟨v, k⟩
  change k < s.1 at hlt
  rcases fin_two_cases v with hv | hv
  · subst v
    have hn : s.1 = 2 := by
      change (quotientOfRaw Φ) 0 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk
    · subst k
      rfl
    · subst k
      exact False.elim (hnot ⟨(0 : Fin 1), Or.inl (by cases first <;> decide)⟩)
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) (if first then 1 else 2) = some s at hs
      cases first <;> simp [quotientOfRaw, Φ] at hs
      all_goals cases hs
      all_goals rfl
    rw [hn] at hlt
    have hk : k = 0 := by omega
    subst k
    exact False.elim (hnot ⟨(0 : Fin 1), Or.inr (by cases first <;> decide)⟩)

/-- The equation of the link is `c(X₀) = c(X₁)`, so a substitution solves it
exactly when it identifies the two variables. -/
theorem satisfied_iff (first : Bool)
    (η : Fin (diagram first).diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (diagram first).diagram.presentation.graph.vertexCount))
    (e : Fin (diagram first).diagram.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied η ((diagram first).underlyingEquation e) ↔
      η (0 : Fin 2) 0 = η (1 : Fin 2) 0 := by
  have he : e = (0 : Fin 1) := fin_one_eq_zero e
  subst e
  have hlhs : ((diagram first).underlyingEquation (0 : Fin 1)).lhs =
      ScopedTerm.app (Head.plain 0 : Head σ) (fun _ => ScopedTerm.var (0 : Fin 2) 0) := by
    cases first <;> rfl
  have hrhs : ((diagram first).underlyingEquation (0 : Fin 1)).rhs =
      ScopedTerm.app (Head.plain 0 : Head σ) (fun _ => ScopedTerm.var (1 : Fin 2) 0) := by
    cases first <;> rfl
  unfold ScopedEquation.Satisfied
  rw [hlhs, hrhs]
  constructor
  · intro h
    have hargs := eq_of_heq (ScopedTerm.app.inj h).2
    exact congrFun hargs (0 : Fin 1)
  · intro h
    change ScopedTerm.app (Head.plain 0 : Head σ) (fun _ => η (0 : Fin 2) 0) =
      ScopedTerm.app (Head.plain 0 : Head σ) (fun _ => η (1 : Fin 2) 0)
    rw [h]

/-- The principal unifier `X₀ ↦ X₁`. -/
def unifier : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x => if v = 0 ∧ x = 0 then .var 1 0 else .var v x

/-- `X₀ ↦ X₁` is a principal solution: every solution identifies the two
variables, and so factors through it. -/
def principal (first : Bool) : (diagram first).PrincipalProblemSolution where
  substitution := unifier
  solves := fun e => (satisfied_iff first unifier e).mpr rfl
  principal := by
    intro η hη
    have h01 : η (0 : Fin 2) 0 = η (1 : Fin 2) 0 :=
      (satisfied_iff first η (0 : Fin 1)).mp (hη _)
    have hfactor : ∀ (w : Fin 2) (x : Nat), η w x = ScopedTerm.subst η (unifier w x) := by
      intro w x
      rcases fin_two_cases w with rfl | rfl
      · by_cases hx : x = 0
        · subst hx
          have hu : unifier 0 0 = ScopedTerm.var 1 0 := by simp [unifier]
          rw [hu]
          exact h01
        · have hu : unifier 0 x = ScopedTerm.var 0 x := by simp [unifier, hx]
          rw [hu]
          rfl
      · have hu : unifier 1 x = ScopedTerm.var 1 x := by simp [unifier]
        rw [hu]
        rfl
    exact ⟨η, fun v x => hfactor v x⟩

theorem correct2022 (first : Bool) : (diagram first).correct2022 :=
  ⟨(principal first).substitution, (principal first).solves⟩

def freeRay (first : Bool) : (diagram first).FreeRayWitness where
  port := ⟨(0 : Fin 2), 0⟩
  ray := { count := 2, star := centre, found := rfl, index := 0 }
  position_eq := rfl
  free := xFree first

/-- The output ray is a variable: `X` actualises to `X₁`. -/
theorem actualiseAt_freeRay (first : Bool) :
    (principal first).actualiseAt (freeRay first) = ScopedTerm.var (1 : Fin 2) 0 :=
  rfl

/-! ## The two classes are distinct -/

theorem noIso : ¬ Nonempty (DiagramOverIsomorphism (diagram true) (diagram false)) := by
  rintro ⟨h⟩
  have hl := h.starLabel (1 : Fin 2)
  have hr : ∀ v : Fin 2, (diagram false).diagram.presentation.map.vertex v ≠ 1 := by
    intro v
    rcases fin_two_cases v with hv | hv <;> subst v <;> decide
  have hleft : (diagram true).diagram.presentation.map.vertex (1 : Fin 2) = 1 := rfl
  exact hr (h.vertex.forward (1 : Fin 2)) (hl.symm.trans hleft)

theorem distinctDiagramClasses :
    sourceDiagramOf (diagram true) ≠ sourceDiagramOf (diagram false) :=
  fun h => noIso (Quotient.exact h)

/-- The class of the one-edge diagram through index 1 (`first`) or 2. -/
def chosenDiagram (b : Bool) : SourceDiagram (quotientOfRaw Φ) C :=
  sourceDiagramOf (diagram b)

/-! ## Which rays can be linked

Every representative of the constellation renames the stars of `Φ`, so its
rays at each position are renamings of `X`, `+c(X)` and `−c(X)`. -/

private theorem raw_renaming (ε : DiagramOver (quotientOfRaw Φ) C) :
    ∃ ρ : Nat → VariablePermutation, renameRawConstellation ρ Φ = ε.raw := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram true) ε
  exact ⟨ρ, by simpa only [diagram, presentedDiagramOver] using hρ⟩

/-- The stars occur at indices 0, 1 and 2 in every representative. -/
theorem occurs_iff (ε : DiagramOver (quotientOfRaw Φ) C) (i : Nat) :
    Occurs ε.raw i ↔ Occurs Φ i := by
  obtain ⟨ρ, hraw⟩ := raw_renaming ε
  rw [← hraw]
  unfold Occurs renameRawConstellation
  cases Φ i <;> simp

/-- In every representative, the ray at index 0, position 0 is a renaming of
`X`, which has no colour. -/
theorem unselectable_zero (ε : DiagramOver (quotientOfRaw Φ) C)
    (r : IndexedRay ε.raw 0) (hr : r.index.val = 0) :
    ¬ HasSelectedColour C r.value := by
  obtain ⟨ρ, hraw⟩ := raw_renaming ε
  have hs : ε.raw 0 = some ⟨2, renameStar (ρ 0).forward centre⟩ := by
    rw [← hraw]
    simp [renameRawConstellation, renameRawStar, Φ]
  let s : IndexedRay ε.raw 0 :=
    { count := 2, star := renameStar (ρ 0).forward centre, found := hs, index := 0 }
  have hv : r.value = s.value :=
    IndexedRay.value_eq_of_position r s (by simpa [s] using hr)
  rw [hv]
  intro hc
  exact hc

/-- In every representative, a selected ray sits at position 1 of the star at
index 0, or at position 0 of the stars at indices 1 and 2. -/
theorem selected_ray_position (ε : DiagramOver (quotientOfRaw Φ) C)
    {i : Nat} (r : IndexedRay ε.raw i) (hsel : HasSelectedColour C r.value) :
    r.index.val = if i = 0 then 1 else 0 := by
  obtain ⟨ρ, hraw⟩ := raw_renaming ε
  by_cases hi : i = 0
  · subst i
    have hs : ε.raw 0 = some ⟨2, renameStar (ρ 0).forward centre⟩ := by
      rw [← hraw]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hc : r.count = 2 :=
      congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by simpa [hc] using r.index.isLt
    have hp : r.index.val = 1 := by
      by_cases hpos : r.index.val = 1
      · exact hpos
      · exact False.elim (unselectable_zero ε r (by omega) hsel)
    simpa using hp
  · have hsupport : i = 1 ∨ i = 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · by_cases h2 : i = 2
        · exact Or.inr h2
        · have hn : ε.raw i = none := by
            rw [← hraw]
            simp [renameRawConstellation, Φ, hi, h1, h2]
          have hf := r.found
          rw [hn] at hf
          cases hf
    have hs : ε.raw i = some ⟨1, renameStar (ρ i).forward negative⟩ := by
      rw [← hraw]
      rcases hsupport with h | h <;> subst h <;>
        simp [renameRawConstellation, renameRawStar, Φ]
    have hc : r.count = 1 :=
      congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 1 := by simpa [hc] using r.index.isLt
    have hp : r.index.val = 0 := by omega
    simpa [hi] using hp

/-- A selected ray is a renaming of `+c(X)` at index 0, and of `−c(X)` at
indices 1 and 2. -/
theorem selected_ray_renamed (ε : DiagramOver (quotientOfRaw Φ) C)
    {i : Nat} (r : IndexedRay ε.raw i) (hsel : HasSelectedColour C r.value) :
    ∃ ρ : VariablePermutation,
      r.value = Term.rename ρ.forward (if i = 0 then plus else minus) := by
  obtain ⟨ρ, hraw⟩ := raw_renaming ε
  have hpos := selected_ray_position ε r hsel
  refine ⟨ρ i, ?_⟩
  by_cases hi : i = 0
  · subst i
    have hs : ε.raw 0 = some ⟨2, renameStar (ρ 0).forward centre⟩ := by
      rw [← hraw]
      simp [renameRawConstellation, renameRawStar, Φ]
    let s : IndexedRay ε.raw 0 :=
      { count := 2, star := renameStar (ρ 0).forward centre, found := hs, index := 1 }
    rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hpos)]
    rfl
  · have hsupport : i = 1 ∨ i = 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · by_cases h2 : i = 2
        · exact Or.inr h2
        · have hn : ε.raw i = none := by
            rw [← hraw]
            simp [renameRawConstellation, Φ, hi, h1, h2]
          have hf := r.found
          rw [hn] at hf
          cases hf
    have hs : ε.raw i = some ⟨1, renameStar (ρ i).forward negative⟩ := by
      rw [← hraw]
      rcases hsupport with h | h <;> subst h <;>
        simp [renameRawConstellation, renameRawStar, Φ]
    let s : IndexedRay ε.raw i :=
      { count := 1, star := renameStar (ρ i).forward negative, found := hs, index := 0 }
    rw [IndexedRay.value_eq_of_position r s (by simpa [s, hi] using hpos)]
    simp [s, IndexedRay.value, renameStar, negative, hi]

private theorem plus_not_self_dual : ¬ Dual C plus plus := by
  rintro ⟨_, _, θ, heq⟩
  have hhead := (Term.app.inj heq).1
  cases hhead

private theorem minus_not_self_dual : ¬ Dual C minus minus := by
  rintro ⟨_, _, θ, heq⟩
  have hhead := (Term.app.inj heq).1
  cases hhead

/-- Every link joins the star at index 0 to one at index 1 or 2. -/
theorem edge_has_positive_and_negative (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ((δ.diagram.presentation.map.edge e).source = 0 ∧
      (δ.diagram.presentation.map.edge e).target ≠ 0) ∨
    ((δ.diagram.presentation.map.edge e).source ≠ 0 ∧
      (δ.diagram.presentation.map.edge e).target = 0) := by
  let d := δ.diagram.presentation.map.edge e
  obtain ⟨ρ, hl⟩ := selected_ray_renamed δ d.left d.dual.1
  obtain ⟨τ, hr⟩ := selected_ray_renamed δ d.right d.dual.2.1
  have hd : Dual C (if d.source = 0 then plus else minus)
      (if d.target = 0 then plus else minus) := by
    have h := d.dual
    rw [hl, hr] at h
    exact (dual_rename_iff C _ _ ρ τ).mp h
  by_cases hs : d.source = 0
  · by_cases ht : d.target = 0
    · exact False.elim (plus_not_self_dual (by simpa [hs, ht] using hd))
    · exact Or.inl ⟨hs, ht⟩
  · by_cases ht : d.target = 0
    · exact Or.inr ⟨hs, ht⟩
    · exact False.elim (minus_not_self_dual (by simpa [hs, ht] using hd))

/-- Every vertex is labelled 0, 1 or 2. -/
theorem vertex_label_three (δ : DiagramOver (quotientOfRaw Φ) C)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v = 0 ∨
    δ.diagram.presentation.map.vertex v = 1 ∨
    δ.diagram.presentation.map.vertex v = 2 := by
  have hocc := (occurs_iff δ _).mp (δ.diagram.presentation.map.vertexDefined v)
  by_cases h0 : δ.diagram.presentation.map.vertex v = 0
  · exact Or.inl h0
  · by_cases h1 : δ.diagram.presentation.map.vertex v = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : δ.diagram.presentation.map.vertex v = 2
      · exact Or.inr (Or.inr h2)
      · simp [Occurs, Φ, h0, h1, h2] at hocc

/-! ## A ray-injective diagram has at most one edge -/

/-- The position of the one ray of each star that can be linked. -/
def chosenPosition (δ : DiagramOver (quotientOfRaw Φ) C)
    (v : Fin δ.diagram.presentation.graph.vertexCount) : Nat :=
  if δ.diagram.presentation.map.vertex v = 0 then 1 else 0

/-- Every link end uses the linkable ray of its star. -/
theorem linked_positions_unique (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.leftPort e).position =
      chosenPosition δ (δ.diagram.presentation.graph.source e) ∧
    (δ.diagram.presentation.rightPort e).position =
      chosenPosition δ (δ.diagram.presentation.graph.target e) := by
  constructor
  · change (δ.diagram.presentation.map.edge e).left.index.val =
        if δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e) = 0 then 1 else 0
    rw [← δ.diagram.presentation.map.preservesSource e]
    exact selected_ray_position δ (δ.diagram.presentation.map.edge e).left
      (δ.diagram.presentation.map.edge e).dual.1
  · change (δ.diagram.presentation.map.edge e).right.index.val =
        if δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e) = 0 then 1 else 0
    rw [← δ.diagram.presentation.map.preservesTarget e]
    exact selected_ray_position δ (δ.diagram.presentation.map.edge e).right
      (δ.diagram.presentation.map.edge e).dual.2.1

/-- In a ray-injective diagram, each vertex meets at most one edge. -/
theorem rayInjective_uniqueIncidentEdge (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) :
    δ.diagram.presentation.graph.UniqueIncidentEdge := by
  have hl := fun e => (linked_positions_unique δ e).1
  have hr := fun e => (linked_positions_unique δ e).2
  intro v e f he hf
  have used (k : Fin δ.diagram.presentation.graph.edgeCount)
      (hk : δ.diagram.presentation.graph.source k = v ∨
        δ.diagram.presentation.graph.target k = v) :
      PortUsedBy δ ⟨v, chosenPosition δ v⟩ k := by
    rcases hk with hs | ht
    · left
      change (⟨δ.diagram.presentation.graph.source k,
        (δ.diagram.presentation.leftPort k).position⟩ :
          RayPort δ.diagram.presentation.graph) = ⟨v, chosenPosition δ v⟩
      rw [hl k, hs]
    · right
      change (⟨δ.diagram.presentation.graph.target k,
        (δ.diagram.presentation.rightPort k).position⟩ :
          RayPort δ.diagram.presentation.graph) = ⟨v, chosenPosition δ v⟩
      rw [hr k, ht]
  exact hi ⟨v, chosenPosition δ v⟩ e f (used e he) (used f hf)

/-- No link is a loop: both its ends would be the one linkable ray. -/
theorem edge_distinct_vertices (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.source e ≠ δ.diagram.presentation.graph.target e := by
  intro hs
  apply δ.diagram.rayLinksSimple.1 e
  change (⟨δ.diagram.presentation.graph.source e,
      (δ.diagram.presentation.leftPort e).position⟩ :
      RayPort δ.diagram.presentation.graph) =
    ⟨δ.diagram.presentation.graph.target e,
      (δ.diagram.presentation.rightPort e).position⟩
  rw [(linked_positions_unique δ e).1, (linked_positions_unique δ e).2, hs]

/-- A connected ray-injective diagram has at most one edge. -/
theorem rayInjective_edge_eq (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) (e₀ e : Fin δ.diagram.presentation.graph.edgeCount) :
    e = e₀ :=
  δ.diagram.connected.edge_eq_of_uniqueIncidentEdge
    (rayInjective_uniqueIncidentEdge δ hi) e₀ e

/-- Its vertices are the two ends of that edge. -/
theorem rayInjective_vertex_endpoint (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀ :=
  δ.diagram.connected.vertex_endpoint_of_uniqueIncidentEdge
    (rayInjective_uniqueIncidentEdge δ hi) e₀ v

/-! ## Every one-edge diagram is one of the two -/

/-- A ray-injective one-edge diagram linking position 1 of a vertex labelled 0
to position 0 of a vertex labelled 1 (`first`) or 2 is the canonical one. -/
theorem iso_of_labelled_link (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (first : Bool) (posV negV : Fin δ.diagram.presentation.graph.vertexCount)
    (hdifferent : posV ≠ negV) (hexhaust : ∀ v, v = posV ∨ v = negV)
    (hpositive : δ.diagram.presentation.map.vertex posV = 0)
    (hnegative : δ.diagram.presentation.map.vertex negV = if first then 1 else 2)
    (hports : SameUndirectedLink
      (⟨posV, 1⟩ : RayPort δ.diagram.presentation.graph)
      (⟨negV, 0⟩ : RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e₀)
      (δ.diagram.presentation.rightPort e₀)) :
    Nonempty (DiagramOverIsomorphism (diagram first) δ) := by
  let vIso := IndexBijection.ofTwo posV negV hdifferent hexhaust
  let eIso := IndexBijection.ofUnique e₀ (fun e => rayInjective_edge_eq δ hi e₀ e)
  refine ⟨{ vertex := vIso, edge := eIso, starLabel := ?_, rayLink := ?_ }⟩
  · intro v
    rcases fin_two_cases v with hv | hv
    · subst v
      change 0 = δ.diagram.presentation.map.vertex posV
      exact hpositive.symm
    · subst v
      change (if first then 1 else 2) = δ.diagram.presentation.map.vertex negV
      exact hnegative.symm
  · intro e
    have he : e = (0 : Fin 1) := fin_one_eq_zero e
    rw [he]
    cases first
    · simpa [vIso, eIso, IndexBijection.ofTwo, IndexBijection.ofUnique, mapRayPort, diagram,
        presented, presentedDiagramOver, graph, graphMap, link, positiveAt,
        negativeAtTwo, DiagramPresentation.leftPort, DiagramPresentation.rightPort]
        using hports
    · simpa [vIso, eIso, IndexBijection.ofTwo, IndexBijection.ofUnique, mapRayPort, diagram,
        presented, presentedDiagramOver, graph, graphMap, link, positiveAt,
        negativeAtOne, DiagramPresentation.leftPort, DiagramPresentation.rightPort]
        using hports

/-- The ports of a link oriented from the star at index 0. -/
theorem ports_of_positive_source (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hpos : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0)
    (hneg : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e) ≠ 0) :
    SameUndirectedLink
      (⟨δ.diagram.presentation.graph.source e, 1⟩ : RayPort δ.diagram.presentation.graph)
      (⟨δ.diagram.presentation.graph.target e, 0⟩ : RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e) := by
  have hl : (δ.diagram.presentation.leftPort e).position = 1 := by
    rw [(linked_positions_unique δ e).1]
    simp [chosenPosition, hpos]
  have hr : (δ.diagram.presentation.rightPort e).position = 0 := by
    rw [(linked_positions_unique δ e).2]
    simp [chosenPosition, hneg]
  refine Or.inl ⟨?_, ?_⟩
  · change (⟨δ.diagram.presentation.graph.source e, 1⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.source e, (δ.diagram.presentation.leftPort e).position⟩
    rw [hl]
  · change (⟨δ.diagram.presentation.graph.target e, 0⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e, (δ.diagram.presentation.rightPort e).position⟩
    rw [hr]

/-- The ports of a link oriented towards the star at index 0. -/
theorem ports_of_positive_target (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hneg : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) ≠ 0)
    (hpos : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e) = 0) :
    SameUndirectedLink
      (⟨δ.diagram.presentation.graph.target e, 1⟩ : RayPort δ.diagram.presentation.graph)
      (⟨δ.diagram.presentation.graph.source e, 0⟩ : RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e) := by
  have hl : (δ.diagram.presentation.leftPort e).position = 0 := by
    rw [(linked_positions_unique δ e).1]
    simp [chosenPosition, hneg]
  have hr : (δ.diagram.presentation.rightPort e).position = 1 := by
    rw [(linked_positions_unique δ e).2]
    simp [chosenPosition, hpos]
  refine Or.inr ⟨?_, ?_⟩
  · change (⟨δ.diagram.presentation.graph.target e, 1⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e, (δ.diagram.presentation.rightPort e).position⟩
    rw [hr]
  · change (⟨δ.diagram.presentation.graph.source e, 0⟩ :
        RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.source e, (δ.diagram.presentation.leftPort e).position⟩
    rw [hl]

/-- Every ray-injective diagram with an edge is in one of the two classes,
whatever its presentation and the orientation of its edge. -/
theorem any_nonempty_rayInjective_is_chosen (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    sourceDiagramOf δ = chosenDiagram true ∨ sourceDiagramOf δ = chosenDiagram false := by
  let src := δ.diagram.presentation.graph.source e₀
  let dst := δ.diagram.presentation.graph.target e₀
  have hdiff : src ≠ dst := edge_distinct_vertices δ e₀
  have hcover : ∀ v, v = src ∨ v = dst := rayInjective_vertex_endpoint δ hi e₀
  have hleftLabel : (δ.diagram.presentation.map.edge e₀).source =
      δ.diagram.presentation.map.vertex src := δ.diagram.presentation.map.preservesSource e₀
  have hrightLabel : (δ.diagram.presentation.map.edge e₀).target =
      δ.diagram.presentation.map.vertex dst := δ.diagram.presentation.map.preservesTarget e₀
  rcases edge_has_positive_and_negative δ e₀ with h | h
  · have hpos : δ.diagram.presentation.map.vertex src = 0 := hleftLabel.symm.trans h.1
    have hneg : δ.diagram.presentation.map.vertex dst ≠ 0 :=
      fun hz => h.2 (hrightLabel.trans hz)
    have hp := ports_of_positive_source δ e₀ hpos hneg
    rcases vertex_label_three δ dst with hz | h1 | h2
    · exact False.elim (hneg hz)
    · obtain ⟨iso⟩ := iso_of_labelled_link δ hi e₀ true src dst hdiff hcover hpos
        (by simpa using h1) hp
      exact Or.inl (sourceDiagram_eq_of_iso iso).symm
    · obtain ⟨iso⟩ := iso_of_labelled_link δ hi e₀ false src dst hdiff hcover hpos
        (by simpa using h2) hp
      exact Or.inr (sourceDiagram_eq_of_iso iso).symm
  · have hpos : δ.diagram.presentation.map.vertex dst = 0 := hrightLabel.symm.trans h.2
    have hneg : δ.diagram.presentation.map.vertex src ≠ 0 :=
      fun hz => h.1 (hleftLabel.trans hz)
    have hp := ports_of_positive_target δ e₀ hneg hpos
    have hcover' : ∀ v, v = dst ∨ v = src := fun v => (hcover v).symm
    rcases vertex_label_three δ src with hz | h1 | h2
    · exact False.elim (hneg hz)
    · obtain ⟨iso⟩ := iso_of_labelled_link δ hi e₀ true dst src (Ne.symm hdiff) hcover'
        hpos (by simpa using h1) hp
      exact Or.inl (sourceDiagram_eq_of_iso iso).symm
    · obtain ⟨iso⟩ := iso_of_labelled_link δ hi e₀ false dst src (Ne.symm hdiff) hcover'
        hpos (by simpa using h2) hp
      exact Or.inr (sourceDiagram_eq_of_iso iso).symm

/-! ## Saturation -/

/-- An edgeless diagram embeds in the canonical diagram at a vertex with its
label. -/
private def zeroEdgeEmbedding (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0)
    (root : Fin δ.diagram.presentation.graph.vertexCount)
    (first : Bool) (target : Fin 2)
    (hlabel : δ.diagram.presentation.map.vertex root =
      (diagram first).diagram.presentation.map.vertex target) :
    DiagramEmbedding δ (diagram first) where
  vertex := {
    forward := fun _ => target
    injective := fun v w _ => δ.diagram.connected.vertex_eq_of_edgeless hz v w }
  edge := {
    forward := fun e => Fin.elim0 (hz ▸ e)
    injective := fun e _ _ => Fin.elim0 (hz ▸ e) }
  starLabel := by
    intro v
    rw [δ.diagram.connected.vertex_eq_of_edgeless hz v root]
    exact hlabel
  rayLink := fun e => Fin.elim0 (hz ▸ e)

/-- Every edgeless diagram extends to one of the two. -/
theorem zeroEdge_embeds_in_chosen (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0) :
    ∃ first : Bool, SourceExtension (sourceDiagramOf δ) (chosenDiagram first) := by
  let root : Fin δ.diagram.presentation.graph.vertexCount := ⟨0, δ.diagram.connected.1⟩
  rcases vertex_label_three δ root with h0 | h1 | h2
  · exact ⟨true, δ, diagram true, rfl, rfl, ⟨zeroEdgeEmbedding δ hz root true 0 h0⟩⟩
  · exact ⟨true, δ, diagram true, rfl, rfl, ⟨zeroEdgeEmbedding δ hz root true 1 h1⟩⟩
  · exact ⟨false, δ, diagram false, rfl, rfl, ⟨zeroEdgeEmbedding δ hz root false 1 h2⟩⟩

/-- The canonical diagrams do not embed back into an edgeless one. -/
theorem zeroEdge_no_reverse (δ : DiagramOver (quotientOfRaw Φ) C)
    (hz : δ.diagram.presentation.graph.edgeCount = 0) (first : Bool) :
    ¬ SourceExtension (chosenDiagram first) (sourceDiagramOf δ) := by
  intro hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hext (diagram first) δ rfl rfl
  exact Fin.elim0 (hz ▸ f.edge.forward (0 : Fin 1))

/-- No edgeless diagram is saturated. -/
theorem zeroEdge_not_rayInjective_saturated (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) (hz : δ.diagram.presentation.graph.edgeCount = 0) :
    ¬ RayInjectiveSaturated
      (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) C) := by
  intro hs
  obtain ⟨first, hext⟩ := zeroEdge_embeds_in_chosen δ hz
  exact zeroEdge_no_reverse δ hz first
    (hs ⟨chosenDiagram first, rayInjective first⟩ hext)

private theorem ray_index_cast_value {raw : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay raw i) : (h ▸ r).value = r.value := by
  cases h
  rfl

private theorem ray_index_cast_position {raw : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay raw i) : (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- In an extension of a canonical diagram, a new edge at the source of the
canonical edge would have to use the free ray `X`, which has no colour. -/
private theorem left_new_impossible (first : Bool) (ε : DiagramOver (quotientOfRaw Φ) C)
    (f : DiagramEmbedding (diagram first) ε) (hi : DiagramRayInjective ε)
    (v : Fin (diagram first).diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  by_cases hnew : ∃ t, f.edge.forward t = e
  · exact hnew
  · exfalso
    have hp := new_left_edge_forces_free_port f hi v e hsrc (fun t h => hnew ⟨t, h⟩)
    have hfree := onlyFree first ⟨v, (ε.diagram.presentation.leftPort e).position⟩ hp
    have hv : v = (0 : Fin 2) := congrArg RayPort.vertex hfree
    have hpos : (ε.diagram.presentation.leftPort e).position = 0 :=
      congrArg RayPort.position hfree
    let r := (ε.diagram.presentation.map.edge e).left
    have hlabel : (ε.diagram.presentation.map.edge e).source = 0 := by
      rw [ε.diagram.presentation.map.preservesSource e, hsrc, ← f.starLabel v, hv]
      rfl
    let r0 : IndexedRay ε.raw 0 := hlabel ▸ r
    have hr0 : r0.index.val = 0 := (ray_index_cast_position hlabel r).trans hpos
    have hc0 : HasSelectedColour C r0.value := by
      rw [ray_index_cast_value hlabel r]
      exact (ε.diagram.presentation.map.edge e).dual.1
    exact unselectable_zero ε r0 hr0 hc0

/-- The same at the target of an edge. -/
private theorem right_new_impossible (first : Bool) (ε : DiagramOver (quotientOfRaw Φ) C)
    (f : DiagramEmbedding (diagram first) ε) (hi : DiagramRayInjective ε)
    (v : Fin (diagram first).diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  by_cases hnew : ∃ t, f.edge.forward t = e
  · exact hnew
  · exfalso
    have hp := new_right_edge_forces_free_port f hi v e hdst (fun t h => hnew ⟨t, h⟩)
    have hfree := onlyFree first ⟨v, (ε.diagram.presentation.rightPort e).position⟩ hp
    have hv : v = (0 : Fin 2) := congrArg RayPort.vertex hfree
    have hpos : (ε.diagram.presentation.rightPort e).position = 0 :=
      congrArg RayPort.position hfree
    let r := (ε.diagram.presentation.map.edge e).right
    have hlabel : (ε.diagram.presentation.map.edge e).target = 0 := by
      rw [ε.diagram.presentation.map.preservesTarget e, hdst, ← f.starLabel v, hv]
      rfl
    let r0 : IndexedRay ε.raw 0 := hlabel ▸ r
    have hr0 : r0.index.val = 0 := (ray_index_cast_position hlabel r).trans hpos
    have hc0 : HasSelectedColour C r0.value := by
      rw [ray_index_cast_value hlabel r]
      exact (ε.diagram.presentation.map.edge e).dual.2.1
    exact unselectable_zero ε r0 hr0 hc0

/-- Both canonical diagrams are saturated among all ray-injective diagrams. -/
theorem candidate_saturated (first : Bool) :
    RayInjectiveSaturated
      (⟨chosenDiagram first, rayInjective first⟩ : RayInjectiveDiagram (quotientOfRaw Φ) C) := by
  intro e hext
  have hextCopy := hext
  obtain ⟨_, ε, _, he, _⟩ := hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hextCopy (diagram first) ε rfl he
  have hi : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [he]
      exact e.property
    exact h
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f
    (left_new_impossible first ε f hi) (right_new_impossible first ε f hi)
  change SourceExtension e.val (chosenDiagram first)
  rw [← he, ← sourceDiagram_eq_of_iso iso]
  exact sourceExtension_refl _

/-! ## The execution -/

/-- **Exactly two saturated classes** among ray-injective diagrams, before
correctness: the one-edge diagrams through index 1 and through index 2. -/
theorem rayInjectiveSaturated_iff (d : RayInjectiveDiagram (quotientOfRaw Φ) C) :
    RayInjectiveSaturated d ↔ d.val = chosenDiagram true ∨ d.val = chosenDiagram false := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := d
    induction x using Quotient.inductionOn with
    | _ δ =>
      change DiagramRayInjective δ at hx
      by_cases hz : δ.diagram.presentation.graph.edgeCount = 0
      · exact False.elim (zeroEdge_not_rayInjective_saturated δ hx hz hs)
      · exact any_nonempty_rayInjective_is_chosen δ hx ⟨0, Nat.pos_of_ne_zero hz⟩
  · rintro (h | h)
    · have heq : d = ⟨chosenDiagram true, rayInjective true⟩ := Subtype.ext h
      rw [heq]
      exact candidate_saturated true
    · have heq : d = ⟨chosenDiagram false, rayInjective false⟩ := Subtype.ext h
      rw [heq]
      exact candidate_saturated false

/-- The two classes, as correct saturated classes. -/
def correctSaturated (first : Bool) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C :=
  ⟨⟨chosenDiagram first, rayInjective first⟩, candidate_saturated first, correct2022 first⟩

/-- **The execution has exactly two classes**: a bijection with `Bool`. -/
noncomputable def classesBijectionBool :
    IndexBijection Bool (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) := by
  classical
  exact {
    forward := correctSaturated
    backward := fun d => if d.val.val = chosenDiagram true then true else false
    leftInv := by
      intro b
      cases b
      · simp [correctSaturated, Ne.symm distinctDiagramClasses, chosenDiagram]
      · simp [correctSaturated]
    rightInv := by
      intro d
      apply Subtype.ext
      apply Subtype.ext
      rcases (rayInjectiveSaturated_iff d.val).mp d.property.1 with h | h
      · change chosenDiagram (if d.val.val = chosenDiagram true then true else false) =
          d.val.val
        rw [ite_eq_left h, h]
      · have hne : d.val.val ≠ chosenDiagram true := by
          rw [h]
          exact Ne.symm distinctDiagramClasses
        change chosenDiagram (if d.val.val = chosenDiagram true then true else false) =
          d.val.val
        rw [ite_eq_right hne, h] }

/-- The star `[X]`: one ray, in one scope. -/
def starX : Unit → ScopedTerm σ (Fin 1) := fun _ => .var 0 0

/-- The canonical presentation of each class. -/
def canonicalPresentation (first : Bool) : (correctSaturated first).Presentation :=
  ⟨diagram first, rfl, principal first⟩

/-- Its output is `[X]`, up to mutual instances. -/
theorem canonical_output_equivalent (first : Bool) :
    OutputEquivalent (canonicalPresentation first).output starX := by
  have hout : (canonicalPresentation first).output ⟨(freeRay first).port, (freeRay first).free⟩ =
      ScopedTerm.var (1 : Fin 2) 0 :=
    ((principal first).actualisation_witness (freeRay first)).trans (actualiseAt_freeRay first)
  refine ⟨⟨fun _ => (), fun _ => ⟨(freeRay first).port, (freeRay first).free⟩,
      fun p => Subtype.ext (onlyFree first p.val p.property).symm, fun _ => rfl⟩,
    ⟨fun _ _ => .var 0 0, fun p => ?_⟩, ⟨fun _ _ => .var (1 : Fin 2) 0, fun _ => ?_⟩⟩
  · have hp : p = ⟨(freeRay first).port, (freeRay first).free⟩ :=
      Subtype.ext (onlyFree first p.val p.property)
    rw [hp, hout]
    rfl
  · exact hout.symm

/-- Every class has a presentation, with its principal unifier given
explicitly, so no MGU hypothesis is needed for this constellation. -/
theorem presentation_exists (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) :
    Nonempty d.Presentation := by
  obtain ⟨b, rfl⟩ : ∃ b, correctSaturated b = d := ⟨_, classesBijectionBool.rightInv d⟩
  exact ⟨canonicalPresentation b⟩

/-- **Each class has output `[X]`**, up to a variant, whatever presentation is
chosen. -/
theorem output_variant_X (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C)
    (P : d.Presentation) : OutputVariant P.output starX := by
  obtain ⟨b, rfl⟩ : ∃ b, correctSaturated b = d := ⟨_, classesBijectionBool.rightInv d⟩
  exact ((P.output_equivalent (canonicalPresentation b)).trans
    (canonical_output_equivalent b)).variant

/-- **Each entry of the execution is the star `[X]`**, up to α-equivalence and
reindexing, whatever hypothesis supplies the principal unifiers. -/
theorem rayInjectiveExecution_eq_X
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨1, fun _ => X⟩ := by
  obtain ⟨P⟩ := presentation_exists d
  rw [rayInjectiveExecution_eq hMGU P]
  exact Quotient.sound ((output_variant_X d P).outputRawStar_variant _
    ⟨fun _ => (), fun _ => 0, fun i => Fin.ext (by have := i.isLt; show 0 = i.val; omega),
      fun _ => rfl⟩ _ (ScopeCode.forFin 1))

/-- **Thesis §52.3, for the ray-injective execution.**
`[X, +c(X)] + [−c(X)] + [−c(X)]` has exactly two correct saturated classes. Each
has a presentation, with no MGU hypothesis, and the output of every
presentation is `[X]` up to a variant: `[X]` occurs twice. As stars, both
entries of the execution are `[X]` (`rayInjectiveExecution_eq_X`). -/
theorem printed_example :
    Nonempty (IndexBijection Bool (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C)) ∧
    (∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C, Nonempty d.Presentation) ∧
    ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) (P : d.Presentation),
      OutputVariant P.output starX :=
  ⟨⟨classesBijectionBool⟩, presentation_exists, output_variant_X⟩

/-! ## Swapping the two `[−c(X)]` -/

private theorem occurrence_Φ {i : Nat} (h : (Φ i).isSome) : i = 0 ∨ i = 1 ∨ i = 2 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : i = 2
      · exact Or.inr (Or.inr h2)
      · simp [Φ, h0, h1, h2] at h

private def swapOcc (i : Φ.Occurrence) : Φ.Occurrence :=
  if i.val = 1 then ⟨2, rfl⟩ else if i.val = 2 then ⟨1, rfl⟩ else i

private theorem starAt_swap (i : Φ.Occurrence) : Φ.starAt i = Φ.starAt (swapOcc i) := by
  obtain ⟨i, hi⟩ := i
  rcases occurrence_Φ hi with rfl | rfl | rfl <;> rfl

/-- **Swapping the two `[−c(X)]` occurrences**, an equivalence of the
constellation with itself. -/
def swapNegatives : Φ.PresentationEquiv Φ where
  occurrence :=
    { forward := swapOcc
      backward := swapOcc
      leftInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_Φ hi with rfl | rfl | rfl <;> rfl
      rightInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_Φ hi with rfl | rfl | rfl <;> rfl }
  star i := RawStar.VariantMap.ofEq (starAt_swap i)

/-- The one-edge diagram through one `[−c(X)]`, transported along the swap, is
the one through the other. -/
private theorem swap_class (first : Bool) :
    SourceDiagram.transport swapNegatives (chosenDiagram first) = chosenDiagram (!first) := by
  change SourceDiagram.transport swapNegatives (sourceDiagramOf (presentedDiagramOver
    (presented first))) = sourceDiagramOf (diagram (!first))
  rw [SourceDiagram.transport_presented]
  refine sourceDiagram_eq_of_iso
    { vertex := IndexBijection.identity _
      edge := IndexBijection.identity _
      starLabel := fun v => ?_
      rayLink := fun f => ?_ }
  · rcases fin_two_cases v with rfl | rfl <;> cases first <;> rfl
  · obtain rfl := fin_one_eq_zero f
    cases first <;> exact Or.inl ⟨rfl, rfl⟩

/-- **Swapping the two `[−c(X)]` exchanges the two classes**, and both keep the
entry `[X]`: the correspondence of classes is a nontrivial permutation, and the
execution is a family indexed by the classes, not a set of entries. -/
theorem swap_exchanges_classes
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    (∀ first : Bool, (RayInjectiveCorrectSaturatedDiagram.transportBijection swapNegatives).forward
        (correctSaturated first) = correctSaturated (!first)) ∧
      ∀ first : Bool, rayInjectiveExecution hMGU
        ((RayInjectiveCorrectSaturatedDiagram.transportBijection swapNegatives).forward
          (correctSaturated first)) = Quotient.mk _ ⟨1, fun _ => X⟩ :=
  ⟨fun first => Subtype.ext (Subtype.ext (swap_class first)),
    fun _ => rayInjectiveExecution_eq_X hMGU _⟩

/-- **Thesis §52.3's execution as a constellation**: `[X] + [X]`. It has two
occurrences, one for each correct saturated class, and the star at each is `[X]`,
up to α and reindexing. -/
theorem printed_example_constellation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    Nonempty (IndexBijection Bool (rayInjectiveExecutionRaw hMGU Φ C).Occurrence) ∧
    ∀ o : (rayInjectiveExecutionRaw hMGU Φ C).Occurrence,
      (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ C).starAt o) : UnorderedAlphaStar σ) =
        Quotient.mk _ ⟨1, fun _ => X⟩ :=
  ⟨⟨classesBijectionBool.trans (rayInjectiveExecutionRaw_occurrences hMGU).symm⟩,
    fun o => (rayInjectiveExecutionRaw_starAt hMGU o).trans (rayInjectiveExecution_eq_X hMGU _)⟩

/-- `[X] + [X]`, as thesis §52.3 prints the execution: the star `[X]` at `0` and
at `1`. -/
def printedExecution : RawConstellation σ :=
  fun i => if i < 2 then some ⟨1, fun _ => X⟩ else none

/-- The classes numbered `0` and `1`, by the census. -/
private noncomputable def classNumber (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) :
    Nat :=
  (classesBijectionBool.backward d).toNat

private theorem classNumber_injective : Function.Injective classNumber := by
  intro d d' h
  have hb : classesBijectionBool.backward d = classesBijectionBool.backward d' := by
    unfold classNumber at h
    cases hd : classesBijectionBool.backward d <;> cases hd' : classesBijectionBool.backward d' <;>
      simp_all
  rw [← classesBijectionBool.rightInv d, ← classesBijectionBool.rightInv d', hb]

private theorem classNumber_forward (b : Bool) :
    classNumber (classesBijectionBool.forward b) = b.toNat :=
  congrArg Bool.toNat (classesBijectionBool.leftInv b)

/-- The classes, numbered `0` and `1`, with the raw star `[X]` for each entry,
are `printedExecution`. -/
private theorem ofFamily_classNumber :
    RawConstellation.ofFamily classNumber (fun _ => ⟨1, fun _ => X⟩) = printedExecution := by
  funext k
  unfold RawConstellation.ofFamily printedExecution
  by_cases hk : k < 2
  · have hex : ∃ d, classNumber d = k := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨_, classNumber_forward false⟩
      · exact ⟨_, classNumber_forward true⟩
    rw [dite_eq_left hex, ite_eq_left hk]
  · have hex : ¬ ∃ d, classNumber d = k := fun ⟨d, hd⟩ =>
      hk (hd ▸ Nat.lt_succ_of_le (Bool.toNat_le _))
    rw [dite_eq_right hex, ite_eq_right hk]

/-- **Thesis §52.3's execution is `[X] + [X]`** as printed, up to equivalence of
presentations: number the two classes `0` and `1`, and present each entry by
`[X]` (`rayInjectiveExecutionRaw_presentationEquivalent_of`). -/
theorem execution_equivalent_printed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    (rayInjectiveExecutionRaw hMGU Φ C).PresentationEquivalent printedExecution := by
  rw [← ofFamily_classNumber]
  exact rayInjectiveExecutionRaw_presentationEquivalent_of hMGU classNumber_injective
    fun d => (rayInjectiveExecution_eq_X hMGU d).symm

/-- **The execution uses up the colour `c`**: the constellation has a link for it
(`link`), and the execution has none (`rayInjectiveExecutionRaw_no_dependencyEdge`). -/
theorem execution_uses_colour
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    Nonempty (DependencyEdge Φ C) ∧
      ¬ Nonempty (DependencyEdge (rayInjectiveExecutionRaw hMGU Φ C) C) :=
  ⟨⟨link true⟩, fun ⟨e⟩ => rayInjectiveExecutionRaw_no_dependencyEdge hMGU Φ C e⟩

/-- **Executing again changes nothing**: the execution, executed again, is still
the printed `[X] + [X]` (`rayInjectiveExecutionRaw_idempotent`). -/
theorem execution_idempotent_printed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ C) C).PresentationEquivalent
      printedExecution :=
  let ⟨e⟩ := execution_equivalent_printed hMGU
  ⟨(rayInjectiveExecutionRaw_idempotent hMGU Φ C).trans e⟩

end TranscendentalSyntax.SourceStellar.ExecutionMultiplicity
