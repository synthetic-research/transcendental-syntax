import Calibration.PreExecutionCounterexample
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.PartialExecutionRoundTrip

/-!
# Contracting into an execution

Calibrations of `PartialExecutionContraction` and `PartialExecutionRoundTrip` (#135,
gate 5, core parts 4c and 4d).

**Nothing executed first.** On #180's constellation
`Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`, which is objective
(`PreExecutionCounterexample.objective`), with `A = {±a}` and `B` empty:
- the hypotheses of the contraction hold for every ray-injective, correct and
  saturated diagram over `Φ` for `{±a}` (`hypotheses`), as `{±a}` and the empty
  selection are closed under `op` and disjoint;
- so every such diagram contracts to a correct saturated diagram over `Ex_∅(Φ)`
  (`contraction_correct_saturated`);
- each part is one star (`part_single`): with nothing executed, there is no link.

**A part of two stars.** On `Φ = [+a(X), +b(Y)] + [−b(0)] + [−a(Z)]`, with
`A = {±a}` and `B = {±b}`:
- `Φ` is objective (`path_objective`), and the selections are disjoint and closed
  under `op`, so the path `[−b(0)] — [+a(X), +b(Y)] — [−a(Z)]` (`pathPresented`)
  satisfies the hypotheses of the contraction (`path_hypotheses`): it is
  ray-injective (`path_rayInjective`), correct, by `Y ↦ 0` and `Z ↦ X`
  (`path_correct`), and saturated, as it uses every ray (`path_saturated`);
- its parts for `B` are the `B`-pair, part `0`, and `[−a(Z)]`, part `1`, of two
  vertices and one (`path_parts`), and its one link is the `a`-link
  (`path_linkAt`);
- so its contraction has two vertices and one edge (`pathContraction_counts`),
  from the part of the `B`-pair to that of `[−a(Z)]`, at the ports of `+a(X)` and
  `−a(Z)` (`pathContraction_edge`), and it is correct and saturated
  (`pathContraction_correct_saturated`);
- expanding the contraction gives the path back, up to isomorphism
  (`pathRoundTrip`), so in its class (`pathRoundTrip_class`): the isomorphism sends
  the expansion's one link to the `a`-link (`pathRoundTrip_link`), and the vertex of
  the part of `[−a(Z)]` to `[−a(Z)]` (`pathRoundTrip_vertexNegA`).

The rays of the execution at the edge's ends depend on the chosen variants of the
stars of `Ex_B(Φ)`, so the positions there are not computed.
-/

namespace TranscendentalSyntax.SourceStellar.PartialContractionExamples

open PreExecutionCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## Nothing executed first -/

/-- No link of `Φ` for the empty selection. -/
private theorem no_link_empty : DependencyEdge Φ (fun _ _ => False) → False :=
  fun e => HasSelectedColour.not_empty e.dual.1

/-- **The hypotheses of the contraction hold** for every ray-injective, correct and
saturated diagram over `Φ` for `{±a}`, with nothing executed first. -/
theorem hypotheses (δ : PresentedDiagram Φ (fun p f => SA p f ∨ False))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => SA p f ∨ False))) :
    ContractionHypotheses (A := SA) (B := fun _ _ => False) δ where
  rayInjective := hi
  correct := hc
  saturated := hsat
  objective := objective
  opClosedA := fun _ _ h => h
  opClosedB := opClosed_empty
  disjoint := fun _ _ _ h => h

/-- **Every correct saturated diagram over `Φ` for `{±a}` contracts to a correct
saturated diagram over `Ex_∅(Φ)`.** -/
theorem contraction_correct_saturated (δ : PresentedDiagram Φ (fun p f => SA p f ∨ False))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => SA p f ∨ False))) :
    (presentedDiagramOver (contraction hMGU (hypotheses δ hi hc hsat))).correct2022 ∧
      RayInjectiveSaturated (⟨sourceDiagramOf
        (presentedDiagramOver (contraction hMGU (hypotheses δ hi hc hsat))),
        contraction_rayInjective hMGU (hypotheses δ hi hc hsat)⟩ :
          RayInjectiveDiagram _ (fun p f => SA p f ∨ False)) :=
  ⟨contraction_correct hMGU (hypotheses δ hi hc hsat),
    contraction_saturated hMGU (hypotheses δ hi hc hsat)⟩

/-- **Each part is one star**: with nothing executed, no part has a link. -/
theorem part_single (δ : PresentedDiagram Φ (fun p f => SA p f ∨ False))
    (k : Fin ((presentedDiagramOver δ).partCount (fun _ _ => False))) :
    (contractionPart δ k).diagram.presentation.graph.vertexCount = 1 :=
  DiagramOver.vertexCount_eq_one_of_unlinked no_link_empty (contractionPart δ k)

/-! ## A part of two stars -/

/-! ### The constellation -/

/-- `[−a(Z)]`. -/
def starNegA : Star σ 1 := fun _ => colA false (.var 0)

/-- `Φ = [+a(X), +b(Y)] + [−b(0)] + [−a(Z)]`. -/
def Φpath : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starSep⟩ else if i = 1 then some ⟨1, starB⟩
  else if i = 2 then some ⟨1, starNegA⟩ else none

/-- The colour `b`, with either polarity. -/
def Sb : Bool → Nat → Prop := fun _ f => f = 3

private theorem rename_zero (ρ : Nat → Nat) : Term.rename ρ zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem opposite_zero : Term.opposite zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem subst_zero (θ : Nat → Term σ) : Term.subst θ zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem plain_zero : PlainTerm zero :=
  PlainTerm.app (σ := σ) 0 Fin.elim0 fun i => (i : Fin 0).elim0

/-- The rays of `Φ`: `+a(X)` and `+b(Y)` at star `0`, `−b(0)` at star `1` and
`−a(Z)` at star `2`. -/
private theorem path_ray {i : Nat} (r : IndexedRay Φpath i) :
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
    let s : IndexedRay Φpath 0 := { count := 2, star := starSep, found := hs, index := ⟨r.index.val, hb⟩ }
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

/-- **`Φ` is objective**: every ray is a colour applied to an uncoloured argument. -/
theorem path_objective : Φpath.Objective := by
  intro i r
  rcases path_ray r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact .inr ⟨true, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨true, 3, Or.inr (Or.inl rfl), fun _ => .var 1, rfl, fun _ => .var 1⟩
  · exact .inr ⟨false, 3, Or.inr (Or.inl rfl), fun _ => zero, rfl, fun _ => plain_zero⟩
  · exact .inr ⟨false, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩

/-! ### The path -/

/-- `+a(X)`. -/
def rayAX : IndexedRay Φpath 0 := { count := 2, star := starSep, found := rfl, index := 0 }

/-- `+b(Y)`. -/
def rayBY : IndexedRay Φpath 0 := { count := 2, star := starSep, found := rfl, index := 1 }

/-- `−b(0)`. -/
def rayB0 : IndexedRay Φpath 1 := { count := 1, star := starB, found := rfl, index := 0 }

/-- `−a(Z)`. -/
def rayAZ : IndexedRay Φpath 2 := { count := 1, star := starNegA, found := rfl, index := 0 }

/-- The link `+b(Y)`, `−b(0)`. -/
def bLinkY : DependencyEdge Φpath (fun p f => SA p f ∨ Sb p f) where
  source := 0
  target := 1
  left := rayBY
  right := rayB0
  dual := by
    refine ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => zero, ?_⟩
    show colB true zero = colB true (Term.subst _ (Term.opposite (Term.rename _ zero)))
    rw [rename_zero, opposite_zero, subst_zero]

/-- The link `+a(X)`, `−a(Z)`. -/
def aLinkZ : DependencyEdge Φpath (fun p f => SA p f ∨ Sb p f) where
  source := 0
  target := 2
  left := rayAX
  right := rayAZ
  dual := ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩

/-- Edge `0` from vertex `0` to vertex `1`, edge `1` from vertex `0` to vertex `2`. -/
def pathGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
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

private theorem pathGraph_connected : pathGraph.Connected := by
  have h0 : ∀ v : Fin 3, pathGraph.Walk (0 : Fin 3) v := by
    intro v
    rcases fin_three_cases v with rfl | rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (h0 u).symm.trans (h0 v)⟩

/-- **The path** `[−b(0)] — [+a(X), +b(Y)] — [−a(Z)]` for `A ∪ B`: vertices `0`, `1`
and `2` at the three stars, the `b`-link as edge `0` and the `a`-link as edge `1`. -/
def pathPresented : PresentedDiagram Φpath (fun p f => SA p f ∨ Sb p f) where
  presentation :=
    { graph := pathGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_three_cases v with rfl | rfl | rfl <;> rfl
          edge := fun e => if e.val = 0 then bLinkY else aLinkZ
          preservesSource := fun e => by
            rcases fin_two_cases e with rfl | rfl <;> rfl
          preservesTarget := fun e => by
            rcases fin_two_cases e with rfl | rfl <;> rfl } }
  connected := pathGraph_connected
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
theorem path_rayInjective : DiagramRayInjective (presentedDiagramOver pathPresented) := by
  intro p e f he hf
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
  · rfl
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rcases he with he | he <;> rcases hf with hf | hf <;> exact absurd (he.trans hf.symm) (by decide)
  · rfl

/-- **The path is correct**: `Y ↦ 0` at vertex `0` and `Z ↦ X` at vertex `2` solve
`b(Y) = b(0)` and `a(X) = a(Z)`. -/
theorem path_correct : (presentedDiagramOver pathPresented).correct2022 := by
  refine ⟨fun v x => if v.val = 0 ∧ x = 1 then zeroS
    else if v.val = 2 ∧ x = 0 then .var (0 : Fin 3) 0 else .var v x, fun e => ?_⟩
  rcases fin_two_cases e with rfl | rfl
  · exact congrArg (ScopedTerm.app (.plain 3)) (funext fun _ =>
      congrArg (ScopedTerm.app (.plain 0)) (funext fun i => Fin.elim0 i))
  · rfl

/-- Every ray of `Φ` is at a port of the path that an edge uses. -/
private theorem path_incident {i : Nat} (r : IndexedRay Φpath i) (v : Fin 3) (hv : i = v.val) :
    PortIncident (presentedDiagramOver pathPresented) ⟨v, r.index.val⟩ := by
  rcases path_ray r with ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ | ⟨h, hk, -⟩ <;> rw [hk]
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 0 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inl rfl⟩
  · obtain rfl : v = 1 := Fin.ext (hv.symm.trans h)
    exact ⟨(0 : Fin 2), Or.inr rfl⟩
  · obtain rfl : v = 2 := Fin.ext (hv.symm.trans h)
    exact ⟨(1 : Fin 2), Or.inr rfl⟩

/-- **The path is saturated**: it uses every ray, so no free port can be linked
(`rayInjectiveSaturated_of_not_linkable`). -/
theorem path_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver pathPresented),
      path_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φpath) (fun p f => SA p f ∨ Sb p f)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hinc ⟨out, d, hd, hk⟩
  apply hinc
  cases out with
  | true =>
      have hk' : d.left.index.val = k := hk
      rw [← hk']
      exact path_incident d.left v hd
  | false =>
      have hk' : d.right.index.val = k := hk
      rw [← hk']
      exact path_incident d.right v hd

/-- **The path satisfies the hypotheses of the contraction**, for `A = {±a}` and
`B = {±b}`. -/
theorem path_hypotheses : ContractionHypotheses (A := SA) (B := Sb) pathPresented where
  rayInjective := path_rayInjective
  correct := path_correct
  saturated := path_saturated
  objective := path_objective
  opClosedA := fun _ _ h => h
  opClosedB := fun _ _ h => h
  disjoint := fun _ f ha hb => by
    change f = 2 at ha
    change f = 3 at hb
    omega

/-! ### Its parts and its link -/

private instance : NeZero (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount :=
  ⟨by decide⟩

private instance : NeZero (presentedDiagramOver pathPresented).diagram.presentation.graph.edgeCount :=
  ⟨by decide⟩

private theorem edge_cases
    (e : Fin (presentedDiagramOver pathPresented).diagram.presentation.graph.edgeCount) :
    e = 0 ∨ e = 1 :=
  fin_two_cases e

/-- The `b`-link is an edge for `B`. -/
private theorem partEdge_b : (presentedDiagramOver pathPresented).PartEdge Sb 0 := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun _ => zero, ?_⟩
  show colB true zero = colB true (Term.subst _ (Term.opposite (Term.rename _ zero)))
  rw [rename_zero, opposite_zero, subst_zero]

/-- The `a`-link is not: `+a(X)` has no colour in `B`. -/
private theorem not_partEdge_a : ¬ (presentedDiagramOver pathPresented).PartEdge Sb 1 := by
  rintro ⟨h, -, -⟩
  rcases h with h | ⟨_, h⟩
  · change (2 : Nat) = 3 at h
    omega
  · exact h

/-- A walk along edges for `B` from or to vertex `2` stays there: they join only
vertices `0` and `1`. -/
private theorem walk_two
    {u w : Fin (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount}
    (h : (presentedDiagramOver pathPresented).diagram.presentation.graph.PWalk
      ((presentedDiagramOver pathPresented).PartEdge Sb) u w) : u = 2 ↔ w = 2 := by
  induction h with
  | refl _ => exact Iff.rfl
  | step e he adj _ ih =>
      rcases edge_cases e with rfl | rfl
      · rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> rw [h2] at ih <;>
          exact ⟨fun h => absurd h (by decide), fun h => absurd (ih.mpr h) (by decide)⟩
      · exact absurd he not_partEdge_a

private theorem walk_10 : (presentedDiagramOver pathPresented).diagram.presentation.graph.PWalk
    ((presentedDiagramOver pathPresented).PartEdge Sb) 1 0 :=
  .step 0 partEdge_b (Or.inr ⟨rfl, rfl⟩) (.refl _)

private theorem head_eq_of_eq {α : Type} {l : List α} (h : l ≠ []) {a : α} {t : List α}
    (e : l = a :: t) : l.head h = a := by
  subst e
  rfl

/-- Vertex `0` represents its part: it comes first. -/
private theorem rep_zero : (presentedDiagramOver pathPresented).diagram.presentation.graph.rep
    ((presentedDiagramOver pathPresented).PartEdge Sb) 0 = 0 := by
  unfold FiniteMultigraph.rep
  apply head_eq_of_eq
  unfold FiniteMultigraph.reachable
  rw [show List.finRange (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount =
    0 :: [1, 2] from rfl, List.filter_cons_of_pos]
  simpa using (FiniteMultigraph.PWalk.refl 0 : (presentedDiagramOver pathPresented).diagram.presentation.graph.PWalk
    ((presentedDiagramOver pathPresented).PartEdge Sb) 0 0)

private theorem rep_one : (presentedDiagramOver pathPresented).diagram.presentation.graph.rep
    ((presentedDiagramOver pathPresented).PartEdge Sb) 1 = 0 :=
  (FiniteMultigraph.rep_eq_of_walk walk_10).trans rep_zero

private theorem rep_two : (presentedDiagramOver pathPresented).diagram.presentation.graph.rep
    ((presentedDiagramOver pathPresented).PartEdge Sb) 2 = 2 :=
  ((walk_two (FiniteMultigraph.walk_rep 2)).mp rfl)

private theorem reps_eq : (presentedDiagramOver pathPresented).diagram.presentation.graph.reps
    ((presentedDiagramOver pathPresented).PartEdge Sb) = [0, 2] := by
  have h01 : (0 : Fin (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount) ≠ 1 := by
    decide
  unfold FiniteMultigraph.reps
  rw [show List.finRange (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount =
    [0, 1, 2] from rfl]
  simp [rep_zero, rep_one, rep_two, h01]

private theorem component_one :
    (presentedDiagramOver pathPresented).partOf Sb 1 = (presentedDiagramOver pathPresented).partOf Sb 0 :=
  FiniteMultigraph.component_eq_iff.mpr walk_10

private theorem component_two :
    (presentedDiagramOver pathPresented).partOf Sb 2 ≠ (presentedDiagramOver pathPresented).partOf Sb 0 :=
  fun h => absurd ((walk_two (FiniteMultigraph.component_eq_iff.mp h)).mp rfl) (by decide)

/-- **The parts for `B`**: two, the `B`-pair, vertices `0` and `1`, as part `0`, and
`[−a(Z)]`, vertex `2`, as part `1`. -/
theorem path_parts :
    (presentedDiagramOver pathPresented).partCount Sb = 2 ∧
      ((presentedDiagramOver pathPresented).partOf Sb 0).val = 0 ∧
      ((presentedDiagramOver pathPresented).partOf Sb 1).val = 0 ∧
      ((presentedDiagramOver pathPresented).partOf Sb 2).val = 1 ∧
      (contractionPart pathPresented
        ((presentedDiagramOver pathPresented).partOf Sb 0)).diagram.presentation.graph.vertexCount = 2 ∧
      (contractionPart pathPresented
        ((presentedDiagramOver pathPresented).partOf Sb 2)).diagram.presentation.graph.vertexCount = 1 := by
  have hrange : List.finRange (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount =
      [0, 1, 2] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.reps
      ((presentedDiagramOver pathPresented).PartEdge Sb)).length = 2
    rw [reps_eq]
    rfl
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.reps
      ((presentedDiagramOver pathPresented).PartEdge Sb)).idxOf
        ((presentedDiagramOver pathPresented).diagram.presentation.graph.rep
          ((presentedDiagramOver pathPresented).PartEdge Sb) 0) = 0
    rw [reps_eq, rep_zero]
    rfl
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.reps
      ((presentedDiagramOver pathPresented).PartEdge Sb)).idxOf
        ((presentedDiagramOver pathPresented).diagram.presentation.graph.rep
          ((presentedDiagramOver pathPresented).PartEdge Sb) 1) = 0
    rw [reps_eq, rep_one]
    rfl
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.reps
      ((presentedDiagramOver pathPresented).PartEdge Sb)).idxOf
        ((presentedDiagramOver pathPresented).diagram.presentation.graph.rep
          ((presentedDiagramOver pathPresented).PartEdge Sb) 2) = 1
    rw [reps_eq, rep_two]
    rfl
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.componentVertices
      ((presentedDiagramOver pathPresented).PartEdge Sb)
        ((presentedDiagramOver pathPresented).partOf Sb 0)).length = 2
    unfold FiniteMultigraph.componentVertices
    rw [hrange]
    simp [component_one, component_two]
  · show ((presentedDiagramOver pathPresented).diagram.presentation.graph.componentVertices
      ((presentedDiagramOver pathPresented).PartEdge Sb)
        ((presentedDiagramOver pathPresented).partOf Sb 2)).length = 1
    unfold FiniteMultigraph.componentVertices
    rw [hrange]
    simp [component_one, Ne.symm component_two]

private theorem links_eq : (presentedDiagramOver pathPresented).links Sb = [1] := by
  show FiniteMultigraph.linkList _ _ = _
  unfold FiniteMultigraph.linkList
  rw [show List.finRange (presentedDiagramOver pathPresented).diagram.presentation.graph.edgeCount =
    [0, 1] from rfl]
  simp [partEdge_b, not_partEdge_a]

/-- **The one link is the `a`-link**, edge `1`. -/
theorem path_linkAt (j : Fin ((presentedDiagramOver pathPresented).links Sb).length) :
    (presentedDiagramOver pathPresented).linkAt Sb j = 1 := by
  have h : (presentedDiagramOver pathPresented).linkAt Sb j ∈
      (presentedDiagramOver pathPresented).links Sb :=
    (((presentedDiagramOver pathPresented).linkNumbering Sb).forward j).property
  exact List.mem_singleton.mp
    (Eq.mp (congrArg (fun l => (presentedDiagramOver pathPresented).linkAt Sb j ∈ l) links_eq) h)

/-- **The contraction of the path has two vertices and one edge**: one per part,
and one per link. -/
theorem pathContraction_counts :
    (contraction hMGU path_hypotheses).presentation.graph.vertexCount = 2 ∧
      (contraction hMGU path_hypotheses).presentation.graph.edgeCount = 1 :=
  ⟨path_parts.1, congrArg List.length links_eq⟩

/-- **Its edge goes from the part of the `B`-pair to that of `[−a(Z)]`, at the ports
of `+a(X)` and `−a(Z)`** (`portOrigin_linkEnd`). -/
theorem pathContraction_edge (j : Fin ((presentedDiagramOver pathPresented).links Sb).length) :
    (contraction hMGU path_hypotheses).presentation.graph.source j =
        (presentedDiagramOver pathPresented).partOf Sb 0 ∧
      (contraction hMGU path_hypotheses).presentation.graph.target j =
        (presentedDiagramOver pathPresented).partOf Sb 2 ∧
      portOrigin hMGU path_hypotheses (linkEndPart j true)
          (linkEndPos hMGU path_hypotheses j true).val = ⟨⟨0, by decide⟩, 0⟩ ∧
      portOrigin hMGU path_hypotheses (linkEndPart j false)
          (linkEndPos hMGU path_hypotheses j false).val = ⟨⟨2, by decide⟩, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (presentedDiagramOver pathPresented).partOf Sb
      (pathPresented.presentation.graph.source ((presentedDiagramOver pathPresented).linkAt Sb j)) = _
    rw [path_linkAt]
    rfl
  · show (presentedDiagramOver pathPresented).partOf Sb
      (pathPresented.presentation.graph.target ((presentedDiagramOver pathPresented).linkAt Sb j)) = _
    rw [path_linkAt]
    rfl
  · refine (portOrigin_linkEnd hMGU path_hypotheses j true).trans ?_
    show pathPresented.presentation.leftPort ((presentedDiagramOver pathPresented).linkAt Sb j) = _
    rw [path_linkAt]
    rfl
  · refine (portOrigin_linkEnd hMGU path_hypotheses j false).trans ?_
    show pathPresented.presentation.rightPort ((presentedDiagramOver pathPresented).linkAt Sb j) = _
    rw [path_linkAt]
    rfl

/-- **The contraction of the path is correct and saturated.** -/
theorem pathContraction_correct_saturated :
    (presentedDiagramOver (contraction hMGU path_hypotheses)).correct2022 ∧
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (contraction hMGU path_hypotheses)),
        contraction_rayInjective hMGU path_hypotheses⟩ :
          RayInjectiveDiagram _ (fun p f => SA p f ∨ Sb p f)) :=
  ⟨contraction_correct hMGU path_hypotheses, contraction_saturated hMGU path_hypotheses⟩

/-! ### The round trip -/

/-- **Expanding the contraction of the path gives the path back**, up to isomorphism
(`expansionContractionIsomorphism`). -/
noncomputable def pathRoundTrip :
    DiagramOverIsomorphism (expandedDiagram hMGU (contraction hMGU path_hypotheses)
      (contraction_rayInjective hMGU path_hypotheses)) (presentedDiagramOver pathPresented) :=
  expansionContractionIsomorphism hMGU path_hypotheses

/-- **So the path is in the class of the expansion of its contraction.** -/
theorem pathRoundTrip_class :
    sourceDiagramOf (expandedDiagram hMGU (contraction hMGU path_hypotheses)
      (contraction_rayInjective hMGU path_hypotheses)) =
      sourceDiagramOf (presentedDiagramOver pathPresented) :=
  sourceDiagram_eq_of_iso (pathRoundTrip hMGU)

/-- **The round trip sends the expansion's one link to the `a`-link**, edge `1`
(`expansionContractionIsomorphism_linkEdge`). -/
theorem pathRoundTrip_link (j : Fin ((presentedDiagramOver pathPresented).links Sb).length) :
    (pathRoundTrip hMGU).edge.forward ((contractionExpansion hMGU path_hypotheses).linkEdge j) =
      1 :=
  (expansionContractionIsomorphism_linkEdge hMGU path_hypotheses j).trans (path_linkAt j)

/-- **And the vertex of the part of `[−a(Z)]` to vertex `2`, `[−a(Z)]`**, whatever the
part's isomorphism: that part has no other vertex
(`expansionContractionIsomorphism_embed`). -/
theorem pathRoundTrip_vertexNegA
    (a : Fin ((contractionExpansion hMGU path_hypotheses).vertexCount
      ((presentedDiagramOver pathPresented).partOf Sb 2))) :
    (pathRoundTrip hMGU).vertex.forward ((contractionExpansion hMGU path_hypotheses).embed
      ((presentedDiagramOver pathPresented).partOf Sb 2) a) = 2 := by
  have only : ∀ v : Fin (presentedDiagramOver pathPresented).diagram.presentation.graph.vertexCount,
      (presentedDiagramOver pathPresented).partOf Sb v =
        (presentedDiagramOver pathPresented).partOf Sb 2 → v = 2 := by
    intro v hv
    rcases fin_three_cases v with rfl | rfl | rfl
    · exact absurd hv.symm component_two
    · exact absurd (component_one.symm.trans hv).symm component_two
    · rfl
  exact (expansionContractionIsomorphism_embed hMGU path_hypotheses _ a).trans
    (only _ ((presentedDiagramOver pathPresented).partOf_partVertex _ _))

end TranscendentalSyntax.SourceStellar.PartialContractionExamples
