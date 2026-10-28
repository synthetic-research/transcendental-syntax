import Calibration.ProofStructureTestExamples
import Calibration.TreeComponentsExamples
import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.ProofStructureOrthogonality
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# Unfolding cycles: #207's loop and ES2022 Figure 29

Calibrations of `CyclicCovers` (#135; the proofs of ES2022 Thm 4.31 and Cor 4.32, thesis
Thm 68.19 and Cor 68.21).

- **#207's loop.** In #202's `[+b(X), −b(X)]` with `{±b}`, the star once with its `+b(X)`
  linked to its own `−b(X)` (`loopDiagram`) is ray-injective, saturated and correct, and
  its loop lies on a cycle (`loop_onCycle`). Its covers are the cycles through `k + 1`
  copies of the star (`loopCover`); with two levels the cover is #207's cycle through two
  copies (`loopCover_one`). So the star lies in infinitely many correct saturated classes
  (`loop_not_finiteClasses`), as thesis §51.14 says of `[−a(X), +a(X)]`: it "has
  infinitely many saturated correct circular closed diagrams all actualising to `[]`".
  Each ray of the star is linkable, so every class is closed (`loop_closed`) and every
  entry is `[]` (`loop_entry`). Counting entries as a set, the execution has the single
  entry `[]` (`loop_singleEntry`): Example 4.21's `Σ_{i=1}^∞ []` read as a set is `{[]}`.
- **ES2022 Figure 29** (thesis Figure 68.2). `ProofStructureTestExamples.figure29`, the
  axiom `(1, 2)` and the tensor `3 = 1 ⊗ 2`, is well formed (`figure29_wellFormed`) and
  incorrect (`figure29_not_correctMIX`). Its test `Φ` and the vehicle `Ψ` it faces
  (`figure29_test29`, `figure29_vehicle29`), with each star once and the five links
  between them (`diagram29`), give a correct saturated ray-injective diagram
  (`diagram29_correct`, `diagram29_saturated`, `diagram29_rayInjective`). Its link from
  the first atom to the vehicle lies on the cycle atom, vehicle, atom, tensor
  (`diagram29_onCycle`), and its one free port is the conclusion's root `p₃(X)`
  (`diagram29_freePort_iff`).
  - **The criterion rejects the structure.** `Φ ⊥^fin Ψ` fails, counting classes and on
    sets of entries, and so does `Φ ⊥^1 Ψ` (`figure29_not_orthogonalFinClasses`,
    `figure29_not_orthogonalFin`, `figure29_not_orthogonalOne`). Through #224's and
    #204's instances of Lemma 5.2, `Ex(Φ) ⊎ Ψ` fails `⊥^fin` in both readings too
    (`figure29_execution_not_orthogonalFin`).
  - **Figure 30** (thesis Figure 68.3) unfolds the cycle twice. The constructed cover with
    two levels corresponds to that unfolding; the drawing itself is not encoded, so no
    theorem identifies the two. Every ray of `Φ ⊎ Ψ` has the one variable `X`
    (`union29_oneVariable`), and linked rays have one colour-erased term
    (`union29_equalLinked`), so by #209 the entry of the cover with `k + 1` levels is
    `[p₃(X), …, p₃(X)]`, with `k + 1` roots (`cover29_entry`, `cover29_size`). The caption
    prints `[p₃(X₉), p₃(X₁₀)]`, with two variables, and the cover's entry is not a variant
    of it (`figure30_caption`). That the drawing's own equations identify `X₉` and `X₁₀`
    is read from the figure, not formalised.

Scope: the ray-injective reconstruction of ES2022's execution, the entries under `hMGU`,
with `{±c, ±t}` for Figure 29. Figure 29's diagram is built by hand and checked here. For
a well-formed proof-structure whose test and vehicle are constructed, a cycle of the
switching graph `S^ϕ` lifts to a closed walk of the dependency graph that does not go back
(`ProofStructure.exists_dependencyCycle_of_hasCycle_withCuts`, in `CorrectionGraphsCuts`),
one of the consequences of Lemma 4.28's correspondence proved there.
`DependencyCycles` turns that walk into such a diagram, the diagram of the walk's
component, with an edge on a cycle (`RawConstellation.exists_onCycle_of_closedWalk`),
given bounded support, unique partners and correct diagrams, which
`ProofStructureTestUnion` and `ProofStructureTestUnionCuts` prove for the test beside its
vehicle.
`DependencyCyclesExamples` rederives Figure 29's results that way.
-/

namespace TranscendentalSyntax.SourceStellar.CyclicCoversExamples

/-! ## #207's loop -/

section Loop

open PreExecutionCounterexample UniquePartnersExamples TreeComponentsExamples

/-- One vertex with one loop. -/
def loopGraph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 1
  source _ := 0
  target _ := 0

private theorem fin1_eq (u v : Fin 1) : u = v :=
  Fin.ext (by have := u.isLt; have := v.isLt; omega)

/-- **#207's loop as a diagram**: the star `[+b(X), −b(X)]` once, its `+b(X)` linked to
its own `−b(X)` (#207's `loopLink`). -/
def loopDiagram : PresentedDiagram Φloop Sb where
  presentation :=
    { graph := loopGraph
      map :=
        { vertex := fun _ => 0
          vertexDefined := fun _ => rfl
          edge := fun _ => loopLink
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨by decide, fun u v => by
    rw [fin1_eq u v]
    exact .refl _⟩
  rayLinksSimple := ⟨fun _ h => Nat.zero_ne_one (congrArg RayPort.position h),
    fun e f hef => absurd (fin1_eq e f) hef⟩

/-- The loop. -/
def loopEdge : Fin loopDiagram.presentation.graph.edgeCount := ⟨0, Nat.zero_lt_one⟩

/-- **The loop lies on a cycle**: its two ends are one vertex. -/
theorem loop_onCycle : loopDiagram.presentation.graph.OnCycle loopEdge := .refl _

/-- The loop's star has two rays. -/
private theorem loop_ray {j : Nat} (r : IndexedRay Φloop j) : j = 0 ∧ r.index.val < 2 := by
  have hlt := r.index.isLt
  by_cases h0 : j = 0
  · subst h0
    have hs : Φloop 0 = some ⟨2, starLoop⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    exact ⟨rfl, by omega⟩
  · have hn : Φloop j = none := by simp [Φloop, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

theorem loop_rayInjective : DiagramRayInjective (presentedDiagramOver loopDiagram) :=
  fun _ e f _ _ => fin1_eq e f

/-- **The loop is saturated**: both rays of its star are at the loop. -/
theorem loop_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver loopDiagram),
      loop_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φloop) Sb) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, -, hk⟩
  apply hfree
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  have hlt : k < 2 := by
    rw [← hk']
    cases out
    · exact (loop_ray d.right).2
    · exact (loop_ray d.left).2
  rw [fin1_eq v 0]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨loopEdge, Or.inl rfl⟩
  · exact ⟨loopEdge, Or.inr rfl⟩

/-- **The loop is correct**: its link only renames (#199). -/
theorem loop_correct : (presentedDiagramOver loopDiagram).correct2022 :=
  ⟨_, (presentedDiagramOver loopDiagram).renamingSolution_solves loop_renamingLinked⟩

/-- The class of the cover of the loop with `k + 1` levels: the cycle through `k + 1`
copies of the star, each copy's `+b(X)` linked to the next copy's `−b(X)`. -/
abbrev loopCover (k : Nat) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φloop) Sb :=
  RayInjectiveCorrectSaturatedDiagram.cyclicCover (presentedDiagramOver loopDiagram)
    loop_rayInjective loop_saturated loop_correct loopEdge loop_onCycle k

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- **With two levels, the cover is #207's cycle through two copies** (`twoCopiesClass`). -/
theorem loopCover_one : loopCover 1 = twoCopiesClass := by
  apply Subtype.ext
  apply Subtype.ext
  apply sourceDiagram_eq_of_iso
  exact
    { vertex := IndexBijection.identity (Fin 2)
      edge := IndexBijection.identity (Fin 2)
      starLabel := fun _ => rfl
      rayLink := fun e => by
        rcases fin2_cases e with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩ }

/-- **The loop's star lies in infinitely many correct saturated classes**: the covers of the
loop, ES2022's unfolded cycles. -/
theorem loop_not_finiteClasses : ¬ Φloop.FiniteClasses Sb :=
  RawConstellation.not_finiteClasses_of_onCycle (presentedDiagramOver loopDiagram)
    loop_rayInjective loop_saturated loop_correct loopEdge loop_onCycle

/-- **Every class of the loop's star is closed**: each ray of the star is linkable, so a
saturated diagram has a link at each of its ports. -/
theorem loop_closed (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φloop) Sb) :
    DiagramClosed (presentedDiagramOver D.onRaw) := by
  rintro ⟨p, havail, hfree⟩
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  apply hsat p hfree
  obtain ⟨r, hr⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p havail
  obtain ⟨hlabel, hlt⟩ := loop_ray r
  rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h
  · exact ⟨true, loopLink, hlabel.symm, h.symm.trans hr⟩
  · exact ⟨false, loopLink, hlabel.symm, h.symm.trans hr⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **So every entry is the empty star**: `Ex(Φ)` has the one entry `[]`, counted as a set,
though its classes are infinitely many. -/
theorem loop_entry (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φloop) Sb) :
    rayInjectiveExecution hMGU D = UnorderedAlphaStar.empty := by
  have hD : D = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver D.onRaw)
      D.onRaw_rayInjective (loop_closed D) D.onRaw_correct :=
    Subtype.ext (Subtype.ext D.onRaw_class.symm)
  exact (congrArg (rayInjectiveExecution hMGU) hD).trans
    (rayInjectiveExecution_ofClosed hMGU _ _ _ _)

/-- **The loop's execution has a single entry**, `[]`. -/
theorem loop_singleEntry : SingleEntry (rayInjectiveExecutionEntries hMGU Φloop Sb) :=
  ⟨UnorderedAlphaStar.empty, fun _ => ⟨fun ⟨D, hD⟩ => hD ▸ loop_entry hMGU D,
    fun hs => ⟨loopCover 0, hs ▸ loop_entry hMGU _⟩⟩⟩

end Loop

/-! ## ES2022 Figure 29 -/

section Figure29

open MLL MLL.ProofStructure MLL.ProofStructureTestExamples

/-- `±t.p₃(π·X)`. -/
def tRay29 (b : Bool) (π : List Branch) : Term signature :=
  colouredWith .t b (located (3 : Fin 4) (pathTerm π))

/-- `±c.p_v(g·X)`. -/
def cRay29 (b : Bool) (v : Fin 4) : Term signature :=
  coloured b (located v gX)

/-- The star of the atom `1`: `[−t.p₃(l·X), +c.p₁(g·X)]`. -/
def atomStarL : RawStar signature := binaryStar (tRay29 false [.left]) (cRay29 true 1)

/-- The star of the atom `2`: `[−t.p₃(r·X), +c.p₂(g·X)]`. -/
def atomStarR : RawStar signature := binaryStar (tRay29 false [.right]) (cRay29 true 2)

/-- The star of the tensor `3 = 1 ⊗ 2`: `[−c.p₁(g·X), −c.p₂(g·X), +c.p₃(g·X)]`. -/
def tensorStar29 : RawStar signature :=
  ternaryStar (cRay29 false 1) (cRay29 false 2) (cRay29 true 3)

/-- The star of the conclusion `3`: `[−c.p₃(g·X), p₃(X)]`. -/
def conclusionStar29 : RawStar signature :=
  binaryStar (cRay29 false 3) (located (3 : Fin 4) X)

/-- The vehicle's star: `[+t.p₃(l·X), +t.p₃(r·X)]`. -/
def vehicleStar29 : RawStar signature := binaryStar (tRay29 true [.left]) (tRay29 true [.right])

/-- Figure 29's test. -/
def test29 : RawConstellation signature :=
  RawConstellation.ofList [atomStarL, atomStarR, tensorStar29, conclusionStar29]

/-- The vehicle it faces. -/
def vehicle29 : RawConstellation signature := RawConstellation.ofList [vehicleStar29]

/-- **They are #198's test and vehicle of `figure29`.** -/
theorem figure29_test29 : figure29.test? [] = some test29 := rfl

theorem figure29_vehicle29 : figure29.testVehicle? = some vehicle29 := rfl

/-- **`figure29` is well formed** (Def 4.1), so its incorrectness
(`figure29_not_correctMIX`) is the cycle of its switching graph. -/
theorem figure29_wellFormed : figure29.WellFormed = true := by decide

/-- The test beside the vehicle: the atoms at `0` and `2`, the tensor at `4`, the
conclusion at `6`, and the vehicle at `1`. -/
abbrev union29 : RawConstellation signature := test29.disjointUnion vehicle29

/-- `±t.p₃(π·X)` and `∓t.p₃(π·X)` are linked for `{±c, ±t}`. -/
theorem dual_tRay29 (b : Bool) (π : List Branch) :
    Dual selectCT (tRay29 b π) (tRay29 (!b) π) := by
  refine ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => X, ?_⟩
  show colouredWith .t b (located (3 : Fin 4)
      (Term.subst (fun _ => X) (Term.rename (fun x => 2 * x) (pathTerm π)))) =
    colouredWith .t (!!b) (located (3 : Fin 4) (Term.subst (fun _ => X)
      (Term.opposite (Term.rename (fun x => 2 * x + 1) (pathTerm π)))))
  rw [Bool.not_not, PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_pathTerm π)),
    Term.subst_rename, Term.subst_rename]

/-- `±c.p_v(g·X)` and `∓c.p_v(g·X)` are linked for `{±c, ±t}` (#203's `dual_c`). -/
theorem dual_cRay29 (b : Bool) (v : Fin 4) : Dual selectCT (cRay29 b v) (cRay29 (!b) v) :=
  Dual.mono (fun _ _ h => Or.inl h) (dual_c b v)

/-- The ray at a star of the union and a position. -/
def rayAt29 (i : Nat) (s : RawStar signature) (hs : union29 i = some s) (j : Nat)
    (hj : j < s.1) : IndexedRay union29 i :=
  { count := s.1, star := s.2, found := hs, index := ⟨j, hj⟩ }

/-- The first atom's `−t.p₃(l·X)` to the vehicle's `+t.p₃(l·X)`. -/
def link29a : DependencyEdge union29 selectCT where
  source := 0
  target := 1
  left := rayAt29 0 atomStarL rfl 0 (by decide)
  right := rayAt29 1 vehicleStar29 rfl 0 (by decide)
  dual := dual_tRay29 false [.left]

/-- The vehicle's `+t.p₃(r·X)` to the second atom's `−t.p₃(r·X)`. -/
def link29b : DependencyEdge union29 selectCT where
  source := 1
  target := 2
  left := rayAt29 1 vehicleStar29 rfl 1 (by decide)
  right := rayAt29 2 atomStarR rfl 0 (by decide)
  dual := dual_tRay29 true [.right]

/-- The second atom's `+c.p₂(g·X)` to the tensor's `−c.p₂(g·X)`. -/
def link29c : DependencyEdge union29 selectCT where
  source := 2
  target := 4
  left := rayAt29 2 atomStarR rfl 1 (by decide)
  right := rayAt29 4 tensorStar29 rfl 1 (by decide)
  dual := dual_cRay29 true 2

/-- The tensor's `−c.p₁(g·X)` to the first atom's `+c.p₁(g·X)`. -/
def link29d : DependencyEdge union29 selectCT where
  source := 4
  target := 0
  left := rayAt29 4 tensorStar29 rfl 0 (by decide)
  right := rayAt29 0 atomStarL rfl 1 (by decide)
  dual := dual_cRay29 false 1

/-- The tensor's `+c.p₃(g·X)` to the conclusion's `−c.p₃(g·X)`. -/
def link29e : DependencyEdge union29 selectCT where
  source := 4
  target := 6
  left := rayAt29 4 tensorStar29 rfl 2 (by decide)
  right := rayAt29 6 conclusionStar29 rfl 0 (by decide)
  dual := dual_cRay29 true 3

private def src29 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 3

private def tgt29 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | _ => 4

private def label29 : Nat → Nat
  | 3 => 4
  | 4 => 6
  | v => v

private def link29 : Nat → DependencyEdge union29 selectCT
  | 0 => link29a
  | 1 => link29b
  | 2 => link29c
  | 3 => link29d
  | _ => link29e

/-- **Figure 29's correctness hypergraph as a graph**: the first atom `0`, the vehicle
`1`, the second atom `2`, the tensor `3` and the conclusion `4`, with the cycle
`0 — 1 — 2 — 3 — 0` and the edge `3 — 4`. -/
def graph29 : FiniteMultigraph where
  vertexCount := 5
  edgeCount := 5
  source e := ⟨src29 e.val, by unfold src29; split <;> omega⟩
  target e := ⟨tgt29 e.val, by unfold tgt29; split <;> omega⟩

private theorem fin5 {P : Fin 5 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (v : Fin 5) :
    P v := by
  rcases v with ⟨_ | _ | _ | _ | _ | n, hv⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · omega

/-- **The diagram of Figure 29's test beside its vehicle**: each star once, with every
link of Lemma 4.28's correspondence. -/
def diagram29 : PresentedDiagram union29 selectCT where
  presentation :=
    { graph := graph29
      map :=
        { vertex := fun v => label29 v.val
          vertexDefined := fin5 rfl rfl rfl rfl rfl
          edge := fun e => link29 e.val
          preservesSource := by decide
          preservesTarget := by decide } }
  connected := by
    have hub : ∀ v, graph29.Walk ⟨3, by decide⟩ v := fin5
      (.step ⟨3, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _))
      (.step ⟨2, by decide⟩ (Or.inr ⟨rfl, rfl⟩) (.step ⟨1, by decide⟩ (Or.inr ⟨rfl, rfl⟩)
        (.refl _)))
      (.step ⟨2, by decide⟩ (Or.inr ⟨rfl, rfl⟩) (.refl _))
      (.refl _)
      (.step ⟨4, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _))
    exact ⟨by decide, fun u v => (hub u).symm.trans (hub v)⟩
  rayLinksSimple := ⟨by decide, by decide⟩

/-- The link from the first atom to the vehicle. -/
def edge29 : Fin diagram29.presentation.graph.edgeCount := ⟨0, by decide⟩

/-- **It lies on the cycle**: the first atom goes back to the vehicle through the tensor
and the second atom. -/
theorem diagram29_onCycle : diagram29.presentation.graph.OnCycle edge29 :=
  .step ⟨3, by decide⟩ (by decide) (Or.inr ⟨rfl, rfl⟩)
    (.step ⟨2, by decide⟩ (by decide) (Or.inr ⟨rfl, rfl⟩)
      (.step ⟨1, by decide⟩ (by decide) (Or.inr ⟨rfl, rfl⟩) (.refl _)))

/-- A diagram whose links share no end is ray-injective. -/
private theorem rayInjective_of_ends {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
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

theorem diagram29_rayInjective : DiagramRayInjective (presentedDiagramOver diagram29) :=
  rayInjective_of_ends _ (by decide)

/-- One scope for every variable. -/
private theorem subst_const_fromTerm {τ : Signature} {ι : Type} (o v : ι) (t : Term τ) :
    ScopedTerm.subst (fun _ x => ScopedTerm.var o x) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm o t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst (fun _ x => ScopedTerm.var o x)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm o (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **The diagram is correct**: each link joins two rays with one colour-erased term, so
sending every variable to the first vertex's solves its equations. -/
theorem diagram29_correct : (presentedDiagramOver diagram29).correct2022 := by
  refine ⟨fun _ x => ScopedTerm.var ⟨0, by decide⟩ x, fun e => ?_⟩
  have h : ∀ e : Fin 5, Term.underlying (link29 e.val).left.value =
      Term.underlying (link29 e.val).right.value := fin5 rfl rfl rfl rfl rfl
  change ScopedTerm.subst (fun _ x => ScopedTerm.var ⟨0, by decide⟩ x)
      (ScopedTerm.fromTerm (graph29.source e) (Term.underlying (link29 e.val).left.value)) =
    ScopedTerm.subst (fun _ x => ScopedTerm.var ⟨0, by decide⟩ x)
      (ScopedTerm.fromTerm (graph29.target e) (Term.underlying (link29 e.val).right.value))
  rw [subst_const_fromTerm, subst_const_fromTerm, h e]

/-- **Every port of the diagram is at a link, but the conclusion's root `p₃(X)`.** -/
private theorem diagram29_port (v : Fin 5) {i : Nat} (hi : i = label29 v.val)
    (r : IndexedRay union29 i) :
    PortIncident (presentedDiagramOver diagram29) ⟨v, r.index.val⟩ ∨
      (v = ⟨4, by decide⟩ ∧ r.index.val = 1 ∧ r.value = located (3 : Fin 4) X) := by
  subst hi
  revert r
  refine fin5 (P := fun v => ∀ r : IndexedRay union29 (label29 v.val),
    PortIncident (presentedDiagramOver diagram29) ⟨v, r.index.val⟩ ∨
      (v = ⟨4, by decide⟩ ∧ r.index.val = 1 ∧ r.value = located (3 : Fin 4) X)) ?_ ?_ ?_ ?_ ?_ v
  · intro r
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj
      (r.found.symm.trans (rfl : union29 0 = some atomStarL)))
    have hlt := r.index.isLt
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;> rw [h]
    · exact Or.inl ⟨⟨0, by decide⟩, Or.inl rfl⟩
    · exact Or.inl ⟨⟨3, by decide⟩, Or.inr rfl⟩
  · intro r
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj
      (r.found.symm.trans (rfl : union29 1 = some vehicleStar29)))
    have hlt := r.index.isLt
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;> rw [h]
    · exact Or.inl ⟨⟨0, by decide⟩, Or.inr rfl⟩
    · exact Or.inl ⟨⟨1, by decide⟩, Or.inl rfl⟩
  · intro r
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj
      (r.found.symm.trans (rfl : union29 2 = some atomStarR)))
    have hlt := r.index.isLt
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;> rw [h]
    · exact Or.inl ⟨⟨1, by decide⟩, Or.inr rfl⟩
    · exact Or.inl ⟨⟨2, by decide⟩, Or.inl rfl⟩
  · intro r
    have hc : r.count = 3 := congrArg Sigma.fst (Option.some.inj
      (r.found.symm.trans (rfl : union29 4 = some tensorStar29)))
    have hlt := r.index.isLt
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1 ∨ r.index.val = 2) with h | h | h <;>
      rw [h]
    · exact Or.inl ⟨⟨3, by decide⟩, Or.inl rfl⟩
    · exact Or.inl ⟨⟨2, by decide⟩, Or.inr rfl⟩
    · exact Or.inl ⟨⟨4, by decide⟩, Or.inl rfl⟩
  · intro r
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj
      (r.found.symm.trans (rfl : union29 6 = some conclusionStar29)))
    have hlt := r.index.isLt
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h
    · rw [h]
      exact Or.inl ⟨⟨4, by decide⟩, Or.inr rfl⟩
    · exact Or.inr ⟨rfl, h, IndexedRay.value_eq_of_position r
        (rayAt29 6 conclusionStar29 rfl 1 (by decide)) h⟩

/-- **The diagram is saturated** (#185's criterion): a linkable ray has a colour in
`{±c, ±t}`, so it is not the root, and every other port is at a link. -/
theorem diagram29_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver diagram29),
      diagram29_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw union29) selectCT) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, hd, hk⟩
  have root : ¬ HasSelectedColour selectCT (located (3 : Fin 4) X) :=
    PlainTerm.not_hasSelectedColour (plainTerm_located _ plainTerm_X)
  cases out
  · have hk' : d.right.index.val = k := hk
    subst hk'
    rcases diagram29_port v hd d.right with h | ⟨-, -, hv⟩
    · exact hfree h
    · exact root (hv ▸ d.dual.2.1)
  · have hk' : d.left.index.val = k := hk
    subst hk'
    rcases diagram29_port v hd d.left with h | ⟨-, -, hv⟩
    · exact hfree h
    · exact root (hv ▸ d.dual.1)

/-- The conclusion's root `p₃(X)`, at the vertex `4`. -/
def root29 : RayPort (presentedDiagramOver diagram29).diagram.presentation.graph :=
  ⟨⟨4, by decide⟩, 1⟩

/-- **The root is the diagram's one free port.** -/
theorem diagram29_freePort_iff
    (p : RayPort (presentedDiagramOver diagram29).diagram.presentation.graph) :
    FreePort (presentedDiagramOver diagram29) p ↔ p = root29 := by
  constructor
  · rintro ⟨havail, hfree⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver diagram29).rawRayAtAvailablePort p havail
    rcases diagram29_port p.vertex rfl r with h | ⟨hv, h1, -⟩
    · have hp : (⟨p.vertex, r.index.val⟩ :
          RayPort (presentedDiagramOver diagram29).diagram.presentation.graph) = p := by
        rw [hr]
      exact (hfree (hp ▸ h)).elim
    · cases p with
      | mk v k =>
          change v = ⟨4, by decide⟩ at hv
          change r.index.val = k at hr
          rw [hv, ← hr, h1]
          rfl
  · rintro rfl
    refine ⟨portAvailable_of_ray _ _ (rayAt29 6 conclusionStar29 rfl 1 (by decide)) rfl, ?_⟩
    rintro ⟨e, h⟩
    revert h
    revert e
    decide

/-- So it has one free port. -/
theorem diagram29_freePortList_length : (presentedDiagramOver diagram29).freePortList.length = 1 :=
  ((presentedDiagramOver diagram29).freePortOrder.trans
    { forward := fun _ => ⟨0, by decide⟩
      backward := fun _ => ⟨root29, (diagram29_freePort_iff _).mpr rfl⟩
      leftInv := fun p => Subtype.ext ((diagram29_freePort_iff p.val).mp p.property).symm
      rightInv := fun i => Fin.ext (by have := i.isLt; omega) }).eq_of_fin

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The class of the cover of `diagram29` with `k + 1` levels: the cycle unfolded `k + 1`
times, each copy of the tensor with its conclusion's star. -/
abbrev cover29 (k : Nat) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw union29) selectCT :=
  RayInjectiveCorrectSaturatedDiagram.cyclicCover (presentedDiagramOver diagram29)
    diagram29_rayInjective diagram29_saturated diagram29_correct edge29 diagram29_onCycle k

/-- **The entry of the cover with `k + 1` levels has `k + 1` rays**, one root `p₃` for each
copy of the conclusion's star. With two levels it corresponds to Figure 30's
unfolding, with two roots. -/
theorem cover29_size (k : Nat) : (rayInjectiveExecution hMGU (cover29 k)).size = k + 1 :=
  (rayInjectiveExecution_cyclicCover_size _ _ _ _ _ _ hMGU k).trans
    (by rw [diagram29_freePortList_length, Nat.mul_one])

/-- **Figure 29's test against its vehicle fails `⊥^fin` counting classes** (thesis
§69.4's reading): the cycle through the atoms, the tensor and the vehicle unfolds into
infinitely many correct saturated classes. -/
theorem figure29_not_orthogonalFinClasses : ¬ OrthogonalFinClasses selectCT test29 vehicle29 :=
  not_orthogonalFinClasses_of_onCycle (presentedDiagramOver diagram29) diagram29_rayInjective
    diagram29_saturated diagram29_correct edge29 diagram29_onCycle

/-- **It fails `⊥^fin` on sets of entries too** (ES2022 Def 5.1's reading): the entries
have ever more roots. -/
theorem figure29_not_orthogonalFin : ¬ OrthogonalFin hMGU selectCT test29 vehicle29 :=
  not_orthogonalFin_of_onCycle hMGU (presentedDiagramOver diagram29) diagram29_rayInjective
    diagram29_saturated diagram29_correct edge29 diagram29_onCycle
    ⟨root29, (diagram29_freePort_iff _).mpr rfl⟩

/-- **And `⊥^1`**: one entry would be finitely many. -/
theorem figure29_not_orthogonalOne : ¬ OrthogonalOne hMGU selectCT test29 vehicle29 :=
  fun ⟨s, hs⟩ => figure29_not_orthogonalFin hMGU
    ⟨[s], fun s' h => List.mem_singleton.mpr ((hs s').mp h)⟩

/-- **Lemma 5.2's instance for the test fails on both sides**: by #224 and #204, which
apply to the well-formed cut-free `figure29`, `Ex(Φ) ⊎ Ψ` fails `⊥^fin` in both readings
as `Φ ⊎ Ψ` does. -/
theorem figure29_execution_not_orthogonalFin :
    ¬ OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU test29 selectCT) vehicle29 ∧
      ¬ OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU test29 selectCT) vehicle29 :=
  ⟨fun h => figure29_not_orthogonalFinClasses
      ((test_vehicle_orthogonalFinClasses_iff hMGU figure29_wellFormed rfl figure29_test29
        figure29_vehicle29).mpr h),
    fun h => figure29_not_orthogonalFin hMGU
      ((test_vehicle_orthogonalFin_iff hMGU figure29_wellFormed rfl figure29_test29
        figure29_vehicle29).mpr h)⟩

/-! ### Figure 30: the entries -/

/-- `t` has the variable `X`, and no other. -/
private def OnlyX29 (t : Term signature) : Prop := t.HasVar 0 ∧ ∀ x, t.HasVar x → x = 0

private theorem onlyX_X : OnlyX29 X := ⟨rfl, fun _ h => h.symm⟩

/-- A head with one argument keeps the variables of its argument. -/
private theorem onlyX_unary {h : Head signature} (hh : h.arity = 1) {t : Term signature}
    (ht : OnlyX29 t) : OnlyX29 (.app h fun _ => t) :=
  ⟨⟨⟨0, by rw [hh]; exact Nat.one_pos⟩, ht.1⟩, fun x ⟨_, hx⟩ => ht.2 x hx⟩

/-- `c · X`, for a constant `c`, has the variable `X` only. -/
private theorem onlyX_dot {c : Term signature} (hc : ∀ x, ¬ c.HasVar x) : OnlyX29 (dot c X) := by
  have h2 : (Head.plain 1 : Head signature).arity = 2 := rfl
  refine ⟨⟨⟨1, by rw [h2]; decide⟩, rfl⟩, fun x ⟨i, hi⟩ => ?_⟩
  rcases i with ⟨_ | _ | m, hm⟩
  · exact absurd hi (hc x)
  · exact hi.symm
  · rw [h2] at hm
    omega

private theorem noVar_const {f : Nat} (hf : (Head.plain f : Head signature).arity = 0)
    (args : Fin (Head.plain f : Head signature).arity → Term signature) (x : Nat) :
    ¬ (Term.app (.plain f) args).HasVar x :=
  fun ⟨i, _⟩ => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt hf)

private theorem arity_p (v : Fin 4) : signature.arity (6 + 2 * v.val) = 1 := by
  revert v
  decide

private theorem onlyX_tRay29 (b : Bool) (β : Branch) : OnlyX29 (tRay29 b [β]) :=
  onlyX_unary rfl (onlyX_unary rfl (onlyX_dot (by cases β <;> exact noVar_const rfl _)))

private theorem onlyX_cRay29 (b : Bool) (v : Fin 4) : OnlyX29 (cRay29 b v) :=
  onlyX_unary rfl (onlyX_unary (h := .plain (6 + 2 * v.val)) (arity_p v)
    (onlyX_dot (noVar_const rfl _)))

/-- The rays of the union: `±t.p₃(l·X)`, `±t.p₃(r·X)`, `±c.p_v(g·X)` and the root
`p₃(X)`. -/
private def Shape29 (t : Term signature) : Prop :=
  (∃ b, t = tRay29 b [.left]) ∨ (∃ b, t = tRay29 b [.right]) ∨ (∃ b v, t = cRay29 b v) ∨
    t = located (3 : Fin 4) X

private theorem binaryStar_shape {t u : Term signature} (ht : Shape29 t) (hu : Shape29 u)
    (k : Fin (binaryStar t u).1) : Shape29 ((binaryStar t u).2 k) := by
  have hk := k.isLt
  rcases k with ⟨_ | _ | m, hm⟩
  · exact ht
  · exact hu
  · exact absurd hk (by change ¬ (m + 2 < 2); omega)

private theorem ternaryStar_shape {t u w : Term signature} (ht : Shape29 t) (hu : Shape29 u)
    (hw : Shape29 w) (k : Fin (ternaryStar t u w).1) : Shape29 ((ternaryStar t u w).2 k) := by
  have hk := k.isLt
  rcases k with ⟨_ | _ | _ | m, hm⟩
  · exact ht
  · exact hu
  · exact hw
  · exact absurd hk (by change ¬ (m + 3 < 3); omega)

private theorem union29_shape {i : Nat} (r : IndexedRay union29 i) : Shape29 r.value := by
  have tL : ∀ b, Shape29 (tRay29 b [.left]) := fun b => .inl ⟨b, rfl⟩
  have tR : ∀ b, Shape29 (tRay29 b [.right]) := fun b => .inr (.inl ⟨b, rfl⟩)
  have cR : ∀ b v, Shape29 (cRay29 b v) := fun b v => .inr (.inr (.inl ⟨b, v, rfl⟩))
  rcases IndexedRay.disjointUnion_cases r with ⟨r₀, h⟩ | ⟨r₀, h⟩ <;> rw [← h]
  · obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray (L :=
      [atomStarL, atomStarR, tensorStar29, conclusionStar29]) r₀
    rw [show r₀.value = s.2 k from hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact binaryStar_shape (tL false) (cR true 1) k
    · exact binaryStar_shape (tR false) (cR true 2) k
    · exact ternaryStar_shape (cR false 1) (cR false 2) (cR true 3) k
    · exact binaryStar_shape (cR false 3) (.inr (.inr (.inr rfl))) k
  · obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray (L := [vehicleStar29]) r₀
    rw [show r₀.value = s.2 k from hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact binaryStar_shape (tL true) (tR true) k

/-- **Every ray of the union has the one variable `X`.** -/
theorem union29_oneVariable : union29.OneVariable := by
  intro i r
  rcases union29_shape r with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, v, hb⟩ | hb <;> rw [hb]
  · exact onlyX_tRay29 b .left
  · exact onlyX_tRay29 b .right
  · exact onlyX_cRay29 b v
  · exact onlyX_unary rfl onlyX_X

/-- The first argument of a term with arguments. -/
private def firstArg : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 0 < h.arity then args ⟨0, hpos⟩ else .var 0

/-- The symbol at the head of a term. -/
private def headSymbol29 : Term signature → Nat
  | .var _ => 0
  | .app h _ => h.underlying

/-- **Two linked rays have one colour-erased term**: links join `±t.p₃(π·X)` to
`∓t.p₃(π·X)`, the two routes `l` and `r` being different constants, and `±c.p_v(g·X)` to
`∓c.p_v(g·X)` (#203's `eq_not_of_dual_c`). -/
theorem union29_equalLinked : union29.EqualLinked selectCT := by
  intro i j s s' hd
  have root : ¬ HasSelectedColour selectCT (located (3 : Fin 4) X) :=
    PlainTerm.not_hasSelectedColour (plainTerm_located _ plainTerm_X)
  have tc : ∀ {b b' : Bool} {π : List Branch} {v : Fin 4},
      ¬ Dual selectCT (tRay29 b π) (cRay29 b' v) := fun hd' =>
    absurd ((dual_colouredBy_iff (plainTerm_located _ (plainTerm_pathTerm _))
      (plainTerm_located _ plainTerm_gX)).mp hd').2.2.2.1 (by decide)
  have ct : ∀ {b b' : Bool} {π : List Branch} {v : Fin 4},
      ¬ Dual selectCT (cRay29 b v) (tRay29 b' π) := fun hd' =>
    absurd ((dual_colouredBy_iff (plainTerm_located _ plainTerm_gX)
      (plainTerm_located _ (plainTerm_pathTerm _))).mp hd').2.2.2.1 (by decide)
  have lr : ∀ {b b' : Bool} {β β' : Branch}, β ≠ β' →
      ¬ Dual selectCT (tRay29 b [β]) (tRay29 b' [β']) := by
    intro b b' β β' hβ hd'
    obtain ⟨-, -, -, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_located _ (plainTerm_pathTerm _))
      (plainTerm_located _ (plainTerm_pathTerm _))).mp hd'
    have h' := congrArg (fun t => headSymbol29 (firstArg (firstArg t))) hθ
    cases β <;> cases β' <;> first
      | exact hβ rfl
      | (change 2 = 3 at h'; exact absurd h' (by decide))
      | (change 3 = 2 at h'; exact absurd h' (by decide))
  have cc : ∀ {b b' : Bool} {v v' : Fin 4}, Dual selectCT (cRay29 b v) (cRay29 b' v') →
      Term.underlying (cRay29 b v) = Term.underlying (cRay29 b' v') := by
    intro b b' v v' hd'
    obtain ⟨-, rfl⟩ := eq_not_of_dual_c (⟨Or.inl rfl, Or.inl rfl, hd'.2.2⟩ :
      Dual selectC (cRay29 b v) (cRay29 b' v'))
    rfl
  rcases union29_shape s with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, v, hb⟩ | hb <;>
    rcases union29_shape s' with ⟨b', hb'⟩ | ⟨b', hb'⟩ | ⟨b', v', hb'⟩ | hb' <;>
    rw [hb, hb'] at hd <;> rw [hb, hb']
  all_goals first
    | rfl
    | exact (lr (by decide) hd).elim
    | exact (tc hd).elim
    | exact (ct hd).elim
    | exact (root hd.1).elim
    | exact (root hd.2.1).elim
    | exact cc hd

/-- The diagram over the union of the cover with `k + 1` levels. -/
abbrev coverDiagram29 (k : Nat) : DiagramOver (quotientOfRaw union29) selectCT :=
  (presentedDiagramOver diagram29).cyclicCover edge29 diagram29_onCycle k

/-- **The free ports of the cover are the copies of the root**, one at each level. -/
def coverRoots29 (k : Nat) :
    IndexBijection (Fin (k + 1)) {p // FreePort (coverDiagram29 k) p} where
  forward i := ⟨(presentedDiagramOver diagram29).diagram.presentation.coverLift edge29 (k + 1) i
      root29, ((presentedDiagramOver diagram29).cyclicCover_freePort_iff edge29 diagram29_onCycle k
        _).mpr ((diagram29_freePort_iff _).mpr (DiagramPresentation.coverBase_coverLift _ _ _ _ _))⟩
  backward p := pairLevel p.val.vertex
  leftInv i := pairLevel_pairIndex _ _
  rightInv p := by
    have hbase := (diagram29_freePort_iff _).mp
      (((presentedDiagramOver diagram29).cyclicCover_freePort_iff edge29 diagram29_onCycle k
        p.val).mp p.property)
    apply Subtype.ext
    show (presentedDiagramOver diagram29).diagram.presentation.coverLift edge29 (k + 1)
      (pairLevel p.val.vertex) root29 = p.val
    rw [← hbase]
    exact DiagramPresentation.coverLift_coverBase _ _ _ _

/-- **The entry of the cover with `k + 1` levels is `[p₃(X), …, p₃(X)]`**, `k + 1` roots
with the one variable `X`: every ray has the variable `X` and links join equal
colour-erased terms, so #209's lemma gives the star of the free rays, each the root. -/
theorem cover29_entry (k : Nat) :
    rayInjectiveExecution hMGU (cover29 k) =
      Quotient.mk _ ⟨k + 1, fun _ => located (3 : Fin 4) X⟩ := by
  refine rayInjectiveExecution_oneVariable_eq hMGU (coverDiagram29 k) rfl union29_oneVariable
    union29_equalLinked _ (coverRoots29 k) fun i => ?_
  have hlabel : (coverDiagram29 k).diagram.presentation.map.vertex
      ((coverRoots29 k).forward i).val.vertex = 6 := by
    show label29 (pairBase (pairIndex i (⟨4, by decide⟩ : Fin 5))).val = 6
    rw [pairBase_pairIndex]
    rfl
  exact (coverDiagram29 k).freeRayValue_eq _
    ⟨2, conclusionStar29.2, hlabel ▸ rfl, ⟨1, by decide⟩⟩ rfl

/-- **Figure 30's caption is not the entry of the constructed unfolding**: the caption
gives `[p₃(X₉), p₃(X₁₀)]`, with two variables. The constructed cover with two levels, which
corresponds to Figure 30's unfolding, has the entry `[p₃(X), p₃(X)]` (`cover29_entry`),
which is not a variant of the printed star. That the published drawing's own equations
identify `X₉` and `X₁₀` is read from the figure, not formalised. -/
theorem figure30_caption :
    rayInjectiveExecution hMGU (cover29 1) ≠
      Quotient.mk _
        (binaryStar (located (3 : Fin 4) (.var 9)) (located (3 : Fin 4) (.var 10))) := by
  rw [cover29_entry]
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h01 := (hρ 0).symm.trans (hρ 1)
  have hne : π.forward 0 ≠ π.forward 1 := fun h' => absurd (π.forward_injective h') (by decide)
  have hvar : ∀ j : Fin (binaryStar (located (3 : Fin 4) (.var 9))
      (located (3 : Fin 4) (.var 10))).1,
      firstArg ((binaryStar (located (3 : Fin 4) (.var 9)) (located (3 : Fin 4) (.var 10))).2 j) =
        .var (if j.val = 0 then 9 else 10) := by
    intro j
    rcases fin2_cases j with rfl | rfl <;> rfl
  have key := congrArg firstArg h01
  rw [hvar, hvar] at key
  have key' := Term.var.inj key
  have h0 : (π.forward 0).val < 2 := (π.forward 0).isLt
  have h1 : (π.forward 1).val < 2 := (π.forward 1).isLt
  have hne' : (π.forward 0).val ≠ (π.forward 1).val := fun h' => hne (Fin.ext h')
  by_cases hz : (π.forward 0).val = 0 <;> by_cases hz' : (π.forward 1).val = 0
  · omega
  · simp [hz, hz'] at key'
  · simp [hz, hz'] at key'
  · omega

end Figure29

end TranscendentalSyntax.SourceStellar.CyclicCoversExamples
