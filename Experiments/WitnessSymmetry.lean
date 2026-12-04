import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PresentationExecution

/-!
# Witness symmetry: the automorphisms of execution's diagrams, statement first

#58, question IV (higher identity): experiment E1 of agent HS's design study (§2, candidate W5;
§6, E1; record 7411236719). An experimental alternative in the blueprint's sense (role X): a
groupoid that the sources do not define, built on the main library's ray-injective
reconstruction of ES2022's execution, which it does not change. The question is whether
execution itself produces self-identifications. This module states the experiment: every
target is a `def … : Prop`, stated before any proof. The proofs are in
`Experiments.WitnessSymmetryProofs`. Every declaration is in the namespace `WitnessSymmetry`.
**Status: all seventeen targets are proved as stated, in `Experiments.WitnessSymmetryProofs`,
and none was found false; each docstring names its proof. The outcome is positive:
nontrivial symmetry of execution witnesses, under the library's isomorphisms, with nontrivial
transport on later witness classes.** The module's code has not changed since the commit that
stated it; only these docstrings have.

**The groupoid `Wit(Ψ)`** (HS's W5). Its objects are the correct saturated ray-injective
diagrams over a constellation `Ψ` (`WitnessDiagram`), and its morphisms are the library's own
diagram isomorphisms (`DiagramOverIsomorphism`, the notion `sourceDiagram_eq_of_iso` takes),
which keep star labels and ray incidences. The automorphisms of a diagram (`Aut`) are its
isomorphisms with itself, with composition (`Aut.comp`, the library's `trans`, first one then
the other), identity (`Aut.one`, `refl`) and inverse (`Aut.inv`, `symm`). These are the
symmetries of execution's diagrams, at the level of 1-cells only: a candidate operational origin
of identification, not a derivation of identity types or of a higher-dimensional semantics.
Nothing here is about univalence or HoTT.

**What it states.**
- *1. The groupoid.* Two isomorphisms are equal exactly when their vertex and edge maps are
  (`isoEqIff`); isomorphisms compose associatively, with identities and inverses
  (`witnessGroupoidLaws`), so the automorphisms of every diagram form a group (`autGroupLaws`);
  and the connected components of `Wit(Ψ)` are exactly the correct saturated classes that the
  execution is indexed by, each the component of some object (`witnessComponents`). So the
  library's classes (`RayInjectiveCorrectSaturatedDiagram`) are the quotient that forgets the
  automorphisms.
- *2. The loop and its shift.* `Φloop = [+b(X), −b(X)]` with `{±b}`, its one-vertex loop and the
  loop's cyclic covers (`loopCover k`, `k + 1` copies of the star in a cycle, each `+b(X)`
  linked to the next copy's `−b(X)`), through the main library's `cyclicCover`. Each cover is an
  object of `Wit(Φloop)` (`loopCoverWitness`). The level shift (`loopCoverShift`, an instance of
  `deckShift`, which every cyclic cover has) has order exactly `k + 1`
  (`loopCoverShiftOrder`), so it is not the identity for `k ≥ 1`.
- *3. No other automorphism.* Every automorphism of the cover with `k + 1` levels is a power of
  the shift, and the powers form `ℤ/(k + 1)`: `m ↦ shift^m` is a bijection from `Fin (k + 1)`
  that turns addition into composition (`loopCoverAutCyclic`). At `k = 1` there are exactly two
  automorphisms, the identity and a shift `p ≠ 1` with `p · p = 1` and `p⁻¹ = p`
  (`loopCoverAutTwo`): the groupoid with one object and automorphism group `ℤ/2`, on the class
  of the cover with two levels. `Φloop` itself has no such symmetry: every self-equivalence of
  its presentation fixes its occurrence, each ray and the variable `X` (`loopStarRigid`). So the
  symmetry comes from execution's diagrams, not from the constellation.
- *4. The action downstream (E1b).* `Φ⁺ = [+b(X), −b(X), +e(X)]` with `{±b}`; its covers
  (`plusCover k`) are objects of `Wit(Φ⁺)`, with exactly the powers of their shift
  (`plusShift`) as automorphisms (`plusCoverWitness`). The free ports of the cover with `k + 1`
  levels are the `+e(X)` ports, one at each level, the free ray at each being `+e(X)`
  (`plusCoverFreeRays`), and the entry is `[+e(X), …, +e(X)]`, one ray for each level
  (`plusCoverEntry`); with two levels, `[+e(X), +e(X)]`. The shift moves the free port of each
  level to the next level's, so it induces on the entry the variant self-map `entryShift`, which
  reindexes the rays by the level shift and renames nothing; for `k ≥ 1` it is not the identity
  on rays, and at `k = 1` it exchanges the two rays (`plusShiftOnEntry`). Downstream, against
  `T = [−e(a)] + [−e(a), f]` with `{±e}`: the entry beside the test (`entryTest`) has the four
  classes `entryTestDiagram x y`, the entry's first ray linked to `[−e(a)]` (`x = false`) or to
  `[−e(a), f]` (`x = true`), and its second ray likewise by `y`; they are correct saturated
  ray-injective (`entryTestWitness`) and pairwise different classes (`entryTestDistinct`).
  Every variant self-map of `[+e(X), +e(X)]` that moves its first ray, extended by the identity
  on the test (`extendEntry`), carries the class `(x, y)` to the class `(y, x)`
  (`entrySwapExchanges`), so the shift's induced self-map fixes two of the four classes and
  exchanges the other two, and moves a correct saturated class of the entry against the test
  (`shiftActsNontrivially`).

**Source contract.**
- HS's design study (`evidence/higher-structure-HS/design-study.md` on
  `research/c3-judgment-evidence` at 63c0243b; #58 record 7411236719): §2 "(W5, the further
  review's item 2) Symmetries of
  execution witnesses": "`Wit(X)` is the groupoid whose objects are the correct saturated diagrams
  of `X` and whose morphisms are diagram isomorphisms keeping star labels and ray incidences.
  `π₀` is the classes that execution indexes; `π₁(δ) = Aut(δ)`"; "The level shift is an
  automorphism of order `k+1`. Reflections would exchange `+b` and `−b` ends, so `Aut = ℤ/(k+1)`";
  "`Φloop` itself has trivial PE automorphisms"; "Propagation. With a free ray,
  `Φ⁺ = [+b(X), −b(X), +e(X)]`, the 2-cover's entry is `[+e(X), +e(X)]` (one copy per level …).
  The shift induces its ray swap, a PE automorphism that then acts on later classes". §6 E1:
  "Against `T = [−e(a)] + [−e(a), f]`, that swap exchanges two of the four classes (W0)";
  "Success: `|Aut(loopCover 1)| = 2`; `Aut(loopCover k) = ℤ/(k+1)`; and in E1b, the induced action
  downstream is faithful".
- The main library, none changed: `DiagramOverIsomorphism` with `refl`, `symm` and `trans`, and
  `sourceDiagram_eq_of_iso` (`TranscendentalSyntax.DiagramQuotient`, ll. 44, 67, 73, 91 and 134);
  `pairIndex`, `pairLevel`, `pairBase`, `nextLevel`, `prevLevel` and `arrivalLevel`, the cover of a
  graph and of a presentation, `coverLift`, `cyclicCover_leftPort`, `cyclicCover_rightPort` and
  `DiagramOver.cyclicCover` (`TranscendentalSyntax.CyclicCovers`, ll. 168, 183, 187, 211, 215, 238,
  267, 342, 368, 383, 391 and 476); `RayInjectiveCorrectSaturatedDiagram`
  (`TranscendentalSyntax.Execution`, l. 313); `FreePort` (`TranscendentalSyntax.FreeRays`, l. 44);
  `DiagramOver.freeRayValue` (`TranscendentalSyntax.ExecutionOneVariable`, l. 227);
  `RawStar.VariantMap` and `RawConstellation.PresentationEquiv`
  (`TranscendentalSyntax.ConstellationIdentity`, ll. 320 and 374); `SourceDiagram.transport`
  (`TranscendentalSyntax.PresentationSaturation`, l. 437) and
  `RayInjectiveCorrectSaturatedDiagram.transport` (`TranscendentalSyntax.PresentationExecution`,
  l. 49).
- **Duplicated from calibration modules, which cannot be imported:** the signature `sig` is
  `PreExecutionCounterexample.σ` (`Calibration/PreExecutionCounterexample.lean`, l. 80), with
  `colB` (l. 94); `starLoop`, `Φloop` and `Sb` are `UniquePartnersExamples`' (ll. 33, 36 and 39);
  `loopLink` is `TreeComponentsExamples.loopLink` (l. 191); `loopGraph`, `loopDiagram` and
  `loopEdge` are `CyclicCoversExamples`' (ll. 71, 82 and 98), and `loopCover k` is the
  representative of `CyclicCoversExamples.loopCover k` (l. 143), whose class at `k = 1` is #207's
  cycle through two copies, `TreeComponentsExamples.twoCopiesClass` (l. 292), by
  `CyclicCoversExamples.loopCover_one` (l. 154). That identification is not restated here.

**What is not claimed.**
- *A proof in this module*: every target here is a `Prop`. The definitions carry the structure
  proofs they need (the shift's labels and links, the fixtures' graphs and links, `extendEntry`'s
  cast), with three support lemmas for them (`nextLevel_arrivalLevel`,
  `mapRayPort_shiftIndex_coverLift`, `entryTest_starAt_zero`), and no target is proved here.
- *Anything beyond one groupoid of diagrams for one constellation and its automorphism groups*:
  `Wit(Ψ)` is a 1-groupoid by definition, no 2-cells are defined, and nothing is said of maps
  between the groupoids of different constellations.
- *That the four classes of `entryTest` are all its classes*: by hand they are, since each
  connected diagram has one copy of the entry and each test star one link; no census is stated.
- *That the action changes any observation of the entry beside the test*: under `hMGU`, a class
  and its transport along a presentation equivalence, `extendEntry (entryShift 1)` among them,
  have the same execution entry (`rayInjectiveExecution_transport`, with the classes in
  correspondence by `RayInjectiveCorrectSaturatedDiagram.transportBijection`, both in
  `TranscendentalSyntax.PresentationExecution`). So the two mixed classes the shift exchanges have
  the same entry: the action is nontrivial on class identities, not on the entry, entry support,
  the class count, or any observation invariant under that correspondence. A class moved by
  transport separates nothing unless observing its identity is independently justified.
- *That witness symmetries ever separate executions that agree on classes* (HS's open
  counter-consideration), K1, or the control W1 (`Aut(2)` in `CaseTyped.ArrowQuotient`), which is
  not stated here.
- A change to any module: the main library, Gate 0, the case-typed targets and the statements of
  #557 to #576 are as they were.

**Choices made here.**
- *The library's isomorphisms, as data*: `Aut δ` is `DiagramOverIsomorphism δ δ`, so two
  automorphisms are equal when their vertex and edge bijections are (`isoEqIff`); `SourceDiagram`
  truncates the same type to `Nonempty`.
- *The objects are representatives*, not classes: an automorphism moves the vertices of a
  diagram, which a class does not have.
- *Composition is the library's `trans`*, first the left automorphism, then the right one;
  `Aut.pow a m` is `a` composed `m` times.
- *The shift is defined for every cyclic cover* (`deckShift`): each copy moves up one level,
  cyclically, the deck transformation of the cover. `loopCoverShift` and `plusShift` are its
  instances.
- *Selections*: `{±b}` for the loops and their covers, as `CyclicCoversExamples`; `{±e}` for the
  entry against the test, whose only colour is `e`.
- *The test*: `f` is the constant `1`, an uncoloured ray, and `a` the constant `0`; the entry
  beside the test is the three-star constellation `[+e(X), +e(X)] + [−e(a)] + [−e(a), f]`, not the
  library's `disjointUnion`, whose indices interleave.
- *The induced action* is read on free ports: the entry's rays are the cover's free rays in
  level order (`plusCoverFreeRays`, `plusCoverEntry`), and the shift moves those ports
  (`plusShiftOnEntry`). The self-map acts downstream through `extendEntry`, by the library's
  transport of classes.

**Choice** (checked by a `#print axioms` probe). The class carrier
(`RayInjectiveCorrectSaturatedDiagram`, through its correctness), `rayInjectiveExecution`,
`DiagramOver.freeRayValue`, `SourceDiagram.transport` and
`RayInjectiveCorrectSaturatedDiagram.transport` depend on `Classical.choice`, so
`WitnessDiagram.toClass`, `witnessComponents`, `plusCoverEntry`, `plusCoverFreeRays`,
`entrySwapExchanges` and `shiftActsNontrivially` do. The other definitions and targets rest on
`propext` and `Quot.sound` at most.

**Ledger.** None: the case-typed ledger covers `CaseTyped` only, and this module is outside it.

**Imports.** `TranscendentalSyntax.CyclicCovers`, for the covers and, through it, diagrams, their
isomorphisms and classes, and the execution; `TranscendentalSyntax.ExecutionOneVariable`, for
`DiagramOver.freeRayValue`; `TranscendentalSyntax.PresentationExecution`, for the transport of
classes. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.SourceStellar.WitnessSymmetry

/-! ## 1. The witness groupoid -/

section Groupoid

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- An **object of `Wit(Ψ)`**: a correct saturated ray-injective diagram over `Ψ`, a
representative, with the three properties that make its class a point of the execution. -/
structure WitnessDiagram (Ψ : Constellation σ) (A : Bool → Nat → Prop) where
  diagram : DiagramOver Ψ A
  rayInjective : DiagramRayInjective diagram
  saturated : RayInjectiveSaturated (⟨sourceDiagramOf diagram, rayInjective⟩ :
    RayInjectiveDiagram Ψ A)
  correct : diagram.correct2022

/-- The **class** of an object: the correct saturated class it represents, which indexes an
entry of the execution. -/
def WitnessDiagram.toClass (δ : WitnessDiagram Ψ A) : RayInjectiveCorrectSaturatedDiagram Ψ A :=
  ⟨⟨sourceDiagramOf δ.diagram, δ.rayInjective⟩, δ.saturated, δ.correct⟩

/-- The **automorphisms** of a diagram: the library's isomorphisms of the diagram with itself
(`DiagramOverIsomorphism`, the notion `sourceDiagram_eq_of_iso` takes). -/
abbrev Aut (δ : DiagramOver Ψ A) : Type :=
  DiagramOverIsomorphism δ δ

namespace Aut

variable {δ : DiagramOver Ψ A}

/-- **Composition**: `a`, then `b` (the library's `trans`). -/
def comp (a b : Aut δ) : Aut δ :=
  DiagramOverIsomorphism.trans a b

/-- The **identity** (`refl`). -/
def one (δ : DiagramOver Ψ A) : Aut δ :=
  DiagramOverIsomorphism.refl δ

/-- The **inverse** (`symm`). -/
def inv (a : Aut δ) : Aut δ :=
  DiagramOverIsomorphism.symm a

/-- `a` composed `m` times. -/
def pow (a : Aut δ) : Nat → Aut δ
  | 0 => one δ
  | m + 1 => comp (pow a m) a

end Aut

end Groupoid

/-- **Two isomorphisms are equal exactly when their vertex and edge maps are**
(proved in `Experiments.WitnessSymmetryProofs`: `isoEqIff_holds`): the
star labels and the links are properties, so an isomorphism is its two bijections, and each
bijection its forward map. HS's witness equality, "equality of the vertex and edge bijections". -/
def isoEqIff : Prop :=
  ∀ {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop} {δ ε : DiagramOver Ψ A}
    (f g : DiagramOverIsomorphism δ ε),
    f = g ↔ f.vertex.forward = g.vertex.forward ∧ f.edge.forward = g.edge.forward

/-- **The groupoid laws**
(proved in `Experiments.WitnessSymmetryProofs`: `witnessGroupoidLaws_holds`):
composition of isomorphisms is associative, `refl` is a
unit on both sides, and `symm` is a two-sided inverse. So the diagrams over `Ψ` and their
isomorphisms form a groupoid, and `Wit(Ψ)` is its full subgroupoid on the correct saturated
ray-injective ones. -/
def witnessGroupoidLaws : Prop :=
  ∀ {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop} {δ ε ζ η : DiagramOver Ψ A}
    (f : DiagramOverIsomorphism δ ε) (g : DiagramOverIsomorphism ε ζ)
    (h : DiagramOverIsomorphism ζ η),
    (f.trans g).trans h = f.trans (g.trans h) ∧
      (DiagramOverIsomorphism.refl δ).trans f = f ∧
      f.trans (DiagramOverIsomorphism.refl ε) = f ∧
      f.trans f.symm = DiagramOverIsomorphism.refl δ ∧
      f.symm.trans f = DiagramOverIsomorphism.refl ε

/-- **The automorphisms of a diagram form a group**
(item 1; proved in `Experiments.WitnessSymmetryProofs`: `autGroupLaws_holds`): `Aut.comp` is
associative, `Aut.one` is a unit and `Aut.inv` an inverse, on both sides. -/
def autGroupLaws : Prop :=
  ∀ {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (a b c : Aut δ),
    (a.comp b).comp c = a.comp (b.comp c) ∧ (Aut.one δ).comp a = a ∧ a.comp (Aut.one δ) = a ∧
      a.comp a.inv = Aut.one δ ∧ a.inv.comp a = Aut.one δ

/-- **The connected components of `Wit(Ψ)` are the classes that execution indexes**
(proved in `Experiments.WitnessSymmetryProofs`: `witnessComponents_holds`):
two objects are isomorphic exactly when they have one class, and every correct saturated class
is the class of an object. So the library's classes are the quotient of `Wit(Ψ)` that forgets
which isomorphism, and so every automorphism. -/
def witnessComponents : Prop :=
  ∀ {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop},
    (∀ δ ε : WitnessDiagram Ψ A,
      Nonempty (DiagramOverIsomorphism δ.diagram ε.diagram) ↔ δ.toClass = ε.toClass) ∧
    ∀ d : RayInjectiveCorrectSaturatedDiagram Ψ A, ∃ δ : WitnessDiagram Ψ A, δ.toClass = d

/-! ## 2. The deck shift of a cyclic cover -/

section Deck

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The **level shift** of `Fin (n * m)`: the copy at the level `i` of `a` goes to the copy at
the next level, cyclically. -/
def shiftIndex {n m : Nat} : IndexBijection (Fin (n * m)) (Fin (n * m)) where
  forward x := pairIndex (nextLevel (pairLevel x)) (pairBase x)
  backward x := pairIndex (prevLevel (pairLevel x)) (pairBase x)
  leftInv x := by
    rw [pairLevel_pairIndex, pairBase_pairIndex, prevLevel_nextLevel, pairIndex_pairLevel_pairBase]
  rightInv x := by
    rw [pairLevel_pairIndex, pairBase_pairIndex, nextLevel_prevLevel, pairIndex_pairLevel_pairBase]

/-- The next level commutes with the level of arrival (support for `deckShift`). -/
theorem nextLevel_arrivalLevel {E n : Nat} (e₀ e : Fin E) (i : Fin n) :
    nextLevel (arrivalLevel e₀ e i) = arrivalLevel e₀ e (nextLevel i) := by
  unfold arrivalLevel
  split <;> rfl

/-- The level shift moves a copy of a port up one level (support for `deckShift`). -/
theorem mapRayPort_shiftIndex_coverLift {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (e₀ : Fin δ.graph.edgeCount) {n : Nat} (i : Fin n) (q : RayPort δ.graph) :
    mapRayPort shiftIndex (δ.coverLift e₀ n i q) = δ.coverLift e₀ n (nextLevel i) q := by
  show (⟨pairIndex (nextLevel (pairLevel (pairIndex i q.vertex))) (pairBase (pairIndex i q.vertex)),
    q.position⟩ : RayPort (δ.cyclicCover e₀ n).graph) =
      ⟨pairIndex (nextLevel i) q.vertex, q.position⟩
  rw [pairLevel_pairIndex, pairBase_pairIndex]

/-- The **deck shift** of the cyclic cover with `k + 1` levels: every copy of a vertex and of an
edge moves up one level, cyclically. It keeps each copy's star, and carries the copy of an edge
leaving a level to the copy leaving the next, whose ends are one level up. -/
def deckShift (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount) (hcyc : δ.graph.OnCycle e₀)
    (k : Nat) : Aut (δ.cyclicCover e₀ hcyc k) where
  vertex := shiftIndex
  edge := shiftIndex
  starLabel v := by
    show δ.diagram.presentation.map.vertex (pairBase v) =
      δ.diagram.presentation.map.vertex
        (pairBase (pairIndex (nextLevel (pairLevel v)) (pairBase v)))
    rw [pairBase_pairIndex]
  rayLink a := by
    obtain ⟨i, e, rfl⟩ : ∃ i e, a = pairIndex i e :=
      ⟨_, _, (pairIndex_pairLevel_pairBase a).symm⟩
    have hfw : (shiftIndex.forward (pairIndex i e) : Fin ((k + 1) * δ.graph.edgeCount)) =
        pairIndex (nextLevel i) e := by
      show pairIndex (nextLevel (pairLevel (pairIndex i e))) (pairBase (pairIndex i e)) = _
      rw [pairLevel_pairIndex, pairBase_pairIndex]
    refine Or.inl ⟨?_, ?_⟩
    · show mapRayPort shiftIndex ((δ.diagram.presentation.cyclicCover e₀ (k + 1)).leftPort _) =
        (δ.diagram.presentation.cyclicCover e₀ (k + 1)).leftPort (shiftIndex.forward _)
      rw [hfw, DiagramPresentation.cyclicCover_leftPort, DiagramPresentation.cyclicCover_leftPort]
      exact mapRayPort_shiftIndex_coverLift _ _ _ _
    · show mapRayPort shiftIndex ((δ.diagram.presentation.cyclicCover e₀ (k + 1)).rightPort _) =
        (δ.diagram.presentation.cyclicCover e₀ (k + 1)).rightPort (shiftIndex.forward _)
      rw [hfw, DiagramPresentation.cyclicCover_rightPort, DiagramPresentation.cyclicCover_rightPort,
        ← nextLevel_arrivalLevel]
      exact mapRayPort_shiftIndex_coverLift _ _ _ _

end Deck

/-! ## 3. The loop, its covers and its shift -/

/-- Two constants, `a` (`0`) and `f` (`1`), and three unary colours (`2`, `3` and `4`), of which
the loops use `b` (`3`) and the entry `e` (`4`): `PreExecutionCounterexample.σ`, restated. -/
def sig : Signature where
  arity := fun f => if f < 2 then 0 else 1
  colourable := fun f => f = 2 ∨ f = 3 ∨ f = 4

/-- The variable `X`. -/
def X : Term sig := .var 0

/-- `±b(t)`. -/
def colB (p : Bool) (t : Term sig) : Term sig :=
  .app (.colour p 3 (Or.inr (Or.inl rfl))) (fun _ => t)

/-- `±e(t)`. -/
def colE (p : Bool) (t : Term sig) : Term sig :=
  .app (.colour p 4 (Or.inr (Or.inr rfl))) (fun _ => t)

/-- The constant `a`. -/
def constA : Term sig := .app (.plain 0) Fin.elim0

/-- The constant `f`, an uncoloured ray. -/
def constF : Term sig := .app (.plain 1) Fin.elim0

/-- The colour `b`, with either polarity. -/
abbrev Sb : Bool → Nat → Prop := fun _ f => f = 3

/-- The colour `e`, with either polarity. -/
abbrev Se : Bool → Nat → Prop := fun _ f => f = 4

/-- `[+b(X), −b(X)]`. -/
def starLoop : Star sig 2 := fun j => if j.val = 0 then colB true X else colB false X

/-- `Φloop = [+b(X), −b(X)]`, the star at `0`. -/
def Φloop : RawConstellation sig := fun i => if i = 0 then some ⟨2, starLoop⟩ else none

/-- The loop's link, joining the two rays `+b(X)` and `−b(X)` of its one star. -/
def loopLink : DependencyEdge Φloop Sb where
  source := 0
  target := 0
  left := { count := 2, star := starLoop, found := rfl, index := 0 }
  right := { count := 2, star := starLoop, found := rfl, index := 1 }
  dual := ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- One vertex with one loop. -/
def loopGraph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 1
  source _ := 0
  target _ := 0

private theorem fin1_eq (u v : Fin 1) : u = v :=
  Fin.ext (by have := u.isLt; have := v.isLt; omega)

/-- **#207's loop as a diagram**: the star `[+b(X), −b(X)]` once, its `+b(X)` linked to its own
`−b(X)`. -/
def loopDiagram : PresentedDiagram Φloop Sb where
  presentation :=
    { graph := loopGraph
      map :=
        { vertex := fun _ => 0
          vertexDefined := fun _ => rfl
          edge := fun _ => loopLink
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨Nat.zero_lt_one, fun u v => by
    rw [fin1_eq u v]
    exact .refl _⟩
  rayLinksSimple := ⟨fun _ h => Nat.zero_ne_one (congrArg RayPort.position h),
    fun e f hef => absurd (fin1_eq e f) hef⟩

/-- The loop. -/
def loopEdge : Fin loopGraph.edgeCount := ⟨0, Nat.zero_lt_one⟩

/-- The **cover of the loop with `k + 1` levels**: the cycle through `k + 1` copies of the star,
each copy's `+b(X)` linked to the next copy's `−b(X)`. The representative of
`CyclicCoversExamples.loopCover k`. -/
def loopCover (k : Nat) : DiagramOver (quotientOfRaw Φloop) Sb :=
  (presentedDiagramOver loopDiagram).cyclicCover loopEdge (.refl _) k

/-- The **level shift** of the cover with `k + 1` levels. -/
def loopCoverShift (k : Nat) : Aut (loopCover k) :=
  deckShift _ _ _ k

/-- **Every cover of the loop is an object of `Wit(Φloop)`**
(proved in `Experiments.WitnessSymmetryProofs`: `loopCoverWitness_holds`): ray-injective, saturated
and correct. -/
def loopCoverWitness : Prop :=
  ∀ k : Nat, ∃ hi : DiagramRayInjective (loopCover k),
    RayInjectiveSaturated (⟨sourceDiagramOf (loopCover k), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Φloop) Sb) ∧ (loopCover k).correct2022

/-- **The shift has order `k + 1`**
(item 2; proved in `Experiments.WitnessSymmetryProofs`: `loopCoverShiftOrder_holds`):
composed `k + 1` times it is the identity,
and composed `m` times, `0 < m < k + 1`, it is not. With `m = 1`, it is not the identity for
`k ≥ 1`. -/
def loopCoverShiftOrder : Prop :=
  ∀ k : Nat, (loopCoverShift k).pow (k + 1) = Aut.one _ ∧
    ∀ m : Nat, 0 < m → m < k + 1 → (loopCoverShift k).pow m ≠ Aut.one _

/-- **The automorphisms of the cover with `k + 1` levels are `ℤ/(k + 1)`**
(item 3; proved in `Experiments.WitnessSymmetryProofs`: `loopCoverAutCyclic_holds`):
`m ↦ shift^m` is a bijection from `Fin (k + 1)`, so every automorphism is a power of the shift,
and it turns the addition of `Fin (k + 1)`, modulo `k + 1`, into composition. A reflection would
exchange the `+b` and `−b` ends of a link, which the isomorphisms keep apart. -/
def loopCoverAutCyclic : Prop :=
  ∀ k : Nat, ∃ c : IndexBijection (Fin (k + 1)) (Aut (loopCover k)),
    (∀ m : Fin (k + 1), c.forward m = (loopCoverShift k).pow m.val) ∧
    ∀ m m' : Fin (k + 1), (c.forward m).comp (c.forward m') = c.forward (m + m')

/-- **With two levels, exactly two automorphisms**
(item 3 at `k = 1`; proved in `Experiments.WitnessSymmetryProofs`: `loopCoverAutTwo_holds`): every
automorphism of the cover with two levels is the identity or the shift `p`, `p` is not the
identity, `p · p` is, and `p⁻¹ = p`: the groupoid with one object and automorphism group `ℤ/2`,
on the class of #207's cycle through two copies. -/
def loopCoverAutTwo : Prop :=
  (∀ a : Aut (loopCover 1), a = Aut.one _ ∨ a = loopCoverShift 1) ∧
    loopCoverShift 1 ≠ Aut.one _ ∧
    (loopCoverShift 1).comp (loopCoverShift 1) = Aut.one _ ∧
    (loopCoverShift 1).inv = loopCoverShift 1

/-- **`Φloop` itself has no nontrivial symmetry**
(proved in `Experiments.WitnessSymmetryProofs`: `loopStarRigid_holds`): every equivalence of its
presentation with itself fixes its one occurrence, each ray of its star and the variable `X`.
Its variable permutation may move other variables, which occur nowhere. So the shift's symmetry
comes from the covers, the execution's diagrams, not from the constellation. -/
def loopStarRigid : Prop :=
  ∀ (e : Φloop.PresentationEquiv Φloop) (o : Φloop.Occurrence),
    e.occurrence.forward o = o ∧
      (∀ j : Fin (Φloop.starAt o).1, ((e.star o).rays.forward j).val = j.val) ∧
      (e.star o).permutation.forward 0 = 0

/-! ## 4. The action downstream (E1b) -/

/-- `[+b(X), −b(X), +e(X)]`. -/
def starPlus : Star sig 3 :=
  fun j => if j.val = 0 then colB true X else if j.val = 1 then colB false X else colE true X

/-- `Φ⁺ = [+b(X), −b(X), +e(X)]`, the star at `0`. -/
def Φplus : RawConstellation sig := fun i => if i = 0 then some ⟨3, starPlus⟩ else none

/-- The loop of `Φ⁺`, joining `+b(X)` and `−b(X)`. -/
def plusLink : DependencyEdge Φplus Sb where
  source := 0
  target := 0
  left := { count := 3, star := starPlus, found := rfl, index := 0 }
  right := { count := 3, star := starPlus, found := rfl, index := 1 }
  dual := ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- `Φ⁺` once, with its loop; `+e(X)` stays free. -/
def plusDiagram : PresentedDiagram Φplus Sb where
  presentation :=
    { graph := loopGraph
      map :=
        { vertex := fun _ => 0
          vertexDefined := fun _ => rfl
          edge := fun _ => plusLink
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨Nat.zero_lt_one, fun u v => by
    rw [fin1_eq u v]
    exact .refl _⟩
  rayLinksSimple := ⟨fun _ h => Nat.zero_ne_one (congrArg RayPort.position h),
    fun e f hef => absurd (fin1_eq e f) hef⟩

/-- The **cover of `Φ⁺`'s loop with `k + 1` levels**. -/
def plusCover (k : Nat) : DiagramOver (quotientOfRaw Φplus) Sb :=
  (presentedDiagramOver plusDiagram).cyclicCover loopEdge (.refl _) k

/-- Its **level shift**. -/
def plusShift (k : Nat) : Aut (plusCover k) :=
  deckShift _ _ _ k

/-- `[+e(X), …, +e(X)]`, with `n` rays. -/
abbrev entryStar (n : Nat) : RawStar sig := ⟨n, fun _ => colE true X⟩

/-- The port of the `+e(X)` of the copy at the level `i`. -/
def plusFreePortAt (k : Nat) (i : Fin (k + 1)) : RayPort (plusCover k).graph :=
  ⟨pairIndex i ⟨0, Nat.zero_lt_one⟩, 2⟩

/-- The level shift of `Fin (k + 1)`, as a bijection. -/
def levelBijection (k : Nat) : IndexBijection (Fin (k + 1)) (Fin (k + 1)) where
  forward := nextLevel
  backward := prevLevel
  leftInv := prevLevel_nextLevel
  rightInv := nextLevel_prevLevel

/-- The **variant self-map of the entry that the shift induces**: the ray of each level goes to
the next level's, and no variable is renamed. -/
def entryShift (k : Nat) : (entryStar (k + 1)).VariantMap (entryStar (k + 1)) where
  rays := levelBijection k
  permutation := VariablePermutation.identity
  maps _ := Term.rename_id _

/-- **Every cover of `Φ⁺`'s loop is an object of `Wit(Φ⁺)`, and its automorphisms are the powers
of its shift** (proved in `Experiments.WitnessSymmetryProofs`: `plusCoverWitness_holds`). -/
def plusCoverWitness : Prop :=
  ∀ k : Nat, (∃ hi : DiagramRayInjective (plusCover k),
      RayInjectiveSaturated (⟨sourceDiagramOf (plusCover k), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Φplus) Sb) ∧ (plusCover k).correct2022) ∧
    ∀ a : Aut (plusCover k), ∃ m : Nat, m < k + 1 ∧ a = (plusShift k).pow m

/-- **The free rays of the cover are the `+e(X)`, one at each level**
(proved in `Experiments.WitnessSymmetryProofs`: `plusCoverFreeRays_holds`): a port of the
cover with `k + 1` levels is free exactly when it is the `+e(X)` port of a copy, one copy for
each level, and the free ray there is `+e(X)`. -/
def plusCoverFreeRays : Prop :=
  ∀ k : Nat,
    (∀ p : RayPort (plusCover k).graph, FreePort (plusCover k) p ↔ ∃ i, p = plusFreePortAt k i) ∧
    (∀ i j : Fin (k + 1), plusFreePortAt k i = plusFreePortAt k j → i = j) ∧
    ∀ (i : Fin (k + 1)) (h : FreePort (plusCover k) (plusFreePortAt k i)),
      (plusCover k).freeRayValue ⟨_, h⟩ = colE true X

/-- **The entry of the cover with `k + 1` levels is `[+e(X), …, +e(X)]`**, one ray for each level
(proved in `Experiments.WitnessSymmetryProofs`: `plusCoverEntry_holds`):
for every `hMGU` and every class whose representative is the cover. With two levels it
is `[+e(X), +e(X)]`. -/
def plusCoverEntry : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists sig (Fin n)) (k : Nat)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φplus) Sb),
    d.val.val = sourceDiagramOf (plusCover k) →
      rayInjectiveExecution hMGU d = Quotient.mk _ (entryStar (k + 1))

/-- **The shift induces `entryShift` on the entry**
(proved in `Experiments.WitnessSymmetryProofs`: `plusShiftOnEntry_holds`): it moves the free port of
each level to the next level's, which is how `entryShift` reindexes the entry's rays; for `k ≥ 1`
that reindexing is not the identity, and with two levels it exchanges the two rays of
`[+e(X), +e(X)]`. -/
def plusShiftOnEntry : Prop :=
  (∀ (k : Nat) (i : Fin (k + 1)),
    mapRayPort (plusShift k).vertex (plusFreePortAt k i) =
      plusFreePortAt k ((entryShift k).rays.forward i)) ∧
    (∀ k : Nat, 1 ≤ k → (entryShift k).rays.forward ≠ id) ∧
    (entryShift 1).rays.forward 0 = 1 ∧ (entryShift 1).rays.forward 1 = 0

/-- `[−e(a)]`. -/
def starT1 : Star sig 1 := fun _ => colE false constA

/-- `[−e(a), f]`. -/
def starT2 : Star sig 2 := fun j => if j.val = 0 then colE false constA else constF

/-- **The entry beside the test**: `[+e(X), +e(X)] + [−e(a)] + [−e(a), f]`, at `0`, `1` and `2`. -/
def entryTest : RawConstellation sig := fun i =>
  if i = 0 then some (entryStar 2) else if i = 1 then some ⟨1, starT1⟩
  else if i = 2 then some ⟨2, starT2⟩ else none

/-- The star at the occurrence `0` is the entry. -/
theorem entryTest_starAt_zero {o : entryTest.Occurrence} (h : o.val = 0) :
    entryTest.starAt o = entryStar 2 := by
  obtain ⟨i, hi⟩ := o
  change i = 0 at h
  subst h
  rfl

/-- **A self-map of the entry, extended by the identity on the test**: an equivalence of the
presentation of the entry beside the test with itself, which acts on the entry's occurrence by
`f` and fixes the test's stars. -/
def extendEntry (f : (entryStar 2).VariantMap (entryStar 2)) :
    entryTest.PresentationEquiv entryTest where
  occurrence := IndexBijection.identity _
  star o := if h : o.val = 0 then
      (RawStar.VariantMap.ofEq (entryTest_starAt_zero h)).trans
        (f.trans (RawStar.VariantMap.ofEq (entryTest_starAt_zero h).symm))
    else RawStar.VariantMap.refl _

/-- The occurrence of the test star at which a ray of the entry ends: `[−e(a)]` (`false`) or
`[−e(a), f]` (`true`). -/
def testOcc (x : Bool) : Nat := if x then 2 else 1

/-- The ray `j` of the entry, `+e(X)`. -/
def entryRay (j : Fin 2) : IndexedRay entryTest 0 :=
  { count := 2, star := (entryStar 2).2, found := rfl, index := j }

/-- The ray `−e(a)` of a test star. -/
def testRay : (x : Bool) → IndexedRay entryTest (testOcc x)
  | false => { count := 1, star := starT1, found := rfl, index := 0 }
  | true => { count := 2, star := starT2, found := rfl, index := 0 }

private theorem rename_constA (ρ : Nat → Nat) : Term.rename ρ constA = constA :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem opposite_constA : Term.opposite constA = constA :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem subst_constA (θ : Nat → Term sig) : Term.subst θ constA = constA :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

/-- The link from the ray `j` of the entry to the `−e(a)` of a test star. -/
def testLink (j : Fin 2) (x : Bool) : DependencyEdge entryTest Se where
  source := 0
  target := testOcc x
  left := entryRay j
  right := testRay x
  dual := by
    refine ⟨Or.inl rfl, ?_, fun _ => constA, ?_⟩
    · cases x <;> exact Or.inl rfl
    · cases x <;>
      · show colE true constA = colE true (Term.subst _ (Term.opposite (Term.rename _ constA)))
        rw [rename_constA, opposite_constA, subst_constA]

/-- The graph of a class of the entry against the test: the entry at the vertex `0`, its ray
`j` linked to the test star at the vertex `j + 1`. -/
def entryTestGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source _ := 0
  target e := e.succ

private theorem entryTestGraph_walk (v : Fin 3) : entryTestGraph.Walk (0 : Fin 3) v :=
  match v with
  | ⟨0, _⟩ => .refl _
  | ⟨1, _⟩ => .step ⟨0, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _)
  | ⟨2, _⟩ => .step ⟨1, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _)

private theorem occurs_testOcc (x : Bool) : Occurs entryTest (testOcc x) := by
  cases x <;> rfl

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- **The class `(x, y)` of the entry against the test**: the entry's ray `0` linked to
`[−e(a)]` (`x = false`) or `[−e(a), f]` (`x = true`), and its ray `1` likewise by `y`. -/
def entryTestDiagram (x y : Bool) : PresentedDiagram entryTest Se where
  presentation :=
    { graph := entryTestGraph
      map :=
        { vertex := fun v => if v.val = 0 then 0 else if v.val = 1 then testOcc x else testOcc y
          vertexDefined := fun v => by
            show (entryTest (if v.val = 0 then 0 else if v.val = 1 then testOcc x
              else testOcc y)).isSome = true
            split
            · rfl
            · split
              · exact occurs_testOcc x
              · exact occurs_testOcc y
          edge := fun e => if e.val = 0 then testLink 0 x else testLink 1 y
          preservesSource := fun e => by
            rcases fin2_cases e with rfl | rfl <;> rfl
          preservesTarget := fun e => by
            rcases fin2_cases e with rfl | rfl <;> rfl } }
  connected := ⟨Nat.succ_pos 2,
    fun u v => (entryTestGraph_walk u).symm.trans (entryTestGraph_walk v)⟩
  rayLinksSimple := by
    refine ⟨fun e h => Nat.succ_ne_zero _ (congrArg (fun p : RayPort entryTestGraph =>
      p.vertex.val) h).symm, fun e f hef h => ?_⟩
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hef (Fin.ext (Nat.succ.inj
        (congrArg (fun p : RayPort entryTestGraph => p.vertex.val) h)))
    · exact Nat.succ_ne_zero _ (congrArg (fun p : RayPort entryTestGraph => p.vertex.val) h).symm

/-- **The four diagrams of the entry against the test are correct saturated ray-injective**
(proved in `Experiments.WitnessSymmetryProofs`: `entryTestWitness_holds`). -/
def entryTestWitness : Prop :=
  ∀ x y : Bool, ∃ hi : DiagramRayInjective (presentedDiagramOver (entryTestDiagram x y)),
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (entryTestDiagram x y)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw entryTest) Se) ∧
    (presentedDiagramOver (entryTestDiagram x y)).correct2022

/-- **They are four different classes**
(proved in `Experiments.WitnessSymmetryProofs`: `entryTestDistinct_holds`):
an isomorphism keeps the entry's vertex and
the position of each of its rays, so it keeps which test star each ray is linked to. -/
def entryTestDistinct : Prop :=
  ∀ x y x' y' : Bool,
    sourceDiagramOf (presentedDiagramOver (entryTestDiagram x y)) =
        sourceDiagramOf (presentedDiagramOver (entryTestDiagram x' y')) →
      x = x' ∧ y = y'

/-- **A self-map of the entry that moves its first ray exchanges the classes `(x, y)` and
`(y, x)`** (proved in `Experiments.WitnessSymmetryProofs`: `entrySwapExchanges_holds`):
every variant self-map `f` of `[+e(X), +e(X)]` with `f(0) = 1`, extended by
the identity on the test, carries the class `(x, y)` to the class `(y, x)`. So it fixes
`(false, false)` and `(true, true)` and exchanges `(false, true)` and `(true, false)`: two of the
four classes. -/
def entrySwapExchanges : Prop :=
  ∀ f : (entryStar 2).VariantMap (entryStar 2), f.rays.forward 0 = 1 →
    ∀ x y : Bool,
      SourceDiagram.transport (extendEntry f)
          (sourceDiagramOf (presentedDiagramOver (entryTestDiagram x y))) =
        sourceDiagramOf (presentedDiagramOver (entryTestDiagram y x))

/-- **The shift acts nontrivially downstream**
(E1b; proved in `Experiments.WitnessSymmetryProofs`: `shiftActsNontrivially_holds`):
the self-map that the shift of the
cover with two levels induces on its entry (`plusShiftOnEntry`), extended by the identity on the
test, moves a correct saturated class of the entry beside the test. With `plusCoverWitness`, the
automorphisms of that cover are the identity and the shift, and the two act differently on these
classes: this two-element action is faithful. No general homomorphism from diagram automorphisms
to permutations of later classes is defined here. The two classes exchanged have the same
execution entry (`rayInjectiveExecution_transport`), so no observation invariant under the output
family sees the action. -/
def shiftActsNontrivially : Prop :=
  ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw entryTest) Se,
    d.transport (extendEntry (entryShift 1)) ≠ d

end TranscendentalSyntax.SourceStellar.WitnessSymmetry
