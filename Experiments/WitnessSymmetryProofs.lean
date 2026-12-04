import Experiments.WitnessSymmetry

/-!
# Witness symmetry: the proofs

#58, question IV (higher identity), experiment E1 of agent HS's design study. An experimental
alternative in the blueprint's sense (role X). This module proves the seventeen targets of
`Experiments.WitnessSymmetry`, whose scope is theirs. Every declaration is in the namespace
`WitnessSymmetry`; no statement or definition of any module is changed here. **All seventeen are
proved as stated, and none was found false. The outcome is positive**: under the library's own
diagram isomorphisms, the cover of `[+b(X), −b(X)]` with `k + 1` levels has `ℤ/(k + 1)` as its
automorphisms, two of them at `k = 1`, while the star itself has none; and the shift's action
on the entry of `[+b(X), −b(X), +e(X)]`'s cover moves a class downstream.

**What it proves.**
- *1. The groupoid* (`isoEqIff_holds`, `witnessGroupoidLaws_holds`, `autGroupLaws_holds`,
  `witnessComponents_holds`): an isomorphism is its vertex and edge maps (`indexBijection_ext`,
  `iso_ext`), its other fields being proofs; associativity and the unit laws hold by
  definition, and the inverse laws by those of the two bijections; the components are the
  classes, by `sourceDiagram_eq_of_iso` and `Quotient.exact`, and a representative of a class is
  ray-injective, saturated and correct, as the class is.
- *2. The deck shift, for every cyclic cover* (`deckShift_pow`, `deckShift_pow_succ`,
  `deckShift_pow_ne_one`): its `m`-th power moves every copy of a vertex and of an edge up `m`
  levels (`levelMap`, `levelAdd`), so it has order exactly `k + 1`; at the loop,
  `loopCoverShiftOrder_holds`.
- *3. The automorphisms of the cover of a one-vertex loop whose two ends have different
  positions are the powers of the shift* (`eq_pow_deckShift`): an automorphism keeps positions,
  so it carries the copy of the loop leaving a level to a copy leaving a level, never reversed,
  and the level of the image of a vertex goes up one level at a time, so the automorphism is the
  shift's power by the level of the image of the copy at the level `0`. Hence
  `m ↦ shift^m` is a bijection from `Fin (k + 1)` turning addition into composition
  (`deckShift_pow_level`, `deckShift_pow_comp`, `deckShift_autCyclic`), and with two levels there
  are exactly the identity and an involution (`deckShift_autTwo`). At the loop:
  `loopCoverWitness_holds` (the loop is ray-injective, saturated and correct, `loop_saturated`,
  `loop_correct`, and the library's cover lemmas keep this), `loopCoverAutCyclic_holds` and
  `loopCoverAutTwo_holds`. *The star is rigid* (`loopStarRigid_holds`): a variant self-map of
  `[+b(X), −b(X)]` keeps each ray, since renaming keeps the polarity of a ray's head, and fixes
  `X`, the one variable of `+b(X)` (`loopStar_variantMap`).
- *4. E1b.* `[+b(X), −b(X), +e(X)]`'s loop is ray-injective, saturated (its `+e(X)` has no link
  for `{±b}`, `plus_selected`) and correct, so its covers are objects with the powers of their
  shift as automorphisms (`plusCoverWitness_holds`). A port of a cover is free exactly when it
  is a `+e(X)` (`plusCover_freePort_iff`); numbered by levels (`plusFreePortOrder`), the free rays
  are `+e(X)` (`plusCoverFreeRays_holds`), and since every ray of the star has the one variable
  `X` and its link joins equal colour-erased terms, the entry is the star of the free rays
  (`rayInjectiveExecution_oneVariable_eq`; `plusCoverEntry_holds`). The shift moves the free
  port of each level to the next level's (`plusShiftOnEntry_holds`). Downstream: each class
  `(x, y)` of the entry beside the test is ray-injective, saturated (a linkable port carries the
  colour `e`, so it is a ray of the entry or the `−e(a)` of a test star, `entryTest_selected`)
  and correct (`X := a`) (`entryTestWitness_holds`); an isomorphism keeps the entry's vertex,
  the only one labelled `0`, and the positions of its rays, so the four classes differ
  (`entryTestDistinct_holds`); transporting the class `(x, y)` along `extendEntry f` transports
  its diagram (`SourceDiagram.transport_presented`), whose links from the entry's rays move by
  `f` and whose test stars stay (`port_entry`, `port_test`), and exchanging the two test
  vertices and the two links relates it to the class `(y, x)` (`transportIso`;
  `entrySwapExchanges_holds`). So `entryShift 1` moves the class `(false, true)`
  (`shiftActsNontrivially_holds`).

**Source contract.** The statements are `Experiments.WitnessSymmetry`'s; its source contract is
theirs. The facts used, none changed:
- `TranscendentalSyntax.CyclicCovers`: `pairLevel_pairIndex`, `pairBase_pairIndex`,
  `pairIndex_pairLevel_pairBase`, `nextLevel_of_lt`, `DiagramPresentation.cyclicCover_leftPort`,
  `DiagramPresentation.cyclicCover_rightPort`, `DiagramOver.cyclicCover_rayInjective`,
  `DiagramOver.cyclicCover_correct`, `DiagramOver.cyclicCover_freePort_iff` and
  `DiagramOver.cyclicCover_saturated` (ll. 190, 197, 202, 232, 383, 391, 506, 553, 591 and 599).
- `sourceDiagram_eq_of_iso` (`TranscendentalSyntax.DiagramQuotient`, l. 134);
  `rayInjectiveSaturated_of_not_linkable` (`TranscendentalSyntax.RayInjectiveSaturation`,
  l. 930); `RayInjectiveCorrectSaturatedDiagram.rayInjective_of_class`, `correct_of_class` and
  `saturated_of_class` (`TranscendentalSyntax.Execution`, ll. 317, 325 and 333).
- `DiagramOver.freeRayValue_eq` and `rayInjectiveExecution_oneVariable_eq`
  (`TranscendentalSyntax.ExecutionOneVariable`, ll. 245 and 324).
- `RawConstellation.PresentationEquiv.port`, `leftPort_presentation` and
  `rightPort_presentation` (`TranscendentalSyntax.PresentationTransport`, ll. 134, 166 and 176);
  `RawConstellation.PresentationEquiv.ofEq_rays_val` and `SourceDiagram.transport_presented`
  (`TranscendentalSyntax.PresentationSaturation`, ll. 75 and 470);
  `IndexedRay.value_eq_of_position` (`TranscendentalSyntax.Diagrams`, l. 240);
  `Term.HasVar.rename` (`TranscendentalSyntax.TermVariables`, l. 72).

**What is not claimed.** Nothing beyond the statements: no census of the classes of the entry
beside the test (that the four are all of them is by hand), nothing on whether witness
symmetries separate executions that agree on classes, nothing on K1, and no control W1.

**Choices made here.**
- *The generic forms are proved once*, for every cyclic cover (the shift's order) and for every
  one-vertex loop whose ends have different positions (the automorphisms), and the loop's and
  `Φ⁺`'s statements are their instances.
- *The inverse of `m ↦ shift^m`* reads the level of the image of the copy at the level `0`, so it
  is computed, not chosen.
- *The entry* is computed through the library's one-variable criterion, with the free ports
  numbered by levels, which is the order in which the shift's action is stated.
- *The class `(y, x)` is reached by an explicit isomorphism* (`transportIso`), not by a census.

**Choice** (checked by a `#print axioms` probe over every public declaration of the two modules).
Besides the statements that mention it (`Experiments.WitnessSymmetry`'s docstring), the proofs
of saturation use `rayInjectiveSaturated_of_not_linkable`, which depends on `Classical.choice`:
`loop_saturated`, `plus_saturated`, `entryTest_saturated`, and so `loopCoverWitness_holds`,
`plusCoverWitness_holds` and `entryTestWitness_holds`. `witnessComponents_holds`,
`plusCoverEntry_holds`, `plusCoverFreeRays_holds`, `entrySwapExchanges_holds` and
`shiftActsNontrivially_holds` depend on it through their statements. Every other public theorem
here, the group laws, the shift's order, `eq_pow_deckShift`, `loopCoverAutCyclic_holds`,
`loopCoverAutTwo_holds`, `loopStarRigid_holds`, `plusShiftOnEntry_holds` and
`entryTestDistinct_holds` among them, rests on `propext` and `Quot.sound` at most.

**Ledger.** None: the case-typed ledger covers `CaseTyped` only.

**Imports.** `Experiments.WitnessSymmetry`, for the statements and, through it, the main
library's covers, isomorphisms, execution and transport. No calibration module.
-/

namespace TranscendentalSyntax.SourceStellar.WitnessSymmetry

/-! ## 1. The witness groupoid -/

section Groupoid

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **An index bijection is its forward map**: the backward map is its inverse. -/
theorem indexBijection_ext {α β : Type} {f g : IndexBijection α β}
    (h : f.forward = g.forward) : f = g := by
  have hb : f.backward = g.backward := funext fun y => by
    have k := f.leftInv (g.backward y)
    rw [congrFun h, g.rightInv] at k
    exact k
  cases f
  cases g
  cases h
  cases hb
  rfl

/-- **An isomorphism is its vertex and edge maps**: its other fields are proofs. -/
theorem iso_ext {δ ε : DiagramOver Ψ A} {f g : DiagramOverIsomorphism δ ε}
    (hv : f.vertex.forward = g.vertex.forward) (he : f.edge.forward = g.edge.forward) : f = g := by
  have hv' := indexBijection_ext hv
  have he' := indexBijection_ext he
  cases f
  cases g
  cases hv'
  cases he'
  rfl

/-- **Two isomorphisms are equal exactly when their vertex and edge maps are.** -/
theorem isoEqIff_holds : isoEqIff := fun f g =>
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨hv, he⟩ => iso_ext hv he⟩

/-- **The groupoid laws**: associativity and the unit laws hold by definition, and the inverse
laws by the inverse laws of the two bijections. -/
theorem witnessGroupoidLaws_holds : witnessGroupoidLaws := fun f _ _ =>
  ⟨rfl, rfl, rfl, iso_ext (funext f.vertex.leftInv) (funext f.edge.leftInv),
    iso_ext (funext f.vertex.rightInv) (funext f.edge.rightInv)⟩

/-- **The automorphisms of a diagram form a group**: the groupoid laws at one object. -/
theorem autGroupLaws_holds : autGroupLaws := fun _ a b c =>
  witnessGroupoidLaws_holds a b c

/-- **The components of `Wit(Ψ)` are the classes**: isomorphic objects have one class by
`sourceDiagram_eq_of_iso`, objects with one class are isomorphic by `Quotient.exact`, and a
representative of a class is ray-injective, saturated and correct, as the class is. -/
theorem witnessComponents_holds : witnessComponents := by
  intro σ Ψ A
  refine ⟨fun δ ε => ⟨fun ⟨h⟩ => Subtype.ext (Subtype.ext (sourceDiagram_eq_of_iso h)),
    fun h => Quotient.exact (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram Ψ A =>
      d.val.val) h)⟩, fun d => ?_⟩
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep d.val.val
  exact ⟨⟨δ, d.rayInjective_of_class hδ, d.saturated_of_class hδ, d.correct_of_class hδ⟩,
    Subtype.ext (Subtype.ext hδ)⟩

end Groupoid

/-! ## 2. The powers of the deck shift -/

section Deck

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A level moved up `m` times, cyclically. -/
def levelAdd {n : Nat} (m : Nat) (i : Fin n) : Fin n :=
  ⟨(i.val + m) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem levelAdd_zero {n : Nat} (i : Fin n) : levelAdd 0 i = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem nextLevel_levelAdd {n : Nat} (m : Nat) (i : Fin n) :
    nextLevel (levelAdd m i) = levelAdd (m + 1) i :=
  Fin.ext (by
    show ((i.val + m) % n + 1) % n = (i.val + (m + 1)) % n
    rw [Nat.mod_add_mod, Nat.add_assoc])

/-- Moving up `n` times is the identity. -/
theorem levelAdd_self {n : Nat} (i : Fin n) : levelAdd n i = i :=
  Fin.ext (by
    show (i.val + n) % n = i.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

/-- Moving up depends on the number of moves modulo `n`. -/
theorem levelAdd_mod {n : Nat} (m : Nat) (i : Fin n) : levelAdd (m % n) i = levelAdd m i :=
  Fin.ext (Nat.add_mod_mod _ _ _)

theorem levelAdd_levelAdd {n : Nat} (m m' : Nat) (i : Fin n) :
    levelAdd m' (levelAdd m i) = levelAdd (m + m') i :=
  Fin.ext (by
    show ((i.val + m) % n + m') % n = (i.val + (m + m')) % n
    rw [Nat.mod_add_mod, Nat.add_assoc])

/-- Every copy moved up `m` levels. -/
def levelMap {n m' : Nat} (m : Nat) (x : Fin (n * m')) : Fin (n * m') :=
  pairIndex (levelAdd m (pairLevel x)) (pairBase x)

theorem levelMap_zero {n m' : Nat} (x : Fin (n * m')) : levelMap 0 x = x := by
  unfold levelMap
  rw [levelAdd_zero, pairIndex_pairLevel_pairBase]

theorem levelMap_self {n m' : Nat} (x : Fin (n * m')) : levelMap n x = x := by
  unfold levelMap
  rw [levelAdd_self, pairIndex_pairLevel_pairBase]

theorem levelMap_levelMap {n m' : Nat} (m m'' : Nat) (x : Fin (n * m')) :
    levelMap m'' (levelMap m x) = levelMap (m + m'') x := by
  unfold levelMap
  rw [pairLevel_pairIndex, pairBase_pairIndex, levelAdd_levelAdd]

theorem levelMap_mod {n m' : Nat} (m : Nat) (x : Fin (n * m')) :
    levelMap (m % n) x = levelMap m x := by
  unfold levelMap
  rw [levelAdd_mod]

theorem shiftIndex_forward {n m' : Nat} (x : Fin (n * m')) :
    (shiftIndex.forward x : Fin (n * m')) = levelMap 1 x := by
  show pairIndex (nextLevel (pairLevel x)) (pairBase x) = pairIndex (levelAdd 1 (pairLevel x)) _
  rw [← nextLevel_levelAdd, levelAdd_zero]

/-- **The `m`-th power of the deck shift moves every copy up `m` levels**, vertices and edges. -/
theorem deckShift_pow (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k m : Nat) :
    ((deckShift δ e₀ hcyc k).pow m).vertex.forward = levelMap m ∧
      ((deckShift δ e₀ hcyc k).pow m).edge.forward = levelMap m := by
  induction m with
  | zero => exact ⟨funext fun x => (levelMap_zero x).symm, funext fun x => (levelMap_zero x).symm⟩
  | succ m ih =>
      refine ⟨funext fun (x : Fin ((k + 1) * δ.graph.vertexCount)) => ?_,
        funext fun (x : Fin ((k + 1) * δ.graph.edgeCount)) => ?_⟩
      · show shiftIndex.forward (((deckShift δ e₀ hcyc k).pow m).vertex.forward x) = _
        rw [ih.1]
        exact (shiftIndex_forward _).trans (levelMap_levelMap m 1 x)
      · show shiftIndex.forward (((deckShift δ e₀ hcyc k).pow m).edge.forward x) = _
        rw [ih.2]
        exact (shiftIndex_forward _).trans (levelMap_levelMap m 1 x)

/-- **The deck shift composed `k + 1` times is the identity.** -/
theorem deckShift_pow_succ (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) :
    (deckShift δ e₀ hcyc k).pow (k + 1) = Aut.one _ :=
  iso_ext ((deckShift_pow δ e₀ hcyc k (k + 1)).1.trans (funext levelMap_self))
    ((deckShift_pow δ e₀ hcyc k (k + 1)).2.trans (funext levelMap_self))

/-- **Composed `m` times, `0 < m < k + 1`, it is not**: the copy of a vertex at the level `0`
goes to the level `m`. -/
theorem deckShift_pow_ne_one (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) {m : Nat} (h0 : 0 < m) (hm : m < k + 1) :
    (deckShift δ e₀ hcyc k).pow m ≠ Aut.one _ := by
  intro h
  have hv := congrFun (congrArg (fun a : Aut (δ.cyclicCover e₀ hcyc k) => a.vertex.forward) h)
    (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) (δ.graph.source e₀))
  simp only [(deckShift_pow δ e₀ hcyc k m).1] at hv
  have hl := congrArg (fun x => (pairLevel x).val) hv
  simp only [levelMap, pairLevel_pairIndex] at hl
  change (0 + m) % (k + 1) = (pairLevel (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1))
    (δ.graph.source e₀))).val at hl
  rw [pairLevel_pairIndex, Nat.zero_add, Nat.mod_eq_of_lt hm] at hl
  exact Nat.ne_of_gt h0 hl

/-- A copy is its level's copy of the base, when the base has one element. -/
private theorem pairIndex_of_base {n m : Nat} {b : Fin m} (hb : ∀ y : Fin m, y = b)
    (x : Fin (n * m)) : pairIndex (pairLevel x) b = x := by
  have h := pairIndex_pairLevel_pairBase x
  rw [hb (pairBase x)] at h
  exact h

/-- **On a one-vertex loop, the automorphisms of the cover follow the levels**: the copy of the
loop leaving the level `i` goes to the copy leaving the level of the image of the vertex at
`i`, and the vertex at the next level goes one level above. The link's two ends have different
positions, which an isomorphism keeps, so it does not reverse the link. -/
private theorem level_step (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat)
    (hV : ∀ v w : Fin δ.graph.vertexCount, v = w) (hE : ∀ e : Fin δ.graph.edgeCount, e = e₀)
    (hpos : (δ.diagram.presentation.leftPort e₀).position ≠
      (δ.diagram.presentation.rightPort e₀).position)
    (a : Aut (δ.cyclicCover e₀ hcyc k)) (i : Fin (k + 1)) :
    pairLevel (a.edge.forward (pairIndex i e₀)) =
        pairLevel (a.vertex.forward (pairIndex i (δ.graph.source e₀))) ∧
      pairLevel (a.vertex.forward (pairIndex (nextLevel i) (δ.graph.source e₀))) =
        nextLevel (pairLevel (a.edge.forward (pairIndex i e₀))) := by
  let P := δ.diagram.presentation
  obtain ⟨j, hj⟩ : ∃ j, a.edge.forward (pairIndex i e₀) = pairIndex j e₀ :=
    ⟨_, (pairIndex_of_base hE (a.edge.forward (pairIndex i e₀))).symm⟩
  have harr : ∀ l : Fin (k + 1), arrivalLevel e₀ e₀ l = nextLevel l := fun l => by
    simp [arrivalLevel]
  have hlink := a.rayLink (pairIndex i e₀)
  change SameUndirectedLink
    (mapRayPort a.vertex ((P.cyclicCover e₀ (k + 1)).leftPort (pairIndex i e₀)))
    (mapRayPort a.vertex ((P.cyclicCover e₀ (k + 1)).rightPort (pairIndex i e₀)))
    ((P.cyclicCover e₀ (k + 1)).leftPort (a.edge.forward (pairIndex i e₀)))
    ((P.cyclicCover e₀ (k + 1)).rightPort (a.edge.forward (pairIndex i e₀))) at hlink
  rw [hj, DiagramPresentation.cyclicCover_leftPort, DiagramPresentation.cyclicCover_rightPort,
    DiagramPresentation.cyclicCover_leftPort, DiagramPresentation.cyclicCover_rightPort,
    harr, harr] at hlink
  rw [hj, pairLevel_pairIndex]
  rcases hlink with ⟨h1, h2⟩ | ⟨h1, -⟩
  · have l1 := congrArg (fun p : RayPort (P.cyclicCover e₀ (k + 1)).graph => pairLevel p.vertex) h1
    have l2 := congrArg (fun p : RayPort (P.cyclicCover e₀ (k + 1)).graph => pairLevel p.vertex) h2
    change pairLevel (a.vertex.forward (pairIndex i (δ.graph.source e₀))) =
      pairLevel (pairIndex j (δ.graph.source e₀)) at l1
    change pairLevel (a.vertex.forward (pairIndex (nextLevel i) (δ.graph.target e₀))) =
      pairLevel (pairIndex (nextLevel j) (δ.graph.target e₀)) at l2
    rw [pairLevel_pairIndex] at l1 l2
    rw [hV (δ.graph.target e₀) (δ.graph.source e₀)] at l2
    exact ⟨l1.symm, l2⟩
  · exact absurd (congrArg RayPort.position h1) hpos

/-- **On a one-vertex loop whose ends have different positions, every automorphism of the cover
is a power of the deck shift**: the levels of the images of the vertices go up one at a time
(`level_step`), so the automorphism moves every copy up by the level of the image of the copy
at the level `0`. -/
theorem eq_pow_deckShift (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat)
    (hV : ∀ v w : Fin δ.graph.vertexCount, v = w) (hE : ∀ e : Fin δ.graph.edgeCount, e = e₀)
    (hpos : (δ.diagram.presentation.leftPort e₀).position ≠
      (δ.diagram.presentation.rightPort e₀).position)
    (a : Aut (δ.cyclicCover e₀ hcyc k)) :
    a = (deckShift δ e₀ hcyc k).pow
      (pairLevel (a.vertex.forward (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1))
        (δ.graph.source e₀)))).val := by
  have hbV : ∀ y : Fin δ.graph.vertexCount, y = δ.graph.source e₀ := fun y => hV _ _
  have step : ∀ i, pairLevel (a.vertex.forward (pairIndex (nextLevel i) (δ.graph.source e₀))) =
      nextLevel (pairLevel (a.vertex.forward (pairIndex i (δ.graph.source e₀)))) := fun i => by
    obtain ⟨h1, h2⟩ := level_step δ e₀ hcyc k hV hE hpos a i
    exact h2.trans (congrArg nextLevel h1)
  have up : ∀ (m : Nat) (hm : m < k + 1),
      pairLevel (a.vertex.forward (pairIndex (⟨m, hm⟩ : Fin (k + 1)) (δ.graph.source e₀))) =
        levelAdd m (pairLevel (a.vertex.forward
          (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) (δ.graph.source e₀)))) := by
    intro m
    induction m with
    | zero => exact fun _ => (levelAdd_zero _).symm
    | succ m ih =>
        intro hm
        rw [← nextLevel_of_lt hm, step, ih (Nat.lt_of_succ_lt hm), nextLevel_levelAdd]
  generalize pairLevel (a.vertex.forward
    (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) (δ.graph.source e₀))) = r at up ⊢
  have hL : ∀ i : Fin (k + 1),
      pairLevel (a.vertex.forward (pairIndex i (δ.graph.source e₀))) = levelAdd r.val i := by
    intro i
    refine (up i.val i.isLt).trans (Fin.ext ?_)
    show (r.val + i.val) % (k + 1) = (i.val + r.val) % (k + 1)
    rw [Nat.add_comm]
  have hv : ∀ x : Fin ((k + 1) * δ.graph.vertexCount), a.vertex.forward x = levelMap r.val x := by
    intro x
    have h3 : pairLevel (a.vertex.forward x) = levelAdd r.val (pairLevel x) :=
      (congrArg (fun z : Fin ((k + 1) * δ.graph.vertexCount) => pairLevel (a.vertex.forward z))
        (pairIndex_of_base hbV x)).symm.trans (hL (pairLevel x))
    refine (pairIndex_of_base hbV (a.vertex.forward x)).symm.trans ?_
    show pairIndex (pairLevel (a.vertex.forward x)) (δ.graph.source e₀) =
      pairIndex (levelAdd r.val (pairLevel x)) (pairBase x)
    rw [h3, ← hbV (pairBase x)]
  have he : ∀ c : Fin ((k + 1) * δ.graph.edgeCount), a.edge.forward c = levelMap r.val c := by
    intro c
    have h3 : pairLevel (a.edge.forward c) = levelAdd r.val (pairLevel c) :=
      (congrArg (fun z : Fin ((k + 1) * δ.graph.edgeCount) => pairLevel (a.edge.forward z))
        (pairIndex_of_base hE c)).symm.trans
        ((level_step δ e₀ hcyc k hV hE hpos a (pairLevel c)).1.trans (hL (pairLevel c)))
    refine (pairIndex_of_base hE (a.edge.forward c)).symm.trans ?_
    show pairIndex (pairLevel (a.edge.forward c)) e₀ =
      pairIndex (levelAdd r.val (pairLevel c)) (pairBase c)
    rw [h3, ← hE (pairBase c)]
  exact iso_ext ((funext hv).trans (deckShift_pow δ e₀ hcyc k r.val).1.symm)
    ((funext he).trans (deckShift_pow δ e₀ hcyc k r.val).2.symm)

/-- **The level of the image of the copy at the level `0` under the `m`-th power is `m`.** -/
theorem deckShift_pow_level (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) (m : Fin (k + 1)) (v₀ : Fin δ.graph.vertexCount) :
    pairLevel (((deckShift δ e₀ hcyc k).pow m.val).vertex.forward
      (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) v₀)) = m := by
  rw [(deckShift_pow δ e₀ hcyc k m.val).1]
  unfold levelMap
  rw [pairLevel_pairIndex, pairLevel_pairIndex]
  exact Fin.ext (by
    show (0 + m.val) % (k + 1) = m.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt m.isLt])

/-- **Two powers compose to the power of the sum, modulo `k + 1`.** -/
theorem deckShift_pow_comp (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) (m m' : Fin (k + 1)) :
    ((deckShift δ e₀ hcyc k).pow m.val).comp ((deckShift δ e₀ hcyc k).pow m'.val) =
      (deckShift δ e₀ hcyc k).pow (m + m').val := by
  rw [Fin.val_add]
  refine iso_ext (funext fun (x : Fin ((k + 1) * δ.graph.vertexCount)) => ?_)
    (funext fun (x : Fin ((k + 1) * δ.graph.edgeCount)) => ?_)
  · show ((deckShift δ e₀ hcyc k).pow m'.val).vertex.forward
      (((deckShift δ e₀ hcyc k).pow m.val).vertex.forward x) =
        ((deckShift δ e₀ hcyc k).pow ((m.val + m'.val) % (k + 1))).vertex.forward x
    rw [(deckShift_pow δ e₀ hcyc k m'.val).1, (deckShift_pow δ e₀ hcyc k m.val).1,
      (deckShift_pow δ e₀ hcyc k ((m.val + m'.val) % (k + 1))).1]
    exact (levelMap_levelMap m.val m'.val x).trans (levelMap_mod _ x).symm
  · show ((deckShift δ e₀ hcyc k).pow m'.val).edge.forward
      (((deckShift δ e₀ hcyc k).pow m.val).edge.forward x) =
        ((deckShift δ e₀ hcyc k).pow ((m.val + m'.val) % (k + 1))).edge.forward x
    rw [(deckShift_pow δ e₀ hcyc k m'.val).2, (deckShift_pow δ e₀ hcyc k m.val).2,
      (deckShift_pow δ e₀ hcyc k ((m.val + m'.val) % (k + 1))).2]
    exact (levelMap_levelMap m.val m'.val x).trans (levelMap_mod _ x).symm

/-- **On a one-vertex loop, the automorphisms of the cover with `k + 1` levels are
`ℤ/(k + 1)`**: `m ↦ shift^m` is a bijection, its inverse reading the level of the image of the
copy at the level `0`, and it turns addition into composition. -/
theorem deckShift_autCyclic (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat)
    (hV : ∀ v w : Fin δ.graph.vertexCount, v = w) (hE : ∀ e : Fin δ.graph.edgeCount, e = e₀)
    (hpos : (δ.diagram.presentation.leftPort e₀).position ≠
      (δ.diagram.presentation.rightPort e₀).position) :
    ∃ c : IndexBijection (Fin (k + 1)) (Aut (δ.cyclicCover e₀ hcyc k)),
      (∀ m : Fin (k + 1), c.forward m = (deckShift δ e₀ hcyc k).pow m.val) ∧
      ∀ m m' : Fin (k + 1), (c.forward m).comp (c.forward m') = c.forward (m + m') :=
  ⟨{ forward := fun m => (deckShift δ e₀ hcyc k).pow m.val
     backward := fun a => pairLevel (a.vertex.forward
       (pairIndex (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) (δ.graph.source e₀)))
     leftInv := fun m => deckShift_pow_level δ e₀ hcyc k m (δ.graph.source e₀)
     rightInv := fun a => (eq_pow_deckShift δ e₀ hcyc k hV hE hpos a).symm },
   fun _ => rfl, deckShift_pow_comp δ e₀ hcyc k⟩

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- **On a one-vertex loop, the cover with two levels has exactly two automorphisms**, the
identity and the shift `p`; `p ≠ 1`, `p · p = 1` and `p⁻¹ = p`. -/
theorem deckShift_autTwo (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀)
    (hV : ∀ v w : Fin δ.graph.vertexCount, v = w) (hE : ∀ e : Fin δ.graph.edgeCount, e = e₀)
    (hpos : (δ.diagram.presentation.leftPort e₀).position ≠
      (δ.diagram.presentation.rightPort e₀).position) :
    (∀ a : Aut (δ.cyclicCover e₀ hcyc 1), a = Aut.one _ ∨ a = deckShift δ e₀ hcyc 1) ∧
      deckShift δ e₀ hcyc 1 ≠ Aut.one _ ∧
      (deckShift δ e₀ hcyc 1).comp (deckShift δ e₀ hcyc 1) = Aut.one _ ∧
      (deckShift δ e₀ hcyc 1).inv = deckShift δ e₀ hcyc 1 := by
  let s := deckShift δ e₀ hcyc 1
  have hsq : s.comp s = Aut.one _ := deckShift_pow_succ δ e₀ hcyc 1
  refine ⟨fun a => ?_, ?_, hsq, ?_⟩
  · have h := eq_pow_deckShift δ e₀ hcyc 1 hV hE hpos a
    generalize pairLevel (a.vertex.forward
      (pairIndex (⟨0, Nat.succ_pos 1⟩ : Fin (1 + 1)) (δ.graph.source e₀))) = r at h
    rcases fin2_cases r with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · exact deckShift_pow_ne_one δ e₀ hcyc 1 Nat.zero_lt_one (by decide)
  · have lawsInv := autGroupLaws_holds (δ.cyclicCover e₀ hcyc 1) s.inv s s
    have lawsS := autGroupLaws_holds (δ.cyclicCover e₀ hcyc 1) s s s
    calc s.inv = s.inv.comp (Aut.one _) := lawsInv.2.2.1.symm
      _ = s.inv.comp (s.comp s) := by rw [hsq]
      _ = (s.inv.comp s).comp s := lawsInv.1.symm
      _ = (Aut.one _).comp s := by rw [lawsS.2.2.2.2]
      _ = s := lawsS.2.1

end Deck

/-! ## 3. The loop: its covers are objects, and their automorphisms -/

private theorem fin1_eq (u v : Fin 1) : u = v :=
  Fin.ext (by have := u.isLt; have := v.isLt; omega)

/-- The loop's star has two rays, at `0`. -/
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
  rw [fin1_eq v ⟨0, Nat.zero_lt_one⟩]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨loopEdge, Or.inl rfl⟩
  · exact ⟨loopEdge, Or.inr rfl⟩

/-- **The loop is correct**: its equation `b(X) = b(X)` holds already. -/
theorem loop_correct : (presentedDiagramOver loopDiagram).correct2022 :=
  ⟨fun v x => .var v x, fun _ => rfl⟩

/-- **Every cover of the loop is an object of `Wit(Φloop)`**, by the library's cover lemmas. -/
theorem loopCoverWitness_holds : loopCoverWitness := fun k =>
  ⟨(presentedDiagramOver loopDiagram).cyclicCover_rayInjective loopEdge (.refl _) k
      loop_rayInjective,
    (presentedDiagramOver loopDiagram).cyclicCover_saturated loopEdge (.refl _) k
      loop_rayInjective loop_saturated,
    (presentedDiagramOver loopDiagram).cyclicCover_correct loopEdge (.refl _) k loop_correct⟩

/-- **The shift has order `k + 1`.** -/
theorem loopCoverShiftOrder_holds : loopCoverShiftOrder := fun k =>
  ⟨deckShift_pow_succ _ _ _ k, fun _ h0 hm => deckShift_pow_ne_one _ _ _ k h0 hm⟩

/-- **The automorphisms of the cover with `k + 1` levels are `ℤ/(k + 1)`**: the loop has one
vertex and one edge, whose ends are at the positions `0` and `1` (`deckShift_autCyclic`). -/
theorem loopCoverAutCyclic_holds : loopCoverAutCyclic := fun k =>
  deckShift_autCyclic (presentedDiagramOver loopDiagram) loopEdge (.refl _) k fin1_eq
    (fun e => fin1_eq e loopEdge) Nat.zero_ne_one

/-- **With two levels, exactly two automorphisms**, the identity and the shift `p`; `p ≠ 1`,
`p · p = 1` and `p⁻¹ = p` (`deckShift_autTwo`). -/
theorem loopCoverAutTwo_holds : loopCoverAutTwo :=
  deckShift_autTwo (presentedDiagramOver loopDiagram) loopEdge (.refl _) fin1_eq
    (fun e => fin1_eq e loopEdge) Nat.zero_ne_one


/-! ## `Φloop` itself is rigid -/

/-- Whether a ray's head is a positive colour. -/
private def headPositive : Term sig → Bool
  | .var _ => false
  | .app (.plain _) _ => false
  | .app (.colour p _ _) _ => p

private theorem headPositive_rename (ρ : Nat → Nat) (t : Term sig) :
    headPositive (Term.rename ρ t) = headPositive t := by
  cases t with
  | var x => rfl
  | app head args => cases head <;> rfl

/-- **A variant self-map of `[+b(X), −b(X)]` fixes both rays and `X`**: renaming keeps the
polarity of a ray's head, and `X` is the one variable of `+b(X)`. -/
private theorem loopStar_variantMap
    (f : RawStar.VariantMap (⟨2, starLoop⟩ : RawStar sig) ⟨2, starLoop⟩) :
    (∀ j, (f.rays.forward j).val = j.val) ∧ f.permutation.forward 0 = 0 := by
  have hpol : ∀ j : Fin 2,
      headPositive (starLoop (f.rays.forward j)) = headPositive (starLoop j) := fun j =>
    (congrArg headPositive (f.maps j)).symm.trans (headPositive_rename _ _)
  have hfix : ∀ j : Fin 2, f.rays.forward j = j := by
    intro j
    have h := hpol j
    rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases (f.rays.forward _) with h' | h' <;>
      rw [h'] at h ⊢ <;> first | rfl | exact absurd h (by decide)
  refine ⟨fun j => congrArg Fin.val (hfix j), ?_⟩
  have hv := Term.HasVar.rename f.permutation.forward
    (show (starLoop 0).HasVar 0 from ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩)
  have hm : Term.rename f.permutation.forward (starLoop 0) = starLoop (f.rays.forward 0) := f.maps 0
  rw [hm, hfix 0] at hv
  obtain ⟨_, hi⟩ := hv
  exact Eq.symm hi

/-- **`Φloop` has no nontrivial symmetry**: it has one occurrence, and a variant self-map of
its star fixes both rays and `X` (`loopStar_variantMap`). -/
theorem loopStarRigid_holds : loopStarRigid := by
  have hocc : ∀ o : Φloop.Occurrence, o.val = 0 := by
    rintro ⟨i, hi⟩
    by_cases h : i = 0
    · exact h
    · have hn : Φloop i = none := by simp [Φloop, h]
      rw [hn] at hi
      cases hi
  have key : ∀ (o o' : Φloop.Occurrence) (f : (Φloop.starAt o).VariantMap (Φloop.starAt o')),
      (∀ j, (f.rays.forward j).val = j.val) ∧ f.permutation.forward 0 = 0 := by
    rintro ⟨i, hi⟩ ⟨i', hi'⟩ f
    obtain rfl : i = 0 := hocc ⟨i, hi⟩
    obtain rfl : i' = 0 := hocc ⟨i', hi'⟩
    exact loopStar_variantMap f
  intro e o
  exact ⟨Subtype.ext ((hocc _).trans (hocc o).symm), (key o _ (e.star o)).1,
    (key o _ (e.star o)).2⟩

/-! ## 4. The action downstream (E1b) -/

/-! ### The covers of `Φ⁺` -/

/-- A ray of `Φ⁺` is at its star `0`, at a position below `3`, and is the star's ray there. -/
private theorem plus_value {j : Nat} (r : IndexedRay Φplus j) :
    j = 0 ∧ ∃ h : r.index.val < 3, r.value = starPlus ⟨r.index.val, h⟩ := by
  have hlt := r.index.isLt
  by_cases h0 : j = 0
  · subst h0
    have hs : Φplus 0 = some ⟨3, starPlus⟩ := rfl
    have hc : r.count = 3 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 3 := by omega
    exact ⟨rfl, hb, IndexedRay.value_eq_of_position r
      { count := 3, star := starPlus, found := hs, index := ⟨r.index.val, hb⟩ } rfl⟩
  · have hn : Φplus j = none := by simp [Φplus, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

/-- **The rays of `Φ⁺`**: `+b(X)`, `−b(X)` and `+e(X)`, at the positions `0`, `1` and `2`. -/
private theorem plus_ray_cases {j : Nat} (r : IndexedRay Φplus j) :
    (r.index.val = 0 ∧ r.value = colB true X) ∨ (r.index.val = 1 ∧ r.value = colB false X) ∨
      (r.index.val = 2 ∧ r.value = colE true X) := by
  obtain ⟨-, hb, hv⟩ := plus_value r
  rw [hv]
  generalize r.index.val = m at hb ⊢
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- **A ray of `Φ⁺` with a colour of `{±b}` is `+b(X)` or `−b(X)`**: `+e(X)` has none. -/
private theorem plus_selected {j : Nat} (r : IndexedRay Φplus j)
    (h : HasSelectedColour Sb r.value) :
    r.index.val < 2 ∧ Term.underlying r.value = Term.underlying (colB true X) := by
  rcases plus_ray_cases r with ⟨hi, hv⟩ | ⟨hi, hv⟩ | ⟨-, hv⟩
  · exact ⟨by omega, (congrArg Term.underlying hv).trans rfl⟩
  · exact ⟨by omega, (congrArg Term.underlying hv).trans rfl⟩
  · rw [hv] at h
    rcases h with h | ⟨_, h⟩
    · exact absurd h (by decide)
    · exact (h : False).elim

theorem plus_rayInjective : DiagramRayInjective (presentedDiagramOver plusDiagram) :=
  fun _ e f _ _ => fin1_eq e f

/-- **`Φ⁺`'s loop is saturated**: its `b` rays are at the loop, and `+e(X)` has no link for
`{±b}`. -/
theorem plus_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver plusDiagram),
      plus_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φplus) Sb) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, -, hk⟩
  apply hfree
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  have hlt : k < 2 := by
    rw [← hk']
    cases out
    · exact (plus_selected d.right d.dual.2.1).1
    · exact (plus_selected d.left d.dual.1).1
  rw [fin1_eq v ⟨0, Nat.zero_lt_one⟩]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨loopEdge, Or.inl rfl⟩
  · exact ⟨loopEdge, Or.inr rfl⟩

/-- **`Φ⁺`'s loop is correct**: its equation `b(X) = b(X)` holds already. -/
theorem plus_correct : (presentedDiagramOver plusDiagram).correct2022 :=
  ⟨fun v x => .var v x, fun _ => rfl⟩

/-- **The covers of `Φ⁺`'s loop are objects of `Wit(Φ⁺)`, and their automorphisms are the powers
of the shift** (`eq_pow_deckShift`). -/
theorem plusCoverWitness_holds : plusCoverWitness := fun k =>
  ⟨⟨(presentedDiagramOver plusDiagram).cyclicCover_rayInjective loopEdge (.refl _) k
      plus_rayInjective,
    (presentedDiagramOver plusDiagram).cyclicCover_saturated loopEdge (.refl _) k
      plus_rayInjective plus_saturated,
    (presentedDiagramOver plusDiagram).cyclicCover_correct loopEdge (.refl _) k plus_correct⟩,
   fun a => ⟨_, (pairLevel _).isLt, eq_pow_deckShift (presentedDiagramOver plusDiagram) loopEdge
     (.refl _) k fin1_eq (fun e => fin1_eq e loopEdge) Nat.zero_ne_one a⟩⟩

private theorem rayPort_ext {g : FiniteMultigraph} {p q : RayPort g}
    (hv : p.vertex = q.vertex) (hp : p.position = q.position) : p = q := by
  cases p
  cases q
  cases hv
  cases hp
  rfl

/-- **The free ports of `Φ⁺`'s loop are its `+e(X)`**: `+b(X)` and `−b(X)` are at the loop. -/
private theorem plus_freePort_iff (p : RayPort (presentedDiagramOver plusDiagram).graph) :
    FreePort (presentedDiagramOver plusDiagram) p ↔ p.position = 2 := by
  constructor
  · rintro ⟨⟨s, hs, hlt⟩, hinc⟩
    have hs' := Option.some.inj hs
    subst hs'
    change p.position < 3 at hlt
    rcases (by omega : p.position = 0 ∨ p.position = 1 ∨ p.position = 2) with h | h | h
    · exact absurd ⟨loopEdge, Or.inl (rayPort_ext (fin1_eq _ _) h.symm)⟩ hinc
    · exact absurd ⟨loopEdge, Or.inr (rayPort_ext (fin1_eq _ _) h.symm)⟩ hinc
    · exact h
  · intro h
    refine ⟨⟨alphaClassOfRaw ⟨3, starPlus⟩, rfl, by show p.position < 3; omega⟩, ?_⟩
    rintro ⟨e, he | he⟩
    · have h0 : (0 : Nat) = 2 := (congrArg RayPort.position he).trans h
      exact absurd h0 (by decide)
    · have h1 : (1 : Nat) = 2 := (congrArg RayPort.position he).trans h
      exact absurd h1 (by decide)

/-- **A port of a cover is free exactly when it is a `+e(X)`.** -/
theorem plusCover_freePort_iff (k : Nat) (p : RayPort (plusCover k).graph) :
    FreePort (plusCover k) p ↔ p.position = 2 :=
  ((presentedDiagramOver plusDiagram).cyclicCover_freePort_iff loopEdge (.refl _) k p).trans
    (plus_freePort_iff _)

/-- **The free rays of the cover are the `+e(X)`, one at each level, each `+e(X)`.** -/
theorem plusCoverFreeRays_holds : plusCoverFreeRays := by
  intro k
  refine ⟨fun p => ⟨fun h => ⟨pairLevel p.vertex, rayPort_ext
      (pairIndex_of_base (fun y => fin1_eq y _) p.vertex).symm
      ((plusCover_freePort_iff k p).mp h)⟩, ?_⟩, fun i j h => ?_, fun i h => ?_⟩
  · rintro ⟨i, rfl⟩
    exact (plusCover_freePort_iff k _).mpr rfl
  · have := congrArg (fun q : RayPort (plusCover k).graph => pairLevel q.vertex) h
    change pairLevel (pairIndex i (⟨0, Nat.zero_lt_one⟩ : Fin 1)) =
      pairLevel (pairIndex j (⟨0, Nat.zero_lt_one⟩ : Fin 1)) at this
    rwa [pairLevel_pairIndex, pairLevel_pairIndex] at this
  · exact (plusCover k).freeRayValue_eq ⟨_, h⟩
      { count := 3, star := starPlus, found := rfl, index := ⟨2, by decide⟩ } rfl

/-- The free ports of the cover with `k + 1` levels, numbered by their levels. -/
def plusFreePortOrder (k : Nat) :
    IndexBijection (Fin (k + 1)) {p : RayPort (plusCover k).graph // FreePort (plusCover k) p} where
  forward i := ⟨plusFreePortAt k i, (plusCover_freePort_iff k _).mpr rfl⟩
  backward p := pairLevel p.val.vertex
  leftInv i := pairLevel_pairIndex i _
  rightInv p := Subtype.ext (rayPort_ext (pairIndex_of_base (fun y => fin1_eq y _) _)
    ((plusCover_freePort_iff k p.val).mp p.property).symm)

/-- `+b(X)`, `−b(X)` and `+e(X)` each have the one variable `X`. -/
private theorem oneVariable_app (h : Head sig) (hpos : 0 < h.arity) :
    (Term.app h (fun _ => .var 0)).HasVar 0 ∧
      ∀ x, (Term.app h (fun _ => .var 0)).HasVar x → x = 0 :=
  ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, hx⟩ => Eq.symm hx⟩

private theorem plus_oneVariable : Φplus.OneVariable := by
  intro i r
  rcases plus_ray_cases r with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] <;>
    exact oneVariable_app _ (by decide)

private theorem plus_equalLinked : Φplus.EqualLinked Sb := fun s s' hd =>
  (plus_selected s hd.1).2.trans (plus_selected s' hd.2.1).2.symm

/-- **The entry of the cover with `k + 1` levels is `[+e(X), …, +e(X)]`**: every ray of `Φ⁺` has
the one variable `X` and its links join equal colour-erased terms, so the entry is the star of
the free rays (`rayInjectiveExecution_oneVariable_eq`), the `+e(X)` of each level. -/
theorem plusCoverEntry_holds : plusCoverEntry := fun hMGU k _ hd =>
  rayInjectiveExecution_oneVariable_eq hMGU (plusCover k) hd.symm plus_oneVariable
    plus_equalLinked _ (plusFreePortOrder k) fun i =>
      (plusCoverFreeRays_holds k).2.2 i ((plusCover_freePort_iff k _).mpr rfl)

/-- **The shift induces `entryShift`**: it moves the `+e(X)` of each level to the next level's;
for `k ≥ 1` the next level of `0` is `1`, and with two levels the two rays are exchanged. -/
theorem plusShiftOnEntry_holds : plusShiftOnEntry := by
  refine ⟨fun k i => rayPort_ext ?_ rfl, fun k hk h => ?_, Fin.ext rfl, Fin.ext rfl⟩
  · show pairIndex (nextLevel (pairLevel (pairIndex i (⟨0, Nat.zero_lt_one⟩ : Fin 1))))
        (pairBase (pairIndex i (⟨0, Nat.zero_lt_one⟩ : Fin 1))) =
      pairIndex (nextLevel i) (⟨0, Nat.zero_lt_one⟩ : Fin 1)
    rw [pairLevel_pairIndex, pairBase_pairIndex]
  · have h0 := congrArg Fin.val (congrFun h ⟨0, Nat.succ_pos k⟩)
    change (0 + 1) % (k + 1) = 0 at h0
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    exact absurd h0 (by decide)

/-! ### The entry against the test -/

private theorem fin3_cases (v : Fin 3) : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by
  have := v.isLt
  omega

/-- The two ports of the link from the entry's ray `e`. -/
private theorem entryTest_leftPort (x y : Bool) (e : Fin 2) :
    (presentedDiagramOver (entryTestDiagram x y)).diagram.presentation.leftPort e =
      ⟨(0 : Fin 3), e.val⟩ := by
  rcases fin2_cases e with rfl | rfl <;> rfl

private theorem entryTest_rightPort (x y : Bool) (e : Fin 2) :
    (presentedDiagramOver (entryTestDiagram x y)).diagram.presentation.rightPort e =
      ⟨e.succ, 0⟩ := by
  rcases fin2_cases e with rfl | rfl <;> cases x <;> cases y <;> rfl

/-- The star labels: the entry `0` at the vertex `0` only. -/
private theorem entryTest_vertex (x y : Bool) (v : Fin 3) :
    (entryTestDiagram x y).presentation.map.vertex v =
      if v.val = 0 then 0 else if v.val = 1 then testOcc x else testOcc y :=
  rfl

private theorem testOcc_ne_zero (x : Bool) : testOcc x ≠ 0 := by
  cases x <;> decide

private theorem testOcc_injective {x x' : Bool} (h : testOcc x = testOcc x') : x = x' := by
  cases x <;> cases x' <;> first | rfl | exact absurd h (by decide)

private theorem entryTest_vertex_eq_zero (x y : Bool) (v : Fin 3) :
    (entryTestDiagram x y).presentation.map.vertex v = 0 ↔ v.val = 0 := by
  rw [entryTest_vertex]
  by_cases h0 : v.val = 0
  · simp [h0]
  · by_cases h1 : v.val = 1
    · simp [h1, testOcc_ne_zero]
    · simp [h0, h1, testOcc_ne_zero]

/-- **A ray of the entry beside the test with a colour of `{±e}`** is a ray of the entry, or the
`−e(a)` of a test star: not `f`. -/
private theorem entryTest_selected {i : Nat} (r : IndexedRay entryTest i)
    (h : HasSelectedColour Se r.value) : (i = 0 ∧ r.index.val < 2) ∨ (i ≠ 0 ∧ r.index.val = 0) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst h0
    have hc : r.count = 2 :=
      congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (rfl : entryTest 0 = some _)))
    exact Or.inl ⟨rfl, by omega⟩
  · refine Or.inr ⟨h0, ?_⟩
    by_cases h1 : i = 1
    · subst h1
      have hc : r.count = 1 :=
        congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (rfl : entryTest 1 = some _)))
      omega
    · by_cases h2 : i = 2
      · subst h2
        have hs : entryTest 2 = some ⟨2, starT2⟩ := rfl
        have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hb : r.index.val < 2 := by omega
        have hv : r.value = starT2 ⟨r.index.val, hb⟩ := IndexedRay.value_eq_of_position r
          { count := 2, star := starT2, found := hs, index := ⟨r.index.val, hb⟩ } rfl
        rw [hv] at h
        revert h
        generalize r.index.val = m at hb ⊢
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · exact fun _ => rfl
        · rintro ⟨i, -⟩
          exact Fin.elim0 i
      · have hn : entryTest i = none := by simp [entryTest, h0, h1, h2]
        have hf := r.found
        rw [hn] at hf
        cases hf

theorem entryTest_rayInjective (x y : Bool) :
    DiagramRayInjective (presentedDiagramOver (entryTestDiagram x y)) := by
  intro p e f he hf
  have hl := entryTest_leftPort x y
  have hr := entryTest_rightPort x y
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Fin.ext (congrArg RayPort.position ((hl e).symm.trans (he.trans (hf.symm.trans (hl f)))))
  · exact absurd (congrArg (fun q : RayPort entryTestGraph => q.vertex.val)
      ((hl e).symm.trans (he.trans (hf.symm.trans (hr f))))) (fun h => Nat.succ_ne_zero _ h.symm)
  · exact absurd (congrArg (fun q : RayPort entryTestGraph => q.vertex.val)
      ((hl f).symm.trans (hf.trans (he.symm.trans (hr e))))) (fun h => Nat.succ_ne_zero _ h.symm)
  · exact Fin.ext (Nat.succ.inj (congrArg (fun q : RayPort entryTestGraph => q.vertex.val)
      ((hr e).symm.trans (he.trans (hf.symm.trans (hr f))))))

/-- **Each class of the entry against the test is saturated**: a linkable port has a ray with
the colour `e` (`entryTest_selected`), so it is a ray of the entry, at the vertex `0`, or the
`−e(a)` of a test star, and each of those is at a link. -/
theorem entryTest_saturated (x y : Bool) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (entryTestDiagram x y)),
      entryTest_rayInjective x y⟩ : RayInjectiveDiagram (quotientOfRaw entryTest) Se) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, j⟩ hfree ⟨out, d, hd, hk⟩
  apply hfree
  obtain ⟨r, hr, hsel⟩ :
      ∃ r : IndexedRay entryTest ((entryTestDiagram x y).presentation.map.vertex v),
      r.index.val = j ∧ HasSelectedColour Se r.value := by
    cases out
    · exact ⟨d.right.castOcc hd, hk, d.dual.2.1⟩
    · exact ⟨d.left.castOcc hd, hk, d.dual.1⟩
  rcases entryTest_selected r hsel with ⟨hi, hlt⟩ | ⟨hi, h0⟩
  · have hv := (entryTest_vertex_eq_zero x y v).mp hi
    refine ⟨⟨j, show j < 2 by omega⟩,
      Or.inl ((entryTest_leftPort x y _).trans (rayPort_ext ?_ rfl))⟩
    exact Fin.ext hv.symm
  · have hv : v.val ≠ 0 := fun h => hi ((entryTest_vertex_eq_zero x y v).mpr h)
    have hv3 : v.val < 3 := v.isLt
    refine ⟨⟨v.val - 1, show v.val - 1 < 2 by omega⟩, Or.inr ((entryTest_rightPort x y _).trans
      (rayPort_ext (Fin.ext ?_) (hr.symm.trans h0).symm))⟩
    show v.val - 1 + 1 = v.val
    omega

/-- **Each class of the entry against the test is correct**: `X := a` solves both links. -/
theorem entryTest_correct (x y : Bool) :
    (presentedDiagramOver (entryTestDiagram x y)).correct2022 := by
  refine ⟨fun _ _ => .app (.plain 0) Fin.elim0, fun e => ?_⟩
  rcases fin2_cases e with rfl | rfl <;> cases x <;> cases y <;>
    exact congrArg (ScopedTerm.app (.plain 4)) (funext fun _ =>
      congrArg (ScopedTerm.app (.plain 0)) (funext fun i => Fin.elim0 i))

theorem entryTestWitness_holds : entryTestWitness := fun x y =>
  ⟨entryTest_rayInjective x y, entryTest_saturated x y, entryTest_correct x y⟩

/-- **The four classes are different**: an isomorphism keeps the entry's vertex, the only one
labelled `0`, and the positions of its rays, so the link from the entry's ray `j` goes to the
link from its ray `j`, and the test star at its other end keeps its label. -/
theorem entryTestDistinct_holds : entryTestDistinct := by
  intro x y x' y' h
  obtain ⟨iso⟩ := Quotient.exact h
  have lab : ∀ v : Fin 3, (entryTestDiagram x y).presentation.map.vertex v =
      (entryTestDiagram x' y').presentation.map.vertex (iso.vertex.forward v) := iso.starLabel
  -- The link from the entry's ray `j` goes to a link whose ends match its ends, either way.
  have ends : ∀ j : Fin 2,
      (j.val = (iso.edge.forward j).val ∧ iso.vertex.forward j.succ = (iso.edge.forward j).succ) ∨
        (iso.vertex.forward (0 : Fin 3) = (iso.edge.forward j).succ ∧ j.val = 0) := by
    intro j
    rcases iso.rayLink j with ⟨a1, a2⟩ | ⟨a1, -⟩
    · refine Or.inl ⟨?_, ?_⟩
      · exact (congrArg RayPort.position (entryTest_leftPort x y j)).symm.trans
          ((congrArg RayPort.position a1).trans
            (congrArg RayPort.position (entryTest_leftPort x' y' (iso.edge.forward j))))
      · exact (congrArg (fun p : RayPort (presentedDiagramOver (entryTestDiagram x y)).graph =>
          iso.vertex.forward p.vertex) (entryTest_rightPort x y j)).symm.trans
          ((congrArg RayPort.vertex a2).trans
            (congrArg RayPort.vertex (entryTest_rightPort x' y' (iso.edge.forward j))))
    · refine Or.inr ⟨?_, ?_⟩
      · exact (congrArg (fun p : RayPort (presentedDiagramOver (entryTestDiagram x y)).graph =>
          iso.vertex.forward p.vertex) (entryTest_leftPort x y j)).symm.trans
          ((congrArg RayPort.vertex a1).trans
            (congrArg RayPort.vertex (entryTest_rightPort x' y' (iso.edge.forward j))))
      · exact (congrArg RayPort.position (entryTest_leftPort x y j)).symm.trans
          ((congrArg RayPort.position a1).trans
            (congrArg RayPort.position (entryTest_rightPort x' y' (iso.edge.forward j))))
  -- The ray `j`'s test vertex keeps its label.
  have keep : ∀ j : Fin 2, (j.val = (iso.edge.forward j).val ∧
      iso.vertex.forward j.succ = (iso.edge.forward j).succ) →
      (entryTestDiagram x y).presentation.map.vertex j.succ =
        (entryTestDiagram x' y').presentation.map.vertex j.succ := by
    rintro j ⟨hp, hv⟩
    have hτ : iso.edge.forward j = j := Fin.ext hp.symm
    have hv' : iso.vertex.forward j.succ = j.succ := hv.trans (congrArg Fin.succ hτ)
    have l := lab j.succ
    rw [hv'] at l
    exact l
  -- The entry's vertex is not moved to a test vertex.
  have notMoved : ∀ j : Fin 2, iso.vertex.forward (0 : Fin 3) ≠ (iso.edge.forward j).succ := by
    intro j hv
    have l0 : (entryTestDiagram x' y').presentation.map.vertex (iso.edge.forward j).succ = 0 :=
      ((lab 0).trans (congrArg (entryTestDiagram x' y').presentation.map.vertex hv)).symm
    exact Nat.succ_ne_zero _ ((entryTest_vertex_eq_zero x' y' _).mp l0)
  refine ⟨?_, ?_⟩
  · rcases ends 0 with h0 | ⟨hv, -⟩
    · exact testOcc_injective (keep 0 h0)
    · exact absurd hv (notMoved 0)
  · rcases ends 1 with h1 | ⟨-, hj⟩
    · exact testOcc_injective (keep 1 h1)
    · exact absurd hj (by decide)

/-! ### The self-map of the entry, downstream -/

/-- At the entry's occurrence, `extendEntry f` reindexes the rays by `f`. -/
private theorem extendEntry_rays_zero (f : (entryStar 2).VariantMap (entryStar 2))
    (o : entryTest.Occurrence) (h : o.val = 0) (k : Fin (entryTest.starAt o).1) (j : Fin 2)
    (hj : k.val = j.val) :
    (((extendEntry f).star o).rays.forward k).val = (f.rays.forward j).val := by
  have hs : (extendEntry f).star o =
      (RawStar.VariantMap.ofEq (entryTest_starAt_zero h)).trans
        (f.trans (RawStar.VariantMap.ofEq (entryTest_starAt_zero h).symm)) := dite_eq_left h
  rw [hs]
  show ((RawStar.VariantMap.ofEq (entryTest_starAt_zero h).symm).rays.forward
    (f.rays.forward ((RawStar.VariantMap.ofEq (entryTest_starAt_zero h)).rays.forward k))).val = _
  rw [RawConstellation.PresentationEquiv.ofEq_rays_val]
  congr 2
  exact Fin.ext ((RawConstellation.PresentationEquiv.ofEq_rays_val _ k).trans hj)

/-- Elsewhere it reindexes nothing. -/
private theorem extendEntry_rays_ne (f : (entryStar 2).VariantMap (entryStar 2))
    (o : entryTest.Occurrence) (h : o.val ≠ 0) (k : Fin (entryTest.starAt o).1) :
    (((extendEntry f).star o).rays.forward k).val = k.val := by
  have hs : (extendEntry f).star o = RawStar.VariantMap.refl _ := dite_eq_right h
  rw [hs]
  rfl

/-- A ray of the entry, transported along `extendEntry f`, moves by `f`. -/
private theorem port_entry (f : (entryStar 2).VariantMap (entryStar 2))
    (D : DiagramPresentation entryTest Se) (v : Fin D.graph.vertexCount) (j : Fin 2)
    (hv : D.map.vertex v = 0) :
    (extendEntry f).port D ⟨v, j.val⟩ = ⟨v, (f.rays.forward j).val⟩ := by
  have hlt : j.val < (entryTest.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence D.map v)).1 := by
    rw [entryTest_starAt_zero (o := RawConstellation.PresentationEquiv.vertexOccurrence D.map v) hv]
    exact j.isLt
  unfold RawConstellation.PresentationEquiv.port
  split
  · exact rayPort_ext rfl (extendEntry_rays_zero f _ hv _ j rfl)
  · next hn => exact absurd hlt hn

/-- A ray of a test star, transported along `extendEntry f`, stays. -/
private theorem port_test (f : (entryStar 2).VariantMap (entryStar 2))
    (D : DiagramPresentation entryTest Se) (v : Fin D.graph.vertexCount) (j : Nat)
    (hv : D.map.vertex v ≠ 0) : (extendEntry f).port D ⟨v, j⟩ = ⟨v, j⟩ := by
  unfold RawConstellation.PresentationEquiv.port
  split
  · exact rayPort_ext rfl (extendEntry_rays_ne f _ hv _)
  · rfl

/-- Exchanging the two test vertices. -/
private def swapTests (v : Fin 3) : Fin 3 :=
  if v.val = 1 then ⟨2, by decide⟩ else if v.val = 2 then ⟨1, by decide⟩ else v

private theorem swapTests_swapTests (v : Fin 3) : swapTests (swapTests v) = v := by
  rcases fin3_cases v with h | h | h <;> exact Fin.ext (by simp [swapTests, h])

/-- **The transported class `(x, y)` is the class `(y, x)`**: exchange the two test vertices
and the two links. The links from the entry's rays move by `f`, which exchanges the rays, and
the test stars stay. -/
private def transportIso (f : (entryStar 2).VariantMap (entryStar 2))
    (hf : f.rays.forward 0 = 1) (x y : Bool) :
    DiagramOverIsomorphism ((presentedDiagramOver (entryTestDiagram x y)).transport (extendEntry f))
      (presentedDiagramOver (entryTestDiagram y x)) where
  vertex := ⟨swapTests, swapTests, swapTests_swapTests, swapTests_swapTests⟩
  edge := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  starLabel := fun (v : Fin 3) => by
    show (if v.val = 0 then 0 else if v.val = 1 then testOcc x else testOcc y) =
      (if (swapTests v).val = 0 then 0 else if (swapTests v).val = 1 then testOcc y
        else testOcc x)
    rcases fin3_cases v with h | h | h <;> simp [swapTests, h]
  rayLink := fun (e : Fin 2) => by
    have hf1 : f.rays.forward 1 = 0 := by
      rcases fin2_cases (f.rays.forward 1) with h | h
      · exact h
      · exact absurd (f.rays.forward_injective (h.trans hf.symm)) (by decide)
    have hfe : (f.rays.forward e).val = (Fin.rev e).val := by
      rcases fin2_cases e with rfl | rfl
      · exact congrArg Fin.val hf
      · exact congrArg Fin.val hf1
    refine Or.inl ⟨?_, ?_⟩
    · have hP : (entryTestDiagram x y).presentation.leftPort e = ⟨(0 : Fin 3), e.val⟩ :=
        entryTest_leftPort x y e
      have hQ : (entryTestDiagram y x).presentation.leftPort (Fin.rev e) =
          ⟨(0 : Fin 3), (Fin.rev e).val⟩ := entryTest_leftPort y x (Fin.rev e)
      have hT : ((extendEntry f).presentation (entryTestDiagram x y).presentation).leftPort e =
          ⟨⟨0, Nat.succ_pos 2⟩, (f.rays.forward e).val⟩ :=
        ((extendEntry f).leftPort_presentation (entryTestDiagram x y).presentation e).trans
          ((congrArg ((extendEntry f).port (entryTestDiagram x y).presentation) hP).trans
            (port_entry f (entryTestDiagram x y).presentation ⟨0, Nat.succ_pos 2⟩ e rfl))
      have hR : mapRayPort (g := entryTestGraph) (h := entryTestGraph)
          ⟨swapTests, swapTests, swapTests_swapTests, swapTests_swapTests⟩
          ⟨⟨0, Nat.succ_pos 2⟩, (f.rays.forward e).val⟩ = ⟨(0 : Fin 3), (Fin.rev e).val⟩ :=
        rayPort_ext rfl hfe
      exact (congrArg (mapRayPort _) hT).trans (hR.trans hQ.symm)
    · have hP : (entryTestDiagram x y).presentation.rightPort e = ⟨e.succ, 0⟩ :=
        entryTest_rightPort x y e
      have hQ : (entryTestDiagram y x).presentation.rightPort (Fin.rev e) =
          ⟨(Fin.rev e).succ, 0⟩ := entryTest_rightPort y x (Fin.rev e)
      have hne : (entryTestDiagram x y).presentation.map.vertex e.succ ≠ 0 := fun h =>
        Nat.succ_ne_zero _ ((entryTest_vertex_eq_zero x y _).mp h)
      have hT : ((extendEntry f).presentation (entryTestDiagram x y).presentation).rightPort e =
          ⟨e.succ, 0⟩ :=
        ((extendEntry f).rightPort_presentation (entryTestDiagram x y).presentation e).trans
          ((congrArg ((extendEntry f).port (entryTestDiagram x y).presentation) hP).trans
            (port_test f (entryTestDiagram x y).presentation e.succ 0 hne))
      have hR : mapRayPort (g := entryTestGraph) (h := entryTestGraph)
          ⟨swapTests, swapTests, swapTests_swapTests, swapTests_swapTests⟩ ⟨e.succ, 0⟩ =
            ⟨(Fin.rev e).succ, 0⟩ := by
        refine rayPort_ext ?_ rfl
        rcases fin2_cases e with rfl | rfl <;> rfl
      exact (congrArg (mapRayPort _) hT).trans (hR.trans hQ.symm)

/-- **A self-map of the entry that moves its first ray exchanges the classes `(x, y)` and
`(y, x)`**: the class of a diagram presented on the entry beside the test is transported by
transporting the diagram (`SourceDiagram.transport_presented`), and `transportIso` relates it
to the class `(y, x)`. -/
theorem entrySwapExchanges_holds : entrySwapExchanges := fun f hf x y =>
  (SourceDiagram.transport_presented (extendEntry f) (entryTestDiagram x y)).trans
    (sourceDiagram_eq_of_iso (transportIso f hf x y))

/-- **The shift acts nontrivially downstream**: `entryShift 1` moves the entry's first ray, so it
carries the class `(false, true)` to the class `(true, false)`, which is a different class. -/
theorem shiftActsNontrivially_holds : shiftActsNontrivially := by
  refine ⟨⟨⟨sourceDiagramOf (presentedDiagramOver (entryTestDiagram false true)),
    entryTest_rayInjective false true⟩, entryTest_saturated false true,
    entryTest_correct false true⟩, fun h => ?_⟩
  have h' := congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw entryTest) Se =>
    d.val.val) h
  have hx := entrySwapExchanges_holds (entryShift 1) (Fin.ext rfl) false true
  exact Bool.noConfusion (entryTestDistinct_holds true false false true (hx.symm.trans h')).1

end TranscendentalSyntax.SourceStellar.WitnessSymmetry
