import Experiments.WitnessSymmetry

/-!
# Witness symmetry: the proofs

#58, question IV, experiment E1 (role X). This module proves the targets of
`Experiments.WitnessSymmetry`, whose scope and source contract are theirs. Every declaration is
in the namespace `WitnessSymmetry`; no statement or definition of any module is changed here.

**What it proves so far.**
- *1. The groupoid* (`isoEqIff_holds`, `witnessGroupoidLaws_holds`, `autGroupLaws_holds`,
  `witnessComponents_holds`): an isomorphism is its vertex and edge maps (`iso_ext`), the
  groupoid laws hold, by definition for associativity and units, and the components are the
  classes, by `sourceDiagram_eq_of_iso` and `Quotient.exact`.
- *2. The deck shift, for every cyclic cover* (`deckShift_pow`, `deckShift_pow_succ`,
  `deckShift_pow_ne_one`): its `m`-th power moves every copy up `m` levels, so it has order
  exactly `k + 1`; at the loop, `loopCoverShiftOrder_holds`.
- *3. On a one-vertex loop whose two ends have different positions, the automorphisms of the
  cover are the powers of the shift* (`eq_pow_deckShift`, `deckShift_autCyclic`,
  `deckShift_autTwo`): an automorphism keeps positions, so it cannot reverse the loop's copies,
  and it moves the levels one at a time; at the loop, `loopCoverAutCyclic_holds` and
  `loopCoverAutTwo_holds`, with the covers objects of `Wit(Φloop)` (`loopCoverWitness_holds`).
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

end TranscendentalSyntax.SourceStellar.WitnessSymmetry
