import Calibration.CyclicCoversExamples
import TranscendentalSyntax.DependencyCycles

/-!
# A cycle of the dependency graph: #207's loop and ES2022 Figure 29 again

Calibrations of `DependencyCycles` (#135; ES2022 Cor 4.32's first point and Thm 4.31's
(⇐) half, from the dependency graph). They rederive #231's results in
`CyclicCoversExamples` from the dependency graph alone, with no diagram built by hand;
those theorems are kept.

- **#207's loop.** `[+b(X), −b(X)]` meets #202's conditions and its dependency graph is
  not acyclic (#207's `loop_not_acyclic`), so it lies in infinitely many classes
  (`loop_cycle_not_finiteClasses`).
- **ES2022 Figure 29.** The test of `figure29` beside its vehicle, for `{±c, ±t}`:
  - its stars are at `0` to `6` (`union29_supportBelow`). Each ray is one of eleven, by
    star and position (`union29_ray`), and two rays are linked exactly when they are
    partners (`union29_dual`, `partner29`), so every ray with a colour has one partner
    (`union29_uniquePartners`). Links join equal colour-erased terms (#231's
    `union29_equalLinked`).
  - The atoms, the vehicle and the tensor form a closed walk that does not go back
    (`union29_walk`), so `D[Φ ⊎ Ψ]` is not acyclic (`union29_not_acyclic`).
  - So `⊥^fin` counting classes fails (`figure29_cycle_not_orthogonalFinClasses`); for
    Figure 29 it is acyclicity of the union's dependency graph
    (`figure29_orthogonalFinClasses_iff`). The root `p₃(X)` lies in the cycle's component
    (`six_mem_component`), so `⊥^fin` on sets of entries fails too
    (`figure29_cycle_not_orthogonalFin`).
- **Two parallel links** (#238's review). In `[+a(X), +b(X)] + [−a(X), −b(X)]` with
  `{±a, ±b}` (`Φpar`), the two stars are joined twice, by `+a(X)` to `−a(X)` and by `+b(X)`
  to `−b(X)` (`par_parallel`). #202's conditions hold (`par_supportBelow`,
  `par_uniquePartners`, `par_renamingLinked`), and the two links form a closed walk of
  length two that does not go back (`par_walk`), with no loop. So an edge of the component's
  diagram lies on a cycle (`par_onCycle`), and `Φpar` lies in infinitely many classes
  (`par_not_finiteClasses`): the bridge counts parallel edges as a cycle.

Scope: the ray-injective reconstruction of ES2022's execution, the entries under `hMGU`.
Here #202's conditions are checked by hand for Figure 29's test beside its vehicle. For
every well-formed proof-structure whose test and vehicle are constructed,
`ProofStructureTestUnionCuts` proves unique partners, with or without cuts, through
`CorrectionGraphs`' keys (`ProofStructure.test_vehicle_uniquePartners_withCuts`,
`ProofStructure.test_vehicle_uniquePartners`), and `ProofStructureTestUnion` proves bounded
support and, without cuts, equal links (`ProofStructure.test_vehicle_supportBelow`,
`ProofStructure.test_vehicle_equalLinked`).
-/

namespace TranscendentalSyntax.SourceStellar.DependencyCyclesExamples

/-! ## #207's loop -/

section Loop

open PreExecutionCounterexample UniquePartnersExamples TreeComponentsExamples

/-- **The loop's star lies in infinitely many classes, from its dependency graph**: #202's
conditions hold (`loop_supportBelow`, `loop_uniquePartners`, `loop_renamingLinked`) and
`D[Φ; B]` is not acyclic (#207's `loop_not_acyclic`). No diagram is built by hand. -/
theorem loop_cycle_not_finiteClasses : ¬ Φloop.FiniteClasses Sb :=
  RawConstellation.not_finiteClasses_of_not_acyclic loop_supportBelow loop_uniquePartners
    loop_renamingLinked loop_not_acyclic

end Loop

/-! ## ES2022 Figure 29 -/

section Figure29

open MLL MLL.ProofStructure CyclicCoversExamples

/-- **The stars of Figure 29's test beside its vehicle are at `0` to `6`.** -/
theorem union29_supportBelow : union29.SupportBelow 7 := by
  intro i hi
  by_cases h7 : i < 7
  · exact h7
  · exfalso
    have hn : union29 i = none := by
      unfold union29 RawConstellation.disjointUnion
      split
      · show [atomStarL, atomStarR, tensorStar29, conclusionStar29][i / 2]? = none
        exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
      · show [vehicleStar29][i / 2]? = none
        exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
    rw [hn] at hi
    exact absurd hi (by decide)

/-- A ray at a star with a known star is one of its rays. -/
private theorem ray_of_star {i : Nat} (s : RawStar signature) (hs : union29 i = some s)
    (r : IndexedRay union29 i) : ∃ k : Fin s.1, r.index.val = k.val ∧ r.value = s.2 k := by
  have hc : r.count = s.1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have hlt : r.index.val < s.1 := hc ▸ r.index.isLt
  exact ⟨⟨r.index.val, hlt⟩, rfl,
    IndexedRay.value_eq_of_position r (rayAt29 i s hs r.index.val hlt) rfl⟩

/-- **Every ray of the union, by star and position**: the atoms' `−t.p₃(l·X)`,
`+c.p₁(g·X)`, `−t.p₃(r·X)`, `+c.p₂(g·X)`, the vehicle's `+t.p₃(l·X)`, `+t.p₃(r·X)`, the
tensor's `−c.p₁(g·X)`, `−c.p₂(g·X)`, `+c.p₃(g·X)`, and the conclusion's `−c.p₃(g·X)` and
root `p₃(X)`. -/
theorem union29_ray {i : Nat} (r : IndexedRay union29 i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = tRay29 false [.left]) ∨
    (i = 0 ∧ r.index.val = 1 ∧ r.value = cRay29 true 1) ∨
    (i = 1 ∧ r.index.val = 0 ∧ r.value = tRay29 true [.left]) ∨
    (i = 1 ∧ r.index.val = 1 ∧ r.value = tRay29 true [.right]) ∨
    (i = 2 ∧ r.index.val = 0 ∧ r.value = tRay29 false [.right]) ∨
    (i = 2 ∧ r.index.val = 1 ∧ r.value = cRay29 true 2) ∨
    (i = 4 ∧ r.index.val = 0 ∧ r.value = cRay29 false 1) ∨
    (i = 4 ∧ r.index.val = 1 ∧ r.value = cRay29 false 2) ∨
    (i = 4 ∧ r.index.val = 2 ∧ r.value = cRay29 true 3) ∨
    (i = 6 ∧ r.index.val = 0 ∧ r.value = cRay29 false 3) ∨
    (i = 6 ∧ r.index.val = 1 ∧ r.value = located (3 : Fin 4) X) := by
  have hi : i < 7 := union29_supportBelow i r.isSome
  have hf := r.found
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨k, hk⟩, hp, hv⟩ := ray_of_star atomStarL rfl r
    rcases k with _ | _ | k
    · exact .inl ⟨rfl, hp, hv⟩
    · exact .inr (.inl ⟨rfl, hp, hv⟩)
    · exact absurd hk (by change ¬ (k + 2 < 2); omega)
  · obtain ⟨⟨k, hk⟩, hp, hv⟩ := ray_of_star vehicleStar29 rfl r
    rcases k with _ | _ | k
    · exact .inr (.inr (.inl ⟨rfl, hp, hv⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩)))
    · exact absurd hk (by change ¬ (k + 2 < 2); omega)
  · obtain ⟨⟨k, hk⟩, hp, hv⟩ := ray_of_star atomStarR rfl r
    rcases k with _ | _ | k
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩)))))
    · exact absurd hk (by change ¬ (k + 2 < 2); omega)
  · exact absurd hf (by simp [union29, RawConstellation.disjointUnion, vehicle29,
      RawConstellation.ofList])
  · obtain ⟨⟨k, hk⟩, hp, hv⟩ := ray_of_star tensorStar29 rfl r
    rcases k with _ | _ | _ | k
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩))))))))
    · exact absurd hk (by change ¬ (k + 3 < 3); omega)
  · exact absurd hf (by simp [union29, RawConstellation.disjointUnion, vehicle29,
      RawConstellation.ofList])
  · obtain ⟨⟨k, hk⟩, hp, hv⟩ := ray_of_star conclusionStar29 rfl r
    rcases k with _ | _ | k
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hp, hv⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hp, hv⟩)))))))))
    · exact absurd hk (by change ¬ (k + 2 < 2); omega)

/-- The root has no colour. -/
private theorem root_unselected : ¬ HasSelectedColour selectCT (located (3 : Fin 4) X) :=
  PlainTerm.not_hasSelectedColour (plainTerm_located _ plainTerm_X)

/-- The first argument of a term with arguments. -/
private def firstArg : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 0 < h.arity then args ⟨0, hpos⟩ else .var 0

/-- The symbol at the head of a term. -/
private def headSymbol : Term signature → Nat
  | .var _ => 0
  | .app h _ => h.underlying

private theorem nd_tt_pol {b : Bool} {π π' : List Branch} :
    ¬ Dual selectCT (tRay29 b π) (tRay29 b π') := fun hd => by
  have h := ((dual_colouredBy_iff (plainTerm_located _ (plainTerm_pathTerm π))
    (plainTerm_located _ (plainTerm_pathTerm π'))).mp hd).2.2.1
  cases b <;> exact absurd h (by decide)

private theorem nd_tt_route {b b' : Bool} {β β' : Branch} (hβ : β ≠ β') :
    ¬ Dual selectCT (tRay29 b [β]) (tRay29 b' [β']) := fun hd => by
  obtain ⟨-, -, -, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_located _ (plainTerm_pathTerm _))
    (plainTerm_located _ (plainTerm_pathTerm _))).mp hd
  have h' := congrArg (fun t => headSymbol (firstArg (firstArg t))) hθ
  cases β <;> cases β' <;> first
    | exact hβ rfl
    | (change 2 = 3 at h'; exact absurd h' (by decide))
    | (change 3 = 2 at h'; exact absurd h' (by decide))

private theorem nd_tc {b b' : Bool} {π : List Branch} {v : Fin 4} :
    ¬ Dual selectCT (tRay29 b π) (cRay29 b' v) := fun hd =>
  absurd ((dual_colouredBy_iff (plainTerm_located _ (plainTerm_pathTerm _))
    (plainTerm_located _ plainTerm_gX)).mp hd).2.2.2.1 (by decide)

private theorem nd_ct {b b' : Bool} {π : List Branch} {v : Fin 4} :
    ¬ Dual selectCT (cRay29 b v) (tRay29 b' π) := fun hd =>
  absurd ((dual_colouredBy_iff (plainTerm_located _ plainTerm_gX)
    (plainTerm_located _ (plainTerm_pathTerm _))).mp hd).2.2.2.1 (by decide)

private theorem nd_cc_pol {b : Bool} {v v' : Fin 4} :
    ¬ Dual selectCT (cRay29 b v) (cRay29 b v') := fun hd => by
  have h := (eq_not_of_dual_c (⟨Or.inl rfl, Or.inl rfl, hd.2.2⟩ :
    Dual selectC (cRay29 b v) (cRay29 b v'))).1
  cases b <;> exact absurd h (by decide)

private theorem nd_cc_pos {b b' : Bool} {v v' : Fin 4} (hv : v ≠ v') :
    ¬ Dual selectCT (cRay29 b v) (cRay29 b' v') := fun hd =>
  hv (eq_not_of_dual_c (⟨Or.inl rfl, Or.inl rfl, hd.2.2⟩ :
    Dual selectC (cRay29 b v) (cRay29 b' v'))).2.symm

private theorem nd_root_l {t : Term signature} : ¬ Dual selectCT (located (3 : Fin 4) X) t :=
  fun hd => root_unselected hd.1

private theorem nd_root_r {t : Term signature} : ¬ Dual selectCT t (located (3 : Fin 4) X) :=
  fun hd => root_unselected hd.2.1

/-- The partner of a ray, by star and position. -/
def partner29 : Nat × Nat → Nat × Nat
  | (0, 0) => (1, 0)
  | (1, 0) => (0, 0)
  | (1, 1) => (2, 0)
  | (2, 0) => (1, 1)
  | (2, 1) => (4, 1)
  | (4, 1) => (2, 1)
  | (4, 0) => (0, 1)
  | (0, 1) => (4, 0)
  | (4, 2) => (6, 0)
  | (6, 0) => (4, 2)
  | k => k

/-- **Two rays of the union are linked exactly as partners**: a `t`-ray to the opposite
`t`-ray with the same route, a `c`-ray to the opposite `c`-ray at the same position. -/
theorem union29_dual {i j : Nat} (r : IndexedRay union29 i) (s : IndexedRay union29 j)
    (hd : Dual selectCT r.value s.value) : partner29 (i, r.index.val) = (j, s.index.val) := by
  rcases union29_ray r with ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ |
      ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ |
      ⟨rfl, hp, hv⟩ | ⟨rfl, hp, hv⟩ <;>
    rcases union29_ray s with ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ |
      ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ |
      ⟨rfl, hq, hw⟩ | ⟨rfl, hq, hw⟩ <;>
    rw [hv, hw] at hd <;> rw [hp, hq] <;>
    first
      | rfl
      | exact (nd_tt_pol hd).elim
      | exact (nd_tt_route (by decide) hd).elim
      | exact (nd_tc hd).elim
      | exact (nd_ct hd).elim
      | exact (nd_cc_pol hd).elim
      | exact (nd_cc_pos (by decide) hd).elim
      | exact (nd_root_l hd).elim
      | exact (nd_root_r hd).elim

/-- **Every ray of the union with a colour in `{±c, ±t}` has one partner**: by Def 4.27's
design, each ray of a test meets one ray of opposite sign (#202's condition, which Lemma
4.28's correspondence makes general; checked here for Figure 29). -/
theorem union29_uniquePartners : union29.UniquePartners selectCT := by
  intro i r hsel
  have hex : ∃ (j : Nat) (s : IndexedRay union29 j), Dual selectCT r.value s.value := by
    rcases union29_ray r with ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ |
        ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ |
        ⟨rfl, -, hv⟩ | ⟨rfl, -, hv⟩ <;> rw [hv]
    · exact ⟨1, rayAt29 1 vehicleStar29 rfl 0 (by decide), dual_tRay29 false [.left]⟩
    · exact ⟨4, rayAt29 4 tensorStar29 rfl 0 (by decide), dual_cRay29 true 1⟩
    · exact ⟨0, rayAt29 0 atomStarL rfl 0 (by decide), dual_tRay29 true [.left]⟩
    · exact ⟨2, rayAt29 2 atomStarR rfl 0 (by decide), dual_tRay29 true [.right]⟩
    · exact ⟨1, rayAt29 1 vehicleStar29 rfl 1 (by decide), dual_tRay29 false [.right]⟩
    · exact ⟨4, rayAt29 4 tensorStar29 rfl 1 (by decide), dual_cRay29 true 2⟩
    · exact ⟨0, rayAt29 0 atomStarL rfl 1 (by decide), dual_cRay29 false 1⟩
    · exact ⟨2, rayAt29 2 atomStarR rfl 1 (by decide), dual_cRay29 false 2⟩
    · exact ⟨6, rayAt29 6 conclusionStar29 rfl 0 (by decide), dual_cRay29 true 3⟩
    · exact ⟨4, rayAt29 4 tensorStar29 rfl 2 (by decide), dual_cRay29 false 3⟩
    · rw [hv] at hsel
      exact (root_unselected hsel).elim
  obtain ⟨j, s, hd⟩ := hex
  refine ⟨j, s, hd, fun j' s' hd' => ?_⟩
  have h := (union29_dual r s hd).symm.trans (union29_dual r s' hd')
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- **The cycle of `D[Φ ⊎ Ψ; {±c, ±t}]`**: from the first atom to the vehicle, to the second
atom, to the tensor and back to the first atom, never traversing a link back. -/
theorem union29_walk :
    DependencyWalk (⟨link29a, false⟩ : DependencyDart union29 selectCT) ⟨link29d, false⟩ :=
  .cons (u := ⟨link29b, false⟩) rfl (fun h => absurd h.2.1 (by decide))
    (.cons (u := ⟨link29c, false⟩) rfl (fun h => absurd h.2.1 (by decide))
      (.cons (u := ⟨link29d, false⟩) rfl (fun h => absurd h.2.1 (by decide)) (.single _)))

/-- **So the dependency graph is not acyclic.** -/
theorem union29_not_acyclic : ¬ DependencyAcyclic union29 selectCT :=
  fun h => h _ _ union29_walk rfl

/-- **Figure 29's test against its vehicle fails `⊥^fin` counting classes, from its
dependency graph**: the general bridge applies to the cycle, with no diagram built by
hand (`CyclicCoversExamples.diagram29` is not used). -/
theorem figure29_cycle_not_orthogonalFinClasses :
    ¬ OrthogonalFinClasses selectCT test29 vehicle29 :=
  RawConstellation.not_finiteClasses_of_not_acyclic union29_supportBelow union29_uniquePartners
    union29_equalLinked.renamingLinked union29_not_acyclic

/-- **For Figure 29, `⊥^fin` counting classes is acyclicity of `D[Φ ⊎ Ψ]`**: the
hypotheses of the general equivalence hold, by hand, for its test beside its vehicle. -/
theorem figure29_orthogonalFinClasses_iff :
    OrthogonalFinClasses selectCT test29 vehicle29 ↔ DependencyAcyclic union29 selectCT :=
  orthogonalFinClasses_iff_dependencyAcyclic union29_supportBelow union29_uniquePartners
    union29_equalLinked.renamingLinked

/-- The conclusion's star is in the component of the first atom: through the tensor. -/
theorem six_mem_component : 6 ∈ union29.component selectCT 7 0 :=
  union29.mem_component.mpr ⟨by decide, rfl, .tail (.tail .refl
    ⟨rayAt29 0 atomStarL rfl 1 (by decide), rayAt29 4 tensorStar29 rfl 0 (by decide),
      dual_cRay29 true 1⟩)
    ⟨rayAt29 4 tensorStar29 rfl 2 (by decide), rayAt29 6 conclusionStar29 rfl 0 (by decide),
      dual_cRay29 true 3⟩⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **It fails `⊥^fin` on sets of entries too, from its dependency graph**: the root
`p₃(X)` is a free ray in the cycle's component. -/
theorem figure29_cycle_not_orthogonalFin : ¬ OrthogonalFin hMGU selectCT test29 vehicle29 :=
  not_orthogonalFin_of_closedWalk hMGU union29_supportBelow union29_uniquePartners
    union29_equalLinked.renamingLinked union29_walk rfl
    ⟨6, six_mem_component, rayAt29 6 conclusionStar29 rfl 1 (by decide), root_unselected⟩

end Figure29

/-! ## Two parallel links -/

section Parallel

open PreExecutionCounterexample

/-- `[−a(X), −b(X)]`. -/
def starNegAB : Star σ 2 := fun j => if j.val = 0 then colA false (.var 0) else colB false (.var 0)

/-- `Φ = [+a(X), +b(X)] + [−a(X), −b(X)]`: two stars, which `+a(X)` to `−a(X)` and `+b(X)` to
`−b(X)` join twice. -/
def Φpar : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starAB⟩ else if i = 1 then some ⟨2, starNegAB⟩ else none

/-- The colours `a` and `b`, with either polarity. -/
abbrev Sab : Bool → Nat → Prop := fun _ f => f = 2 ∨ f = 3

/-- The rays of `Φpar`, by star and position. -/
def parRay : Nat → Nat → Term σ
  | 0, 0 => colA true (.var 0)
  | 0, _ => colB true (.var 0)
  | _, 0 => colA false (.var 0)
  | _, _ => colB false (.var 0)

/-- **Every ray of `Φpar`, by star and position.** -/
theorem par_ray_cases {i : Nat} (r : IndexedRay Φpar i) :
    (i = 0 ∨ i = 1) ∧ r.index.val < 2 ∧ r.value = parRay i r.index.val := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φpar 0 = some ⟨2, starAB⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φpar 0 :=
      { count := 2, star := starAB, found := hs, index := ⟨r.index.val, hb⟩ }
    refine ⟨.inl rfl, hb, ?_⟩
    rw [IndexedRay.value_eq_of_position r s rfl]
    change starAB ⟨r.index.val, hb⟩ = _
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;>
      simp only [starAB, h] <;> rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φpar 1 = some ⟨2, starNegAB⟩ := rfl
      have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hb : r.index.val < 2 := by omega
      let s : IndexedRay Φpar 1 :=
        { count := 2, star := starNegAB, found := hs, index := ⟨r.index.val, hb⟩ }
      refine ⟨.inr rfl, hb, ?_⟩
      rw [IndexedRay.value_eq_of_position r s rfl]
      change starNegAB ⟨r.index.val, hb⟩ = _
      rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;>
        simp only [starNegAB, h] <;> rfl
    · have hn : Φpar i = none := by simp [Φpar, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- **`Φpar` has bounded support**: its stars are at `0` and `1`. -/
theorem par_supportBelow : Φpar.SupportBelow 2 := by
  intro i hi
  by_cases h : i < 2
  · exact h
  · have hn : Φpar i = none := by simp [Φpar, show i ≠ 0 by omega, show i ≠ 1 by omega]
    rw [hn] at hi
    cases hi

/-- The head of a term, if any. -/
private def parHeadOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays have opposite polarities of one colour at their heads.** -/
private theorem par_dual_heads {p q : Bool} {k k' : Nat} {hk : σ.colourable k}
    {hk' : σ.colourable k'} {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual Sab (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg parHeadOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- The partner of a ray of `Φpar`: the ray of its colour on the other star. -/
def parPartner : Nat → Nat → Nat × Nat
  | 0, n => (1, n)
  | _, n => (0, n)

/-- **Two rays of `Φpar` are linked exactly as partners**: a link needs opposite polarities of
one colour. -/
theorem par_dual {i j : Nat} (r : IndexedRay Φpar i) (s : IndexedRay Φpar j)
    (hd : Dual Sab r.value s.value) : parPartner i r.index.val = (j, s.index.val) := by
  obtain ⟨hi, hn, hr⟩ := par_ray_cases r
  obtain ⟨hj, hm, hs⟩ := par_ray_cases s
  rw [hr, hs] at hd
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with hn' | hn' <;>
    rcases (by omega : s.index.val = 0 ∨ s.index.val = 1) with hm' | hm' <;>
    rw [hn', hm'] at hd <;> rw [hn', hm'] <;>
    first
      | rfl
      | exact absurd (par_dual_heads hd).1 (by decide)
      | exact absurd (par_dual_heads hd).2 (by decide)

/-- `+a(X)`. -/
def parPosA : IndexedRay Φpar 0 := { count := 2, star := starAB, found := rfl, index := 0 }

/-- `+b(X)`. -/
def parPosB : IndexedRay Φpar 0 := { count := 2, star := starAB, found := rfl, index := 1 }

/-- `−a(X)`. -/
def parNegA : IndexedRay Φpar 1 := { count := 2, star := starNegAB, found := rfl, index := 0 }

/-- `−b(X)`. -/
def parNegB : IndexedRay Φpar 1 := { count := 2, star := starNegAB, found := rfl, index := 1 }

/-- `±a(X)` and `∓a(X)` are dual. -/
private theorem par_dual_a (p : Bool) : Dual Sab (colA p (.var 0)) (colA (!p) (.var 0)) := by
  cases p <;> exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩

/-- `±b(X)` and `∓b(X)` are dual. -/
private theorem par_dual_b (p : Bool) : Dual Sab (colB p (.var 0)) (colB (!p) (.var 0)) := by
  cases p <;> exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => .var 0, rfl⟩

/-- **Every ray has one partner.** -/
theorem par_uniquePartners : Φpar.UniquePartners Sab := by
  intro i r _
  have hex : ∃ (j : Nat) (s : IndexedRay Φpar j), Dual Sab r.value s.value := by
    obtain ⟨hi, hn, hr⟩ := par_ray_cases r
    rw [hr]
    rcases hi with rfl | rfl <;>
      rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with hn' | hn' <;> rw [hn']
    · exact ⟨1, parNegA, par_dual_a true⟩
    · exact ⟨1, parNegB, par_dual_b true⟩
    · exact ⟨0, parPosA, par_dual_a false⟩
    · exact ⟨0, parPosB, par_dual_b false⟩
  obtain ⟨j, s, hd⟩ := hex
  refine ⟨j, s, hd, fun j' s' hd' => ?_⟩
  have h := (par_dual r s hd).symm.trans (par_dual r s' hd')
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- Erasing colours, a ray of `Φpar` depends only on its position. -/
private theorem par_underlying (i n : Nat) :
    Term.underlying (parRay i n) = Term.underlying (parRay 0 n) := by
  cases i <;> cases n <;> rfl

/-- **The links only rename**: linked rays erase to one term. -/
theorem par_renamingLinked : Φpar.RenamingLinked Sab := by
  intro i j s s' hd
  refine ⟨VariablePermutation.identity, ?_⟩
  have hpos := congrArg Prod.snd (par_dual s s' hd)
  have hp : s'.index.val = s.index.val := by
    obtain ⟨hi, -, -⟩ := par_ray_cases s
    rcases hi with rfl | rfl <;> exact hpos.symm
  rw [(par_ray_cases s').2.2, (par_ray_cases s).2.2, hp, par_underlying j, par_underlying i]
  exact (Term.rename_id _).symm

/-- The link `+a(X)` to `−a(X)`. -/
def parLinkA : DependencyEdge Φpar Sab :=
  { source := 0, target := 1, left := parPosA, right := parNegA, dual := par_dual_a true }

/-- The link `+b(X)` to `−b(X)`. -/
def parLinkB : DependencyEdge Φpar Sab :=
  { source := 0, target := 1, left := parPosB, right := parNegB, dual := par_dual_b true }

/-- **The two links are parallel**: both join the star `0` to the star `1`, by different rays. -/
theorem par_parallel : parLinkA.source = parLinkB.source ∧ parLinkA.target = parLinkB.target ∧
    parLinkA.left.index.val ≠ parLinkB.left.index.val :=
  ⟨rfl, rfl, by decide⟩

/-- **A closed walk of length two**: along `+a(X)` to `−a(X)`, then back along `−b(X)` to
`+b(X)`. It does not go back, since it leaves the star `1` by another ray than it arrived by. -/
theorem par_walk :
    DependencyWalk (⟨parLinkA, false⟩ : DependencyDart Φpar Sab) ⟨parLinkB, true⟩ :=
  .cons (u := ⟨parLinkB, true⟩) rfl (fun h => absurd h.2.1 (by decide)) (.single _)

/-- **So the dependency graph is not acyclic**, although it has no loop. -/
theorem par_not_acyclic : ¬ DependencyAcyclic Φpar Sab :=
  fun h => h _ _ par_walk rfl

/-- **An edge of the component's diagram lies on a cycle** (#238's bridge): the two parallel
edges of the diagram that has both stars once. -/
theorem par_onCycle :
    ∃ e, (Φpar.componentGraph 2 0 par_supportBelow par_uniquePartners).OnCycle e :=
  Φpar.exists_onCycle_of_closedWalk par_supportBelow par_uniquePartners par_walk rfl

/-- **So `Φpar` lies in infinitely many classes**, from its dependency graph alone. -/
theorem par_not_finiteClasses : ¬ Φpar.FiniteClasses Sab :=
  Φpar.not_finiteClasses_of_closedWalk par_supportBelow par_uniquePartners par_renamingLinked
    par_walk rfl

end Parallel

end TranscendentalSyntax.SourceStellar.DependencyCyclesExamples
