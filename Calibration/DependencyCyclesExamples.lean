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

Scope: the ray-injective reconstruction of ES2022's execution, the entries under `hMGU`.
Unique partners for a test beside its vehicle are checked here for Figure 29 only; for
every test they would follow from Lemma 4.28's correspondence, not formalised here.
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

end TranscendentalSyntax.SourceStellar.DependencyCyclesExamples
