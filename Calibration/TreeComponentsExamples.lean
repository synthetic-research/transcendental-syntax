import Calibration.RenamingSeparationExamples
import Calibration.UniquePartnersExamples
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# Tree components: a path, and a loop

Calibrations of `PartialExecutionTreeComponents` (#135, the plan for ES2022 Thm 4.19).

- **A path and a lone star.** In #199's `Φ = [+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, with
  `B = {±b}`, every star has at most one ray for `B` (`shared_atMostOneSelected`), so
  `D[Φ; B]` is acyclic (`shared_acyclic`) and every component is a tree
  (`shared_trees`). The components are the path `[+a(X), +b(X)] — [−b(Y)]`, and
  `[−a(Z)]` alone, which has no ray for `B` (`negA_noSelected`). One star of each
  (`transversal`) gives the census: two correct saturated classes (`census`), and
  `Ex_B(Φ)` is presented by the path's entry at `0` and the star `[−a(Z)]` itself at `2`
  (`shared_execution`). The path's entry is not computed.
- **A loop.** In #202's `[+b(X), −b(X)]`, the one link joins two rays of the one star,
  so traversing it returns to the star: the component is not a tree
  (`loop_not_tree`), and the dependency graph is not acyclic (`loop_not_acyclic`).
  Uniqueness fails there. Besides the class of the component, one vertex with a loop
  (`loopClass`), there is the cycle through two copies of the star, each copy's
  `+b(X)` linked to the other's `−b(X)` (`twoCopies`). It is ray-injective, saturated
  and correct, and has two vertices, so the star lies in two correct saturated classes
  (`loop_two_classes`).
-/

namespace TranscendentalSyntax.SourceStellar.TreeComponentsExamples

open PreExecutionCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## A path and a lone star -/

section Path

open RenamingSeparationExamples

/-- **Every star of `Φ = [+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` has at most one ray for
`B = {±b}`.** -/
theorem shared_atMostOneSelected (i : Nat) : Φshared.AtMostOneSelected Sb i := by
  intro r s hr hs
  rcases shared_ray_cases r with ⟨hi, hk, h⟩ | ⟨hi, hk, h⟩ | ⟨hi, hk, h⟩ | ⟨hi, hk, h⟩ <;>
    rcases shared_ray_cases s with ⟨hi', hk', h'⟩ | ⟨hi', hk', h'⟩ | ⟨hi', hk', h'⟩ |
      ⟨hi', hk', h'⟩ <;>
    first
    | (rw [h] at hr; exact absurd hr (not_selected_a_b _))
    | (rw [h'] at hs; exact absurd hs (not_selected_a_b _))
    | omega

/-- **So its dependency graph for `B` is acyclic**
(`RawConstellation.UniquePartners.dependencyAcyclic`): its one link joins `+b(X)` and
`−b(Y)`. -/
theorem shared_acyclic : DependencyAcyclic Φshared Sb :=
  uniquePartners_b.dependencyAcyclic fun d => Or.inl (shared_atMostOneSelected d.source)

/-- **Its components are trees.** -/
theorem shared_trees (o : Φshared.Occurrence) : Φshared.TreeComponent Sb 3 o.val :=
  shared_acyclic.treeComponent 3 o.val

/-- `[−a(Z)]` has no ray for `B`. -/
theorem negA_noSelected (r : IndexedRay Φshared 2) : ¬ HasSelectedColour Sb r.value := by
  intro hr
  rcases shared_ray_cases r with ⟨hi, -, -⟩ | ⟨hi, -, -⟩ | ⟨hi, -, -⟩ | ⟨-, -, h⟩
  · omega
  · omega
  · omega
  · rw [h] at hr
    exact not_selected_a_b false hr

/-- From `[+a(X), +b(X)]`, the links for `B` reach `[−b(Y)]` and nothing else. -/
theorem reach_path {j : Nat} (h : Φshared.LinkReach Sb 0 j) : j = 0 ∨ j = 1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hl _ =>
      obtain ⟨_, s, hd⟩ := hl
      rcases shared_ray_cases s with ⟨-, -, h⟩ | ⟨hk, -, -⟩ | ⟨hk, -, -⟩ | ⟨-, -, h⟩
      · rw [h] at hd
        exact absurd hd.2.1 (not_selected_a_b true)
      · exact Or.inl hk
      · exact Or.inr hk
      · rw [h] at hd
        exact absurd hd.2.1 (not_selected_a_b false)

/-- `[+a(X), +b(X)]`, the first star of the path. -/
def pathStar : Φshared.Occurrence := ⟨0, rfl⟩

/-- `[−a(Z)]`, alone in its component. -/
def loneStar : Φshared.Occurrence := ⟨2, rfl⟩

/-- One star of each component: the path's first star, and the lone star. -/
def transversal (b : Bool) : Φshared.Occurrence := if b then loneStar else pathStar

/-- Every star is reached from one of them: `[−b(Y)]` from the path's first star. -/
theorem transversal_cover (o : Φshared.Occurrence) :
    ∃ b, Φshared.LinkReach Sb (transversal b).val o.val := by
  have hlt := shared_supportBelow o.val o.property
  rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2) with h | h | h
  · refine ⟨false, ?_⟩
    rw [h]
    exact .refl
  · refine ⟨false, ?_⟩
    rw [h]
    exact .tail .refl ⟨sharedB, negB, Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩
  · refine ⟨true, ?_⟩
    rw [h]
    exact .refl

/-- Neither is reached from the other. -/
theorem transversal_separate (b b' : Bool)
    (h : Φshared.LinkReach Sb (transversal b).val (transversal b').val) : b = b' := by
  cases b <;> cases b'
  · rfl
  · rcases reach_path h with h' | h' <;> cases h'
  · cases RawConstellation.LinkReach.eq_of_noSelected negA_noSelected h
  · rfl

/-- The class of the path `[+a(X), +b(X)] — [−b(Y)]` for `B`. -/
noncomputable def pathClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φshared) Sb :=
  Φshared.componentClass shared_supportBelow uniquePartners_b renamingLinked_b pathStar

/-- **The census for `B`: two classes**, the path's and the lone star's
(`RawConstellation.componentCensus`). -/
noncomputable def census :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φshared) Sb) Bool :=
  Φshared.componentCensus shared_supportBelow uniquePartners_b renamingLinked_b shared_trees
    transversal transversal_cover transversal_separate

/-- **`Ex_B(Φ)` has one star for each component**: at `0`, the entry of the path
`[+a(X), +b(X)] — [−b(Y)]`; at `2`, the star `[−a(Z)]` itself, which has no ray for
`B` (`RawConstellation.componentClass_entry_of_noSelected`). -/
theorem shared_execution :
    (rayInjectiveExecutionRaw hMGU Φshared Sb).PresentationEquivalent
      (RawConstellation.ofFamily (fun b : Bool => if b then 2 else 0) fun b =>
        if b then ⟨1, PartialContractionExamples.starNegA⟩
        else (rayInjectiveExecution hMGU pathClass).rep) := by
  refine rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    shared_supportBelow uniquePartners_b renamingLinked_b shared_trees transversal
    transversal_cover transversal_separate ?_ ?_
  · intro b b' h
    cases b <;> cases b' <;> first | rfl | (simp at h)
  · intro b
    cases b
    · exact UnorderedAlphaStar.rep_spec _
    · exact (Φshared.componentClass_entry_of_noSelected hMGU shared_supportBelow uniquePartners_b
        renamingLinked_b loneStar negA_noSelected).symm

end Path

/-! ## A loop -/

section Loop

open UniquePartnersExamples

/-- The loop's link, joining the two rays `+b(X)` and `−b(X)` of its one star. -/
def loopLink : DependencyEdge Φloop Sb where
  source := 0
  target := 0
  left := posB
  right := negB
  dual := ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- **The loop's component is not a tree**: traversing the loop once returns to its
star. -/
theorem loop_not_tree : ¬ Φloop.TreeComponent Sb 1 0 := by
  have h0 : (0 : Nat) ∈ Φloop.component Sb 1 0 := Φloop.self_mem_component loop_supportBelow rfl
  intro h
  exact h ⟨⟨0, 0, posB.restrict h0, negB.restrict h0, loopLink.dual⟩, false⟩ _ (.single _) rfl

/-- **So its dependency graph is not acyclic.** -/
theorem loop_not_acyclic : ¬ DependencyAcyclic Φloop Sb :=
  fun h => loop_not_tree (h.treeComponent 1 0)

/-- The loop's star has two rays. -/
private theorem loop_index_lt {j : Nat} (r : IndexedRay Φloop j) : r.index.val < 2 := by
  have hlt := r.index.isLt
  by_cases h0 : j = 0
  · subst h0
    have hs : Φloop 0 = some ⟨2, starLoop⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    omega
  · have hn : Φloop j = none := by simp [Φloop, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- Two copies of the loop's star: edge `e` goes from vertex `e` to the other
vertex. -/
def twoCopiesGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source e := e
  target e := e.rev

/-- **The cycle through two copies of the loop's star**: the `+b(X)` of each copy is
linked to the `−b(X)` of the other. -/
def twoCopies : PresentedDiagram Φloop Sb where
  presentation :=
    { graph := twoCopiesGraph
      map :=
        { vertex := fun _ => 0
          vertexDefined := fun _ => rfl
          edge := fun _ => loopLink
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := by
    refine ⟨by decide, fun u v => ?_⟩
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact .refl _
    · exact .step (g := twoCopiesGraph) ⟨0, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (g := twoCopiesGraph) ⟨1, by decide⟩ (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _
  rayLinksSimple := ⟨fun _ h => Nat.zero_ne_one (congrArg RayPort.position h),
    fun _ _ hef h => by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact hef (congrArg RayPort.vertex h)
      · exact Nat.zero_ne_one (congrArg RayPort.position h)⟩

theorem twoCopies_rayInjective : DiagramRayInjective (presentedDiagramOver twoCopies) := by
  intro p e f he hf
  rcases he with he | he <;> rcases hf with hf | hf
  · exact congrArg RayPort.vertex (he.trans hf.symm)
  · exact absurd (congrArg RayPort.position (he.trans hf.symm)) Nat.zero_ne_one
  · exact absurd (congrArg RayPort.position (he.trans hf.symm)) Nat.one_ne_zero
  · exact Fin.rev_inj.mp (congrArg RayPort.vertex (he.trans hf.symm))

/-- **The cycle is saturated**: every ray of both copies is at an edge. -/
theorem twoCopies_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver twoCopies),
      twoCopies_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φloop) Sb) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, -, hk⟩
  apply hfree
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  have hlt : k < 2 := by
    rw [← hk']
    cases out
    · exact loop_index_lt d.right
    · exact loop_index_lt d.left
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨v, Or.inl rfl⟩
  · refine ⟨v.rev, Or.inr ?_⟩
    show (⟨v.rev.rev, 1⟩ : RayPort twoCopiesGraph) = ⟨v, 1⟩
    rw [Fin.rev_rev]

/-- **The cycle is correct**: its links only rename (#199). -/
theorem twoCopies_correct : (presentedDiagramOver twoCopies).correct2022 :=
  ⟨_, (presentedDiagramOver twoCopies).renamingSolution_solves loop_renamingLinked⟩

/-- The class of the cycle through two copies. -/
noncomputable def twoCopiesClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φloop) Sb :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver twoCopies), twoCopies_rayInjective⟩,
    twoCopies_saturated, twoCopies_correct⟩

/-- The class of the loop's component: one vertex, with the loop. -/
noncomputable def loopClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φloop) Sb :=
  Φloop.componentClass loop_supportBelow loop_uniquePartners loop_renamingLinked ⟨0, rfl⟩

/-- **Off trees, the component's class is not the only one**: the loop's star lies in
the class of its component and in the class of the cycle through two copies, which
differ, since the component has one star and the cycle two vertices. -/
theorem loop_two_classes :
    loopClass.HasVertexAt 0 ∧ twoCopiesClass.HasVertexAt 0 ∧ twoCopiesClass ≠ loopClass := by
  refine ⟨(Φloop.componentClass_hasVertexAt_iff loop_supportBelow loop_uniquePartners
    loop_renamingLinked ⟨0, rfl⟩).mpr (Φloop.self_mem_component loop_supportBelow rfl),
    ⟨_, rfl, ⟨0, by decide⟩, rfl⟩, fun h => ?_⟩
  have h' : sourceDiagramOf (presentedDiagramOver twoCopies) =
      sourceDiagramOf (presentedDiagramOver
        (Φloop.componentDiagram 1 0 loop_supportBelow loop_uniquePartners rfl)) :=
    congrArg (fun d => d.val.val) h
  obtain ⟨iso⟩ := Quotient.exact h'
  have hlen : (Φloop.component Sb 1 0).length ≤ 1 := by
    unfold RawConstellation.component
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  exact no_injection_fin_succ 1
    (fun x => ⟨(iso.vertex.forward x).val, Nat.lt_of_lt_of_le (iso.vertex.forward x).isLt hlen⟩)
    (fun x y hxy => iso.vertex.forward_injective (Fin.ext (by
      have h := congrArg Fin.val hxy
      exact (h : (iso.vertex.forward x).val = (iso.vertex.forward y).val))))

end Loop

end TranscendentalSyntax.SourceStellar.TreeComponentsExamples
