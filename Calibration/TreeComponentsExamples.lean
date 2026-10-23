import Calibration.RenamingSeparationExamples
import Calibration.UniquePartnersExamples
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# Tree components: paths, a loop, and a tree without leaf ends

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

Two more, from #207's review, with `{±a, ±b, ±c}`:
- **Two paths apart.** `Φtwo = [+a(X), 0] + [−a(Y)] + [+b(Z), 1] + [−b(W)]` has two
  components of one link each, with no link between them (`two_dual_iff`). Every star
  has at most one ray for the selection (`two_atMostOneSelected`), so `Φtwo` is acyclic
  (`two_acyclic`). One star of each path (`twoOcc`) gives the census: two classes
  (`two_census`), and `Ex(Φtwo)` is presented by the two paths' entries, at `0` and `2`
  (`two_execution`). The entries are not computed.
- **A tree without leaf ends.** `Φfour = [+a(X), 0] + [−a(X), +b(X)] + [−b(X), +c(X)] +
  [−c(X), 1]` is a path of three links (`four_dual_iff`). Its middle link joins two
  stars with two rays each for the selection (`four_not_atMostOneSelected_one`,
  `four_not_atMostOneSelected_two`), so the hypothesis of
  `RawConstellation.UniquePartners.dependencyAcyclic` fails (`four_not_leafEnd`).
  It is acyclic anyway (`four_acyclic`), by a direct argument:
  - every traversal of a link goes up or down the path (`four_dart_cases`);
  - turning back at a star traverses back the link just used, since each star has at
    most one ray linking upwards and one linking downwards (`four_reverses_up_down`,
    `four_reverses_down_up`);
  - so a walk that does not go back climbs or descends strictly
    (`four_walk_monotone`), and never returns.

  So the census applies to it, with unique partners (`four_uniquePartners`): one class
  (`four_census`), and `Ex(Φfour)` is presented by its entry (`four_execution`). The
  census's hypothesis, that every component is a tree, holds where the sufficient
  condition for acyclicity does not.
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

/-! ## Rays of two- and four-star constellations -/

section Helpers

/-- The head of a term, if any. -/
private def headOfTerm : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
private theorem dual_colour_heads {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOfTerm hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- A constant, `0` or `1`, has no selected colour. -/
private theorem not_selected_constant {S : Bool → Nat → Prop} {c : Nat}
    {args : Fin (σ.arity c) → Term σ} (hc : c < 2) :
    ¬ HasSelectedColour S (.app (.plain c) args) := by
  rintro ⟨i, -⟩
  have h := i.isLt
  change i.val < (if c < 2 then 0 else 1) at h
  simp [hc] at h

end Helpers

/-! ## Two paths apart -/

section TwoPaths

/-- `[+a(X), 0]`. -/
def starPosA0 : Star σ 2 := fun j => if j.val = 0 then colA true (.var 0) else zero

/-- `[−a(Y)]`. -/
def starNegA' : Star σ 1 := fun _ => colA false (.var 0)

/-- `[+b(Z), 1]`. -/
def starPosB1 : Star σ 2 := fun j => if j.val = 0 then colB true (.var 0) else one

/-- `[−b(W)]`. -/
def starNegB' : Star σ 1 := fun _ => colB false (.var 0)

/-- `Φtwo = [+a(X), 0] + [−a(Y)] + [+b(Z), 1] + [−b(W)]`: two paths of one link each,
with no link between them. -/
def Φtwo : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starPosA0⟩ else if i = 1 then some ⟨1, starNegA'⟩
  else if i = 2 then some ⟨2, starPosB1⟩ else if i = 3 then some ⟨1, starNegB'⟩ else none

/-- The rays of `Φtwo`, by star and position. -/
def twoRay : Nat → Nat → Term σ
  | 0, 0 => colA true (.var 0)
  | 0, _ => zero
  | 1, _ => colA false (.var 0)
  | 2, 0 => colB true (.var 0)
  | 2, _ => one
  | _, _ => colB false (.var 0)

/-- The six rays of `Φtwo`. -/
def TwoRayKind (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0) ∨ (i = 2 ∧ n = 0) ∨ (i = 2 ∧ n = 1) ∨
    (i = 3 ∧ n = 0)

/-- Every ray of `Φtwo` is one of the six. -/
theorem two_ray_cases {i : Nat} (r : IndexedRay Φtwo i) :
    TwoRayKind i r.index.val ∧ r.value = twoRay i r.index.val := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φtwo 0 = some ⟨2, starPosA0⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φtwo 0 :=
      { count := 2, star := starPosA0, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    change TwoRayKind 0 r.index.val ∧ starPosA0 ⟨r.index.val, hb⟩ = twoRay 0 r.index.val
    by_cases hz : r.index.val = 0
    · refine ⟨.inl ⟨rfl, hz⟩, ?_⟩
      simp only [starPosA0, hz]
      rfl
    · have h1 : r.index.val = 1 := by omega
      refine ⟨.inr (.inl ⟨rfl, h1⟩), ?_⟩
      simp only [starPosA0, hz]
      rw [h1]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φtwo 1 = some ⟨1, starNegA'⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hz : r.index.val = 0 := by omega
      let s : IndexedRay Φtwo 1 := { count := 1, star := starNegA', found := hs, index := 0 }
      refine ⟨.inr (.inr (.inl ⟨rfl, hz⟩)), ?_⟩
      rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hz), hz]
      rfl
    · by_cases h2 : i = 2
      · subst i
        have hs : Φtwo 2 = some ⟨2, starPosB1⟩ := rfl
        have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hb : r.index.val < 2 := by omega
        let s : IndexedRay Φtwo 2 :=
          { count := 2, star := starPosB1, found := hs, index := ⟨r.index.val, hb⟩ }
        rw [IndexedRay.value_eq_of_position r s rfl]
        change TwoRayKind 2 r.index.val ∧ starPosB1 ⟨r.index.val, hb⟩ = twoRay 2 r.index.val
        by_cases hz : r.index.val = 0
        · refine ⟨.inr (.inr (.inr (.inl ⟨rfl, hz⟩))), ?_⟩
          simp only [starPosB1, hz]
          rfl
        · have h1 : r.index.val = 1 := by omega
          refine ⟨.inr (.inr (.inr (.inr (.inl ⟨rfl, h1⟩)))), ?_⟩
          simp only [starPosB1, hz]
          rw [h1]
          rfl
      · by_cases h3 : i = 3
        · subst i
          have hs : Φtwo 3 = some ⟨1, starNegB'⟩ := rfl
          have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
          have hz : r.index.val = 0 := by omega
          let s : IndexedRay Φtwo 3 := { count := 1, star := starNegB', found := hs, index := 0 }
          refine ⟨.inr (.inr (.inr (.inr (.inr ⟨rfl, hz⟩)))), ?_⟩
          rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hz), hz]
          rfl
        · have hn : Φtwo i = none := by simp [Φtwo, h0, h1, h2, h3]
          have hf := r.found
          rw [hn] at hf
          cases hf

/-- The two links of `Φtwo`, `+a(X)` to `−a(Y)` and `+b(Z)` to `−b(W)`, in either
orientation. -/
def TwoLinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0) ∨
    (i = 2 ∧ n = 0 ∧ j = 3 ∧ m = 0) ∨ (i = 3 ∧ n = 0 ∧ j = 2 ∧ m = 0)

/-- **Two rays of `Φtwo` are dual for `{±a, ±b, ±c}` exactly when they form one of its
two links.** -/
theorem two_dual_iff {i n j m : Nat} (hl : TwoRayKind i n) (hr : TwoRayKind j m) :
    Dual SAB (twoRay i n) (twoRay j m) ↔ TwoLinkKind i n j m := by
  unfold TwoRayKind at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun _ => by unfold TwoLinkKind; decide,
        fun _ => ⟨.inl (.inl rfl), .inl (.inl rfl), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun _ => by unfold TwoLinkKind; decide,
        fun _ => ⟨.inl (.inr (.inl rfl)), .inl (.inr (.inl rfl)), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_colour_heads h).1 (by decide),
        fun h => absurd h (by unfold TwoLinkKind; decide)⟩
    | exact ⟨fun h => absurd (dual_colour_heads h).2 (by decide),
        fun h => absurd h (by unfold TwoLinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_constant (by decide)),
        fun h => absurd h (by unfold TwoLinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_constant (by decide)),
        fun h => absurd h (by unfold TwoLinkKind; decide)⟩

/-- Two rays of `Φtwo` are dual exactly when they form a link. -/
theorem two_dual_iff' {i j : Nat} (r : IndexedRay Φtwo i) (s : IndexedRay Φtwo j) :
    Dual SAB r.value s.value ↔ TwoLinkKind i r.index.val j s.index.val := by
  obtain ⟨hl, hlv⟩ := two_ray_cases r
  obtain ⟨hm, hsv⟩ := two_ray_cases s
  rw [hlv, hsv]
  exact two_dual_iff hl hm

/-- **`Φtwo` has bounded support**: its stars are at `0` to `3`. -/
theorem two_supportBelow : Φtwo.SupportBelow 4 := by
  intro i hi
  by_cases hlt : i < 4
  · exact hlt
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have hn : Φtwo i = none := by simp [Φtwo, h0, h1, h2, h3]
    rw [hn] at hi
    cases hi

/-- **Every star of `Φtwo` has at most one ray for `{±a, ±b, ±c}`.** -/
theorem two_atMostOneSelected (i : Nat) : Φtwo.AtMostOneSelected SAB i := by
  intro r s hr hs
  obtain ⟨hk, hv⟩ := two_ray_cases r
  obtain ⟨hk', hv'⟩ := two_ray_cases s
  rw [hv] at hr
  rw [hv'] at hs
  unfold TwoRayKind at hk hk'
  rcases hk with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;>
    rcases hk' with ⟨hi, hn'⟩ | ⟨hi, hn'⟩ | ⟨hi, hn'⟩ | ⟨hi, hn'⟩ | ⟨hi, hn'⟩ | ⟨hi, hn'⟩ <;>
    first
    | omega
    | (rw [hn] at hr; exact absurd hr (not_selected_constant (by decide)))
    | (rw [hn'] at hs; exact absurd hs (not_selected_constant (by decide)))

/-- **Every ray of `Φtwo` for `{±a, ±b, ±c}` has one partner.** -/
theorem two_uniquePartners : Φtwo.UniquePartners SAB := by
  intro i r hr
  obtain ⟨hk, hv⟩ := two_ray_cases r
  unfold TwoRayKind at hk
  rcases hk with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine ⟨1, { count := 1, star := starNegA', found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (by unfold TwoLinkKind; rw [hn]; decide), fun j' s' hd => ?_⟩
    have h := (two_dual_iff' r s').mp hd
    unfold TwoLinkKind at h
    show j' = 1 ∧ s'.index.val = 0
    exact ⟨by omega, by omega⟩
  · rw [hv, hn] at hr
    exact absurd hr (not_selected_constant (by decide))
  · refine ⟨0, { count := 2, star := starPosA0, found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (by unfold TwoLinkKind; rw [hn]; decide), fun j' s' hd => ?_⟩
    have h := (two_dual_iff' r s').mp hd
    unfold TwoLinkKind at h
    show j' = 0 ∧ s'.index.val = 0
    exact ⟨by omega, by omega⟩
  · refine ⟨3, { count := 1, star := starNegB', found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (by unfold TwoLinkKind; rw [hn]; decide), fun j' s' hd => ?_⟩
    have h := (two_dual_iff' r s').mp hd
    unfold TwoLinkKind at h
    show j' = 3 ∧ s'.index.val = 0
    exact ⟨by omega, by omega⟩
  · rw [hv, hn] at hr
    exact absurd hr (not_selected_constant (by decide))
  · refine ⟨2, { count := 2, star := starPosB1, found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (by unfold TwoLinkKind; rw [hn]; decide), fun j' s' hd => ?_⟩
    have h := (two_dual_iff' r s').mp hd
    unfold TwoLinkKind at h
    show j' = 2 ∧ s'.index.val = 0
    exact ⟨by omega, by omega⟩

/-- **The links of `Φtwo` only rename**: each joins `f(X)` with `f(Y)`, for a colour
`f`, once colours are erased. -/
theorem two_renamingLinked : Φtwo.RenamingLinked SAB := by
  intro i j s s' hd
  refine ⟨VariablePermutation.identity, ?_⟩
  obtain ⟨hl, hlv⟩ := two_ray_cases s
  obtain ⟨hm, hsv⟩ := two_ray_cases s'
  have hlink := (two_dual_iff' s s').mp hd
  rw [hlv, hsv]
  rcases hlink with ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ |
      ⟨rfl, hn, rfl, hm'⟩ <;> rw [hn, hm'] <;> exact (Term.rename_id _).symm

/-- **So the dependency graph of `Φtwo` is acyclic**, and each component is a tree. -/
theorem two_acyclic : DependencyAcyclic Φtwo SAB :=
  two_uniquePartners.dependencyAcyclic fun d => Or.inl (two_atMostOneSelected d.source)

/-- **Its components are trees.** -/
theorem two_trees (o : Φtwo.Occurrence) : Φtwo.TreeComponent SAB 4 o.val :=
  two_acyclic.treeComponent 4 o.val

/-- From a star of one path, the links reach only that path's stars. -/
theorem two_reach {o j : Nat} (ho : o = 0 ∨ o = 1) (h : Φtwo.LinkReach SAB o j) :
    j = 0 ∨ j = 1 := by
  induction h with
  | refl => exact ho
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hlink := (two_dual_iff' r s).mp hd
      unfold TwoLinkKind at hlink
      omega

/-- From a star of the other path, likewise. -/
theorem two_reach' {o j : Nat} (ho : o = 2 ∨ o = 3) (h : Φtwo.LinkReach SAB o j) :
    j = 2 ∨ j = 3 := by
  induction h with
  | refl => exact ho
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hlink := (two_dual_iff' r s).mp hd
      unfold TwoLinkKind at hlink
      omega

/-- One star of each path: `[+a(X), 0]` and `[+b(Z), 1]`. -/
def twoOcc (b : Bool) : Φtwo.Occurrence := if b then ⟨2, rfl⟩ else ⟨0, rfl⟩

/-- Every star is reached from one of them. -/
theorem two_cover (o : Φtwo.Occurrence) : ∃ b, Φtwo.LinkReach SAB (twoOcc b).val o.val := by
  have hlt := two_supportBelow o.val o.property
  rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2 ∨ o.val = 3) with h | h | h | h <;>
    rw [h]
  · exact ⟨false, .refl⟩
  · exact ⟨false, .tail .refl ⟨{ count := 2, star := starPosA0, found := rfl, index := 0 },
      { count := 1, star := starNegA', found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩⟩
  · exact ⟨true, .refl⟩
  · exact ⟨true, .tail .refl ⟨{ count := 2, star := starPosB1, found := rfl, index := 0 },
      { count := 1, star := starNegB', found := rfl, index := 0 },
      (two_dual_iff' _ _).mpr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩⟩

/-- Neither is reached from the other. -/
theorem two_separate (b b' : Bool) (h : Φtwo.LinkReach SAB (twoOcc b).val (twoOcc b').val) :
    b = b' := by
  cases b <;> cases b'
  · rfl
  · have := two_reach (.inl rfl) h
    change (2 : Nat) = 0 ∨ (2 : Nat) = 1 at this
    omega
  · have := two_reach' (.inl rfl) h
    change (0 : Nat) = 2 ∨ (0 : Nat) = 3 at this
    omega
  · rfl

/-- **The census: two classes**, one for each path (`RawConstellation.componentCensus`). -/
noncomputable def two_census :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φtwo) SAB) Bool :=
  Φtwo.componentCensus two_supportBelow two_uniquePartners two_renamingLinked two_trees twoOcc
    two_cover two_separate

/-- **`Ex(Φtwo)` has one star for each path**: at `0` the entry of the `a`-path, at `2`
that of the `b`-path. The entries are not computed. -/
theorem two_execution :
    (rayInjectiveExecutionRaw hMGU Φtwo SAB).PresentationEquivalent
      (RawConstellation.ofFamily (fun b : Bool => if b then 2 else 0) fun b =>
        (rayInjectiveExecution hMGU (Φtwo.componentClass two_supportBelow two_uniquePartners
          two_renamingLinked (twoOcc b))).rep) := by
  refine rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    two_supportBelow two_uniquePartners two_renamingLinked two_trees twoOcc two_cover
    two_separate ?_ ?_
  · intro b b' h
    cases b <;> cases b' <;> first | rfl | (simp at h)
  · intro b
    exact UnorderedAlphaStar.rep_spec _

end TwoPaths

/-! ## A tree whose middle link has no leaf end -/

section FourPath

/-- `[−a(X), +b(X)]`. -/
def starNegAPosB : Star σ 2 := fun j =>
  if j.val = 0 then colA false (.var 0) else colB true (.var 0)

/-- `[−b(X), +c(X)]`. -/
def starNegBPosC : Star σ 2 := fun j =>
  if j.val = 0 then colB false (.var 0) else colC true (.var 0)

/-- `[−c(X), 1]`. -/
def starNegC1 : Star σ 2 := fun j => if j.val = 0 then colC false (.var 0) else one

/-- `Φfour = [+a(X), 0] + [−a(X), +b(X)] + [−b(X), +c(X)] + [−c(X), 1]`: a path of
three links, `a`, `b` and `c`. -/
def Φfour : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starPosA0⟩ else if i = 1 then some ⟨2, starNegAPosB⟩
  else if i = 2 then some ⟨2, starNegBPosC⟩ else if i = 3 then some ⟨2, starNegC1⟩ else none

/-- The rays of `Φfour`, by star and position. -/
def fourRay : Nat → Nat → Term σ
  | 0, 0 => colA true (.var 0)
  | 0, _ => zero
  | 1, 0 => colA false (.var 0)
  | 1, _ => colB true (.var 0)
  | 2, 0 => colB false (.var 0)
  | 2, _ => colC true (.var 0)
  | _, 0 => colC false (.var 0)
  | _, _ => one

/-- The eight rays of `Φfour`: two at each of its four stars. -/
def FourRayKind (i n : Nat) : Prop := (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) ∧ (n = 0 ∨ n = 1)

/-- The rays of the star at `i`, read off its definition. -/
private theorem four_star_value {i : Nat} {st : Star σ 2} (hs : Φfour i = some ⟨2, st⟩)
    (hst : ∀ n (h : n < 2), st ⟨n, h⟩ = fourRay i n) (r : IndexedRay Φfour i) :
    r.value = fourRay i r.index.val := by
  have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have hb : r.index.val < 2 := by
    have := r.index.isLt
    omega
  let s : IndexedRay Φfour i := { count := 2, star := st, found := hs, index := ⟨r.index.val, hb⟩ }
  rw [IndexedRay.value_eq_of_position r s rfl]
  exact hst r.index.val hb

/-- Every ray of `Φfour` is one of the eight. -/
theorem four_ray_cases {i : Nat} (r : IndexedRay Φfour i) :
    FourRayKind i r.index.val ∧ r.value = fourRay i r.index.val := by
  have hocc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    by_cases h0 : i = 0
    · exact .inl h0
    · by_cases h1 : i = 1
      · exact .inr (.inl h1)
      · by_cases h2 : i = 2
        · exact .inr (.inr (.inl h2))
        · by_cases h3 : i = 3
          · exact .inr (.inr (.inr h3))
          · have hn : Φfour i = none := by simp [Φfour, h0, h1, h2, h3]
            have hf := r.found
            rw [hn] at hf
            cases hf
  have hval : r.value = fourRay i r.index.val := by
    rcases hocc with rfl | rfl | rfl | rfl
    · refine four_star_value rfl (fun n h => ?_) r
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    · refine four_star_value rfl (fun n h => ?_) r
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    · refine four_star_value rfl (fun n h => ?_) r
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    · refine four_star_value rfl (fun n h => ?_) r
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
  refine ⟨⟨hocc, ?_⟩, hval⟩
  have hlt := r.index.isLt
  have hc : r.count = 2 := by
    rcases hocc with rfl | rfl | rfl | rfl <;>
      exact congrArg Sigma.fst (Option.some.inj (r.found.symm.trans rfl))
  omega

/-- The three links of `Φfour`, `+a(X)` to `−a(X)`, `+b(X)` to `−b(X)` and `+c(X)` to
`−c(X)`, in either orientation. -/
def FourLinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0) ∨
    (i = 1 ∧ n = 1 ∧ j = 2 ∧ m = 0) ∨ (i = 2 ∧ n = 0 ∧ j = 1 ∧ m = 1) ∨
    (i = 2 ∧ n = 1 ∧ j = 3 ∧ m = 0) ∨ (i = 3 ∧ n = 0 ∧ j = 2 ∧ m = 1)

/-- **Two rays of `Φfour` are dual for `{±a, ±b, ±c}` exactly when they form one of its
three links.** -/
theorem four_dual_iff {i n j m : Nat} (hl : FourRayKind i n) (hr : FourRayKind j m) :
    Dual SAB (fourRay i n) (fourRay j m) ↔ FourLinkKind i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hn with rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold FourLinkKind; decide,
        fun _ => ⟨.inl (.inl rfl), .inl (.inl rfl), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun _ => by unfold FourLinkKind; decide,
        fun _ => ⟨.inl (.inr (.inl rfl)), .inl (.inr (.inl rfl)), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun _ => by unfold FourLinkKind; decide,
        fun _ => ⟨.inl (.inr (.inr rfl)), .inl (.inr (.inr rfl)), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_colour_heads h).1 (by decide),
        fun h => absurd h (by unfold FourLinkKind; decide)⟩
    | exact ⟨fun h => absurd (dual_colour_heads h).2 (by decide),
        fun h => absurd h (by unfold FourLinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_constant (by decide)),
        fun h => absurd h (by unfold FourLinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_constant (by decide)),
        fun h => absurd h (by unfold FourLinkKind; decide)⟩

/-- Two rays of `Φfour` are dual exactly when they form a link. -/
theorem four_dual_iff' {i j : Nat} (r : IndexedRay Φfour i) (s : IndexedRay Φfour j) :
    Dual SAB r.value s.value ↔ FourLinkKind i r.index.val j s.index.val := by
  obtain ⟨hl, hlv⟩ := four_ray_cases r
  obtain ⟨hm, hsv⟩ := four_ray_cases s
  rw [hlv, hsv]
  exact four_dual_iff hl hm

/-- **The middle link of `Φfour`**, `+b(X)` to `−b(X)`. -/
def fourMiddle : DependencyEdge Φfour SAB where
  source := 1
  target := 2
  left := { count := 2, star := starNegAPosB, found := rfl, index := 1 }
  right := { count := 2, star := starNegBPosC, found := rfl, index := 0 }
  dual := ⟨.inl (.inr (.inl rfl)), .inl (.inr (.inl rfl)), fun _ => .var 0, rfl⟩

/-- **`[−a(X), +b(X)]` has two rays for `{±a, ±b, ±c}`.** -/
theorem four_not_atMostOneSelected_one : ¬ Φfour.AtMostOneSelected SAB 1 := by
  intro h
  have h' := h { count := 2, star := starNegAPosB, found := rfl, index := 0 }
    { count := 2, star := starNegAPosB, found := rfl, index := 1 } (.inl (.inl rfl))
    (.inl (.inr (.inl rfl)))
  exact absurd h' (by decide)

/-- **And so has `[−b(X), +c(X)]`.** -/
theorem four_not_atMostOneSelected_two : ¬ Φfour.AtMostOneSelected SAB 2 := by
  intro h
  have h' := h { count := 2, star := starNegBPosC, found := rfl, index := 0 }
    { count := 2, star := starNegBPosC, found := rfl, index := 1 } (.inl (.inr (.inl rfl)))
    (.inl (.inr (.inr rfl)))
  exact absurd h' (by decide)

/-- **The middle link has no leaf end**: both its stars have two rays for the selection.
So the hypothesis of `RawConstellation.UniquePartners.dependencyAcyclic` fails. -/
theorem four_not_leafEnd :
    ¬ ∀ d : DependencyEdge Φfour SAB,
      Φfour.AtMostOneSelected SAB d.source ∨ Φfour.AtMostOneSelected SAB d.target := by
  intro h
  rcases h fourMiddle with h' | h'
  · exact four_not_atMostOneSelected_one h'
  · exact four_not_atMostOneSelected_two h'

/-- The position of the ray by which the star at `i` links to the star at `i + 1`: `0`
at the first star, `1` at the others. -/
def upPosition (i : Nat) : Nat := if i = 0 then 0 else 1

/-- A traversal of a link of `Φfour` **goes up** the path, from the star at `i` to the
one at `i + 1`, leaving by the first's upward ray and arriving by the second's ray `0`. -/
def DartUp (t : DependencyDart Φfour SAB) : Prop :=
  t.head = t.tail + 1 ∧ t.tailPosition = upPosition t.tail ∧ t.headPosition = 0

/-- A traversal **goes down** the path, from the star at `i + 1` to the one at `i`. -/
def DartDown (t : DependencyDart Φfour SAB) : Prop :=
  t.tail = t.head + 1 ∧ t.tailPosition = 0 ∧ t.headPosition = upPosition t.head

/-- **Every traversal goes up or down the path.** -/
theorem four_dart_cases (t : DependencyDart Φfour SAB) : DartUp t ∨ DartDown t := by
  obtain ⟨d, rev⟩ := t
  have h := (four_dual_iff' d.left d.right).mp d.dual
  unfold FourLinkKind at h
  cases rev <;>
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp [DartUp, DartDown, DependencyDart.head, DependencyDart.tail,
      DependencyDart.tailPosition, DependencyDart.headPosition, upPosition, h1, h2, h3, h4]

/-- **Turning back after going up traverses the link back**: at a star of the path, the
only ray linking downwards is the one just arrived by. -/
theorem four_reverses_up_down {t u : DependencyDart Φfour SAB} (ht : DartUp t)
    (hu : DartDown u) (hc : u.tail = t.head) : t.Reverses u := by
  obtain ⟨ht1, ht2, ht3⟩ := ht
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hh : u.head = t.tail := by omega
  exact ⟨hc, by rw [hu2, ht3], hh, by rw [hu3, hh, ht2]⟩

/-- **Likewise after going down.** -/
theorem four_reverses_down_up {t u : DependencyDart Φfour SAB} (ht : DartDown t)
    (hu : DartUp u) (hc : u.tail = t.head) : t.Reverses u := by
  obtain ⟨ht1, ht2, ht3⟩ := ht
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hh : u.head = t.tail := by omega
  exact ⟨hc, by rw [hu2, hc, ht3], hh, by rw [hu3, ht2]⟩

/-- **A walk that does not go back keeps its direction**, so it strictly climbs or
strictly descends the path. -/
theorem four_walk_monotone {t l : DependencyDart Φfour SAB} (hw : DependencyWalk t l) :
    (DartUp t → DartUp l ∧ t.tail < l.head) ∧ (DartDown t → DartDown l ∧ l.head < t.tail) := by
  induction hw with
  | single t =>
      exact ⟨fun h => ⟨h, by have := h.1; omega⟩, fun h => ⟨h, by have := h.1; omega⟩⟩
  | @cons t u l chain forward rest ih =>
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · rcases four_dart_cases u with hu | hu
        · obtain ⟨hl, hlt⟩ := ih.1 hu
          exact ⟨hl, by have := ht.1; omega⟩
        · exact absurd (four_reverses_up_down ht hu chain) forward
      · rcases four_dart_cases u with hu | hu
        · exact absurd (four_reverses_down_up ht hu chain) forward
        · obtain ⟨hl, hlt⟩ := ih.2 hu
          exact ⟨hl, by have := ht.1; omega⟩

/-- **So the dependency graph of `Φfour` is acyclic**, although its middle link has no
leaf end: no walk that does not go back returns to its start. -/
theorem four_acyclic : DependencyAcyclic Φfour SAB := by
  intro t l hw hcycle
  rcases four_dart_cases t with ht | ht
  · have := ((four_walk_monotone hw).1 ht).2
    omega
  · have := ((four_walk_monotone hw).2 ht).2
    omega

/-- **Its one component is a tree.** -/
theorem four_trees (o : Φfour.Occurrence) : Φfour.TreeComponent SAB 4 o.val :=
  four_acyclic.treeComponent 4 o.val

/-- **`Φfour` has bounded support.** -/
theorem four_supportBelow : Φfour.SupportBelow 4 := by
  intro i hi
  by_cases hlt : i < 4
  · exact hlt
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have hn : Φfour i = none := by simp [Φfour, h0, h1, h2, h3]
    rw [hn] at hi
    cases hi

/-- The partner of a ray of `Φfour` for the selection: its star and position. -/
private def fourPartner : Nat → Nat → Nat × Nat
  | 0, _ => (1, 0)
  | 1, 0 => (0, 0)
  | 1, _ => (2, 0)
  | 2, 0 => (1, 1)
  | 2, _ => (3, 0)
  | _, _ => (2, 1)

/-- **Every ray of `Φfour` for `{±a, ±b, ±c}` has one partner**, its neighbour along
the path. -/
theorem four_uniquePartners : Φfour.UniquePartners SAB := by
  intro i r hr
  obtain ⟨⟨hi, hn⟩, hv⟩ := four_ray_cases r
  have hsel : ¬ (i = 0 ∧ r.index.val = 1) ∧ ¬ (i = 3 ∧ r.index.val = 1) := by
    refine ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_⟩ <;> subst h0 <;> rw [hv, h1] at hr <;>
      exact absurd hr (not_selected_constant (by decide))
  have hlink : FourLinkKind i r.index.val (fourPartner i r.index.val).1
      (fourPartner i r.index.val).2 := by
    unfold FourLinkKind
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hn with hn | hn <;> rw [hn] <;>
      first | decide | exact absurd ⟨rfl, hn⟩ hsel.1 | exact absurd ⟨rfl, hn⟩ hsel.2
  generalize fourPartner i r.index.val = jm at hlink
  obtain ⟨j, m⟩ := jm
  change FourLinkKind i r.index.val j m at hlink
  have hm : m < 2 := by
    unfold FourLinkKind at hlink
    omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    unfold FourLinkKind at hlink
    omega
  have hstar : ∃ st : Star σ 2, Φfour j = some ⟨2, st⟩ := by
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hstar
  let s : IndexedRay Φfour j := { count := 2, star := st, found := hst, index := ⟨m, hm⟩ }
  refine ⟨j, s, (four_dual_iff' r s).mpr hlink, fun j' s' hd => ?_⟩
  have h' := (four_dual_iff' r s').mp hd
  change j' = j ∧ s'.index.val = m
  unfold FourLinkKind at hlink h'
  exact ⟨by omega, by omega⟩

/-- **The links of `Φfour` only rename**: each joins `f(X)` with `f(X)`, for a colour
`f`, once colours are erased. -/
theorem four_renamingLinked : Φfour.RenamingLinked SAB := by
  intro i j s s' hd
  refine ⟨VariablePermutation.identity, ?_⟩
  obtain ⟨-, hlv⟩ := four_ray_cases s
  obtain ⟨-, hsv⟩ := four_ray_cases s'
  have hlink := (four_dual_iff' s s').mp hd
  rw [hlv, hsv]
  rcases hlink with ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ |
      ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ <;>
    rw [hn, hm'] <;> exact (Term.rename_id _).symm

/-- Every star of `Φfour` is reached from its first, along the path. -/
theorem four_cover (o : Φfour.Occurrence) :
    ∃ _ : Unit, Φfour.LinkReach SAB (⟨0, rfl⟩ : Φfour.Occurrence).val o.val := by
  have hlt := four_supportBelow o.val o.property
  have l01 : Φfour.Linked SAB 0 1 :=
    ⟨{ count := 2, star := starPosA0, found := rfl, index := 0 },
      { count := 2, star := starNegAPosB, found := rfl, index := 0 },
      .inl (.inl rfl), .inl (.inl rfl), fun _ => .var 0, rfl⟩
  have l12 : Φfour.Linked SAB 1 2 := ⟨fourMiddle.left, fourMiddle.right, fourMiddle.dual⟩
  have l23 : Φfour.Linked SAB 2 3 :=
    ⟨{ count := 2, star := starNegBPosC, found := rfl, index := 1 },
      { count := 2, star := starNegC1, found := rfl, index := 0 },
      .inl (.inr (.inr rfl)), .inl (.inr (.inr rfl)), fun _ => .var 0, rfl⟩
  refine ⟨(), ?_⟩
  rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2 ∨ o.val = 3) with h | h | h | h <;>
    rw [h]
  · exact .refl
  · exact .tail .refl l01
  · exact .tail (.tail .refl l01) l12
  · exact .tail (.tail (.tail .refl l01) l12) l23

/-- **The census applies: one class**, the whole path's
(`RawConstellation.componentCensus`), although the sufficient condition for acyclicity
fails. -/
noncomputable def four_census :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φfour) SAB) Unit :=
  Φfour.componentCensus four_supportBelow four_uniquePartners four_renamingLinked four_trees
    (fun _ => ⟨0, rfl⟩) four_cover (fun _ _ _ => rfl)

/-- **`Ex(Φfour)` has one star**, the entry of the whole path, which is not computed. -/
theorem four_execution :
    (rayInjectiveExecutionRaw hMGU Φfour SAB).PresentationEquivalent
      (RawConstellation.ofFamily (fun _ : Unit => 0) fun _ =>
        (rayInjectiveExecution hMGU (Φfour.componentClass four_supportBelow four_uniquePartners
          four_renamingLinked ⟨0, rfl⟩)).rep) := by
  refine rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    four_supportBelow four_uniquePartners four_renamingLinked four_trees (fun _ => ⟨0, rfl⟩)
    four_cover (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro _
  exact UnorderedAlphaStar.rep_spec _

end FourPath


end TranscendentalSyntax.SourceStellar.TreeComponentsExamples
