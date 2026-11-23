import TranscendentalSyntax.ExecutionLinkPaths
import TranscendentalSyntax.ExecutionMatching
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# Entries when links instantiate variables

Calibrations of `ExecutionMatching` (#135, T5).

- **#209's regression,** `Φ = [+c(f(X)), d(X)] + [−c(Y), e(Y)]` with `{±c}`. Its one link
  matches `−c(Y)` against `+c(f(X))`, putting `f(X)` for `Y`
  (`instantiating_matchingLinked`). So its links are not equal, nor renamings
  (`instantiating_not_equalLinked`, `instantiating_not_renamingLinked`), and neither
  #209's lemma nor #202's correctness applies. The assignment of `X` to the first star
  and `f(X)` to the second solves the links (`instantiating_linksSolvedBy`), so the
  class of the whole constellation is correct (`instantiatingClass`). Its entry is
  `[d(X), e(f(X))]` (`instantiating_entry`). That is not the star of its free rays,
  `[d(X), e(X)]` (`instantiating_entry_ne_freeRays`), which #209's lemma would give, nor
  `[d(X), e(Y)]` (`instantiating_entry_ne_separate`). This proves the hand computation
  in #209's header.
- **A star between two others,** `Φ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(X))] +
  [+c(q(g₂(X))), b(X)]` with `{±c}`, for plain symbols `g₁` and `g₂`. Its links are
  matchings that put `g₁(X)` and `g₂(X)` for the middle star's variable
  (`cut_matchingLinked`), and its component is a tree (`cut_treeComponent`, by #207's
  criterion).
  - **A cut star,** with `g` on both sides: the shape of a test's cut star between two
    of the test's links. The links pass through the cut star (`cutStar_cutMatched`), and
    are not equal (`cutStar_not_equalLinked`). The entry of the whole constellation's
    class is `[a(X), b(X)]` (`cutStar_entry`), the star of its free rays. Every class's
    entry is the star of its own free rays (`cutStar_entries`), since every ray of the
    cut star is linkable (`cut_linkable`).
  - **Two different symbols**, as `f` and `g`: no assignment solves the links
    (`mismatch_not_linksSolvedBy`), and there is no correct saturated class at all
    (`mismatch_no_class`, from `ExecutionLinkPaths`' negative lemma on the path through the
    three stars, whose two links are jointly inconsistent). A tree does not give one class. So matching links on a tree component need not have
    a solving assignment: both matchings instantiate the middle star, from its two
    sides. The propagation from a root that the module header proposes, with every
    matching instantiating the end farther from the root, is one sufficient strategy; this
    example does not show that the orientation is necessary.
- **Two variables in the middle star,** `Φ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(Y))] +
  [+c(q(g₂(X))), b(X)]`: the mismatched path with the middle star's second ray on its own
  variable. For `g₁ ≠ g₂` no term per star solves the links (`twoVariables_not_linksSolvedBy`),
  and the rays do not have one variable (`twoVariables_not_oneVariable`), but one substitution per
  star does, `X ↦ g₁(X)` and `Y ↦ g₂(X)` at the middle star
  (`twoVariables_linksSolvedBySubstitutions`). The dependency graph is acyclic by a grading
  (`twoVariables_dependencyAcyclic`), and the constellation is exactly one class
  (`twoVariables_singleClass`, by `ExecutionLinkPaths`' star-scoped positive lemma). Counting
  classes, with no MGU hypothesis.
- **A branching tree,** `ΦB`: the root `[−c(p(X)), −c(q(X)), −c(r(X))]` with children
  `[+c(p(g(X))), −c(s(X)), a(X)]`, `[+c(q(g(X))), a(X), b(X)]` and `[+c(r(g(X))), a(X), b(X)]`, and
  the first child's child `[+c(s(g(X))), a(X), b(X)]`. The depth changes by one along every link,
  and each star has one parent position, so the dependency graph is acyclic by
  `DependencyAcyclic.of_rank` (`branching_dependencyAcyclic`). No grading meets the hypotheses of
  `DependencyAcyclic.of_grading`, since the root links from three positions
  (`branching_not_grading`), and #207's leaf criterion does not apply either
  (`branching_not_atMostOneSelected`). One substitution per star solves the links across the
  branches (`branching_linksSolvedBySubstitutions`), and the constellation is exactly one class
  (`branching_singleClass`, by `singleClass_of_solvedRankedTree`). Counting classes, with no MGU
  hypothesis. Other acyclicity criteria of the library are not examined here.
- **Solving the links along an orientation,** `ExecutionLinkPaths`' oriented solving on the path
  `ΦK` through the middle star `[−c(p(X)), −c(q(X))]`, with two orientations; the admissible values
  at a reference are the instances of a term there (`InstanceOf`).
  - **From the left,** with `g` on both sides (`FromLeft`: the first rays of the second and third
    stars are the inputs). The values are `c(p(g(t)))` along the link of `p` and `c(q(g(t)))` along
    that of `q` (`cutStarType`, `cutStar_transfer`), and every star is free at its inputs
    (`cutStar_freeAtInputs`): the middle star matches `c(p(g(t)))` by `X ↦ g(t)` and passes
    `c(q(g(t)))` on. So one substitution per star solves the links
    (`cutStar_linksSolvedBySubstitutions`), and the cut-star path is exactly one class
    (`cutStar_singleClass`).
  - **At the middle** (`InMiddle`: the middle star's two rays are the inputs), with the instances
    of the colour-erased rays as admissible values, for any `g₁` and `g₂`. Every link joins an
    output to an input (`cut_inMiddle_orient`), the values pass along the links
    (`cut_inMiddle_transfer`), and the outer stars are free (`cut_outer_freeAtInputs`), but the
    middle star is not: it shares `X` between its inputs, and `c(p(X))` and `c(q(Y))` are
    admissible (`cut_middle_not_freeAtInputs`). For `g₁ ≠ g₂` no family solves the links
    (`mismatch_not_linksSolvedBySubstitutions`), so freedom cannot be dropped, and no orientation
    makes every star free (`mismatch_not_free_of_oriented`). For `g₁ = g₂` the links are solved:
    for given inputs and admissible values, freedom is sufficient, not necessary.
  - **The converse of the solved tree** (`mismatch_not_singleClass`): exactly one class on a tree
    with at most one partner per ray gives one substitution per star solving its links
    (`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`), so
    for `g₁ ≠ g₂` the mismatched path is not exactly one class, as `mismatch_no_class` already
    shows by another route.

Scope: the ray-injective reconstruction of ES2022's execution. The entry calculations are under
`hMGU`; the class-counting results (`mismatch_no_diagram`, `mismatch_no_class`, the `TwoVariables`,
`Branching` and `Orientation` sections) do not need it.
-/

namespace TranscendentalSyntax.SourceStellar.MatchingExamples

/-- Unary symbols: the colour `c` (`0`), and the plain `f` (`1`), `d` (`2`), `e` (`3`),
`g` (`4`), `p` (`5`), `q` (`6`), `a` (`7`), `b` (`8`), `r` (`9`) and `s` (`10`). -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0

/-- The selection `{±c}`. -/
def Sel : Bool → Nat → Prop := fun _ f => f = 0

/-- The variable `X`. -/
def X : Term σ := .var 0

/-- A plain symbol applied to a term. -/
def sym (f : Nat) (t : Term σ) : Term σ := .app (.plain f) (fun _ => t)

/-- `±c(t)`. -/
def col (pos : Bool) (t : Term σ) : Term σ := .app (.colour pos 0 rfl) (fun _ => t)

/-! ## Stars of two rays -/

section Pairs

/-- `N` stars of two rays each: `ray i 0` and `ray i 1` at the star `i`. -/
def pairs (N : Nat) (ray : Nat → Nat → Term σ) : RawConstellation σ :=
  fun i => if i < N then some ⟨2, fun j => ray i j.val⟩ else none

variable {N : Nat} {ray : Nat → Nat → Term σ}

theorem pairs_of_lt {i : Nat} (hi : i < N) :
    pairs N ray i = some ⟨2, fun j => ray i j.val⟩ := by
  simp [pairs, hi]

/-- The ray at a star and a position. -/
def canon (N : Nat) (ray : Nat → Nat → Term σ) (i n : Nat) (hi : i < N) (hn : n < 2) :
    IndexedRay (pairs N ray) i :=
  { count := 2, star := fun j => ray i j.val, found := pairs_of_lt hi, index := ⟨n, hn⟩ }

/-- **Every ray is at a star below `N` and a position below 2.** -/
theorem ray_cases {i : Nat} (r : IndexedRay (pairs N ray) i) :
    i < N ∧ r.index.val < 2 ∧ r.value = ray i r.index.val := by
  have hi : i < N := by
    by_cases h : i < N
    · exact h
    · have hf := r.found
      simp [pairs, h] at hf
  have hc : r.count = 2 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (pairs_of_lt hi)))
  have hb : r.index.val < 2 := by omega
  exact ⟨hi, hb, IndexedRay.value_eq_of_position r (canon N ray i r.index.val hi hb) rfl⟩

/-- **Bounded support**: the stars are below `N`. -/
theorem pairs_supportBelow : (pairs N ray).SupportBelow N := by
  intro i hi
  by_cases h : i < N
  · exact h
  · simp [pairs, h] at hi

end Pairs

/-! ## Rays -/

section Rays

theorem hasVar_X {x : Nat} : X.HasVar x ↔ x = 0 :=
  ⟨fun h => h.symm, fun h => h.symm⟩

theorem hasVar_sym {f x : Nat} {t : Term σ} : (sym f t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, Nat.zero_lt_one⟩, h⟩⟩

theorem hasVar_col {p : Bool} {x : Nat} {t : Term σ} : (col p t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, Nat.zero_lt_one⟩, h⟩⟩

/-- A term whose variables are exactly `0` has the one variable `0`. -/
theorem oneVar_of {t : Term σ} (h : ∀ x, t.HasVar x ↔ x = 0) :
    t.HasVar 0 ∧ ∀ x, t.HasVar x → x = 0 :=
  ⟨(h 0).mpr rfl, fun x hx => (h x).mp hx⟩

/-- A plain symbol applied to `X` has no selected colour. -/
theorem not_selected_sym {S : Bool → Nat → Prop} (f : Nat) : ¬ HasSelectedColour S (sym f X) := by
  rintro ⟨_, h⟩
  exact h

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays coloured at their heads have opposite polarities.** -/
theorem dual_polarity {S : Bool → Nat → Prop} {p q : Bool} {t u : Term σ}
    (h : Dual S (col p t) (col q u)) : p = !q := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p 0 rfl) = some (Head.colour (!q) 0 rfl) at hh
  injection hh with hh
  injection hh with hp _

/-- **Dual rays `±c(f(t))` and `±c(f′(u))` have one plain symbol under the colour.** -/
theorem dual_symbol {S : Bool → Nat → Prop} {p q : Bool} {f f' : Nat} {t u : Term σ}
    (h : Dual S (col p (sym f t)) (col q (sym f' u))) : f = f' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hargs := eq_of_heq (Term.app.inj hθ).2
  have h0 := (Term.app.inj (congrFun hargs ⟨0, Nat.zero_lt_one⟩)).1
  change Head.plain f = Head.plain f' at h0
  injection h0

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

end Rays

/-! ## #209's regression -/

section Instantiating

/-- The rays, by star and position: `[+c(f(X)), d(X)]` and `[−c(Y), e(Y)]`, with `Y`
written `X`. -/
def rayI : Nat → Nat → Term σ
  | 0, 0 => col true (sym 1 X)
  | 0, _ => sym 2 X
  | _, 0 => col false X
  | _, _ => sym 3 X

/-- `Φ = [+c(f(X)), d(X)] + [−c(Y), e(Y)]`. -/
abbrev ΦI : RawConstellation σ := pairs 2 rayI

/-- The one link, `+c(f(X))` to `−c(Y)`, in either orientation. -/
def LinkKindI (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0)

/-- `+c(f(X))` and `−c(Y)` are dual, by `Y := f(X)`. -/
theorem dualI : Dual Sel (col true (sym 1 X)) (col false X) :=
  ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 0 then X else sym 1 X, rfl⟩

theorem dualI_canon : Dual Sel (canon 2 rayI 0 0 (by decide) (by decide)).value
    (canon 2 rayI 1 0 (by decide) (by decide)).value :=
  dualI

/-- **Two rays are dual for `{±c}` exactly when they form the link.** -/
theorem dual_iff_linkKindI {i n j m : Nat} (hl : i < 2 ∧ n < 2) (hr : j < 2 ∧ m < 2) :
    Dual Sel (rayI i n) (rayI j m) ↔ LinkKindI i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKindI; decide, fun _ => dualI⟩
    | exact ⟨fun _ => by unfold LinkKindI; decide, fun _ => dualI.symm⟩
    | exact ⟨fun h => absurd (dual_polarity h) (by decide),
        fun h => absurd h (by unfold LinkKindI; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindI; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindI; decide)⟩

/-- Dual rays of `Φ` form the link. -/
theorem linkKindI_of_dual {i j : Nat} {r : IndexedRay ΦI i} {s : IndexedRay ΦI j}
    (hd : Dual Sel r.value s.value) : LinkKindI i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := ray_cases r
  obtain ⟨hj, hm, hsv⟩ := ray_cases s
  rw [hrv, hsv] at hd
  exact (dual_iff_linkKindI ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- **Every ray has the one variable `X`.** -/
theorem instantiating_oneVariable : ΦI.OneVariable := by
  intro i r
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv]
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with h | h <;> rw [h] <;>
    exact oneVar_of fun x => by simp only [rayI, hasVar_col, hasVar_sym, hasVar_X]

/-- **The link is a matching**: `+c(f(X))` is `−c(Y)` with `f(X)` put for `Y`, after
erasing colours. -/
theorem instantiating_matchingLinked : ΦI.MatchingLinked Sel := by
  intro i j s s' hd
  refine ⟨sym 1 X, oneVar_of fun x => by simp only [hasVar_sym, hasVar_X], ?_⟩
  have hk := linkKindI_of_dual hd
  rw [(ray_cases s).2.2, (ray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂]
  · exact .inr rfl
  · exact .inl rfl

/-- **The link is not equal**: `c(f(X))` is not `c(X)`. -/
theorem instantiating_not_equalLinked : ¬ ΦI.EqualLinked Sel := by
  intro h
  have h1 := h _ _ dualI_canon
  have h2 := congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩
  cases h2

/-- **Nor a renaming**, with one variable (#209). -/
theorem instantiating_not_renamingLinked : ¬ ΦI.RenamingLinked Sel := fun h =>
  instantiating_not_equalLinked
    (RawConstellation.RenamingLinked.equalLinked instantiating_oneVariable h)

/-- The assignment: `f(X)` at the star of `−c(Y)`, `X` elsewhere. -/
def κI (i : Nat) : Term σ := if i = 1 then sym 1 X else X

/-- **The assignment solves the link**: both rays become `c(f(X))`. -/
theorem instantiating_linksSolvedBy : ΦI.LinksSolvedBy Sel κI := by
  intro i j s s' hd
  have hk := linkKindI_of_dual hd
  rw [(ray_cases s).2.2, (ray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

theorem instantiating_supportBelow : ΦI.SupportBelow 2 := pairs_supportBelow

/-- **Every ray with a colour in `{±c}` has one partner.** -/
theorem instantiating_uniquePartners : ΦI.UniquePartners Sel := by
  intro i r hsel
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  have hex : ∃ j m, j < 2 ∧ m < 2 ∧ LinkKindI i r.index.val j m := by
    have hi' : i = 0 ∨ i = 1 := by omega
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hn' with h | h
    · exact ⟨1, 0, by decide, by decide, by unfold LinkKindI; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_sym 2)
    · exact ⟨0, 0, by decide, by decide, by unfold LinkKindI; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_sym 3)
  obtain ⟨j, m, hj, hm, hk⟩ := hex
  refine ⟨j, canon 2 rayI j m hj hm, ?_, fun j' s' hd' => ?_⟩
  · rw [hv]
    exact (dual_iff_linkKindI ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk
  · have hk' := linkKindI_of_dual hd'
    change j' = j ∧ s'.index.val = m
    unfold LinkKindI at hk hk'
    omega

/-- **The class of the whole constellation**: #202's diagram of the component of
`[+c(f(X)), d(X)]`, correct by the assignment. -/
noncomputable def instantiatingClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw ΦI) Sel :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver
      (ΦI.componentDiagram 2 0 instantiating_supportBelow instantiating_uniquePartners rfl)),
    ΦI.componentDiagram_rayInjective instantiating_supportBelow instantiating_uniquePartners rfl⟩,
    ΦI.componentDiagram_saturated instantiating_supportBelow instantiating_uniquePartners rfl,
    ΦI.componentDiagram_correct_of_linksSolvedBy instantiating_supportBelow
      instantiating_uniquePartners instantiating_oneVariable instantiating_linksSolvedBy rfl⟩

/-- The diagram of `instantiatingClass`. -/
noncomputable abbrev instantiatingDiagram : DiagramOver (quotientOfRaw ΦI) Sel :=
  presentedDiagramOver
    (ΦI.componentDiagram 2 0 instantiating_supportBelow instantiating_uniquePartners rfl)

theorem instantiating_zero_mem : 0 ∈ ΦI.component Sel 2 0 :=
  ΦI.self_mem_component instantiating_supportBelow rfl

theorem instantiating_one_mem : 1 ∈ ΦI.component Sel 2 0 :=
  ΦI.mem_component_of_linked instantiating_supportBelow instantiating_zero_mem
    ⟨_, _, dualI_canon⟩

/-- The vertices of `[+c(f(X)), d(X)]` and `[−c(Y), e(Y)]`. -/
noncomputable abbrev u0 : Fin (ΦI.component Sel 2 0).length :=
  ΦI.componentVertex 2 0 instantiating_zero_mem
noncomputable abbrev u1 : Fin (ΦI.component Sel 2 0).length :=
  ΦI.componentVertex 2 0 instantiating_one_mem

theorem label_u0 : instantiatingDiagram.diagram.presentation.map.vertex u0 = 0 :=
  ΦI.componentVertex_label instantiating_zero_mem

theorem label_u1 : instantiatingDiagram.diagram.presentation.map.vertex u1 = 1 :=
  ΦI.componentVertex_label instantiating_one_mem

theorem u0_ne_u1 : u0 ≠ u1 := by
  intro h
  have h' := congrArg instantiatingDiagram.diagram.presentation.map.vertex h
  rw [label_u0, label_u1] at h'
  exact absurd h' (by decide)

theorem eq_u0 {v : Fin (ΦI.component Sel 2 0).length}
    (h : instantiatingDiagram.diagram.presentation.map.vertex v = 0) : v = u0 :=
  ΦI.component_vertex_inj (h.trans label_u0.symm)

theorem eq_u1 {v : Fin (ΦI.component Sel 2 0).length}
    (h : instantiatingDiagram.diagram.presentation.map.vertex v = 1) : v = u1 :=
  ΦI.component_vertex_inj (h.trans label_u1.symm)

/-- The rays with no colour in `{±c}` are `d(X)` and `e(Y)`. -/
private theorem instantiating_unselected {i : Nat} (r : IndexedRay ΦI i)
    (h : ¬ HasSelectedColour Sel r.value) :
    (i = 0 ∧ r.index.val = 1) ∨ (i = 1 ∧ r.index.val = 1) := by
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv] at h
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with h' | h' <;> rw [h'] at h
  · exact absurd (Or.inl rfl) h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl rfl) h
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the diagram is free exactly when it is `d(X)` or `e(Y)`.** -/
theorem instantiating_freePort_iff (p : RayPort instantiatingDiagram.graph) :
    FreePort instantiatingDiagram p ↔
      (p.vertex = u0 ∧ p.position = 1) ∨ (p.vertex = u1 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := instantiatingDiagram.rawRayAtAvailablePort p hp.1
    have hsel := (ΦI.componentDiagram_freePort_iff instantiating_supportBelow
      instantiating_uniquePartners rfl p r hr).mp hp
    rcases instantiating_unselected r hsel with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · exact .inl ⟨eq_u0 hi, hr ▸ hn⟩
    · exact .inr ⟨eq_u1 hi, hr ▸ hn⟩
  · rintro (⟨hv, hpos⟩ | ⟨hv, hpos⟩)
    · obtain ⟨w, k⟩ := p
      change w = u0 at hv
      change k = 1 at hpos
      subst hv hpos
      exact (ΦI.componentDiagram_freePort_iff instantiating_supportBelow
        instantiating_uniquePartners rfl ⟨u0, 1⟩
        ((canon 2 rayI 0 1 (by decide) (by decide)).castOcc label_u0.symm) rfl).mpr
        (not_selected_sym 2)
    · obtain ⟨w, k⟩ := p
      change w = u1 at hv
      change k = 1 at hpos
      subst hv hpos
      exact (ΦI.componentDiagram_freePort_iff instantiating_supportBelow
        instantiating_uniquePartners rfl ⟨u1, 1⟩
        ((canon 2 rayI 1 1 (by decide) (by decide)).castOcc label_u1.symm) rfl).mpr
        (not_selected_sym 3)

/-- The free port `d(X)`. -/
noncomputable def portD : {p : RayPort instantiatingDiagram.graph //
    FreePort instantiatingDiagram p} :=
  ⟨⟨u0, 1⟩, (instantiating_freePort_iff _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `e(Y)`. -/
noncomputable def portE : {p : RayPort instantiatingDiagram.graph //
    FreePort instantiatingDiagram p} :=
  ⟨⟨u1, 1⟩, (instantiating_freePort_iff _).mpr (.inr ⟨rfl, rfl⟩)⟩

open Classical in
/-- The free ports of the diagram, `d(X)` first. -/
noncomputable def instantiatingOrder :
    IndexBijection (Fin 2) {p : RayPort instantiatingDiagram.graph //
      FreePort instantiatingDiagram p} where
  forward j := if j.val = 0 then portD else portE
  backward p := if p.val.vertex = u0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm u0_ne_u1)
  rightInv p := by
    rcases (instantiating_freePort_iff p.val).mp p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · have hb : (if p.val.vertex = u0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hv h
      show (if (if p.val.vertex = u0 then (0 : Fin 2) else 1).val = 0 then portD else portE) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = u0 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl
    · have hne : p.val.vertex ≠ u0 := hv ▸ Ne.symm u0_ne_u1
      have hb : (if p.val.vertex = u0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = u0 then (0 : Fin 2) else 1).val = 0 then portD else portE) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = u1 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl

/-- The free rays are `d(X)` and `e(Y)`, written with `X`. -/
theorem instantiating_freeRayValue_d : instantiatingDiagram.freeRayValue portD = sym 2 X :=
  instantiatingDiagram.freeRayValue_eq portD
    ((canon 2 rayI 0 1 (by decide) (by decide)).castOcc label_u0.symm) rfl

theorem instantiating_freeRayValue_e : instantiatingDiagram.freeRayValue portE = sym 3 X :=
  instantiatingDiagram.freeRayValue_eq portE
    ((canon 2 rayI 1 1 (by decide) (by decide)).castOcc label_u1.symm) rfl

/-- The star `[d(X), e(f(X))]`. -/
def starDEf : Star σ 2 := fun j => if j.val = 0 then sym 2 X else sym 3 (sym 1 X)

/-- **The entry of the whole constellation is `[d(X), e(f(X))]`**: the free rays, with
`f(X)` put for the variable of `e(Y)`. -/
theorem instantiating_entry
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU instantiatingClass = Quotient.mk _ ⟨2, starDEf⟩ := by
  refine rayInjectiveExecution_linksSolvedBy_eq hMGU instantiatingDiagram rfl
    instantiating_oneVariable _
    (RawConstellation.LinksSolvedBy.diagram (δ := instantiatingDiagram)
      instantiating_linksSolvedBy) u0 (by
        show κI (instantiatingDiagram.diagram.presentation.map.vertex u0) = X
        rw [label_u0]
        rfl) starDEf instantiatingOrder fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · show Term.subst (fun _ => κI (instantiatingDiagram.diagram.presentation.map.vertex u0))
        (instantiatingDiagram.freeRayValue portD) = sym 2 X
    rw [label_u0, instantiating_freeRayValue_d]
    rfl
  · show Term.subst (fun _ => κI (instantiatingDiagram.diagram.presentation.map.vertex u1))
        (instantiatingDiagram.freeRayValue portE) = sym 3 (sym 1 X)
    rw [label_u1, instantiating_freeRayValue_e]
    rfl

/-- `[d(X), e(f(X))]` is not a variant of a star of `d` and `e` applied to variables. -/
private theorem starDEf_ne {b : Star σ 2}
    (hb : ∀ j, ∃ y, b j = sym 2 (.var y) ∨ b j = sym 3 (.var y)) :
    (Quotient.mk _ ⟨2, starDEf⟩ : UnorderedAlphaStar σ) ≠ Quotient.mk _ ⟨2, b⟩ := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h1 : Term.rename ρ.forward (starDEf 1) = b (π.forward 1) := hρ 1
  obtain ⟨y, hy | hy⟩ := hb (π.forward 1)
  · rw [hy] at h1
    have hh := (Term.app.inj h1).1
    change Head.plain 3 = Head.plain 2 at hh
    injection hh with hh
    exact absurd hh (by decide)
  · rw [hy] at h1
    have h0 := congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩
    cases h0

/-- **The entry is not the star of the free rays**, `[d(X), e(X)]`: the conclusion of
#209's lemma fails here. -/
theorem instantiating_entry_ne_freeRays
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU instantiatingClass ≠ Quotient.mk _
      ⟨2, fun j => instantiatingDiagram.freeRayValue (instantiatingOrder.forward j)⟩ := by
  rw [instantiating_entry]
  refine starDEf_ne fun j => ⟨0, ?_⟩
  rcases fin_two_cases j with rfl | rfl
  · exact .inl instantiating_freeRayValue_d
  · exact .inr instantiating_freeRayValue_e

/-- The star `[d(X), e(Y)]`. -/
def starDY : Star σ 2 := fun j => if j.val = 0 then sym 2 X else sym 3 (.var 1)

/-- **Nor `[d(X), e(Y)]`**, the free rays with their variables kept apart. -/
theorem instantiating_entry_ne_separate
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU instantiatingClass ≠ Quotient.mk _ ⟨2, starDY⟩ := by
  rw [instantiating_entry]
  refine starDEf_ne fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact ⟨0, .inl rfl⟩
  · exact ⟨1, .inr rfl⟩

end Instantiating

/-! ## A cut star -/

section CutStar

/-- The rays, by star and position: `[a(X), +c(p(g₁(X)))]`, `[−c(p(X)), −c(q(X))]` and
`[+c(q(g₂(X))), b(X)]`, for plain symbols `g₁` and `g₂`. -/
def rayK (g₁ g₂ : Nat) : Nat → Nat → Term σ
  | 0, 0 => sym 7 X
  | 0, _ => col true (sym 5 (sym g₁ X))
  | 1, 0 => col false (sym 5 X)
  | 1, _ => col false (sym 6 X)
  | _, 0 => col true (sym 6 (sym g₂ X))
  | _, _ => sym 8 X

/-- `Φ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(X))] + [+c(q(g₂(X))), b(X)]`. -/
abbrev ΦK (g₁ g₂ : Nat) : RawConstellation σ := pairs 3 (rayK g₁ g₂)

/-- The two links, `+c(p(g₁(X)))` to `−c(p(X))` and `−c(q(X))` to `+c(q(g₂(X)))`, in
either orientation. -/
def LinkKindK (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 1 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 1) ∨
    (i = 1 ∧ n = 1 ∧ j = 2 ∧ m = 0) ∨ (i = 2 ∧ n = 0 ∧ j = 1 ∧ m = 1)

variable {g₁ g₂ : Nat}

/-- `+c(p(g₁(X)))` and `−c(p(X))` are dual, by putting `g₁(X)` for the second `X`. -/
theorem dualKp : Dual Sel (col true (sym 5 (sym g₁ X))) (col false (sym 5 X)) :=
  ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 0 then X else sym g₁ X, rfl⟩

/-- `−c(q(X))` and `+c(q(g₂(X)))` are dual, by putting `g₂(X)` for the first `X`. -/
theorem dualKq : Dual Sel (col false (sym 6 X)) (col true (sym 6 (sym g₂ X))) :=
  ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 0 then sym g₂ X else X, rfl⟩

theorem dualKp_canon : Dual Sel (canon 3 (rayK g₁ g₂) 0 1 (by decide) (by decide)).value
    (canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide)).value :=
  dualKp

theorem dualKq_canon : Dual Sel (canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide)).value
    (canon 3 (rayK g₁ g₂) 2 0 (by decide) (by decide)).value :=
  dualKq

/-- **Two rays are dual for `{±c}` exactly when they form one of the two links.** -/
theorem dual_iff_linkKindK {i n j m : Nat} (hl : i < 3 ∧ n < 2) (hr : j < 3 ∧ m < 2) :
    Dual Sel (rayK g₁ g₂ i n) (rayK g₁ g₂ j m) ↔ LinkKindK i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKp⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKp.symm⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKq⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKq.symm⟩
    | exact ⟨fun h => absurd (dual_polarity h) (by decide),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd (dual_symbol h) (by decide),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindK; decide)⟩

/-- Dual rays of `Φ` form a link. -/
theorem linkKindK_of_dual {i j : Nat} {r : IndexedRay (ΦK g₁ g₂) i}
    {s : IndexedRay (ΦK g₁ g₂) j} (hd : Dual Sel r.value s.value) :
    LinkKindK i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := ray_cases r
  obtain ⟨hj, hm, hsv⟩ := ray_cases s
  rw [hrv, hsv] at hd
  exact (dual_iff_linkKindK ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- **Every ray has the one variable `X`.** -/
theorem cut_oneVariable : (ΦK g₁ g₂).OneVariable := by
  intro i r
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with h | h <;> rw [h] <;>
    exact oneVar_of fun x => by simp only [rayK, hasVar_col, hasVar_sym, hasVar_X]

/-- **The links are matchings**: `+c(p(g₁(X)))` is `−c(p(X))` with `g₁(X)` put for `X`,
and `+c(q(g₂(X)))` is `−c(q(X))` with `g₂(X)` put for `X`, after erasing colours. -/
theorem cut_matchingLinked : (ΦK g₁ g₂).MatchingLinked Sel := by
  intro i j s s' hd
  have hk := linkKindK_of_dual hd
  rw [(ray_cases s).2.2, (ray_cases s').2.2]
  have hvar : ∀ g : Nat, (sym g X).HasVar 0 ∧ ∀ x, (sym g X).HasVar x → x = 0 := fun _ =>
    oneVar_of fun x => by simp only [hasVar_sym, hasVar_X]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂]
  · exact ⟨sym g₁ X, hvar g₁, .inr rfl⟩
  · exact ⟨sym g₁ X, hvar g₁, .inl rfl⟩
  · exact ⟨sym g₂ X, hvar g₂, .inl rfl⟩
  · exact ⟨sym g₂ X, hvar g₂, .inr rfl⟩

theorem cut_supportBelow : (ΦK g₁ g₂).SupportBelow 3 := pairs_supportBelow

/-- **Every ray with a colour in `{±c}` has one partner.** -/
theorem cut_uniquePartners : (ΦK g₁ g₂).UniquePartners Sel := by
  intro i r hsel
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  have hex : ∃ j m, j < 3 ∧ m < 2 ∧ LinkKindK i r.index.val j m := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hn' with h | h
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_sym 7)
    · exact ⟨1, 0, by decide, by decide, by unfold LinkKindK; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold LinkKindK; omega⟩
    · exact ⟨2, 0, by decide, by decide, by unfold LinkKindK; omega⟩
    · exact ⟨1, 1, by decide, by decide, by unfold LinkKindK; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_sym 8)
  obtain ⟨j, m, hj, hm, hk⟩ := hex
  refine ⟨j, canon 3 (rayK g₁ g₂) j m hj hm, ?_, fun j' s' hd' => ?_⟩
  · rw [hv]
    exact (dual_iff_linkKindK ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk
  · have hk' := linkKindK_of_dual hd'
    change j' = j ∧ s'.index.val = m
    unfold LinkKindK at hk hk'
    omega

/-- At a star of `Φ`, the rays with a colour in `{±c}` are at the position `k`. -/
private theorem cut_atMostOne {i k : Nat} (hk : ∀ r : IndexedRay (ΦK g₁ g₂) i,
      HasSelectedColour Sel r.value → r.index.val = k) :
    (ΦK g₁ g₂).AtMostOneSelected Sel i :=
  fun r s hr hs => (hk r hr).trans (hk s hs).symm

/-- **The dependency graph is acyclic**, so every component is a tree: each link has an
end at `[a(X), +c(p(g₁(X)))]` or `[+c(q(g₂(X))), b(X)]`, which have one ray for `{±c}`
(#207's criterion). -/
theorem cut_dependencyAcyclic : DependencyAcyclic (ΦK g₁ g₂) Sel := by
  have zero : (ΦK g₁ g₂).AtMostOneSelected Sel 0 := cut_atMostOne (k := 1) fun r hr => by
    obtain ⟨-, hn, hv⟩ := ray_cases r
    rw [hv] at hr
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hn' with h | h
    · rw [h] at hr
      exact absurd hr (not_selected_sym 7)
    · exact h
  have two : (ΦK g₁ g₂).AtMostOneSelected Sel 2 := cut_atMostOne (k := 0) fun r hr => by
    obtain ⟨-, hn, hv⟩ := ray_cases r
    rw [hv] at hr
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hn' with h | h
    · exact h
    · rw [h] at hr
      exact absurd hr (not_selected_sym 8)
  refine RawConstellation.UniquePartners.dependencyAcyclic cut_uniquePartners fun d => ?_
  have hk := linkKindK_of_dual d.dual
  unfold LinkKindK at hk
  rcases hk with ⟨h, -, -, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -, -, -⟩
  · exact .inl (h ▸ zero)
  · exact .inr (h ▸ zero)
  · exact .inr (h ▸ two)
  · exact .inl (h ▸ two)

/-- **Every component is a tree** (#207). -/
theorem cut_treeComponent (N o : Nat) : (ΦK g₁ g₂).TreeComponent Sel N o :=
  DependencyAcyclic.treeComponent cut_dependencyAcyclic N o

/-- **Every ray of the middle star is linkable.** -/
theorem cut_linkable {i : Nat} (s : IndexedRay (ΦK g₁ g₂) i) (hi : i = 1) :
    ∃ (j : Nat) (s' : IndexedRay (ΦK g₁ g₂) j), Dual Sel s.value s'.value := by
  subst hi
  obtain ⟨-, hn, hv⟩ := ray_cases s
  rw [hv]
  have hn' : s.index.val = 0 ∨ s.index.val = 1 := by omega
  rcases hn' with h | h <;> rw [h]
  · exact ⟨0, _, (dualKp_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  · exact ⟨2, _, dualKq_canon (g₁ := g₁) (g₂ := g₂)⟩

/-- **With two different symbols, no assignment solves the links**, although they are
matchings (`cut_matchingLinked`) and the component is a tree (`cut_treeComponent`):
the middle star's variable would be both `g₁(X)` and `g₂(X′)`. So matching links on a
tree need not propagate without conflict: here both matchings instantiate the middle
star, from its two sides. -/
theorem mismatch_not_linksSolvedBy (hg : g₁ ≠ g₂) (κ : Nat → Term σ) :
    ¬ (ΦK g₁ g₂).LinksSolvedBy Sel κ := by
  intro h
  have h1 := h _ _ dualKp_canon
  have h2 := h _ _ dualKq_canon
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e2 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have hh := (Term.app.inj (e1.trans e2)).1
  change Head.plain g₁ = Head.plain g₂ at hh
  injection hh with hh
  exact hg hh

/-- The path `[a(X), +c(p(g₁(X)))] → [−c(p(X)), −c(q(X))] → [+c(q(g₂(X))), b(X)]` of the two
links. -/
def mismatchPath (g₁ g₂ : Nat) : LinkPath (ΦK g₁ g₂) Sel where
  len := 2
  star := fun k => k
  out := fun _ => 1
  inn := fun _ => 0
  outVal := fun k => rayK g₁ g₂ k 1
  inVal := fun k => rayK g₁ g₂ k 0
  out_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (canon 3 (rayK g₁ g₂) 0 1 (by decide) (by decide)).rayRef_eq
    · exact (canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide)).rayRef_eq
  in_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide)).rayRef_eq
    · exact (canon 3 (rayK g₁ g₂) 2 0 (by decide) (by decide)).rayRef_eq
  dual := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact dualKp
    · exact dualKq

/-- **The path is jointly inconsistent for `g₁ ≠ g₂`**: the middle variable would be `g₁(x₀)` and
`g₂(x₂)` (`mismatch_not_linksSolvedBy`'s argument, at path positions). -/
theorem mismatchPath_not_solvable (hg : g₁ ≠ g₂) : ¬ (mismatchPath g₁ g₂).Solvable := by
  rintro ⟨x, h⟩
  have h1 := h 0 (show 0 < 2 by decide)
  have h2 := h 1 (show 1 < 2 by decide)
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e2 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have hh := (Term.app.inj (e1.trans e2)).1
  change Head.plain g₁ = Head.plain g₂ at hh
  injection hh with hh
  exact hg hh

/-- **Every star reaches the first star of the path** through links. -/
theorem mismatch_reach (o : (ΦK g₁ g₂).Occurrence) : (ΦK g₁ g₂).LinkReach Sel o.val 0 := by
  obtain ⟨o, ho⟩ := o
  have hlt : o < 3 := pairs_supportBelow o ho
  have l10 : (ΦK g₁ g₂).Linked Sel 1 0 :=
    ⟨canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide),
      canon 3 (rayK g₁ g₂) 0 1 (by decide) (by decide), (dualKp_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  have l21 : (ΦK g₁ g₂).Linked Sel 2 1 :=
    ⟨canon 3 (rayK g₁ g₂) 2 0 (by decide) (by decide),
      canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide), (dualKq_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  obtain rfl | rfl | rfl : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  · exact .refl
  · exact .tail .refl l10
  · exact .tail (.tail .refl l21) l10

/-- **With two different symbols there is no correct saturated diagram at all** (zero classes), although the
dependency graph is acyclic (`cut_dependencyAcyclic`), every ray has the one variable `0`
(`cut_oneVariable`), every linked ray has one partner (`cut_uniquePartners`), and every link is a
matching (`cut_matchingLinked`), so pairwise unifiable. The two links are jointly inconsistent
(`mismatchPath_not_solvable`), and `LinkPath.not_singleClass`, which needs no tree, turns that
into the absence of any diagram (`LinkPath.no_class`); `mismatch_not_linksSolvedBy` only rules out a solving assignment.
So a tree does not give one class: `singleClass_of_solvedTree`'s solving assignment cannot be
dropped. Counting classes, on the library's ray-injective execution. -/
theorem mismatch_no_diagram (hg : g₁ ≠ g₂) :
    ∀ _D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ΦK g₁ g₂)) Sel, False :=
  (mismatchPath g₁ g₂).no_class cut_oneVariable cut_uniquePartners.atMostOnePartner
    mismatch_reach (mismatchPath_not_solvable hg)

/-- **Its counting-classes corollaries**: not one class, finitely many (zero, by
`mismatch_no_diagram`) classes, and the dependency graph acyclic. -/
theorem mismatch_no_class (hg : g₁ ≠ g₂) :
    ¬ (ΦK g₁ g₂).SingleClass Sel ∧ (ΦK g₁ g₂).FiniteClasses Sel ∧
      DependencyAcyclic (ΦK g₁ g₂) Sel :=
  have h := (mismatchPath g₁ g₂).not_singleClass cut_oneVariable
    cut_uniquePartners.atMostOnePartner mismatch_reach (mismatchPath_not_solvable hg)
  ⟨h.1, h.2, cut_dependencyAcyclic⟩

/-- **With one symbol `g` on both sides, the links pass through the cut star**, the
star `1`: they match its rays `−c(p(X))` and `−c(q(X))` against `+c(p(g(X)))` and
`+c(q(g(X)))`, which put `g(X)` for its variable from both sides. -/
theorem cutStar_cutMatched (g : Nat) :
    (ΦK g g).CutMatched Sel (fun i => i = 1) (fun _ => sym g X) where
  not_both s s' hd hi hj := by
    have hk := linkKindK_of_dual hd
    unfold LinkKindK at hk
    omega
  equal s s' hd hi hj := by
    have hk := linkKindK_of_dual hd
    unfold LinkKindK at hk
    omega
  matching s s' hd hi hj := by
    have hk := linkKindK_of_dual hd
    rw [(ray_cases s).2.2, (ray_cases s').2.2]
    rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
        ⟨rfl, h₁, rfl, h₂⟩
    · rw [h₁, h₂]
      rfl
    · exact absurd rfl hi
    · exact absurd rfl hi
    · rw [h₁, h₂]
      rfl

/-- **The links are not equal**: `c(p(g(X)))` is not `c(p(X))`. -/
theorem cutStar_not_equalLinked (g : Nat) : ¬ (ΦK g g).EqualLinked Sel := by
  intro h
  have h1 := h _ _ dualKp_canon
  have h2 := congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩
  have h3 := congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩
  cases h3

/-- **Every entry is the star of the free rays of its class**, presented on `Φ`, since
every ray of the cut star is linkable. -/
theorem cutStar_entries (g : Nat)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ΦK g g)) Sel) :
    rayInjectiveExecution hMGU D = Quotient.mk _ (presentedDiagramOver D.onRaw).freeRayStar :=
  rayInjectiveExecution_cutMatched_onRaw hMGU cut_oneVariable (cutStar_cutMatched g)
    (fun s hi => cut_linkable s hi) D

/-- **The class of the whole constellation**, with `g` the symbol `4`: #202's diagram of
the component of `[a(X), +c(p(g(X)))]`, correct by the cut star's terms. -/
noncomputable def cutStarClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ΦK 4 4)) Sel :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver
      ((ΦK 4 4).componentDiagram 3 0 cut_supportBelow cut_uniquePartners rfl)),
    (ΦK 4 4).componentDiagram_rayInjective cut_supportBelow cut_uniquePartners rfl⟩,
    (ΦK 4 4).componentDiagram_saturated cut_supportBelow cut_uniquePartners rfl,
    (ΦK 4 4).componentDiagram_correct_of_linksSolvedBy cut_supportBelow cut_uniquePartners
      cut_oneVariable ((cutStar_cutMatched 4).linksSolvedBy cut_oneVariable) rfl⟩

/-- The diagram of `cutStarClass`. -/
noncomputable abbrev cutStarDiagram : DiagramOver (quotientOfRaw (ΦK 4 4)) Sel :=
  presentedDiagramOver ((ΦK 4 4).componentDiagram 3 0 cut_supportBelow cut_uniquePartners rfl)

theorem cutStar_zero_mem : 0 ∈ (ΦK 4 4).component Sel 3 0 :=
  (ΦK 4 4).self_mem_component cut_supportBelow rfl

theorem cutStar_one_mem : 1 ∈ (ΦK 4 4).component Sel 3 0 :=
  (ΦK 4 4).mem_component_of_linked cut_supportBelow cutStar_zero_mem ⟨_, _, dualKp_canon⟩

theorem cutStar_two_mem : 2 ∈ (ΦK 4 4).component Sel 3 0 :=
  (ΦK 4 4).mem_component_of_linked cut_supportBelow cutStar_one_mem ⟨_, _, dualKq_canon⟩

/-- The vertices of `[a(X), +c(p(g(X)))]` and `[+c(q(g(X))), b(X)]`. -/
noncomputable abbrev w0 : Fin ((ΦK 4 4).component Sel 3 0).length :=
  (ΦK 4 4).componentVertex 3 0 cutStar_zero_mem
noncomputable abbrev w2 : Fin ((ΦK 4 4).component Sel 3 0).length :=
  (ΦK 4 4).componentVertex 3 0 cutStar_two_mem

theorem label_w0 : cutStarDiagram.diagram.presentation.map.vertex w0 = 0 :=
  (ΦK 4 4).componentVertex_label cutStar_zero_mem

theorem label_w2 : cutStarDiagram.diagram.presentation.map.vertex w2 = 2 :=
  (ΦK 4 4).componentVertex_label cutStar_two_mem

theorem w0_ne_w2 : w0 ≠ w2 := by
  intro h
  have h' := congrArg cutStarDiagram.diagram.presentation.map.vertex h
  rw [label_w0, label_w2] at h'
  exact absurd h' (by decide)

theorem eq_w0 {v : Fin ((ΦK 4 4).component Sel 3 0).length}
    (h : cutStarDiagram.diagram.presentation.map.vertex v = 0) : v = w0 :=
  (ΦK 4 4).component_vertex_inj (h.trans label_w0.symm)

theorem eq_w2 {v : Fin ((ΦK 4 4).component Sel 3 0).length}
    (h : cutStarDiagram.diagram.presentation.map.vertex v = 2) : v = w2 :=
  (ΦK 4 4).component_vertex_inj (h.trans label_w2.symm)

/-- The rays with no colour in `{±c}` are `a(X)` and `b(X)`. -/
private theorem cutStar_unselected {i : Nat} (r : IndexedRay (ΦK 4 4) i)
    (h : ¬ HasSelectedColour Sel r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 2 ∧ r.index.val = 1) := by
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv] at h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with h' | h' <;> rw [h'] at h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the diagram is free exactly when it is `a(X)` or `b(X)`.** -/
theorem cutStar_freePort_iff (p : RayPort cutStarDiagram.graph) :
    FreePort cutStarDiagram p ↔
      (p.vertex = w0 ∧ p.position = 0) ∨ (p.vertex = w2 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := cutStarDiagram.rawRayAtAvailablePort p hp.1
    have hsel := ((ΦK 4 4).componentDiagram_freePort_iff cut_supportBelow
      cut_uniquePartners rfl p r hr).mp hp
    rcases cutStar_unselected r hsel with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · exact .inl ⟨eq_w0 hi, hr ▸ hn⟩
    · exact .inr ⟨eq_w2 hi, hr ▸ hn⟩
  · rintro (⟨hv, hpos⟩ | ⟨hv, hpos⟩)
    · obtain ⟨w, k⟩ := p
      change w = w0 at hv
      change k = 0 at hpos
      subst hv hpos
      exact ((ΦK 4 4).componentDiagram_freePort_iff cut_supportBelow cut_uniquePartners rfl
        ⟨w0, 0⟩ ((canon 3 (rayK 4 4) 0 0 (by decide) (by decide)).castOcc label_w0.symm) rfl).mpr
        (not_selected_sym 7)
    · obtain ⟨w, k⟩ := p
      change w = w2 at hv
      change k = 1 at hpos
      subst hv hpos
      exact ((ΦK 4 4).componentDiagram_freePort_iff cut_supportBelow cut_uniquePartners rfl
        ⟨w2, 1⟩ ((canon 3 (rayK 4 4) 2 1 (by decide) (by decide)).castOcc label_w2.symm) rfl).mpr
        (not_selected_sym 8)

/-- The free port `a(X)`. -/
noncomputable def portA :
    {p : RayPort cutStarDiagram.graph // FreePort cutStarDiagram p} :=
  ⟨⟨w0, 0⟩, (cutStar_freePort_iff _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `b(X)`. -/
noncomputable def portB :
    {p : RayPort cutStarDiagram.graph // FreePort cutStarDiagram p} :=
  ⟨⟨w2, 1⟩, (cutStar_freePort_iff _).mpr (.inr ⟨rfl, rfl⟩)⟩

open Classical in
/-- The free ports of the diagram, `a(X)` first. -/
noncomputable def cutStarOrder :
    IndexBijection (Fin 2)
      {p : RayPort cutStarDiagram.graph // FreePort cutStarDiagram p} where
  forward j := if j.val = 0 then portA else portB
  backward p := if p.val.vertex = w0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm w0_ne_w2)
  rightInv p := by
    rcases (cutStar_freePort_iff p.val).mp p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · have hb : (if p.val.vertex = w0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hv h
      show (if (if p.val.vertex = w0 then (0 : Fin 2) else 1).val = 0 then portA else portB) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = w0 at hv
      change k = 0 at hpos
      subst hv hpos
      rfl
    · have hne : p.val.vertex ≠ w0 := hv ▸ Ne.symm w0_ne_w2
      have hb : (if p.val.vertex = w0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = w0 then (0 : Fin 2) else 1).val = 0 then portA else portB) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = w2 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl

/-- **No free ray is at the cut star.** -/
theorem cutStar_free_not_cut
    (p : {p : RayPort cutStarDiagram.graph // FreePort cutStarDiagram p}) :
    ¬ (fun i => i = 1) (cutStarDiagram.diagram.presentation.map.vertex p.val.vertex) := by
  rcases (cutStar_freePort_iff p.val).mp p.property with ⟨hv, -⟩ | ⟨hv, -⟩
  · show ¬ cutStarDiagram.diagram.presentation.map.vertex p.val.vertex = 1
    rw [hv, label_w0]
    decide
  · show ¬ cutStarDiagram.diagram.presentation.map.vertex p.val.vertex = 1
    rw [hv, label_w2]
    decide

/-- The star `[a(X), b(X)]`. -/
def starAB : Star σ 2 := fun j => if j.val = 0 then sym 7 X else sym 8 X

/-- **The entry of the whole constellation is `[a(X), b(X)]`**: its free rays, unchanged,
by the cut-star theorem. -/
theorem cutStar_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU cutStarClass = Quotient.mk _ ⟨2, starAB⟩ := by
  rw [rayInjectiveExecution_cutMatched hMGU cutStarDiagram rfl cut_oneVariable
    (cutStar_cutMatched 4) cutStar_free_not_cut cutStarOrder]
  refine congrArg (fun t : Star σ 2 => (Quotient.mk _ ⟨2, t⟩ : UnorderedAlphaStar σ))
    (funext fun j => ?_)
  rcases fin_two_cases j with rfl | rfl
  · exact cutStarDiagram.freeRayValue_eq portA
      ((canon 3 (rayK 4 4) 0 0 (by decide) (by decide)).castOcc label_w0.symm) rfl
  · exact cutStarDiagram.freeRayValue_eq portB
      ((canon 3 (rayK 4 4) 2 1 (by decide) (by decide)).castOcc label_w2.symm) rfl

end CutStar

/-! ## Two variables in the middle star -/

section TwoVariables

/-- The variable `Y`. -/
def Y : Term σ := .var 1

/-- The rays, by star and position: `[a(X), +c(p(g₁(X)))]`, `[−c(p(X)), −c(q(Y))]` and
`[+c(q(g₂(X))), b(X)]`: the mismatched path of `ΦK` with the middle star's second ray on its own
variable `Y`. -/
def rayY (g₁ g₂ : Nat) : Nat → Nat → Term σ
  | 0, 0 => sym 7 X
  | 0, _ => col true (sym 5 (sym g₁ X))
  | 1, 0 => col false (sym 5 X)
  | 1, _ => col false (sym 6 Y)
  | _, 0 => col true (sym 6 (sym g₂ X))
  | _, _ => sym 8 X

/-- `Φ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(Y))] + [+c(q(g₂(X))), b(X)]`. -/
abbrev ΦY (g₁ g₂ : Nat) : RawConstellation σ := pairs 3 (rayY g₁ g₂)

variable {g₁ g₂ : Nat}

/-- `−c(q(Y))` and `+c(q(g₂(X)))` are dual, by putting `g₂(X)` for `Y`. -/
theorem dualYq : Dual Sel (col false (sym 6 Y)) (col true (sym 6 (sym g₂ X))) :=
  ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 2 then sym g₂ (.var 1) else .var x, rfl⟩

theorem dualYp_canon : Dual Sel (canon 3 (rayY g₁ g₂) 0 1 (by decide) (by decide)).value
    (canon 3 (rayY g₁ g₂) 1 0 (by decide) (by decide)).value :=
  dualKp

theorem dualYq_canon : Dual Sel (canon 3 (rayY g₁ g₂) 1 1 (by decide) (by decide)).value
    (canon 3 (rayY g₁ g₂) 2 0 (by decide) (by decide)).value :=
  dualYq

/-- **Two rays are dual for `{±c}` exactly when they form one of the two links**, as in `ΦK`. -/
theorem dual_iff_linkKindY {i n j m : Nat} (hl : i < 3 ∧ n < 2) (hr : j < 3 ∧ m < 2) :
    Dual Sel (rayY g₁ g₂ i n) (rayY g₁ g₂ j m) ↔ LinkKindK i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKp⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualKp.symm⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualYq⟩
    | exact ⟨fun _ => by unfold LinkKindK; decide, fun _ => dualYq.symm⟩
    | exact ⟨fun h => absurd (dual_polarity h) (by decide),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd (dual_symbol h) (by decide),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindK; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindK; decide)⟩

/-- Dual rays of `Φ` form a link. -/
theorem linkKindY_of_dual {i j : Nat} {r : IndexedRay (ΦY g₁ g₂) i}
    {s : IndexedRay (ΦY g₁ g₂) j} (hd : Dual Sel r.value s.value) :
    LinkKindK i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := ray_cases r
  obtain ⟨hj, hm, hsv⟩ := ray_cases s
  rw [hrv, hsv] at hd
  exact (dual_iff_linkKindY ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- Linked references of `Φ` form a link. -/
theorem linkKindY_of_linkedRefs {i p j q : Nat} (h : (ΦY g₁ g₂).LinkedRefs Sel (i, p) (j, q)) :
    LinkKindK i p j q := by
  obtain ⟨v, w, hv, hw, hd⟩ := h
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hw
  have k := linkKindY_of_dual hd
  rw [hr, hs] at k
  exact k

/-- **The middle star's second ray has the variable `Y`**, so the rays do not have one variable,
and `singleClass_of_solvedTree` does not apply. -/
theorem twoVariables_not_oneVariable : ¬ (ΦY g₁ g₂).OneVariable := fun h =>
  absurd ((h (canon 3 (rayY g₁ g₂) 1 1 (by decide) (by decide))).2 1
    (hasVar_col.mpr (hasVar_sym.mpr rfl))) (by decide)

/-- **No term per star solves the links for `g₁ ≠ g₂`**: one term put for both `X` and `Y` of the
middle star would be both `g₁(X)` and `g₂(X′)` (`mismatch_not_linksSolvedBy`'s argument). -/
theorem twoVariables_not_linksSolvedBy (hg : g₁ ≠ g₂) (κ : Nat → Term σ) :
    ¬ (ΦY g₁ g₂).LinksSolvedBy Sel κ := by
  intro h
  have h1 := h _ _ dualYp_canon
  have h2 := h _ _ dualYq_canon
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e2 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have hh := (Term.app.inj (e1.trans e2)).1
  change Head.plain g₁ = Head.plain g₂ at hh
  injection hh with hh
  exact hg hh

/-- One substitution per star: `X ↦ g₁(X)` and `Y ↦ g₂(X)` at the middle star, the identity
elsewhere. -/
def substY (g₁ g₂ : Nat) : Nat → Nat → Term σ :=
  fun i => if i = 1 then fun x => if x = 0 then sym g₁ X else sym g₂ X else Term.var

/-- **One substitution per star solves the links**, for any `g₁` and `g₂`. -/
theorem twoVariables_linksSolvedBySubstitutions :
    (ΦY g₁ g₂).LinksSolvedBySubstitutions Sel (substY g₁ g₂) := by
  intro i j s s' hd
  have hk := linkKindY_of_dual hd
  rw [(ray_cases s).2.2, (ray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **Every ray has at most one partner.** -/
theorem twoVariables_atMostOnePartner : (ΦY g₁ g₂).AtMostOnePartner Sel :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc => by
    have kb := linkKindY_of_linkedRefs hb
    have kc := linkKindY_of_linkedRefs hc
    unfold LinkKindK at kb kc
    exact Prod.ext (by omega) (by omega)

/-- **The dependency graph is acyclic**: the links form a path graded by the star index, each
star linking up from one position and down from one position (`DependencyAcyclic.of_grading`). -/
theorem twoVariables_dependencyAcyclic : DependencyAcyclic (ΦY g₁ g₂) Sel :=
  DependencyAcyclic.of_grading twoVariables_atMostOnePartner id
    (fun _ _ _ _ h => by
      have k := linkKindY_of_linkedRefs h
      unfold LinkKindK at k; simp only [id]; omega)
    (fun _ _ _ _ _ _ _ h h' _ _ => by
      have k := linkKindY_of_linkedRefs h; have k' := linkKindY_of_linkedRefs h'
      unfold LinkKindK at k k'; simp only [id] at *; omega)
    (fun _ _ _ _ _ _ _ h h' _ _ => by
      have k := linkKindY_of_linkedRefs h; have k' := linkKindY_of_linkedRefs h'
      unfold LinkKindK at k k'; simp only [id] at *; omega)

/-- **Every star reaches the first** through links. -/
theorem twoVariables_reach (o : (ΦY g₁ g₂).Occurrence) : (ΦY g₁ g₂).LinkReach Sel o.val 0 := by
  obtain ⟨o, ho⟩ := o
  have hlt : o < 3 := pairs_supportBelow o ho
  have l10 : (ΦY g₁ g₂).Linked Sel 1 0 := ⟨_, _, (dualYp_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  have l21 : (ΦY g₁ g₂).Linked Sel 2 1 := ⟨_, _, (dualYq_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  obtain rfl | rfl | rfl : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  · exact .refl
  · exact .tail .refl l10
  · exact .tail (.tail .refl l21) l10

/-- **With its own variable `Y`, the mismatched path is exactly one class**, for any `g₁` and
`g₂`, by `singleClass_of_solvedTreeBySubstitutions`: the dependency graph is acyclic, every ray
has at most one partner, the stars reach each other, and one substitution per star solves the
links (`twoVariables_linksSolvedBySubstitutions`). For `g₁ ≠ g₂` no term per star solves them
(`twoVariables_not_linksSolvedBy`), and the rays do not have one variable
(`twoVariables_not_oneVariable`), so `singleClass_of_solvedTree` does not apply. With `Y` replaced
by `X` the same path has no class (`mismatch_no_diagram`): the sharing of the variable inside the
middle star is what makes the links jointly inconsistent there. Counting classes, on the library's
ray-injective execution. -/
theorem twoVariables_singleClass : (ΦY g₁ g₂).SingleClass Sel :=
  singleClass_of_solvedTreeBySubstitutions pairs_supportBelow twoVariables_atMostOnePartner
    twoVariables_dependencyAcyclic ⟨⟨0, rfl⟩⟩
    (fun o o' => (twoVariables_reach o).trans (twoVariables_reach o').symm)
    twoVariables_linksSolvedBySubstitutions

end TwoVariables

/-! ## A branching tree

A root with three children, one of which has a child of its own. Every link changes the depth by
one and each star has one parent position, so `DependencyAcyclic.of_rank` applies; the root has
three linked positions, so no grading meets the hypotheses of `DependencyAcyclic.of_grading`. -/

section Branching

/-- `N` stars of three rays each: `ray i 0`, `ray i 1` and `ray i 2` at the star `i`. -/
def triples (N : Nat) (ray : Nat → Nat → Term σ) : RawConstellation σ :=
  fun i => if i < N then some ⟨3, fun j => ray i j.val⟩ else none

section Triples

variable {N : Nat} {ray : Nat → Nat → Term σ}

theorem triples_of_lt {i : Nat} (hi : i < N) :
    triples N ray i = some ⟨3, fun j => ray i j.val⟩ := by
  simp [triples, hi]

/-- The ray at a star and a position. -/
def canon3 (N : Nat) (ray : Nat → Nat → Term σ) (i n : Nat) (hi : i < N) (hn : n < 3) :
    IndexedRay (triples N ray) i :=
  { count := 3, star := fun j => ray i j.val, found := triples_of_lt hi, index := ⟨n, hn⟩ }

/-- **Every ray is at a star below `N` and a position below 3.** -/
theorem ray_cases3 {i : Nat} (r : IndexedRay (triples N ray) i) :
    i < N ∧ r.index.val < 3 ∧ r.value = ray i r.index.val := by
  have hi : i < N := by
    by_cases h : i < N
    · exact h
    · have hf := r.found
      simp [triples, h] at hf
  have hc : r.count = 3 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (triples_of_lt hi)))
  have hb : r.index.val < 3 := by omega
  exact ⟨hi, hb, IndexedRay.value_eq_of_position r (canon3 N ray i r.index.val hi hb) rfl⟩

/-- **Bounded support**: the stars are below `N`. -/
theorem triples_supportBelow : (triples N ray).SupportBelow N := by
  intro i hi
  by_cases h : i < N
  · exact h
  · simp [triples, h] at hi

end Triples

/-- The rays, by star and position, with `g` (`4`), `p` (`5`), `q` (`6`), `r` (`9`) and `s`
(`10`) under the colour: the root `[−c(p(X)), −c(q(X)), −c(r(X))]`, its children
`[+c(p(g(X))), −c(s(X)), a(X)]`, `[+c(q(g(X))), a(X), b(X)]` and `[+c(r(g(X))), a(X), b(X)]`, and
the first child's child `[+c(s(g(X))), a(X), b(X)]`. -/
def rayB : Nat → Nat → Term σ
  | 0, 0 => col false (sym 5 X)
  | 0, 1 => col false (sym 6 X)
  | 0, _ => col false (sym 9 X)
  | 1, 0 => col true (sym 5 (sym 4 X))
  | 1, 1 => col false (sym 10 X)
  | 2, 0 => col true (sym 6 (sym 4 X))
  | 3, 0 => col true (sym 9 (sym 4 X))
  | _, 0 => col true (sym 10 (sym 4 X))
  | _, 1 => sym 7 X
  | _, _ => sym 8 X

/-- The branching tree `ΦB`, of five stars. -/
abbrev ΦB : RawConstellation σ := triples 5 rayB

/-- The four links, each from the parent's negative ray to the child's positive ray at position
`0`, in either orientation. -/
def LinkKindB (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0) ∨
    (i = 0 ∧ n = 1 ∧ j = 2 ∧ m = 0) ∨ (i = 2 ∧ n = 0 ∧ j = 0 ∧ m = 1) ∨
    (i = 0 ∧ n = 2 ∧ j = 3 ∧ m = 0) ∨ (i = 3 ∧ n = 0 ∧ j = 0 ∧ m = 2) ∨
    (i = 1 ∧ n = 1 ∧ j = 4 ∧ m = 0) ∨ (i = 4 ∧ n = 0 ∧ j = 1 ∧ m = 1)

/-- `−c(f(X))` and `+c(f(g(X)))` are dual, by putting `g(X)` for the first `X`. -/
theorem dualB (f : Nat) : Dual Sel (col false (sym f X)) (col true (sym f (sym 4 X))) :=
  ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 0 then sym 4 X else X, rfl⟩

/-- **Two rays are dual for `{±c}` exactly when they form one of the four links.** -/
theorem dual_iff_linkKindB {i n j m : Nat} (hl : i < 5 ∧ n < 3) (hr : j < 5 ∧ m < 3) :
    Dual Sel (rayB i n) (rayB j m) ↔ LinkKindB i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKindB; decide, fun _ => dualB _⟩
    | exact ⟨fun _ => by unfold LinkKindB; decide, fun _ => (dualB _).symm⟩
    | exact ⟨fun h => absurd (dual_polarity h) (by decide),
        fun h => absurd h (by unfold LinkKindB; decide)⟩
    | exact ⟨fun h => absurd (dual_symbol h) (by decide),
        fun h => absurd h (by unfold LinkKindB; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindB; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_sym _),
        fun h => absurd h (by unfold LinkKindB; decide)⟩

/-- Linked references of `ΦB` form a link. -/
theorem linkKindB_of_linkedRefs {i p j q : Nat} (h : ΦB.LinkedRefs Sel (i, p) (j, q)) :
    LinkKindB i p j q := by
  obtain ⟨v, w, hv, hw, hd⟩ := h
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hw
  obtain ⟨hi, hn, hrv⟩ := ray_cases3 r
  obtain ⟨hj, hm, hsv⟩ := ray_cases3 s
  rw [hrv, hsv] at hd
  have k := (dual_iff_linkKindB ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd
  rw [hr, hs] at k
  exact k

/-- The link from the root's ray at position `n` to the child `j`'s ray at position `m`. -/
theorem branching_linkedRefs {i n j m : Nat} (hi : i < 5) (hn : n < 3) (hj : j < 5) (hm : m < 3)
    (hk : LinkKindB i n j m) : ΦB.LinkedRefs Sel (i, n) (j, m) :=
  ⟨_, _, (canon3 5 rayB i n hi hn).rayRef_eq, (canon3 5 rayB j m hj hm).rayRef_eq,
    (dual_iff_linkKindB ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk⟩

/-- **Every ray has at most one partner.** -/
theorem branching_atMostOnePartner : ΦB.AtMostOnePartner Sel :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc => by
    have kb := linkKindB_of_linkedRefs hb
    have kc := linkKindB_of_linkedRefs hc
    unfold LinkKindB at kb kc
    exact Prod.ext (by omega) (by omega)

/-- The depth of a star: `0` for the root, `2` for the first child's child, `1` otherwise. -/
def depthB (i : Nat) : Nat := if i = 0 then 0 else if i = 4 then 2 else 1

/-- **Every link changes the depth by one.** -/
theorem branching_step {i p j q : Nat} (h : ΦB.LinkedRefs Sel (i, p) (j, q)) :
    depthB j = depthB i + 1 ∨ depthB i = depthB j + 1 := by
  have k := linkKindB_of_linkedRefs h
  unfold LinkKindB at k
  rcases k with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ |
    ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ <;> decide

/-- **Each star has at most one linked position towards lower depths**, its parent position. -/
theorem branching_down {i p q j p' k q' : Nat} (h : ΦB.LinkedRefs Sel (i, p) (j, p'))
    (h' : ΦB.LinkedRefs Sel (i, q) (k, q')) (hj : depthB j < depthB i)
    (hk : depthB k < depthB i) : p = q := by
  have k₁ := linkKindB_of_linkedRefs h
  have k₂ := linkKindB_of_linkedRefs h'
  unfold LinkKindB at k₁ k₂
  rcases k₁ with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨rfl, rfl, rfl, -⟩ <;>
  first
    | exact absurd hj (by decide)
    | (rcases k₂ with ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ |
          ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ <;>
        first
          | omega
          | (subst h₃; exact absurd hk (by decide)))

/-- **The dependency graph is acyclic**, by the depth (`DependencyAcyclic.of_rank`). -/
theorem branching_dependencyAcyclic : DependencyAcyclic ΦB Sel :=
  DependencyAcyclic.of_rank branching_atMostOnePartner depthB (fun _ _ _ _ h => branching_step h)
    (fun _ _ _ _ _ _ _ h h' hj hk => branching_down h h' hj hk)

/-- **No grading meets the hypotheses of `DependencyAcyclic.of_grading`**: the root links from its
three positions to three stars, and a grading that every link changes by one puts two of them on
the same side of the root, which links to them from two positions. -/
theorem branching_not_grading (ρ : Nat → Nat) :
    ¬ ((∀ i p j q, ΦB.LinkedRefs Sel (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1) ∧
      (∀ i p q j p' k q', ΦB.LinkedRefs Sel (i, p) (j, p') →
        ΦB.LinkedRefs Sel (i, q) (k, q') → ρ i < ρ j → ρ i < ρ k → p = q) ∧
      (∀ i p q j p' k q', ΦB.LinkedRefs Sel (i, p) (j, p') →
        ΦB.LinkedRefs Sel (i, q) (k, q') → ρ j < ρ i → ρ k < ρ i → p = q)) := by
  rintro ⟨hstep, hup, hdown⟩
  have l₁ := branching_linkedRefs (i := 0) (n := 0) (j := 1) (m := 0) (by decide) (by decide)
    (by decide) (by decide) (by unfold LinkKindB; decide)
  have l₂ := branching_linkedRefs (i := 0) (n := 1) (j := 2) (m := 0) (by decide) (by decide)
    (by decide) (by decide) (by unfold LinkKindB; decide)
  have l₃ := branching_linkedRefs (i := 0) (n := 2) (j := 3) (m := 0) (by decide) (by decide)
    (by decide) (by decide) (by unfold LinkKindB; decide)
  rcases hstep _ _ _ _ l₁ with h₁ | h₁ <;> rcases hstep _ _ _ _ l₂ with h₂ | h₂ <;>
    rcases hstep _ _ _ _ l₃ with h₃ | h₃
  all_goals first
    | exact absurd (hup _ _ _ _ _ _ _ l₁ l₂ (by omega) (by omega)) (by decide)
    | exact absurd (hup _ _ _ _ _ _ _ l₁ l₃ (by omega) (by omega)) (by decide)
    | exact absurd (hup _ _ _ _ _ _ _ l₂ l₃ (by omega) (by omega)) (by decide)
    | exact absurd (hdown _ _ _ _ _ _ _ l₁ l₂ (by omega) (by omega)) (by decide)
    | exact absurd (hdown _ _ _ _ _ _ _ l₁ l₃ (by omega) (by omega)) (by decide)
    | exact absurd (hdown _ _ _ _ _ _ _ l₂ l₃ (by omega) (by omega)) (by decide)

/-- **Both ends of the link from the root to its first child have two rays for `{±c}`**, so #207's
leaf criterion (`RawConstellation.UniquePartners.dependencyAcyclic`) does not apply either. -/
theorem branching_not_atMostOneSelected :
    ¬ ΦB.AtMostOneSelected Sel 0 ∧ ¬ ΦB.AtMostOneSelected Sel 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := h (canon3 5 rayB 0 0 (by decide) (by decide))
      (canon3 5 rayB 0 1 (by decide) (by decide))
    exact absurd (e (dualB 5).1 (dualB 6).1) (by decide)
  · have e := h (canon3 5 rayB 1 0 (by decide) (by decide))
      (canon3 5 rayB 1 1 (by decide) (by decide))
    exact absurd (e (dualB 5).2.1 (dualB 10).1) (by decide)

/-- One substitution per star: `X ↦ g(g(X))` at the root, `X ↦ g(X)` at its children, the
identity at the first child's child. -/
def substB : Nat → Nat → Term σ :=
  fun i => if i = 0 then fun _ => sym 4 (sym 4 X) else if i = 4 then Term.var else fun _ => sym 4 X

/-- **One substitution per star solves the links**, across the root's three branches. -/
theorem branching_linksSolvedBySubstitutions : ΦB.LinksSolvedBySubstitutions Sel substB := by
  intro i j s s' hd
  obtain ⟨hi, hn, hsv⟩ := ray_cases3 s
  obtain ⟨hj, hm, hs'v⟩ := ray_cases3 s'
  rw [hsv, hs'v] at hd ⊢
  have hk := (dual_iff_linkKindB ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd
  unfold LinkKindB at hk
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **The root reaches every star.** -/
theorem branching_reach (o : ΦB.Occurrence) : ΦB.LinkReach Sel 0 o.val := by
  obtain ⟨o, ho⟩ := o
  have hlt : o < 5 := triples_supportBelow o ho
  change ΦB.LinkReach Sel 0 o
  clear ho
  have link : ∀ {i n j m : Nat} (hi : i < 5) (hn : n < 3) (hj : j < 5) (hm : m < 3),
      LinkKindB i n j m → ΦB.Linked Sel i j := fun hi hn hj hm hk =>
    ⟨canon3 5 rayB _ _ hi hn, canon3 5 rayB _ _ hj hm,
      (dual_iff_linkKindB ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk⟩
  have l01 : ΦB.Linked Sel 0 1 :=
    link (n := 0) (m := 0) (by decide) (by decide) (by decide) (by decide)
      (by unfold LinkKindB; decide)
  obtain rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 := by omega
  · exact .refl
  · exact .tail .refl l01
  · exact .tail .refl (link (n := 1) (m := 0) (by decide) (by decide) (by decide) (by decide)
      (by unfold LinkKindB; decide))
  · exact .tail .refl (link (n := 2) (m := 0) (by decide) (by decide) (by decide) (by decide)
      (by unfold LinkKindB; decide))
  · exact .tail (.tail .refl l01) (link (n := 1) (m := 0) (by decide) (by decide) (by decide)
      (by decide) (by unfold LinkKindB; decide))

/-- **The branching tree is exactly one class**, by `singleClass_of_solvedRankedTree`: the depth
changes by one along every link and each star has one parent position, the root reaches every
star, and one substitution per star solves the links across the branches
(`branching_linksSolvedBySubstitutions`). Neither `DependencyAcyclic.of_grading`
(`branching_not_grading`) nor #207's leaf criterion (`branching_not_atMostOneSelected`) gives its
acyclicity. Counting classes, on the library's ray-injective execution, with no MGU hypothesis.
-/
theorem branching_singleClass : ΦB.SingleClass Sel :=
  singleClass_of_solvedRankedTree triples_supportBelow branching_atMostOnePartner depthB
    (fun _ _ _ _ h => branching_step h)
    (fun _ _ _ _ _ _ _ h h' hj hk => branching_down h h' hj hk) (o := 0) rfl branching_reach
    branching_linksSolvedBySubstitutions

end Branching

/-! ## Solving the links along an orientation

`ExecutionLinkPaths`' solving along an orientation, on the path `ΦK` through the middle star
`[−c(p(X)), −c(q(X))]`, with two orientations. The admissible values at a reference are the
instances of a term there (`InstanceOf`). -/

section Orientation

/-- **The admissible values at a reference `a`**: the instances of the term `P a`. -/
def InstanceOf (P : Nat × Nat → Term σ) (a : Nat × Nat) (t : Term σ) : Prop :=
  ∃ τ : Nat → Term σ, t = Term.subst τ (P a)

/-- **Inputs from the left**: the first ray of every star but the first, so that each link of `ΦK`
leaves a star by its second ray and enters the next by its first. -/
def FromLeft (a : Nat × Nat) : Prop := 0 < a.1 ∧ a.2 = 0

/-- **Inputs at the middle**: the rays of the middle star, so that both links of `ΦK` go into it. -/
def InMiddle (a : Nat × Nat) : Prop := a.1 = 1

/-- The colour-erased ray of `ΦK` at a reference. -/
def erasedK (g₁ g₂ : Nat) (a : Nat × Nat) : Term σ := Term.underlying (rayK g₁ g₂ a.1 a.2)

/-- The values passed from left to right along `ΦK g g`: at both ends of the link of `p`, the
instances of `c(p(g(X)))`; at both ends of the link of `q`, those of `c(q(g(X)))`, which the middle
star passes on from `p` to `q`; at the unlinked rays, those of the colour-erased ray. -/
def cutStarType (g : Nat) : Nat × Nat → Term σ
  | (0, 1) | (1, 0) => Term.underlying (col true (sym 5 (sym g X)))
  | (1, 1) | (2, 0) => Term.underlying (col true (sym 6 (sym g X)))
  | a => erasedK g g a

variable {g₁ g₂ : Nat}

/-- **The ray at a reference of `pairs N ray`** is `ray` there, at a star below `N` and a position
below 2. -/
theorem pairs_rayRef {N : Nat} {ray : Nat → Nat → Term σ} {i p : Nat} {x : Term σ}
    (h : (pairs N ray).rayRef i p = some x) : i < N ∧ p < 2 ∧ x = ray i p := by
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [← hr]
  exact ⟨hi, hn, hv⟩

/-- Linked references of `ΦK` form a link. -/
theorem linkKindK_of_linkedRefs {i p j q : Nat} (h : (ΦK g₁ g₂).LinkedRefs Sel (i, p) (j, q)) :
    LinkKindK i p j q := by
  obtain ⟨v, w, hv, hw, hd⟩ := h
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hw
  have k := linkKindK_of_dual hd
  rw [hr, hs] at k
  exact k

/-- The ends of the links of `ΦK` have partners. -/
theorem cut_hasPartner {i n j m : Nat} (hi : i < 3) (hn : n < 2) (hj : j < 3) (hm : m < 2)
    (hk : LinkKindK i n j m) : (ΦK g₁ g₂).HasPartner Sel (i, n) :=
  ⟨(j, m), _, _, (canon 3 (rayK g₁ g₂) i n hi hn).rayRef_eq,
    (canon 3 (rayK g₁ g₂) j m hj hm).rayRef_eq, (dual_iff_linkKindK ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk⟩

/-- **From the left, every link of `ΦK` joins an output to an input.** -/
theorem cut_fromLeft_orient (a b : Nat × Nat) (h : (ΦK g₁ g₂).LinkedRefs Sel a b) :
    FromLeft a ↔ ¬ FromLeft b := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have k := linkKindK_of_linkedRefs h
  unfold LinkKindK at k
  show (0 < i ∧ p = 0) ↔ ¬ (0 < j ∧ q = 0)
  omega

/-- **From the left, the admissible values pass along the links of `ΦK g g`**: both ends of a link
have one type. -/
theorem cutStar_transfer (g : Nat) (a b : Nat × Nat) (h : (ΦK g g).LinkedRefs Sel a b)
    (ha : ¬ FromLeft a) (t : Term σ) (ht : InstanceOf (cutStarType g) a t) :
    InstanceOf (cutStarType g) b t := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have k := linkKindK_of_linkedRefs h
  unfold LinkKindK at k
  rcases k with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  · exact ht
  · exact (ha ⟨Nat.one_pos, rfl⟩).elim
  · exact ht
  · exact (ha ⟨by decide, rfl⟩).elim

/-- **From the left, every star of `ΦK g g` is free at its inputs.** The first star has no input.
The middle star receives an instance `c(p(g(t)))` at `−c(p(X))`, matched by `X ↦ g(t)`, which
gives `c(q(g(t)))` at `−c(q(X))`: it passes the value on. The last star receives an instance
`c(q(g(t)))` at `+c(q(g(X)))`, matched by `X ↦ t`. -/
theorem cutStar_freeAtInputs (g : Nat) {k : Nat} (hk : ((ΦK g g) k).isSome) :
    (ΦK g g).FreeAtInputs Sel FromLeft (InstanceOf (cutStarType g)) k := by
  have hk3 : k < 3 := pairs_supportBelow k hk
  intro f hf
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · refine ⟨Term.var, fun q x _ hq _ => absurd hq.1 (Nat.lt_irrefl 0), fun p x hx _ _ => ?_⟩
    obtain ⟨-, hp, rfl⟩ := pairs_rayRef hx
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · exact ⟨Term.var, rfl⟩
    · exact ⟨Term.var, rfl⟩
  · obtain ⟨τ, h₀⟩ := hf 0 ⟨Nat.one_pos, rfl⟩
      (cut_hasPartner (j := 0) (m := 1) (by decide) (by decide) (by decide) (by decide)
        (by unfold LinkKindK; decide))
    refine ⟨fun _ => sym g (τ 0), fun q x hx hq _ => ?_, fun p x hx hp _ => ?_⟩
    · obtain ⟨-, -, rfl⟩ := pairs_rayRef hx
      obtain rfl : q = 0 := hq.2
      rw [h₀]
      rfl
    · obtain ⟨-, hp2, rfl⟩ := pairs_rayRef hx
      obtain rfl : p = 1 := by
        refine Classical.byContradiction fun hne => hp ⟨Nat.one_pos, ?_⟩
        show p = 0
        omega
      exact ⟨fun _ => τ 0, rfl⟩
  · obtain ⟨τ, h₀⟩ := hf 0 ⟨by decide, rfl⟩
      (cut_hasPartner (j := 1) (m := 1) (by decide) (by decide) (by decide) (by decide)
        (by unfold LinkKindK; decide))
    refine ⟨τ, fun q x hx hq _ => ?_, fun p x hx hp _ => ?_⟩
    · obtain ⟨-, -, rfl⟩ := pairs_rayRef hx
      obtain rfl : q = 0 := hq.2
      rw [h₀]
      rfl
    · obtain ⟨-, hp2, rfl⟩ := pairs_rayRef hx
      obtain rfl : p = 1 := by
        refine Classical.byContradiction fun hne => hp ⟨Nat.zero_lt_two, ?_⟩
        show p = 0
        omega
      exact ⟨τ, rfl⟩

/-- **Solving along the orientation from the left gives the cut-star path one substitution per
star solving its links**: `ExecutionLinkPaths`' oriented solving, with bounded support, at most one
partner per ray (`cut_uniquePartners`), an acyclic dependency graph (`cut_dependencyAcyclic`),
every link from an output to an input (`cut_fromLeft_orient`), the types passing along the links
(`cutStar_transfer`) and every star free at its inputs (`cutStar_freeAtInputs`). -/
theorem cutStar_linksSolvedBySubstitutions (g : Nat) :
    ∃ κ : Nat → Nat → Term σ, (ΦK g g).LinksSolvedBySubstitutions Sel κ :=
  RawConstellation.exists_linksSolvedBySubstitutions_of_oriented pairs_supportBelow
    cut_uniquePartners.atMostOnePartner cut_dependencyAcyclic FromLeft (InstanceOf (cutStarType g))
    cut_fromLeft_orient (cutStar_transfer g) fun _ hk => cutStar_freeAtInputs g hk

/-- **The cut-star path is exactly one class**, by `singleClass_of_solvedTreeBySubstitutions` with
the family of `cutStar_linksSolvedBySubstitutions`: the payload half of a class count by oriented
solving, then the class count. Counting classes, on the library's ray-injective execution, with no
MGU hypothesis. -/
theorem cutStar_singleClass (g : Nat) : (ΦK g g).SingleClass Sel :=
  let ⟨_, hκ⟩ := cutStar_linksSolvedBySubstitutions g
  singleClass_of_solvedTreeBySubstitutions pairs_supportBelow cut_uniquePartners.atMostOnePartner
    cut_dependencyAcyclic ⟨⟨0, rfl⟩⟩
    (fun o o' => (mismatch_reach o).trans (mismatch_reach o').symm) hκ

/-- **At the middle, every link of `ΦK` joins an output to an input.** -/
theorem cut_inMiddle_orient (a b : Nat × Nat) (h : (ΦK g₁ g₂).LinkedRefs Sel a b) :
    InMiddle a ↔ ¬ InMiddle b := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have k := linkKindK_of_linkedRefs h
  unfold LinkKindK at k
  show i = 1 ↔ ¬ j = 1
  omega

/-- **At the middle, the instances of an outer star's linked ray are instances of its partner**:
those of `c(p(g₁(X)))` of `c(p(X))`, and those of `c(q(g₂(X)))` of `c(q(X))`. -/
theorem cut_inMiddle_transfer (a b : Nat × Nat) (h : (ΦK g₁ g₂).LinkedRefs Sel a b)
    (ha : ¬ InMiddle a) (t : Term σ) (ht : InstanceOf (erasedK g₁ g₂) a t) :
    InstanceOf (erasedK g₁ g₂) b t := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have k := linkKindK_of_linkedRefs h
  obtain ⟨τ, rfl⟩ := ht
  unfold LinkKindK at k
  rcases k with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ => sym g₁ (τ 0), rfl⟩
  · exact (ha rfl).elim
  · exact (ha rfl).elim
  · exact ⟨fun _ => sym g₂ (τ 0), rfl⟩

/-- **At the middle, the outer stars are free at their inputs**: they have none, and every
substitution gives instances of their rays. -/
theorem cut_outer_freeAtInputs {k : Nat} (hk : k ≠ 1) :
    (ΦK g₁ g₂).FreeAtInputs Sel InMiddle (InstanceOf (erasedK g₁ g₂)) k :=
  fun _ _ => ⟨Term.var, fun _ _ _ hq _ => absurd hq hk, fun _ _ hx _ _ =>
    ⟨Term.var, by rw [(pairs_rayRef hx).2.2]; rfl⟩⟩

/-- **At the middle, the middle star of `ΦK` is not free at its inputs**, for any `g₁` and `g₂`:
its two rays `−c(p(X))` and `−c(q(X))` share `X`, so the admissible values `c(p(X))` and `c(q(Y))`
would put both `X` and `Y` for it. -/
theorem cut_middle_not_freeAtInputs :
    ¬ (ΦK g₁ g₂).FreeAtInputs Sel InMiddle (InstanceOf (erasedK g₁ g₂)) 1 := by
  intro hfree
  obtain ⟨θ, h, -⟩ := hfree (fun q => Term.subst (fun _ => .var q) (erasedK g₁ g₂ (1, q)))
    fun _ _ _ => ⟨_, rfl⟩
  have h0 := h 0 _ (canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide)).rayRef_eq rfl
    (cut_hasPartner (j := 0) (m := 1) (by decide) (by decide) (by decide) (by decide)
      (by unfold LinkKindK; decide))
  have h1 := h 1 _ (canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide)).rayRef_eq rfl
    (cut_hasPartner (j := 2) (m := 0) (by decide) (by decide) (by decide) (by decide)
      (by unfold LinkKindK; decide))
  have e0 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h0).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e : (Term.var 0 : Term σ) = Term.var 1 := e0.symm.trans e1
  exact absurd (Term.var.inj e) (by decide)

/-- **With two different symbols, no substitution per star solves the links of `ΦK`**: the middle
star's `X` would be both `g₁(t)` and `g₂(t′)`. This strengthens `mismatch_not_linksSolvedBy` from
one term per star to one substitution per star: the middle star shares `X` between its two rays. -/
theorem mismatch_not_linksSolvedBySubstitutions (hg : g₁ ≠ g₂) (κ : Nat → Nat → Term σ) :
    ¬ (ΦK g₁ g₂).LinksSolvedBySubstitutions Sel κ := by
  intro h
  have h1 := h _ _ dualKp_canon
  have h2 := h _ _ dualKq_canon
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e2 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have hh := (Term.app.inj (e1.trans e2)).1
  change Head.plain g₁ = Head.plain g₂ at hh
  injection hh with hh
  exact hg hh

/-- **Freedom cannot be dropped from oriented solving.** For `g₁ ≠ g₂`, oriented at the middle,
`ΦK` meets every other hypothesis of `RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`:
bounded support, at most one partner per ray (`cut_uniquePartners`), an acyclic dependency graph
(`cut_dependencyAcyclic`), every link from an output to an input (`cut_inMiddle_orient`) and the
admissible values passing along the links (`cut_inMiddle_transfer`), and its outer stars are free
(`cut_outer_freeAtInputs`); but its middle star is not (`cut_middle_not_freeAtInputs`), and no
family solves its links (`mismatch_not_linksSolvedBySubstitutions`), which are each unifiable but
jointly inconsistent (`mismatchPath_not_solvable`). Nor does any other orientation help: whatever
the inputs and admissible values, if every link joins an output to an input and the admissible
values pass along the links, some star is not free at its inputs. -/
theorem mismatch_not_free_of_oriented (hg : g₁ ≠ g₂) (In : Nat × Nat → Prop)
    (Adm : Nat × Nat → Term σ → Prop)
    (horient : ∀ a b, (ΦK g₁ g₂).LinkedRefs Sel a b → (In a ↔ ¬ In b))
    (htrans : ∀ a b, (ΦK g₁ g₂).LinkedRefs Sel a b → ¬ In a → ∀ t, Adm a t → Adm b t) :
    ¬ ∀ k, ((ΦK g₁ g₂) k).isSome → (ΦK g₁ g₂).FreeAtInputs Sel In Adm k := fun hfree =>
  let ⟨κ, hκ⟩ := RawConstellation.exists_linksSolvedBySubstitutions_of_oriented pairs_supportBelow
    cut_uniquePartners.atMostOnePartner cut_dependencyAcyclic In Adm horient htrans hfree
  mismatch_not_linksSolvedBySubstitutions hg κ hκ

/-- **The converse of the solved tree, on the mismatched path.** `ΦK` is a tree with at most one
partner per ray, so exactly one class would give one substitution per star solving its links
(`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`). For
`g₁ ≠ g₂` no family does, so `ΦK` is not exactly one class; `mismatch_no_class` shows more, that
it has no correct saturated class at all. -/
theorem mismatch_not_singleClass (hg : g₁ ≠ g₂) : ¬ (ΦK g₁ g₂).SingleClass Sel := fun h =>
  let ⟨κ, hκ⟩ :=
    RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
      pairs_supportBelow cut_uniquePartners.atMostOnePartner cut_dependencyAcyclic h
      (fun o o' => (mismatch_reach o).trans (mismatch_reach o').symm)
  mismatch_not_linksSolvedBySubstitutions hg κ hκ

end Orientation

end TranscendentalSyntax.SourceStellar.MatchingExamples
