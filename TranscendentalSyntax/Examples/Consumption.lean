import TranscendentalSyntax.Examples.Listing

/-!
# Consumption: `[+c] + [−c] + [−c]` and the triple 𝒜

Every symbol is selected, and the completion is structural maximality, as in the paper's
examples. Each execution is listed: its classes, pairwise not isomorphic, every accepted
interaction isomorphic to one of them, and the resolvent of each.

* **Two readings** (`Pair`, `Three`). `[+c] + [−c]` has one class, with resolvent `[]`
  (`Pair.oneClass`). `[+c] + [−c] + [−c]` has two classes, `[+c]` linked to either `[−c]`, both
  with resolvent `[]` (`Three.listing`, `Three.not_oneClass`). As sets of resolvents both
  executions are `{[]}` (`Pair.resolventsAre`, `Three.resolventsAre`).
* **The triple 𝒜 = ([−c], [+c] + [−c], G)**, with `G = [+b, +b']`.
  * The union `[−c] + [+c] + [−c] + G` has three classes, with resolvents `[]`, `[]` and `G`
    (`TripleA.Union.listing`).
  * Right bracketing: `[+c] + [−c] + G` executes first, to two classes with resolvents `[]` and
    `G` (`TripleA.Right.listing`). The staged programme corresponds to the explicit programme
    `[−c] + [] + G` (`TripleA.Right.staged`), which has three classes, with resolvents `[−c]`, `[]`
    and `G` (`TripleA.RightStaged.listing`). So the right bracketing is unfaithful on sets: `[−c]`
    is a resolvent of the staged execution and of no class of the union
    (`TripleA.right_unfaithful`).
  * Left bracketing: `[−c] + [+c] + [−c]` executes first; it is `Three`, with two classes, both
    with resolvent `[]`. The staged programme corresponds to `G + [] + []`
    (`TripleA.Left.staged`), which has three classes, with resolvents `G`, `[]` and `[]`
    (`TripleA.LeftStaged.listing`), as the union does.

Sources. The paper's Example 2.14 (`ex:readings`): "`Ex([+c] ⊎ [−c] ⊎ [−c])` has two classes,
`[+c] −c− [−c]` with either copy of `[−c]`, both with entry `[ ]`. As a set of entries it is
`{[ ]}`, like `Ex([+c] ⊎ [−c])`; counting classes, it is `[ ] ⊎ [ ]`." The paper's Example 3.2
(`ex:tripleA`, item F10) and its table: the union has three classes, the right bracketing gives
`[−c] ⊎ [ ] ⊎ G` and the left one `[ ] ⊎ [ ] ⊎ G`; "the left bracketing is faithful even on
counts, the right one not even on sets". Example 3.5(1) (`ex:eligibility`, consumption) is the
right bracketing without `G`. Nullary colours are literals whose argument is the constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

/-- `+c` is required wherever `−c` is in the programme. -/
theorem requires_lit {ι : Type} {P : ι → Clause Sym} {σ σ' : Sign} {s : Sym} (hσ : σ ≠ σ') {j : ι}
    {k : Nat} (hj : (P j)[k]? = some (.literal (lit σ' s))) :
    Completion.maximal.Requires P all (lit σ s) :=
  ⟨trivial, j, k, _, hj, lit_complementary_iff.2 ⟨hσ, rfl⟩⟩

namespace Pair

/-- `[+c] + [−c]`. -/
inductive Idx where
  | x
  | y
  deriving DecidableEq, Repr

/-- The programme `[+c] + [−c]`. -/
def P : Idx → Clause Sym
  | .x => [pos .c]
  | .y => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem linkableAt (δ : Interaction Idx) : LinkableAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k => cases i <;> simp [P] at hk

theorem accepted : (pair Idx.x Idx.y 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (pair Idx.x Idx.y 0 0) := by
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl))
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact hiso.trans (pair_isomorphic_swap _ _ _ _)

/-- **One class.** -/
def listing : Listing P all .maximal Unit where
  classes _ := pair Idx.x Idx.y 0 0
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (pair Idx.x Idx.y 0 0).resolvent P = [] := by
  rw [resolvent_eq_of_ground ground]
  rfl

theorem oneClass : OneClass P all .maximal :=
  listing.oneClass () fun _ => rfl

theorem resolventsAre : ResolventsAre P all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun _ => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((pair Idx.x Idx.y 0 0).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨(), by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((pair Idx.x Idx.y 0 0).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end Pair


namespace Three

/-- `[+c] + [−c] + [−c]`. -/
inductive Idx where
  | x
  | y₁
  | y₂
  deriving DecidableEq, Repr

/-- The programme `[+c] + [−c] + [−c]`. -/
def P : Idx → Clause Sym
  | .x => [pos .c]
  | .y₁ => [neg .c]
  | .y₂ => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem linkableAt (δ : Interaction Idx) : LinkableAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k => cases i <;> simp [P] at hk

/-- The two classes: `[+c]` linked to the first `[−c]`, or to the second. -/
inductive Cls where
  | one
  | two
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .one => pair .x .y₁ 0 0
  | .two => pair .x .y₂ 0 0

theorem accepted_pair {j : Idx} (hj : P j = [neg .c]) :
    (pair Idx.x j 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
      (fun k₀ _ hk _ => by
        cases k₀ with
        | zero => rfl
        | succ k =>
          rw [hj] at hk
          simp at hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    cases i
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y₁) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl) h
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.one, hiso⟩
      | exact ⟨.two, hiso⟩
      | exact ⟨.one, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.two, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k'
  · rfl
  · rcases pair_isomorphic_pair h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
  · rcases pair_isomorphic_pair h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
  · rfl

/-- **Two classes.** -/
def listing : Listing P all .maximal Cls where
  classes := classes
  accepted k := by
    cases k
    · exact accepted_pair rfl
    · exact accepted_pair rfl
  distinct := distinct
  exhaustive := exhaustive

theorem resolvent (k : Cls) : (classes k).resolvent P = [] := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

theorem not_oneClass : ¬ OneClass P all .maximal :=
  listing.not_oneClass (k := .one) (k' := .two) (by decide)

/-- On sets, the execution is `{[]}`. -/
theorem resolventsAre : ResolventsAre P all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun k => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((classes k).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨.one, by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((classes .one).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

theorem oneResolvent : OneResolvent P all .maximal :=
  resolventsAre.oneResolvent

end Three

/-- **Two readings.** `[+c] + [−c]` and `[+c] + [−c] + [−c]` have the same resolvents, `{[]}`,
but one has one class and the other two. -/
theorem readings : SameSets Pair.P all .maximal Three.P all .maximal ∧
    ¬ SameCounts Pair.P all .maximal Three.P all .maximal := by
  constructor
  · refine ⟨fun δ hδ => ?_, fun δ' hδ' => ?_⟩
    · obtain ⟨r, hr, hv⟩ := Pair.resolventsAre.1 δ hδ
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨Three.classes .one, Three.listing.accepted .one, ?_⟩
      rw [Three.resolvent]
      exact hv
    · obtain ⟨r, hr, hv⟩ := Three.resolventsAre.1 δ' hδ'
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨pair Pair.Idx.x Pair.Idx.y 0 0, Pair.accepted, ?_⟩
      rw [Pair.resolvent]
      exact hv
  · rintro ⟨F, -, hsurj, -⟩
    obtain ⟨κ₁, h₁⟩ := hsurj (Three.listing.mkClass .one)
    obtain ⟨κ₂, h₂⟩ := hsurj (Three.listing.mkClass .two)
    have hκ : κ₁ = κ₂ := by
      rw [← Pair.listing.mkClass_classOf κ₁, ← Pair.listing.mkClass_classOf κ₂]
    rw [hκ, h₂] at h₁
    exact absurd (Three.listing.mkClass_injective h₁) (by decide)

end Examples

end TranscendentalSyntax
