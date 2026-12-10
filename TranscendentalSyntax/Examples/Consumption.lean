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

end Examples

end TranscendentalSyntax
