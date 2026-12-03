import Experiments.CaseTyped.Naturals.Presentations
import Experiments.CaseTyped.Naturals.SplitLemma
import Experiments.CaseTyped.Naturals.InternalCompletenessAt

/-!
# R_c⁺ with N: the arrows out of N, IK's A2 (unary normal forms)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the third step of P3's third proof wave, in the
order the reviews of #521 and #524 set (6157090302, item 6, and 6157092229, item 7: "unary normal
forms"): IK's A2, the target `arrowsOutOfNat`.

**What it proves.**
- *The shape of the relation of an arrow out of `N`* (`arrowsOutOfNat_holds`, the target
  `arrowsOutOfNat`): every case-defined arrow `N → B`, `B` any type of `M_c^N`, computes `k`
  constants `b_0, …, b_{k-1}`, closed values of `B`, followed by one tail `k + n ↦ t(n)`, `t` a
  term of `T_B` over one variable of sort `N`.
- *A2's shape as a predicate on relations* (`IsUnaryNormalForm`, with
  `isUnaryNormalForm_of_caseArrow` and `IsUnaryNormalForm.congr`): the target's conclusion, named,
  for the relations that are not given as arrows', the functional members' and PM's. Into `N` it
  is, from some `k` on, a constant or a translation (`IsUnaryNormalForm.tail_nat`).

The proof follows IK's, "N1, determinacy and typing": the arrow's cells
(`exists_cells_of_caseArrow`, at N's values) have guards that are well-sorted at `N`, pairwise
non-unifiable and exhaustive, so they are the split `{sⁱ(z) : i < k} ∪ {s^k(y)}`
(`splitLemma_holds`); each cell's context sorts only variables of its guard, so the output beside a
numeral is closed, a value of `B`, and the output beside the tail has no variable but `y`, of sort
`N`. Two cells with one guard are one cell (`eq_of_guard_eq`), the guards being pairwise
non-unifiable, so the cell of a guard is determined; more generally two cells whose guards unify
are one (`eq_of_unifiable_guards`, added in P3's fourth proof wave for the cells of `N × N`).

**Source contract.** IK report §1.2, ll. 192–199, Theorem A2 ("(a) Every arrow is ~ps [sⁱ(0) ↦ b_i
(i < k)] ⊎ [s^k(x) ↦ t(x)], with b_i ∈ V_B and vars(t) ⊆ {x}. This follows from N1, determinacy and
typing"); IK record 7238107856 §1; VIK report l. 24 ("N1 and A2 … confirmed") and l. 128. Read-only
in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md).

**What is not claimed.**
- IK's `~ps`: a member may carry pads in its stars, which `~ps` counts, so the target states the
  relation (`CaseTyped.Naturals.Targets`, its reading choices), and so does this proof.
- A2's (b) and (c): its class is its function (`separationNat`, proved), and every such function is
  realised (K2's `PM ⊆ image`, `pmAdequacy`).
- The hom-sets `M(N, F)` and `M(N, N)` as sets of classes: only the shape of a relation's tail
  is stated, into `N` here (`IsUnaryNormalForm.tail_nat`) and into `2` in
  `CaseTyped.Naturals.Parity`; that every such relation is an arrow's is K2's `PM ⊆ image`.
- Anything about members that are not case-defined: for the functional ones it follows through
  semantic determinacy (`CaseTyped.Naturals.Parity`).

**Choices made here.**
- *The tail's variable is renamed `0`*, as the target asks, and its context is `tailCtx`, which
  gives every variable the sort `N`.
- *The heads are a function `Nat → Term`*, as the target asks: the outputs beside the numerals
  below `k`, by finite choice (`exists_fin_family`), and a variable elsewhere, which the statement
  does not read.
- *No value of `N` is enumerated*: the cells are finitely many, and the split lemma reads their
  guards.

**Choice.** `arrowsOutOfNat_holds` and `isUnaryNormalForm_of_caseArrow` use `Classical.choice`,
through IC6 in `exists_cells_of_caseArrow` (a case-defined arrow is exhaustive). The lemmas on
A2's shape, `eq_or_rel_of_pairwise`, `eq_of_unifiable_guards` and `eq_of_guard_eq` use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `arrowsOutOfNat_holds` and
`isUnaryNormalForm_of_caseArrow` (G3.PM, given S0.* and S3.N). Support: `IsUnaryNormalForm`
(G3.PM), and, proved, `IsUnaryNormalForm.congr` and `IsUnaryNormalForm.tail_nat` (G3.PM),
`eq_or_rel_of_pairwise` (no ledger item), `eq_of_unifiable_guards` and `eq_of_guard_eq`
(S0.H3c). The target `arrowsOutOfNat` (G3.PM) is proved here.

**Imports.** `CaseTyped.Naturals.Presentations`, for the cells of a case-defined arrow
(`exists_cells_of_caseArrow`); `CaseTyped.Naturals.SplitLemma`, for the split lemma
(`splitLemma_holds`) and the numerals under substitution;
`CaseTyped.Naturals.InternalCompletenessAt`, for N's values (`isValue_natValue`), and through them
`CaseTyped.Naturals.Constructors` (`natValueSubst`, `isValue_nat_iff`) and the naturals' targets.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The cell of a guard -/

/-- **Two members of a pairwise related list are equal or related** (support; no ledger item). -/
theorem eq_or_rel_of_pairwise {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => nomatch ha
  | x :: l, h, a, b, ha, hb => by
      obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact .inl rfl
      · exact .inr (.inl (hx b hb'))
      · exact .inr (.inr (hx a ha'))
      · exact eq_or_rel_of_pairwise hl ha' hb'

/-- **Two cells whose guards unify are one cell** (support; ledger S0.H3c), in a list whose guards
are pairwise non-unifiable. So a value is an instance of at most one cell's guard: two guards with
a common instance unify (`unifiable_of_instanceSet_instanceSet`). -/
theorem eq_of_unifiable_guards {S : SortSignature}
    {cells : List (SortCtx S × Term signature × Term signature)}
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1)))
    {c c' : SortCtx S × Term signature × Term signature} (hc : c ∈ cells) (hc' : c' ∈ cells)
    (hu : LocalisedStellar.Unifiable c.2.1 c'.2.1) : c = c' := by
  rcases eq_or_rel_of_pairwise (List.pairwise_map.mp hdis) hc hc' with h | h | h
  · exact h
  · exact absurd hu h
  · exact absurd hu.symm h

/-- **Two cells with one guard are one cell** (support; ledger S0.H3c), in a list whose guards are
pairwise non-unifiable: a term unifies with itself (`eq_of_unifiable_guards`). -/
theorem eq_of_guard_eq {S : SortSignature}
    {cells : List (SortCtx S × Term signature × Term signature)}
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1)))
    {c c' : SortCtx S × Term signature × Term signature} (hc : c ∈ cells) (hc' : c' ∈ cells)
    (e : c.2.1 = c'.2.1) : c = c' :=
  eq_of_unifiable_guards hdis hc hc' ⟨fun x => .var x, fun x => .var x, by rw [e]⟩

/-! ## A2 -/

/-- **`arrowsOutOfNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.2,
ll. 192–199, Theorem A2 (a): "Every arrow is ~ps [sⁱ(0) ↦ b_i (i < k)] ⊎ [s^k(x) ↦ t(x)], with b_i
∈ V_B and vars(t) ⊆ {x}. This follows from N1, determinacy and typing"; VIK report l. 24): every
case-defined arrow `N → B` computes `k` constants followed by one tail `k + n ↦ t(n)`.

The arrow's cells (`exists_cells_of_caseArrow`) have guards in `T_N`, pairwise non-unifiable and
exhaustive: by N1 (`splitLemma_holds`) they are the numerals below some `k` and one tail `s^k(y)`.
A cell's context sorts only variables of its guard (determinacy), so the output beside the numeral
`i` is closed, a value `b_i` of `B` (typing), and the output `u` beside the tail has no variable but
`y`, of sort `N`; `t` is `u` with `y` renamed `0`. The cell of a guard is determined
(`eq_of_guard_eq`), so the relation, the union of the cells' instances, is as stated: a closed
sorted substitution of the tail's context sends `y` to a numeral `n`, the guard to `k + n` and the
output to `t(n)`. Stated on the relation, as the target is. No value of `N` is enumerated. -/
theorem arrowsOutOfNat_holds : arrowsOutOfNat := by
  intro κ a b B ha hb f hf
  obtain ⟨cells, hcells, hdis, hex, hrel⟩ := exists_cells_of_caseArrow isValue_natValue ha hb hf
  -- the guards are a split
  have hws : WellSortedFamily natSignature sortNat (cells.map fun c => (c.1, c.2.1)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact (hcells c hc).1
  obtain ⟨k, y, hperm⟩ := (splitLemma_holds _ hws hdis).mp hex
  have hguard : ∀ t : Term signature, (∃ c ∈ cells, c.2.1 = t) ↔
      t ∈ (List.range k).map numeral ++ [succIter k (.var y)] := fun t => by
    rw [← hperm.mem_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact List.mem_map.mpr ⟨(c.1, c.2.1), List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
    · intro ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      exact ⟨c, hc, rfl⟩
  have hcases : ∀ c ∈ cells, (∃ i, i < k ∧ c.2.1 = numeral i) ∨ c.2.1 = succIter k (.var y) := by
    intro c hc
    rcases List.mem_append.mp ((hguard c.2.1).mp ⟨c, hc, rfl⟩) with h | h
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
      exact .inl ⟨i, List.mem_range.mp hi, e.symm⟩
    · exact .inr (List.mem_singleton.mp h)
  -- the output beside a numeral is a value of `B`
  have hclosed : ∀ c ∈ cells, ∀ i, c.2.1 = numeral i → IsValue natSignature B c.2.2 := by
    intro c hc i e
    obtain ⟨-, hB, hvars⟩ := hcells c hc
    refine InTWith.congr_vars hB fun x s _ hxs => ?_
    have hx := hvars x s hxs.1
    rw [e] at hx
    exact absurd hx
      (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue (isValue_numeral i)) x)
  -- the heads, by finite choice
  obtain ⟨hd, hhd⟩ := exists_fin_family
    (P := fun (i : Fin k) (u : Term signature) => ∃ c ∈ cells, c.2.1 = numeral i.val ∧ c.2.2 = u)
    fun i => by
      obtain ⟨c, hc, e⟩ := (hguard (numeral i.val)).mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))
      exact ⟨c.2.2, c, hc, e, rfl⟩
  obtain ⟨heads, hheads⟩ : ∃ heads : Nat → Term signature,
      ∀ i, i < k → ∃ c ∈ cells, c.2.1 = numeral i ∧ c.2.2 = heads i := by
    refine ⟨fun i => if h : i < k then hd ⟨i, h⟩ else .var 0, fun i hi => ?_⟩
    obtain ⟨c, hc, e₁, e₂⟩ := hhd ⟨i, hi⟩
    refine ⟨c, hc, e₁, ?_⟩
    show c.2.2 = if h : i < k then hd ⟨i, h⟩ else .var 0
    rw [dite_eq_left hi]
    exact e₂
  -- the tail
  obtain ⟨c₀, hc₀, e₀⟩ := (hguard (succIter k (.var y))).mpr
    (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hπ₀, hu₀, hvars₀⟩ := hcells c₀ hc₀
  rw [e₀] at hπ₀
  have hy : c₀.1 y = some sortNat := inT_succIter_var hπ₀
  have huvars : ∀ x, c₀.2.2.HasVar x → x = y := fun x hx => by
    obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hu₀ hx
    have hx' := hvars₀ x s hs.1
    rw [e₀] at hx'
    exact hasVar_succIter_var hx'
  have hu' : InTWith natSignature (fun x s => x = y ∧ s = sortNat) B c₀.2.2 :=
    InTWith.congr_vars hu₀ fun x s hx hxs => by
      obtain rfl := huvars x hx
      exact ⟨rfl, Option.some.inj (hxs.1.symm.trans hy)⟩
  have ht : InT natSignature tailCtx B (Term.subst (fun _ => .var 0) c₀.2.2) :=
    InTWith.subst hu' fun x s hxs => by
      obtain ⟨-, rfl⟩ := hxs
      exact InTWith.var ⟨rfl, sortInhabited_of_bases basesInhabited_nat _⟩
  refine ⟨k, heads, tailCtx, Term.subst (fun _ => .var 0) c₀.2.2, fun i hi => ?_, rfl, ht,
    fun x hx => ?_, fun x z => ?_⟩
  · obtain ⟨c, hc, e₁, e₂⟩ := hheads i hi
    rw [← e₂]
    exact hclosed c hc i e₁
  · obtain ⟨_, -, hx'⟩ := exists_hasVar_of_hasVar_subst hx
    exact Eq.symm hx'
  · rw [hrel]
    constructor
    · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
      rcases hcases c hc with ⟨i, hi, e⟩ | e
      · obtain ⟨c', hc', e₁, e₂⟩ := hheads i hi
        obtain rfl := eq_of_guard_eq hdis hc hc' (e.trans e₁.symm)
        refine .inl ⟨i, hi, by rw [e, subst_numeral], ?_⟩
        rw [← e₂]
        exact Term.subst_of_ground (ground_of_isValue (hclosed c hc i e)) σ
      · obtain rfl := eq_of_guard_eq hdis hc hc₀ (e.trans e₀.symm)
        obtain ⟨n, hn⟩ := isValue_nat_iff.mp (hσ y sortNat hy)
        refine .inr ⟨n, ?_, ?_⟩
        · rw [e, subst_succIter]
          show succIter k (σ y) = _
          rw [hn, succIter_numeral]
        · rw [SourceDualDescent.subst_subst]
          refine Term.subst_congr_hasVar _ _ fun x hx => ?_
          rw [huvars x hx]
          exact hn
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
      · obtain ⟨c, hc, e₁, e₂⟩ := hheads i hi
        refine ⟨c, hc, natValueSubst c.1, closedSorted_natValueSubst _, by rw [e₁, subst_numeral],
          ?_⟩
        rw [← e₂]
        exact Term.subst_of_ground (ground_of_isValue (hclosed c hc i e₁)) _
      · refine ⟨c₀, hc₀, _, closedSorted_update (closedSorted_natValueSubst c₀.1) hy n,
          by rw [e₀, subst_update_succIter_self], ?_⟩
        rw [SourceDualDescent.subst_subst]
        refine Term.subst_congr_hasVar _ _ fun x hx => ?_
        rw [huvars x hx]
        exact ite_eq_left rfl

/-! ## A2's shape, as a predicate on relations -/

/-- **`R` has A2's shape at `B`: `k` constants, then one tail** (support; ledger G3.PM; IK report
§1.2, l. 193, "[sⁱ(0) ↦ b_i (i < k)] ⊎ [s^k(x) ↦ t(x)], with b_i ∈ V_B and vars(t) ⊆ {x}"): the
conclusion of the target `arrowsOutOfNat`, named, for the relations that are not given as arrows'
(the functional members, the functions of PM). `R` relates the numeral `i < k` to a closed value
`b_i` of `B`, and `k + n` to `t(n)`, `t` a term of `T_B` over the one variable `0`, of sort `N`. -/
def IsUnaryNormalForm (B : CaseSort natSignature.Base)
    (R : Term signature → Term signature → Prop) : Prop :=
  ∃ (k : Nat) (heads : Nat → Term signature) (Γ : SortCtx natSignature) (t : Term signature),
    (∀ i, i < k → IsValue natSignature B (heads i)) ∧ Γ 0 = some sortNat ∧
    InT natSignature Γ B t ∧ (∀ x, t.HasVar x → x = 0) ∧
    ∀ x z, R x z ↔ (∃ i, i < k ∧ x = numeral i ∧ z = heads i) ∨
      ∃ n, x = numeral (k + n) ∧ z = Term.subst (fun _ => numeral n) t

/-- **The relation of a case-defined arrow out of `N` has A2's shape** (generated; ledger G3.PM,
given S0.* and S3.N): `arrowsOutOfNat_holds`, read with `IsUnaryNormalForm`. -/
theorem isUnaryNormalForm_of_caseArrow {κ : Nat → Option (CaseSort natSignature.Base)}
    {a b : Nat} {B : CaseSort natSignature.Base} {f : RawConstellation signature}
    (ha : κ a = some sortNat) (hb : κ b = some B) (hf : CaseArrow κ a b f) :
    IsUnaryNormalForm B
      (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :=
  arrowsOutOfNat_holds κ a b B ha hb f hf

/-- **A2's shape is a property of the relation** (support; ledger G3.PM). -/
theorem IsUnaryNormalForm.congr {B : CaseSort natSignature.Base}
    {R R' : Term signature → Term signature → Prop} (h : ∀ x z, R x z ↔ R' x z)
    (hR : IsUnaryNormalForm B R) : IsUnaryNormalForm B R' :=
  let ⟨k, heads, Γ, t, h₁, h₂, h₃, h₄, h₅⟩ := hR
  ⟨k, heads, Γ, t, h₁, h₂, h₃, h₄, fun x z => (h x z).symm.trans (h₅ x z)⟩

/-- **A relation of A2's shape into `N` is, from some `k` on, a constant or a translation**
(support; ledger G3.PM; IK report l. 198, "M(N, N): the finitely patterned maps, constant or n ↦ n
+ d (d ∈ ℤ) from some k on"): the tail's term, a term of `T_N` over the variable `0`, is a numeral
`c` or `s^c(x₀)` (`inT_nat_iff`), so `k + n` goes to `c`, or to `c + n`. The translation is by
`c - k`, which may be negative; it is stated without subtraction. -/
theorem IsUnaryNormalForm.tail_nat {R : Term signature → Term signature → Prop}
    (hR : IsUnaryNormalForm sortNat R) :
    ∃ k c, (∀ n z, R (numeral (k + n)) z ↔ z = numeral c) ∨
      ∀ n z, R (numeral (k + n)) z ↔ z = numeral (c + n) := by
  obtain ⟨k, heads, Γ, t, -, -, ht, -, hrel⟩ := hR
  have key : ∀ n z, R (numeral (k + n)) z ↔ z = Term.subst (fun _ => numeral n) t := by
    intro n z
    rw [hrel]
    constructor
    · rintro (⟨i, hi, e, -⟩ | ⟨m, e, rfl⟩)
      · exact absurd (numeral_injective e) (by omega)
      · rw [Nat.add_left_cancel (numeral_injective e)]
    · rintro rfl
      exact .inr ⟨n, rfl, rfl⟩
  rcases inT_nat_iff.mp ht with ⟨c, rfl⟩ | ⟨c, y, -, rfl⟩
  · exact ⟨k, c, .inl fun n z => by rw [key, subst_numeral]⟩
  · refine ⟨k, c, .inr fun n z => ?_⟩
    rw [key, subst_succIter]
    show z = succIter c (numeral n) ↔ _
    rw [succIter_numeral]

end TranscendentalSyntax.MLL.CaseTyped.Naturals
