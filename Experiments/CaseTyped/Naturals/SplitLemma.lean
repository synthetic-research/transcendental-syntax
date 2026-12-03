import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.ConsumerTests

/-!
# R_c⁺ with N: the split lemma and the realisable sets of N

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module opens P3's third proof wave, in the order the
reviews of #521 and #524 set (6157090302, item 6, and 6157092229, item 7: "linearisation/term
separation, unary normal forms, parity obstruction … PM adequacy"), with the two targets of P3's
item 3 that the others read: IK's Lemma N1, `splitLemma`, and IF's Lemma R_N, `realisableNat`.

**What it proves.**
- *Unification at N* (`unifiable_numeral_numeral_iff`, `unifiable_numeral_succIter_var_iff`,
  `unifiable_succIter_var`): two numerals unify iff they are equal; `sⁿ(z)` and `s^k(y)` unify iff
  `k ≤ n`; two tails `s^k(y)` and `s^k'(y')` always unify. With `succIter_var_ne_numeral` and
  `succIter_var_inj`, the two kinds of terms of `T_N` are apart, and each is read off uniquely.
- *Numerals under substitution* (`subst_numeral`, `succIter_numeral`, `closedSorted_update`,
  `subst_update_succIter_self`, `subst_update_succIter_of_ne`): a numeral is closed, a tail
  `s^n(y)` at `y ↦ m` is `n + m`, and a closed sorted substitution changed to a numeral at a
  variable of sort `N` is one. The term lemma and A2 read them.
- *A family of guards of N has a tail, or its numerals are bounded* (`exists_tail_or_bound`), by
  the classification of the terms of `T_N` (`inT_nat_iff`), guard by guard.
- *The split lemma* (`splitLemma_holds`, the target `splitLemma`): a well-sorted family of
  pairwise non-unifiable guards of `N` is exhaustive iff its guards are, up to order, the numerals
  below some `k` and one tail `s^k(y)`.
- *The realisable sets of N* (`realisableNat_holds`, the target `realisableNat`): a set of terms is
  `⟦G⟧` for a nonempty well-sorted family of pairwise non-unifiable guards of `N` iff it is a
  nonempty set of numerals that is bounded or contains every numeral from some `m` on.
- *The same, with no excluded middle* (P3's fourth proof wave; the review of #525, 6164060826,
  item 1: "A decidable-predicate variant would be useful"). A realisable set decides its numerals,
  its family deciding those it covers (`familyCovers_numeral_or_not`,
  `shape_of_realisable_nat`); a set whose numerals are decided, nonempty, and bounded or cofinite,
  is realisable (`realisable_nat_of_decidable`, the converse for a decidable predicate, through
  `exists_list_below_of_decidable`); so the realisable sets are exactly those
  (`realisable_nat_iff_decidable`). And the target itself decides every proposition
  (`em_of_realisableNat`), by the set `{0} ∪ {1 : P}`.

**Source contract.** IK report §1.2, ll. 174–177, Lemma N1 ("A finite set of pairwise
non-unifiable terms of T_N covers ℕ iff it is split_k = {sⁱ(0) : i < k} ∪ {s^k(y)}. Proof. ⟦sⁿ(0)⟧
= {n} and ⟦sⁿ(y)⟧ = [n, ∞). Two variable patterns always unify. Finitely many singletons cannot
cover ℕ"); IF report l. 142, Lemma R_N ("The realisable subsets of ℕ are exactly the non-empty
finite and cofinite sets. A split is exhaustive iff it is some D_m. This is IK's split lemma"); IF
report l. 15 ("⟦sⁿ(z)⟧ = {n}, and ⟦sⁿ(y)⟧ = ↑n"); VIK report l. 24 and l. 128 ("Exhaustive disjoint
families from {sⁿ(0), sⁿ(y) : n ≤ 4} are exactly split_0 to split_4"); VIF report l. 36. Read-only
in the Gate 0 notes (reports/IK-final-report.md, reports/IF-final-report.md,
reports/VIK-final-report.md, reports/VIF-final-report.md).

**What is not claimed.** Anything about constellations, verdicts or arrows: these are facts about
guard families of `N`. That the guards of an arrow out of `N` are such a split is A2
(`arrowsOutOfNat`, in `CaseTyped.Naturals.UnaryArrows`). Nothing at another sort: at `N × N` a
realisable set need not be finite or cofinite, and exactness fails (`notExactNatPair`).

**Choices made here.**
- *The carrier of `N` is not enumerated.* The proofs read the guards, which are finitely many
  terms, each a numeral or a tail (`inT_nat_iff`); a family with no tail misses the numeral above
  its bound. A realising family does list a finite prefix of numerals
  (`realisable_nat_of_decidable`).
- *"Finite" and "cofinite"* are read as the target states them: bounded (`∃ m, ∀ n, Y (numeral n)
  → n < m`), or containing every numeral from some `m` on.
- *The split's order.* The target states the split up to a permutation of the guards; the proof
  compares two duplicate-free lists by their members (`perm_of_nodup_of_mem_iff`, proved by hand,
  core's `List.perm_ext_iff_of_nodup` and `List.nodup_range` using `Classical.choice`).
- *The realising family of a bounded or cofinite set* takes the numerals of the set below the
  bound, each under the empty sort context, and for a cofinite set the tail `s^m(x₀)` with every
  variable of sort `N`.
- *"A decidable predicate"* is read as a proposition, `Y (numeral n) ∨ ¬ Y (numeral n)` for each
  `n`, on the numerals only: a `DecidablePred` gives it, and it is what a realisable set has. The
  classical target is its instance at excluded middle; the proofs are not written twice.

**Choice.** `realisableNat_holds` and `exists_list_below` use `Classical.choice`: the numerals of
an arbitrary set below a bound are decided by excluded middle. It cannot be avoided: for a
proposition `P`, the set `{0} ∪ {1 : P}` is bounded, and a realising family decides `P`, its guards
being terms, which `em_of_realisableNat` proves from the target. Every other declaration here, the
split lemma and the four statements with no excluded middle among them
(`exists_list_below_of_decidable`, `familyCovers_numeral_or_not`, `shape_of_realisable_nat`,
`realisable_nat_of_decidable`, `realisable_nat_iff_decidable` and `em_of_realisableNat`), rests on
`propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: naturals. Generated here: `splitLemma_holds` (G3.PM, given S0.* and
S3.N), and `realisableNat_holds`, `shape_of_realisable_nat`, `realisable_nat_of_decidable`,
`realisable_nat_iff_decidable` and `em_of_realisableNat` (G3.IC, given S0.* and S3.N). Support,
proved: `exists_list_below_of_decidable` (S0.pres), `familyCovers_numeral_or_not` (S3.N),
`succIter_var_ne_numeral`, `succIter_var_inj`, `numeral_eq_succIter`, `inT_succIter_var`,
`hasVar_succIter_var`, `succIter_numeral`, `subst_numeral`, `closedSorted_update`,
`subst_update_succIter_self`, `subst_update_succIter_of_ne`, `unifiable_numeral_numeral_iff`,
`unifiable_numeral_succIter_var_iff`, `unifiable_succIter_var`, `exists_tail_or_bound`, `tailCtx`,
`inT_tail` (S3.N), `exists_list_below` (S0.pres) and `perm_of_nodup_of_mem_iff` (no ledger item).
The targets `splitLemma` (G3.PM) and `realisableNat` (G3.IC) are proved here.

**Imports.** `CaseTyped.Naturals.Constructors`, for the terms and values of `N` (`inT_nat_iff`,
`isValue_nat_iff`), their instance sets (`instanceSet_numeral_iff`,
`instanceSet_succIter_var_iff`) and the numerals (`numeral_injective`, `succIter_add`), and through
it the naturals' targets and `CaseTyped.Patterns` (`GuardFamily`, `DisjointFamily`,
`ExhaustiveFamily`, `Realisable`); `CaseTyped.ConsumerTests`, for `range_nodup`, the choice-free
form of core's `List.nodup_range`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The two kinds of terms of `T_N` -/

/-- **A tail `s^k(y)` is no numeral** (support; ledger S3.N). -/
theorem succIter_var_ne_numeral : ∀ (k y n : Nat), succIter k (.var y) ≠ numeral n
  | 0, _, 0 => fun h => ctorTerm_ne_var h.symm
  | 0, _, _ + 1 => fun h => ctorTerm_ne_var h.symm
  | _ + 1, _, 0 => fun h => zeroTerm_ne_succTerm _ h.symm
  | k + 1, y, n + 1 => fun h => succIter_var_ne_numeral k y n (succTerm_injective h)

/-- **A tail `s^k(y)` determines `k` and `y`** (support; ledger S3.N). -/
theorem succIter_var_inj : ∀ {k k' y y' : Nat},
    succIter k (.var y) = succIter k' (.var y') → k = k' ∧ y = y'
  | 0, 0, _, _, h => ⟨rfl, by injection h⟩
  | 0, _ + 1, _, _, h => absurd h.symm ctorTerm_ne_var
  | _ + 1, 0, _, _, h => absurd h ctorTerm_ne_var
  | k + 1, k' + 1, _, _, h => by
      obtain ⟨hk, hy⟩ := succIter_var_inj (k := k) (k' := k') (succTerm_injective h)
      exact ⟨congrArg (· + 1) hk, hy⟩

/-- **A numeral under `k` successors**: `sⁿ(z) = s^k(u)` only if `k ≤ n` (support; ledger S3.N).
-/
theorem numeral_eq_succIter : ∀ {k n : Nat} {u : Term signature},
    numeral n = succIter k u → k ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, h => absurd h (zeroTerm_ne_succTerm _)
  | k + 1, n + 1, _, h =>
      Nat.succ_le_succ (numeral_eq_succIter (k := k) (n := n) (succTerm_injective h))

/-- **The variable of a tail of `T_N` has the sort `N`** (support; ledger S3.N). -/
theorem inT_succIter_var {Γ : SortCtx natSignature} {k y : Nat}
    (h : InT natSignature Γ sortNat (succIter k (.var y))) : Γ y = some sortNat := by
  rcases inT_nat_iff.mp h with ⟨n, hn⟩ | ⟨n, y', hy', hn⟩
  · exact absurd hn (succIter_var_ne_numeral k y n)
  · rw [(succIter_var_inj hn).2]
    exact hy'

/-- **The only variable of a tail `s^k(y)` is `y`** (support; ledger S3.N). -/
theorem hasVar_succIter_var : ∀ {k y x : Nat}, (succIter k (.var y)).HasVar x → x = y
  | 0, _, _, h => Eq.symm h
  | k + 1, _, _, ⟨_, h⟩ => hasVar_succIter_var (k := k) h

/-! ## Numerals under substitution -/

/-- **`s^n(sᵐ(z)) = s^{n+m}(z)`** (support; ledger S3.N). -/
theorem succIter_numeral (n m : Nat) : succIter n (numeral m) = numeral (n + m) :=
  succIter_add n m zeroTerm

/-- **A numeral is closed** (support; ledger S3.N). -/
theorem subst_numeral (θ : Nat → Term signature) (n : Nat) :
    Term.subst θ (numeral n) = numeral n :=
  Term.subst_of_ground (ground_of_isValue (isValue_numeral n)) θ

/-- **A closed sorted substitution, changed to a numeral at a variable of sort `N`** (support;
ledger S3.N). -/
theorem closedSorted_update {Γ : SortCtx natSignature} {σ : Nat → Term signature}
    (hσ : ClosedSorted natSignature Γ σ) {y : Nat} (hy : Γ y = some sortNat) (m : Nat) :
    ClosedSorted natSignature Γ fun x => if x = y then numeral m else σ x := by
  intro x s hx
  show IsValue natSignature s (if x = y then numeral m else σ x)
  by_cases hxy : x = y
  · subst hxy
    rw [hy] at hx
    cases hx
    rw [ite_eq_left rfl]
    exact isValue_numeral m
  · rw [ite_eq_right hxy]
    exact hσ x s hx

/-- **A tail at the changed variable** (support; ledger S3.N): `s^n(y)` at `y ↦ m` is `n + m`. -/
theorem subst_update_succIter_self (σ : Nat → Term signature) (y m n : Nat) :
    Term.subst (fun x => if x = y then numeral m else σ x) (succIter n (.var y)) =
      numeral (n + m) := by
  rw [subst_succIter]
  show succIter n (if y = y then numeral m else σ y) = _
  rw [ite_eq_left rfl, succIter_numeral]

/-- **A tail at another variable** (support; ledger S3.N): the change at `y` is not seen. -/
theorem subst_update_succIter_of_ne (σ : Nat → Term signature) {y y' : Nat} (h : y' ≠ y)
    (m n : Nat) :
    Term.subst (fun x => if x = y then numeral m else σ x) (succIter n (.var y')) =
      Term.subst σ (succIter n (.var y')) := by
  rw [subst_succIter, subst_succIter]
  show succIter n (if y' = y then numeral m else σ y') = succIter n (σ y')
  rw [ite_eq_right h]

/-! ## Unification at N -/

/-- **Two numerals unify iff they are equal** (support; ledger S3.N). -/
theorem unifiable_numeral_numeral_iff {m n : Nat} :
    LocalisedStellar.Unifiable (numeral m) (numeral n) ↔ m = n := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [Term.subst_of_ground (ground_of_isValue (isValue_numeral m)),
      Term.subst_of_ground (ground_of_isValue (isValue_numeral n))] at e
    exact numeral_injective e
  · rintro rfl
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩

/-- **`sⁿ(z)` and `s^k(y)` unify iff `k ≤ n`** (support; ledger S3.N; IF report l. 15, "⟦sⁿ(y)⟧ =
↑n"). -/
theorem unifiable_numeral_succIter_var_iff {n k y : Nat} :
    LocalisedStellar.Unifiable (numeral n) (succIter k (.var y)) ↔ k ≤ n := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [Term.subst_of_ground (ground_of_isValue (isValue_numeral n)), subst_succIter] at e
    exact numeral_eq_succIter e
  · intro h
    refine ⟨fun x => .var x, fun _ => numeral (n - k), ?_⟩
    rw [Term.subst_var, subst_succIter]
    show numeral n = succIter k (numeral (n - k))
    rw [show numeral (n - k) = succIter (n - k) zeroTerm from rfl, succIter_add,
      Nat.add_sub_cancel' h]
    rfl

/-- **Two tails always unify** (support; ledger S3.N; IK report l. 176, "Two variable patterns
always unify"): `s^k(y)` and `s^k'(y')` have the common instance `k + k'`. -/
theorem unifiable_succIter_var (k y k' y' : Nat) :
    LocalisedStellar.Unifiable (succIter k (.var y)) (succIter k' (.var y')) := by
  refine ⟨fun _ => numeral k', fun _ => numeral k, ?_⟩
  rw [subst_succIter, subst_succIter]
  show succIter k (succIter k' zeroTerm) = succIter k' (succIter k zeroTerm)
  rw [succIter_add, succIter_add, Nat.add_comm]

/-! ## A family of guards of N -/

/-- **A family of guards of `N` has a tail, or its numerals are bounded** (support; ledger S3.N; IK
report l. 177, "Finitely many singletons cannot cover ℕ"): each guard is a numeral or a tail
(`inT_nat_iff`). No value of `N` is enumerated: the guards are read. -/
theorem exists_tail_or_bound : ∀ G : GuardFamily natSignature,
    WellSortedFamily natSignature sortNat G →
    (∃ g ∈ G, ∃ k y, g.1 y = some sortNat ∧ g.2 = succIter k (.var y)) ∨
      ∃ m, ∀ g ∈ G, ∃ n, n < m ∧ g.2 = numeral n
  | [], _ => .inr ⟨0, fun _ h => nomatch h⟩
  | g :: G, hws => by
      rcases inT_nat_iff.mp (hws g List.mem_cons_self) with ⟨n, hn⟩ | ⟨k, y, hy, hk⟩
      · rcases exists_tail_or_bound G fun g' hg' => hws g' (List.mem_cons_of_mem _ hg') with
          ⟨g', hg', h⟩ | ⟨m, hm⟩
        · exact .inl ⟨g', List.mem_cons_of_mem _ hg', h⟩
        · refine .inr ⟨max m (n + 1), fun g' hg' => ?_⟩
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact ⟨n, by omega, hn⟩
          · obtain ⟨n', hn', e⟩ := hm g' hg'
            exact ⟨n', by omega, e⟩
      · exact .inl ⟨g, List.mem_cons_self, k, y, hy, hk⟩

/-! ## The split lemma -/

/-- **Two duplicate-free lists with the same members are permutations of each other** (support; no
ledger item), proved by hand: core's `List.perm_ext_iff_of_nodup` uses `Classical.choice`. -/
theorem perm_of_nodup_of_mem_iff {α : Type} : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, h => by
      rw [eq_nil_of_forall_not_mem fun a ha => nomatch (h a).mpr ha]
  | a :: l, l₂, h₁, h₂, h => by
      obtain ⟨s, t, rfl⟩ := List.append_of_mem ((h a).mp List.mem_cons_self)
      obtain ⟨hal, hl⟩ := List.nodup_cons.mp h₁
      obtain ⟨hs, hat, hcross⟩ := List.pairwise_append.mp h₂
      obtain ⟨hta, ht⟩ := List.pairwise_cons.mp hat
      have has : a ∉ s ++ t := fun ha => (List.mem_append.mp ha).elim
        (fun ha => hcross a ha a List.mem_cons_self rfl) fun ha => hta a ha rfl
      have ih : l.Perm (s ++ t) := perm_of_nodup_of_mem_iff hl
        (List.pairwise_append.mpr ⟨hs, ht, fun x hx y hy =>
          hcross x hx y (List.mem_cons_of_mem _ hy)⟩) fun b => by
        constructor
        · intro hb
          rcases List.mem_append.mp ((h b).mp (List.mem_cons_of_mem _ hb)) with hb' | hb'
          · exact List.mem_append_left _ hb'
          · rcases List.mem_cons.mp hb' with rfl | hb'
            · exact absurd hb hal
            · exact List.mem_append_right _ hb'
        · intro hb
          have hb' : b ∈ s ++ a :: t := (List.mem_append.mp hb).elim
            (fun hb => List.mem_append_left _ hb)
            fun hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb)
          rcases List.mem_cons.mp ((h b).mpr hb') with rfl | hb''
          · exact absurd hb has
          · exact hb''
      exact (ih.cons a).trans List.perm_middle.symm

/-- **`splitLemma`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.2,
ll. 174–177, Lemma N1; IF report l. 142; VIK report l. 24 and l. 128): a well-sorted family of
pairwise non-unifiable guards of `N` is exhaustive iff its guards are, up to order, the numerals
below some `k` and one tail `s^k(y)`.

(⇒) An exhaustive family has a tail `s^k(y)`: otherwise its guards are numerals below some `m`
(`exists_tail_or_bound`), and `m` is covered by none. Every other guard does not unify with the
tail, so it is no tail (`unifiable_succIter_var`) and is a numeral below `k`
(`unifiable_numeral_succIter_var_iff`); no two of them are equal, equal terms being unifiable; and
every numeral below `k`, which the tail does not cover, is covered by one of them, so is one of
them. Two duplicate-free lists with the same members are permutations of each other.

(⇐) A numeral below `k` is a guard; one from `k` on is an instance of the tail, whose variable has
the sort `N` by well-sortedness. -/
theorem splitLemma_holds : splitLemma := by
  intro G hws hdis
  constructor
  · intro hex
    rcases exists_tail_or_bound G hws with ⟨g₀, hg₀, k, y, hy, hg₀e⟩ | ⟨m, hm⟩
    · obtain ⟨G₁, G₂, rfl⟩ := List.append_of_mem hg₀
      obtain ⟨hp₁, hp₂, hcross⟩ := List.pairwise_append.mp hdis
      obtain ⟨hhead, hp₂⟩ := List.pairwise_cons.mp hp₂
      -- the other guards do not unify with the tail
      have hrest : ∀ g ∈ G₁ ++ G₂, ∃ n, n < k ∧ g.2 = numeral n := by
        intro g hg
        have hnu : ¬ LocalisedStellar.Unifiable g.2 (succIter k (.var y)) := by
          rw [← hg₀e]
          rcases List.mem_append.mp hg with hg | hg
          · exact hcross g hg g₀ List.mem_cons_self
          · exact fun h => hhead g hg h.symm
        have hgG : g ∈ G₁ ++ g₀ :: G₂ := by
          rcases List.mem_append.mp hg with hg | hg
          · exact List.mem_append_left _ hg
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
        rcases inT_nat_iff.mp (hws g hgG) with ⟨n, hn⟩ | ⟨n, y', -, hn⟩
        · refine ⟨n, Nat.lt_of_not_le fun hkn => hnu ?_, hn⟩
          rw [hn]
          exact unifiable_numeral_succIter_var_iff.mpr hkn
        · rw [hn] at hnu
          exact absurd (unifiable_succIter_var n y' k y) hnu
      -- they are pairwise distinct
      have hnd : ((G₁ ++ G₂).map Prod.snd).Nodup := by
        refine List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} hab e => hab ?_)
          (List.pairwise_append.mpr ⟨hp₁, hp₂, fun a ha b hb =>
            hcross a ha b (List.mem_cons_of_mem _ hb)⟩))
        rw [e]
        exact ⟨fun x => .var x, fun x => .var x, rfl⟩
      have hnd' : ((List.range k).map numeral).Nodup :=
        List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} hab e => hab (numeral_injective e))
          (range_nodup k))
      -- and they are the numerals below `k`
      have hmem : ∀ t, t ∈ (G₁ ++ G₂).map Prod.snd ↔ t ∈ (List.range k).map numeral := by
        intro t
        constructor
        · intro ht
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
          obtain ⟨n, hn, e⟩ := hrest g hg
          exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, e.symm⟩
        · intro ht
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
          have hn := List.mem_range.mp hn
          obtain ⟨g, hg, hinst⟩ := hex (numeral n) (isValue_numeral n)
          have hgr : g ∈ G₁ ++ G₂ := by
            rcases List.mem_append.mp hg with hg | hg
            · exact List.mem_append_left _ hg
            · rcases List.mem_cons.mp hg with rfl | hg
              · rw [hg₀e] at hinst
                obtain ⟨j, hj⟩ := (instanceSet_succIter_var_iff hy).mp hinst
                exact absurd (numeral_injective hj) (by omega)
              · exact List.mem_append_right _ hg
          obtain ⟨n', -, e⟩ := hrest g hgr
          rw [e] at hinst
          exact List.mem_map.mpr ⟨g, hgr, e.trans (instanceSet_numeral_iff.mp hinst).symm⟩
      have hperm := perm_of_nodup_of_mem_iff hnd hnd' hmem
      rw [List.map_append] at hperm
      refine ⟨k, y, ?_⟩
      rw [List.map_append, List.map_cons, hg₀e]
      exact List.perm_middle.trans ((List.perm_append_comm (l₁ := [succIter k (.var y)])).trans
        (hperm.append_right _))
    · -- no tail: the numeral above the bound is covered by no guard
      obtain ⟨g, hg, hinst⟩ := hex (numeral m) (isValue_numeral m)
      obtain ⟨n, hn, e⟩ := hm g hg
      rw [e] at hinst
      exact absurd (numeral_injective (instanceSet_numeral_iff.mp hinst)) (by omega)
  · rintro ⟨k, y, hperm⟩ v hv
    obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hv
    by_cases hn : n < k
    · have hmem : numeral n ∈ G.map Prod.snd := hperm.mem_iff.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))
      obtain ⟨g, hg, e⟩ := List.mem_map.mp hmem
      exact ⟨g, hg, by rw [e]; exact instanceSet_numeral_iff.mpr rfl⟩
    · have hmem : succIter k (.var y) ∈ G.map Prod.snd := hperm.mem_iff.mpr
        (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨g, hg, e⟩ := List.mem_map.mp hmem
      have hin := hws g hg
      rw [e] at hin
      refine ⟨g, hg, ?_⟩
      rw [e]
      exact (instanceSet_succIter_var_iff (inT_succIter_var hin)).mpr
        ⟨n - k, by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hn)]⟩

/-! ## The realisable sets of N -/

/-- **The members of a decidable set of numbers below a bound, listed** (support; ledger S0.pres):
a duplicate-free list of the `n < m` with `P n`, when `P n` or its negation holds of each `n`. No
excluded middle: the hypothesis decides `P`. -/
theorem exists_list_below_of_decidable (P : Nat → Prop) (hP : ∀ n, P n ∨ ¬ P n) :
    ∀ m : Nat, ∃ l : List Nat, l.Nodup ∧ ∀ n, n ∈ l ↔ n < m ∧ P n
  | 0 => ⟨[], List.nodup_nil, fun _ => ⟨(fun h => nomatch h), fun h => absurd h.1 (by omega)⟩⟩
  | m + 1 => by
      obtain ⟨l, hnd, hl⟩ := exists_list_below_of_decidable P hP m
      rcases hP m with hPm | hPm
      · refine ⟨m :: l, List.nodup_cons.mpr ⟨fun h => absurd ((hl m).mp h).1 (by omega), hnd⟩,
          fun n => ?_⟩
        rw [List.mem_cons, hl]
        constructor
        · rintro (rfl | ⟨h₁, h₂⟩)
          · exact ⟨by omega, hPm⟩
          · exact ⟨by omega, h₂⟩
        · rintro ⟨h₁, h₂⟩
          by_cases hnm : n = m
          · exact .inl hnm
          · exact .inr ⟨by omega, h₂⟩
      · refine ⟨l, hnd, fun n => ?_⟩
        rw [hl]
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨by omega, h₂⟩
        · rintro ⟨h₁, h₂⟩
          refine ⟨?_, h₂⟩
          by_cases hnm : n = m
          · exact absurd (hnm ▸ h₂) hPm
          · omega

/-- **The members of a set of numbers below a bound, listed** (support; ledger S0.pres),
classically: a duplicate-free list of the `n < m` with `P n`. Excluded middle decides `P`
(`exists_list_below_of_decidable`). -/
theorem exists_list_below (P : Nat → Prop) :
    ∀ m : Nat, ∃ l : List Nat, l.Nodup ∧ ∀ n, n ∈ l ↔ n < m ∧ P n :=
  exists_list_below_of_decidable P fun n => Classical.em (P n)

/-- **The sort context of a tail guard** (support; ledger S3.N): every variable of sort `N`. -/
def tailCtx : SortCtx natSignature := fun _ => some sortNat

/-- **The tail `s^m(x₀)` is a term of `T_N`** under `tailCtx` (support; ledger S3.N). -/
theorem inT_tail (m : Nat) : InT natSignature tailCtx sortNat (succIter m (.var 0)) :=
  inT_nat_iff.mpr (.inr ⟨m, 0, rfl, rfl⟩)

/-- **A family of guards of `N` decides the numerals it covers** (support; ledger S3.N): a numeral
is an instance of one of the guards, or of none. A guard is a numeral `i`, which covers `n` iff
`n = i`, or a tail `s^k(y)`, which covers `n` iff `k ≤ n` (`inT_nat_iff`), guard by guard. No
excluded middle. -/
theorem familyCovers_numeral_or_not : ∀ G : GuardFamily natSignature,
    WellSortedFamily natSignature sortNat G → ∀ n : Nat,
      FamilyCovers natSignature G (numeral n) ∨ ¬ FamilyCovers natSignature G (numeral n)
  | [], _, _ => .inr fun ⟨_, h, _⟩ => nomatch h
  | g :: G, hws, n => by
      have hhead : InstanceSet natSignature g.1 g.2 (numeral n) ∨
          ¬ InstanceSet natSignature g.1 g.2 (numeral n) := by
        rcases inT_nat_iff.mp (hws g List.mem_cons_self) with ⟨i, hi⟩ | ⟨k, y, hy, hk⟩
        · rw [hi, instanceSet_numeral_iff]
          by_cases hni : n = i
          · exact .inl (by rw [hni])
          · exact .inr fun e => hni (numeral_injective e)
        · rw [hk, instanceSet_succIter_var_iff hy]
          by_cases hkn : k ≤ n
          · exact .inl ⟨n - k, by rw [Nat.add_sub_cancel' hkn]⟩
          · exact .inr fun ⟨m, e⟩ => hkn (by have := numeral_injective e; omega)
      rcases hhead with h | h
      · exact .inl ⟨g, List.mem_cons_self, h⟩
      · rcases familyCovers_numeral_or_not G
            (fun g' hg' => hws g' (List.mem_cons_of_mem _ hg')) n with h' | h'
        · obtain ⟨g', hg', hinst⟩ := h'
          exact .inl ⟨g', List.mem_cons_of_mem _ hg', hinst⟩
        · refine .inr fun ⟨g', hg', hinst⟩ => ?_
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact h hinst
          · exact h' ⟨g', hg', hinst⟩

/-- **A realisable set of `N` is decidable on the numerals, nonempty, and bounded or cofinite**
(generated; ledger G3.IC, given S0.* and S3.N; IF report l. 142, Lemma R_N; the review of #525,
6164060826, item 1): the (⇒) of `realisableNat`, with the decidability that its converse needs.
The realising family decides the numerals it covers (`familyCovers_numeral_or_not`). The first
guard has an instance. If some guard is a tail `s^k(y)`, every numeral from `k` on is covered; if
none is, the guards are numerals below some `m` (`exists_tail_or_bound`). No excluded middle. -/
theorem shape_of_realisable_nat {Y : Term signature → Prop}
    (h : Realisable natSignature sortNat Y) :
    (∀ n, Y (numeral n) ∨ ¬ Y (numeral n)) ∧ (∀ v, Y v → IsValue natSignature sortNat v) ∧
      (∃ v, Y v) ∧
      ((∃ m, ∀ n, Y (numeral n) → n < m) ∨ ∃ m, ∀ n, m ≤ n → Y (numeral n)) := by
  obtain ⟨G, hne, hws, -, hY⟩ := h
  refine ⟨fun n => ?_, fun v hv => ((hY v).mp hv).1, ?_, ?_⟩
  · rcases familyCovers_numeral_or_not G hws n with hc | hc
    · exact .inl ((hY _).mpr ⟨isValue_numeral n, hc⟩)
    · exact .inr fun hn => hc ((hY _).mp hn).2
  · obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
    rcases inT_nat_iff.mp (hws g hg) with ⟨n, hn⟩ | ⟨n, y, hy, hn⟩
    · exact ⟨numeral n, (hY _).mpr ⟨isValue_numeral n, g, hg, by
        rw [hn]; exact instanceSet_numeral_iff.mpr rfl⟩⟩
    · exact ⟨numeral n, (hY _).mpr ⟨isValue_numeral n, g, hg, by
        rw [hn]; exact (instanceSet_succIter_var_iff hy).mpr ⟨0, rfl⟩⟩⟩
  · rcases exists_tail_or_bound G hws with ⟨g, hg, k, y, hy, e⟩ | ⟨m, hm⟩
    · refine .inr ⟨k, fun n hn => (hY _).mpr ⟨isValue_numeral n, g, hg, ?_⟩⟩
      rw [e]
      exact (instanceSet_succIter_var_iff hy).mpr ⟨n - k, by rw [Nat.add_sub_cancel' hn]⟩
    · refine .inl ⟨m, fun n hn => ?_⟩
      obtain ⟨-, g, hg, hinst⟩ := (hY _).mp hn
      obtain ⟨n', hn', e⟩ := hm g hg
      rw [e] at hinst
      rw [numeral_injective (instanceSet_numeral_iff.mp hinst)]
      exact hn'

/-- **A decidable, nonempty set of numerals that is bounded or cofinite is realisable** (generated;
ledger G3.IC, given S0.* and S3.N; IF report l. 142, Lemma R_N; the review of #525, 6164060826,
item 1: "The reverse direction uses excluded middle to list an arbitrary bounded predicate … A
decidable-predicate variant would be useful"): the (⇐) of `realisableNat` for a set whose numerals
are decided, with no excluded middle. The numerals of the set below the bound `m`, listed without
repetition (`exists_list_below_of_decidable`), are pairwise non-unifiable guards; for a cofinite
set the tail `s^m(x₀)` joins them, which unifies with none of them
(`unifiable_numeral_succIter_var_iff`). A finite prefix of numerals is listed; the carrier of `N`
is not enumerated. The hypothesis is a proposition, `Y (numeral n) ∨ ¬ Y (numeral n)` for each
`n`; a `DecidablePred` gives it (`Decidable.em`), and it is necessary
(`shape_of_realisable_nat`). -/
theorem realisable_nat_of_decidable {Y : Term signature → Prop}
    (hdec : ∀ n, Y (numeral n) ∨ ¬ Y (numeral n))
    (hval : ∀ v, Y v → IsValue natSignature sortNat v) (hne : ∃ v, Y v)
    (hfc : (∃ m, ∀ n, Y (numeral n) → n < m) ∨ ∃ m, ∀ n, m ≤ n → Y (numeral n)) :
    Realisable natSignature sortNat Y := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨n₀, rfl⟩ := isValue_nat_iff.mp (hval v₀ hv₀)
  -- the numerals of `Y` below a bound, as guards under the empty context
  have hnum : ∀ l : List Nat, l.Nodup →
      WellSortedFamily natSignature sortNat
          (l.map fun n => ((fun _ => none : SortCtx natSignature), numeral n)) ∧
        DisjointFamily natSignature
          (l.map fun n => ((fun _ => none : SortCtx natSignature), numeral n)) ∧
        ∀ v, FamilyCovers natSignature
            (l.map fun n => ((fun _ => none : SortCtx natSignature), numeral n)) v ↔
          ∃ n ∈ l, v = numeral n := by
    intro l hnd
    refine ⟨fun g hg => ?_, ?_, fun v => ⟨?_, ?_⟩⟩
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hg
      exact isValue_iff_inT_none.mp (isValue_numeral n)
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun {a b} hab hu => hab (unifiable_numeral_numeral_iff.mp hu)) hnd)
    · rintro ⟨g, hg, hinst⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hg
      exact ⟨n, hn, instanceSet_numeral_iff.mp hinst⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, instanceSet_numeral_iff.mpr rfl⟩
  rcases hfc with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- bounded: the numerals of `Y`
    obtain ⟨l, hnd, hl⟩ := exists_list_below_of_decidable (fun n => Y (numeral n)) hdec m
    obtain ⟨hws, hdis, hcov⟩ := hnum l hnd
    refine ⟨_, fun h => ?_, hws, hdis, fun v => ⟨fun hv => ?_, ?_⟩⟩
    · have h₀ : n₀ ∈ l := (hl n₀).mpr ⟨hm n₀ hv₀, hv₀⟩
      rw [List.map_eq_nil_iff.mp h] at h₀
      cases h₀
    · obtain ⟨n, rfl⟩ := isValue_nat_iff.mp (hval v hv)
      exact ⟨isValue_numeral n, (hcov _).mpr ⟨n, (hl n).mpr ⟨hm n hv, hv⟩, rfl⟩⟩
    · rintro ⟨-, hc⟩
      obtain ⟨n, hn, rfl⟩ := (hcov v).mp hc
      exact ((hl n).mp hn).2
  · -- cofinite: the numerals of `Y` below `m`, and the tail `s^m(x₀)`
    obtain ⟨l, hnd, hl⟩ := exists_list_below_of_decidable (fun n => Y (numeral n)) hdec m
    obtain ⟨hws, hdis, hcov⟩ := hnum l hnd
    refine ⟨(l.map fun n => ((fun _ => none : SortCtx natSignature), numeral n)) ++
        [(tailCtx, succIter m (.var 0))], fun h => ?_, fun g hg => ?_, ?_,
      fun v => ⟨fun hv => ?_, ?_⟩⟩
    · exact absurd (List.append_eq_nil_iff.mp h).2 (List.cons_ne_nil _ _)
    · rcases List.mem_append.mp hg with hg | hg
      · exact hws g hg
      · rw [List.mem_singleton.mp hg]
        exact inT_tail m
    · refine List.pairwise_append.mpr ⟨hdis, List.pairwise_singleton _ _, fun g hg g' hg' => ?_⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_singleton.mp hg']
      exact fun hu => absurd (unifiable_numeral_succIter_var_iff.mp hu)
        (Nat.not_le.mpr ((hl n).mp hn).1)
    · obtain ⟨n, rfl⟩ := isValue_nat_iff.mp (hval v hv)
      refine ⟨isValue_numeral n, ?_⟩
      by_cases hnm : n < m
      · obtain ⟨g, hg, hinst⟩ := (hcov (numeral n)).mpr ⟨n, (hl n).mpr ⟨hnm, hv⟩, rfl⟩
        exact ⟨g, List.mem_append_left _ hg, hinst⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          (instanceSet_succIter_var_iff (Γ := tailCtx) rfl).mpr
            ⟨n - m, by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hnm)]⟩⟩
    · rintro ⟨-, g, hg, hinst⟩
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨n, hn, rfl⟩ := (hcov v).mp ⟨g, hg, hinst⟩
        exact ((hl n).mp hn).2
      · rw [List.mem_singleton.mp hg] at hinst
        obtain ⟨j, rfl⟩ := (instanceSet_succIter_var_iff (Γ := tailCtx) rfl).mp hinst
        exact hm _ (Nat.le_add_right m j)

/-- **The realisable sets of `N`, with no excluded middle** (generated; ledger G3.IC, given S0.*
and S3.N; IF report l. 142, Lemma R_N: "The realisable subsets of ℕ are exactly the non-empty
finite and cofinite sets"; the review of #525, item 1): a set of terms is `⟦G⟧` for a nonempty
well-sorted family of pairwise non-unifiable guards of `N` iff its numerals are decided, its
members are values of `N`, it has one, and its numerals are bounded or hold every numeral from some
`m` on (`shape_of_realisable_nat`, `realisable_nat_of_decidable`). Classically the first clause
holds of every set, which gives `realisableNat`. -/
theorem realisable_nat_iff_decidable (Y : Term signature → Prop) :
    Realisable natSignature sortNat Y ↔
      (∀ n, Y (numeral n) ∨ ¬ Y (numeral n)) ∧ (∀ v, Y v → IsValue natSignature sortNat v) ∧
        (∃ v, Y v) ∧
        ((∃ m, ∀ n, Y (numeral n) → n < m) ∨ ∃ m, ∀ n, m ≤ n → Y (numeral n)) :=
  ⟨shape_of_realisable_nat, fun ⟨hdec, hval, hne, hfc⟩ =>
    realisable_nat_of_decidable hdec hval hne hfc⟩

/-- **`realisableNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IF report l. 142,
Lemma R_N: "The realisable subsets of ℕ are exactly the non-empty finite and cofinite sets"; IF
record 7238256438, l. 11; VIF report l. 36): a set of terms is `⟦G⟧` for a nonempty well-sorted
family of pairwise non-unifiable guards of `N` iff its members are values of `N`, it has one, and
its numerals are bounded or hold every numeral from some `m` on.

(⇒) `shape_of_realisable_nat`: the first guard has an instance; if some guard is a tail `s^k(y)`,
every numeral from `k` on is covered; if none is, the guards are numerals below some `m`
(`exists_tail_or_bound`).

(⇐) `realisable_nat_of_decidable`, the numerals of the set being decided by excluded middle: the
numerals of the set below the bound `m`, listed without repetition, are pairwise non-unifiable
guards; for a cofinite set the tail `s^m(x₀)` joins them. A finite prefix of numerals is listed;
the carrier of `N` is not enumerated. -/
theorem realisableNat_holds : realisableNat := fun _ =>
  ⟨fun h => (shape_of_realisable_nat h).2, fun ⟨hval, hne, hfc⟩ =>
    realisable_nat_of_decidable (fun _ => Classical.em _) hval hne hfc⟩

/-- **`realisableNat` decides every proposition** (generated; ledger G3.IC, given S0.* and S3.N;
the review of #525, 6164060826, item 1: "the {0} ∪ {1 : P} argument explains why this general
assertion cannot be uniformly constructive"): from the target, with no axiom of choice, `P ∨ ¬ P`
for every proposition `P`. The set `{0} ∪ {1 : P}` is nonempty and bounded, so by the target's (⇐)
it is realisable, and a realisable set decides its numerals (`shape_of_realisable_nat`), here
whether `1` is in it. So the excluded middle of `realisableNat_holds` cannot be avoided, and the
decidability hypothesis of `realisable_nat_of_decidable` cannot be dropped. -/
theorem em_of_realisableNat (h : realisableNat) (P : Prop) : P ∨ ¬ P := by
  have hY : Realisable natSignature sortNat fun v => v = numeral 0 ∨ (v = numeral 1 ∧ P) :=
    (h _).mpr ⟨fun v hv => by
        rcases hv with rfl | ⟨rfl, -⟩
        · exact isValue_numeral 0
        · exact isValue_numeral 1,
      ⟨numeral 0, .inl rfl⟩, .inl ⟨2, fun n hn => by
        rcases hn with e | ⟨e, -⟩
        · have := numeral_injective e
          omega
        · have := numeral_injective e
          omega⟩⟩
  rcases (shape_of_realisable_nat hY).1 1 with h₁ | h₁
  · rcases h₁ with e | ⟨-, hP⟩
    · exact absurd (numeral_injective e) (by omega)
    · exact .inl hP
  · exact .inr fun hP => h₁ (.inr ⟨rfl, hP⟩)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
