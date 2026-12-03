import Experiments.CaseTyped.Naturals.PM
import Experiments.CaseTyped.NegativeGuardProofs

/-!
# R_c⁺ with N: the functions of PM out of `N × N`, on a far quadrant

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module opens P3's fourth proof wave, in the order the
review of #525 sets (6164060826, item 7: "Complete addition obstruction: on a sufficiently far
quadrant of N×N every applicable linear guard is either a whole-product variable or two independent
tails, and a natural output can be constant or depend on just one N variable via a successor chain.
Addition varies in both coordinates; prove this for actual PM cells, not merely informal unary
composition"). It proves the general lemma on the cells of a presentation at `N × N`; the addition
obstruction, which is one use of it, is in `CaseTyped.Naturals.PMCalibration`.

**What it proves.**
- *The guards of `N × N`* (`natPairGuard_cases`): a term of `T_{N×N}` is a variable of sort
  `N × N`, or a pair of two tails `pair(s^a(y), s^b(y'))`, or a pair with a numeral component, and
  then, for some `M`, each of its instances `pair(m, n)` has `m < M` or `n < M`. In a linear guard
  the two tails are over two variables (`ne_of_linearTerm_pair_tails`, with
  `varOccurrences_succIter_var`).
- *The far quadrant of a family of guards* (`exists_quadrant_bound`): a family of guards of
  `N × N` has a bound `M` such that every guard with an instance `pair(m, n)`, `M ≤ m` and
  `M ≤ n`, is a variable of sort `N × N` or a pair of two tails. Neither linearity, nor
  disjointness, nor exhaustiveness is used: the guards are read.
- *The tail of a function of PM on the far quadrant* (`HasQuadrantTail`,
  `hasQuadrantTail_of_isPMFunction`): for every type `B` of `M_c^N`, a function of `PM(N × N, B)`
  is, on some quadrant `[M, ∞)²`, one term `t` of `T_B` over two variables of sort `N`: it relates
  `pair(M + p, M + q)` to `t(p, q)` and to nothing else. The cell that covers the corner `(M, M)`
  is a variable or two tails over two variables; it covers the whole quadrant, and no other cell
  meets the quadrant, two guards with a common instance being unifiable. Its output, over the
  guard's variables, is read at `x₀ ↦ p`, `x₁ ↦ q`.
- *Into `N`* (`HasQuadrantTail.tail_nat`): a term of `T_N` is a numeral or a tail over one
  variable, so on the quadrant the function is a constant `c`, or `c + p`, or `c + q`: "a natural
  output can be constant or depend on just one N variable via a successor chain".
- *The case-defined arrows out of `N × N`* (`hasQuadrantTail_of_caseArrow`), by K2's
  `image ⊆ PM`.

**Source contract.** IK report §1.5, ll. 309–311 ("Intrinsically [hand: me, from L]: PM(N^k, N)
consists of the functions that are a constant or a translation x_i + d on each cell of a finite
partition of ℕ^k into boxes (products of singletons and final segments); in general, each
N-position of an output is a constant or a translation of one input coordinate, and coordinates
may be shared (the diagonal)"), and l. 79, PM's presentations; IK report l. 82 and l. 307 ("Not
full in Set: parity, 2n, ⌊n/2⌋ and m + n are missing"). Read-only in the Gate 0 notes
(reports/IK-final-report.md). The review of #525 (6164060826), item 7, quoted above.

**What is not claimed.**
- IK's intrinsic description of `PM(N^k, N)` in full: only `k = 2`, and only the cell of the far
  quadrant. The cells with a numeral component, the boxes that are no quadrant, are not described.
- A normal form: the bound `M` and the term `t` are not unique, and nothing is said below the
  quadrant, where finitely many columns and rows remain; reading them, each by A2, is not done
  here.
- Anything about members that are not case-defined: for the functional ones it follows, through
  `CaseTyped.Naturals.PMMembers`. Nothing about products of `M_c^N` (`productsNat`, stated) or
  about `N × N ≇ N` (`notIsomorphicNat`, stated).

**Choices made here.**
- *The tail is stated for every output type `B`*, with the output read as a term over two
  variables, renamed `0` and `1`, of sort `N`; the reading into `N` is a corollary. A
  whole-product variable `w` is read through `w ↦ pair(s^M(x₀), s^M(x₁))`, so that both kinds of
  far cell give one statement.
- *The bound is taken at the guards*, by recursion on the family, as `exists_tail_or_bound` does at
  `N`: no value of `N` is enumerated.
- *A PM presentation is read directly*, through its cells, not through the case-defined arrow that
  realises it: so the PM statements here use no choice.

**Choice.** `hasQuadrantTail_of_caseArrow` uses `Classical.choice`, through K2's image clause
(Lemma L's Ramsey step, IC6). Every other declaration here rests on `propext` and `Quot.sound`
alone.

**Ledger** (plan §4). Scope: naturals. Generated here: `exists_quadrant_bound`,
`hasQuadrantTail_of_isPMFunction` and `hasQuadrantTail_of_caseArrow` (G3.PM, given S0.* and S3.N).
Support: `HasQuadrantTail` (G3.PM), and, proved, `HasQuadrantTail.congr` and
`HasQuadrantTail.tail_nat` (G3.PM), `varOccurrences_succIter_var`, `ne_of_linearTerm_pair_tails`
and `natPairGuard_cases` (S3.N). No target is proved here.

**Imports.** `CaseTyped.Naturals.PM`, for K2's image clause (`isPMFunction_of_caseArrow`), and
through it `CaseTyped.Naturals.UnaryArrows` (`eq_of_unifiable_guards`),
`CaseTyped.Naturals.Linearisation` (`InTWith.prod_cases`), `CaseTyped.Naturals.SplitLemma` (the
numerals under substitution, `tailCtx`) and the naturals' targets (`IsPMFunction`);
`CaseTyped.NegativeGuardProofs`, for `varOccurrences_pairTerm` alone.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The guards of `N × N` -/

/-- **The variable occurrences of a tail** (support; ledger S3.N): `s^k(y)` holds `y` once. -/
theorem varOccurrences_succIter_var : ∀ k y : Nat, varOccurrences (succIter k (.var y)) = [y]
  | 0, _ => rfl
  | k + 1, y => by
      show (List.ofFn fun (_ : Fin 1) => varOccurrences (succIter k (.var y))).flatten = [y]
      rw [varOccurrences_succIter_var k y]
      rfl

/-- **In a linear pair of two tails, the tails are over two variables** (support; ledger S3.N; the
review of #525, item 7, "two independent tails"). -/
theorem ne_of_linearTerm_pair_tails {a b y y' : Nat}
    (h : LinearTerm (pairTerm (succIter a (.var y)) (succIter b (.var y')))) : y ≠ y' := by
  unfold LinearTerm at h
  rw [varOccurrences_pairTerm, varOccurrences_succIter_var, varOccurrences_succIter_var] at h
  exact fun e => (List.nodup_cons.mp h).1 (e ▸ List.mem_singleton_self _)

/-- **The guards of `N × N`** (support; ledger S3.N; IK report l. 310, "boxes (products of
singletons and final segments)"): a term of `T_{N×N}` is a variable of sort `N × N`; or a pair of
two tails `pair(s^a(y), s^b(y'))`; or a pair with a numeral component `i`, and then each of its
instances `pair(m, n)` has `m < i + 1`, or `n < i + 1`. By the classification of the terms of
`T_N` (`inT_nat_iff`), component by component. -/
theorem natPairGuard_cases {Γ : SortCtx natSignature} {π : Term signature}
    (hπ : InT natSignature Γ (.prod sortNat sortNat) π) :
    (∃ w, Γ w = some (.prod sortNat sortNat) ∧ π = .var w) ∨
      (∃ a y b y', Γ y = some sortNat ∧ Γ y' = some sortNat ∧
        π = pairTerm (succIter a (.var y)) (succIter b (.var y'))) ∨
      ∃ M, ∀ (θ : Nat → Term signature) (m n : Nat),
        Term.subst θ π = pairTerm (numeral m) (numeral n) → m < M ∨ n < M := by
  rcases InTWith.prod_cases hπ with ⟨w, rfl, hw⟩ | ⟨u, v, rfl, hu, hv⟩
  · exact .inl ⟨w, hw.1, rfl⟩
  · rcases inT_nat_iff.mp hu with ⟨i, rfl⟩ | ⟨a, y, hy, rfl⟩
    · refine .inr (.inr ⟨i + 1, fun θ m n e => .inl ?_⟩)
      rw [subst_pairTerm, subst_numeral] at e
      rw [← numeral_injective (pairTerm_inj e).1]
      exact Nat.lt_succ_self i
    · rcases inT_nat_iff.mp hv with ⟨j, rfl⟩ | ⟨b, y', hy', rfl⟩
      · refine .inr (.inr ⟨j + 1, fun θ m n e => .inr ?_⟩)
        rw [subst_pairTerm, subst_numeral] at e
        rw [← numeral_injective (pairTerm_inj e).2]
        exact Nat.lt_succ_self j
      · exact .inr (.inl ⟨a, y, b, y', hy, hy', rfl⟩)

/-- **On a far quadrant of `N × N`, every guard that applies is a whole-product variable or two
tails** (generated; ledger G3.PM, given S0.* and S3.N; the review of #525, 6164060826, item 7: "on
a sufficiently far quadrant of N×N every applicable linear guard is either a whole-product variable
or two independent tails"; IK report l. 310): a well-sorted family of guards of `N × N` has a bound
`M` such that every guard with an instance `pair(m, n)`, `M ≤ m` and `M ≤ n`, is a variable of sort
`N × N` or a pair `pair(s^a(y), s^b(y'))`. The bound exceeds the numeral components of the guards
(`natPairGuard_cases`), by recursion on the family; no value of `N` is enumerated. Linearity is not
used: in a linear guard the two tails are independent (`ne_of_linearTerm_pair_tails`). -/
theorem exists_quadrant_bound : ∀ G : GuardFamily natSignature,
    WellSortedFamily natSignature (.prod sortNat sortNat) G →
    ∃ M, ∀ g ∈ G, ∀ (θ : Nat → Term signature) (m n : Nat), M ≤ m → M ≤ n →
      Term.subst θ g.2 = pairTerm (numeral m) (numeral n) →
      (∃ w, g.1 w = some (.prod sortNat sortNat) ∧ g.2 = .var w) ∨
        ∃ a y b y', g.1 y = some sortNat ∧ g.1 y' = some sortNat ∧
          g.2 = pairTerm (succIter a (.var y)) (succIter b (.var y'))
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | g :: G, hws => by
      obtain ⟨M, hM⟩ := exists_quadrant_bound G fun g' hg' => hws g' (List.mem_cons_of_mem _ hg')
      rcases natPairGuard_cases (hws g List.mem_cons_self) with h | h | ⟨M₀, h₀⟩
      · refine ⟨M, fun g' hg' θ m n hm hn e => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact .inl h
        · exact hM g' hg' θ m n hm hn e
      · refine ⟨M, fun g' hg' θ m n hm hn e => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact .inr h
        · exact hM g' hg' θ m n hm hn e
      · refine ⟨max M M₀, fun g' hg' θ m n hm hn e => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hg'
        · rcases h₀ θ m n e with h | h
          · exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_max_right M M₀) hm))
              (Nat.lt_irrefl m)
          · exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_max_right M M₀) hn))
              (Nat.lt_irrefl n)
        · exact hM g' hg' θ m n (Nat.le_trans (Nat.le_max_left M M₀) hm)
            (Nat.le_trans (Nat.le_max_left M M₀) hn) e

/-! ## The tail of a function of PM on the far quadrant -/

/-- **`R` has a tail on a far quadrant of `N × N`, at `B`** (support; ledger G3.PM; IK report
ll. 309–311, "each N-position of an output is a constant or a translation of one input coordinate",
on one box; the review of #525, item 7): there are a bound `M` and a term `t` of `T_B` over the two
variables `0` and `1`, of sort `N`, such that `R` relates `pair(M + p, M + q)` to `t(p, q)`, and to
nothing else. The analogue at `N × N` of the tail of A2's shape (`IsUnaryNormalForm`); below the
quadrant nothing is said. -/
def HasQuadrantTail (B : CaseSort natSignature.Base)
    (R : Term signature → Term signature → Prop) : Prop :=
  ∃ (M : Nat) (Γ : SortCtx natSignature) (t : Term signature),
    Γ 0 = some sortNat ∧ Γ 1 = some sortNat ∧ InT natSignature Γ B t ∧
    (∀ x, t.HasVar x → x = 0 ∨ x = 1) ∧
    ∀ p q z, R (pairTerm (numeral (M + p)) (numeral (M + q))) z ↔
      z = Term.subst (fun x => if x = 0 then numeral p else numeral q) t

/-- **A quadrant tail is a property of the relation** (support; ledger G3.PM). -/
theorem HasQuadrantTail.congr {B : CaseSort natSignature.Base}
    {R R' : Term signature → Term signature → Prop} (h : ∀ x z, R x z ↔ R' x z)
    (hR : HasQuadrantTail B R) : HasQuadrantTail B R' :=
  let ⟨M, Γ, t, h₁, h₂, h₃, h₄, h₅⟩ := hR
  ⟨M, Γ, t, h₁, h₂, h₃, h₄, fun p q z => (h _ z).symm.trans (h₅ p q z)⟩

/-- **A function of `PM(N × N, B)` has a tail on a far quadrant** (generated; ledger G3.PM, given
S0.* and S3.N; the review of #525, 6164060826, item 7; IK report ll. 309–311), for every type `B`
of `M_c^N`, read on the cells of a presentation, with no choice.

Let `M` be the bound of the presentation's guards (`exists_quadrant_bound`). The corner
`pair(M, M)` is covered by a cell `c₀`, the guards being exhaustive, and its guard is a variable
`w` of sort `N × N` or a pair of two tails `pair(s^a(y), s^b(y'))`, with `a, b ≤ M` and `y ≠ y'`,
the guard being linear. Either way every `pair(M + p, M + q)` is an instance of it, `w` going to
the pair, or `y` to `M − a + p` and `y'` to `M − b + q`. So `c₀` is the only cell that covers a
point of the quadrant, two guards with a common instance being unifiable
(`eq_of_unifiable_guards`), and the relation there is `c₀`'s. Its output `u` is over the guard's
variables: `t` is `u` at `w ↦ pair(s^M(x₀), s^M(x₁))`, or at `y ↦ s^{M−a}(x₀)`,
`y' ↦ s^{M−b}(x₁)`. No value of `N` is enumerated. -/
theorem hasQuadrantTail_of_isPMFunction {B : CaseSort natSignature.Base}
    {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction (.prod sortNat sortNat) B R) : HasQuadrantTail B R := by
  obtain ⟨cells, hcells, hdis, hex, hrel⟩ := hR
  have hws : WellSortedFamily natSignature (.prod sortNat sortNat)
      (cells.map fun c => (c.1, c.2.1)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact (hcells c hc).1
  obtain ⟨M, hM⟩ := exists_quadrant_bound _ hws
  -- the cell of the corner `(M, M)`
  obtain ⟨g, hg, θ₀, -, e₀⟩ := hex (pairTerm (numeral M) (numeral M))
    (InTWith.pair (isValue_numeral M) (isValue_numeral M))
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨-, hlin₀, ht₀, hvars₀⟩ := hcells c₀ hc₀
  -- it is enough to read that cell on the quadrant
  suffices h : ∃ t : Term signature, InT natSignature tailCtx B t ∧
      (∀ x, t.HasVar x → x = 0 ∨ x = 1) ∧
      ∀ p q, (∃ σ, ClosedSorted natSignature c₀.1 σ ∧
          Term.subst σ c₀.2.1 = pairTerm (numeral (M + p)) (numeral (M + q))) ∧
        ∀ σ, ClosedSorted natSignature c₀.1 σ →
          Term.subst σ c₀.2.1 = pairTerm (numeral (M + p)) (numeral (M + q)) →
          Term.subst σ c₀.2.2 =
            Term.subst (fun x => if x = 0 then numeral p else numeral q) t by
    obtain ⟨t, ht, htv, hpq⟩ := h
    refine ⟨M, tailCtx, t, rfl, rfl, ht, htv, fun p q z => ?_⟩
    obtain ⟨⟨σ₀, hσ₀, eσ₀⟩, hout⟩ := hpq p q
    rw [hrel]
    constructor
    · rintro ⟨c, hc, σ, hσ, e₁, rfl⟩
      obtain rfl : c = c₀ := eq_of_unifiable_guards hdis hc hc₀ ⟨σ, σ₀, e₁.trans eσ₀.symm⟩
      exact hout σ hσ e₁
    · rintro rfl
      exact ⟨c₀, hc₀, σ₀, hσ₀, eσ₀, hout σ₀ hσ₀ eσ₀⟩
  have htail : ∀ k j : Nat, InT natSignature tailCtx sortNat (succIter k (.var j)) :=
    fun k j => inT_nat_iff.mpr (.inr ⟨k, j, rfl, rfl⟩)
  rcases hM (c₀.1, c₀.2.1) (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩) θ₀ M M (Nat.le_refl M)
      (Nat.le_refl M) e₀ with ⟨w, hw, eπ⟩ | ⟨a, y, b, y', hy, hy', eπ⟩
  · -- a whole-product variable
    have eπ' : c₀.2.1 = .var w := eπ
    have hvw : ∀ x, c₀.2.2.HasVar x → x = w := fun x hx => by
      have h := hvars₀ x hx
      rw [eπ'] at h
      exact h.symm
    refine ⟨Term.subst (fun _ => pairTerm (succIter M (.var 0)) (succIter M (.var 1))) c₀.2.2,
      ?_, fun x hx => ?_, fun p q => ⟨?_, fun σ _ e => ?_⟩⟩
    · have ht' : InTWith natSignature (fun x s => x = w ∧ s = .prod sortNat sortNat) B c₀.2.2 :=
        InTWith.congr_vars ht₀ fun x s hx hxs => by
          obtain rfl := hvw x hx
          exact ⟨rfl, Option.some.inj (hxs.1.symm.trans hw)⟩
      exact InTWith.subst ht' fun x s hxs => by
        obtain ⟨-, rfl⟩ := hxs
        exact InTWith.pair (htail M 0) (htail M 1)
    · obtain ⟨_, -, hx'⟩ := exists_hasVar_of_hasVar_subst hx
      obtain ⟨_, ⟨j, hj⟩, hx'⟩ := hx'
      match j, hj, hx' with
      | 0, _, h => exact .inl (hasVar_succIter_var h)
      | 1, _, h => exact .inr (hasVar_succIter_var h)
    · refine ⟨fun x => if x = w then pairTerm (numeral (M + p)) (numeral (M + q))
        else natValueSubst c₀.1 x, fun x s hx => ?_, ?_⟩
      · show IsValue natSignature s (if x = w then _ else _)
        by_cases hxw : x = w
        · subst hxw
          rw [ite_eq_left rfl]
          cases Option.some.inj (hw.symm.trans hx)
          exact InTWith.pair (isValue_numeral _) (isValue_numeral _)
        · rw [ite_eq_right hxw]
          exact closedSorted_natValueSubst c₀.1 x s hx
      · rw [eπ']
        exact ite_eq_left rfl
    · rw [eπ'] at e
      rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun x hx => ?_
      rw [hvw x hx]
      show σ w = Term.subst _ (pairTerm (succIter M (.var 0)) (succIter M (.var 1)))
      rw [subst_pairTerm, subst_succIter, subst_succIter]
      show σ w = pairTerm (succIter M (numeral p)) (succIter M (numeral q))
      rw [succIter_numeral, succIter_numeral]
      exact e
  · -- two tails, over two variables
    have eπ' : c₀.2.1 = pairTerm (succIter a (.var y)) (succIter b (.var y')) := eπ
    have hyy : y ≠ y' := ne_of_linearTerm_pair_tails (eπ' ▸ hlin₀)
    have haM : a ≤ M := by
      rw [eπ', subst_pairTerm, subst_succIter] at e₀
      exact numeral_eq_succIter (pairTerm_inj e₀).1.symm
    have hbM : b ≤ M := by
      rw [eπ', subst_pairTerm, subst_succIter, subst_succIter] at e₀
      exact numeral_eq_succIter (pairTerm_inj e₀).2.symm
    have hvy : ∀ x, c₀.2.2.HasVar x → x = y ∨ x = y' := fun x hx => by
      have h := hvars₀ x hx
      rw [eπ'] at h
      obtain ⟨_, ⟨j, hj⟩, h⟩ := h
      match j, hj, h with
      | 0, _, h => exact .inl (hasVar_succIter_var h)
      | 1, _, h => exact .inr (hasVar_succIter_var h)
    refine ⟨Term.subst (fun x => if x = y then succIter (M - a) (.var 0)
        else succIter (M - b) (.var 1)) c₀.2.2, ?_, fun x hx => ?_,
      fun p q => ⟨?_, fun σ hσ e => ?_⟩⟩
    · have ht' : InTWith natSignature (fun x s => (x = y ∨ x = y') ∧ s = sortNat) B c₀.2.2 :=
        InTWith.congr_vars ht₀ fun x s hx hxs => by
          refine ⟨hvy x hx, ?_⟩
          rcases hvy x hx with rfl | rfl
          · exact Option.some.inj (hxs.1.symm.trans hy)
          · exact Option.some.inj (hxs.1.symm.trans hy')
      exact InTWith.subst ht' fun x s hxs => by
        obtain ⟨-, rfl⟩ := hxs
        show InTWith natSignature _ sortNat (if x = y then _ else _)
        by_cases hxy : x = y
        · rw [ite_eq_left hxy]
          exact htail _ 0
        · rw [ite_eq_right hxy]
          exact htail _ 1
    · obtain ⟨x', -, hx'⟩ := exists_hasVar_of_hasVar_subst hx
      have hx'' : (if x' = y then succIter (M - a) (.var 0)
          else succIter (M - b) (.var 1) : Term signature).HasVar x := hx'
      by_cases hxy : x' = y
      · rw [ite_eq_left hxy] at hx''
        exact .inl (hasVar_succIter_var hx'')
      · rw [ite_eq_right hxy] at hx''
        exact .inr (hasVar_succIter_var hx'')
    · refine ⟨fun x => if x = y then numeral (M - a + p) else
          if x = y' then numeral (M - b + q) else natValueSubst c₀.1 x,
        closedSorted_update (closedSorted_update (closedSorted_natValueSubst c₀.1) hy' _) hy _, ?_⟩
      rw [eπ', subst_pairTerm, subst_update_succIter_self,
        subst_update_succIter_of_ne _ (Ne.symm hyy), subst_update_succIter_self]
      rw [show a + (M - a + p) = M + p by omega, show b + (M - b + q) = M + q by omega]
    · rw [eπ', subst_pairTerm, subst_succIter, subst_succIter] at e
      obtain ⟨e₁, e₂⟩ := pairTerm_inj e
      obtain ⟨m, hm⟩ := isValue_nat_iff.mp (hσ y sortNat hy)
      obtain ⟨n, hn⟩ := isValue_nat_iff.mp (hσ y' sortNat hy')
      have e₁' : succIter a (σ y) = numeral (M + p) := e₁
      have e₂' : succIter b (σ y') = numeral (M + q) := e₂
      rw [hm, succIter_numeral] at e₁'
      rw [hn, succIter_numeral] at e₂'
      have hmp : m = M - a + p := by have := numeral_injective e₁'; omega
      have hnq : n = M - b + q := by have := numeral_injective e₂'; omega
      rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun x hx => ?_
      show σ x = Term.subst _ (if x = y then succIter (M - a) (.var 0)
        else succIter (M - b) (.var 1))
      rcases hvy x hx with rfl | rfl
      · rw [ite_eq_left rfl, subst_succIter]
        show σ x = succIter (M - a) (numeral p)
        rw [succIter_numeral, hm, hmp]
      · rw [ite_eq_right (Ne.symm hyy), subst_succIter]
        show σ x = succIter (M - b) (numeral q)
        rw [succIter_numeral, hn, hnq]

/-- **Into `N`, a quadrant tail is a constant, or a translation of one coordinate** (support;
ledger G3.PM; the review of #525, item 7: "a natural output can be constant or depend on just one N
variable via a successor chain"; IK report l. 310, "a constant or a translation x_i + d"): the
tail's term, a term of `T_N` over the variables `0` and `1`, is a numeral `c`, or `s^c(x₀)`, or
`s^c(x₁)` (`inT_nat_iff`), so `pair(M + p, M + q)` goes to `c`, to `c + p` or to `c + q`. The
translation is by `c − M`, which may be negative; it is stated without subtraction, as
`IsUnaryNormalForm.tail_nat` is. -/
theorem HasQuadrantTail.tail_nat {R : Term signature → Term signature → Prop}
    (hR : HasQuadrantTail sortNat R) :
    ∃ M c, (∀ p q z, R (pairTerm (numeral (M + p)) (numeral (M + q))) z ↔ z = numeral c) ∨
      (∀ p q z, R (pairTerm (numeral (M + p)) (numeral (M + q))) z ↔ z = numeral (c + p)) ∨
      ∀ p q z, R (pairTerm (numeral (M + p)) (numeral (M + q))) z ↔ z = numeral (c + q) := by
  obtain ⟨M, Γ, t, -, -, ht, htv, hrel⟩ := hR
  rcases inT_nat_iff.mp ht with ⟨c, rfl⟩ | ⟨c, y, -, rfl⟩
  · exact ⟨M, c, .inl fun p q z => by rw [hrel, subst_numeral]⟩
  · have hy : (succIter c (.var y) : Term signature).HasVar y := by
      clear hrel htv ht
      induction c with
      | zero => exact rfl
      | succ c ih => exact ⟨⟨0, by decide⟩, ih⟩
    rcases htv y hy with rfl | rfl
    · refine ⟨M, c, .inr (.inl fun p q z => ?_)⟩
      rw [hrel, subst_succIter]
      show z = succIter c (numeral p) ↔ _
      rw [succIter_numeral]
    · refine ⟨M, c, .inr (.inr fun p q z => ?_)⟩
      rw [hrel, subst_succIter]
      show z = succIter c (numeral q) ↔ _
      rw [succIter_numeral]

/-- **The relation of a case-defined arrow out of `N × N` has a tail on a far quadrant**
(generated; ledger G3.PM, given S0.* and S3.N; IK report ll. 309–311, with K2's `image ⊆ PM`,
l. 304): it is a function of `PM(N × N, B)` (`isPMFunction_of_caseArrow`). -/
theorem hasQuadrantTail_of_caseArrow {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
    {B : CaseSort natSignature.Base} {f : RawConstellation signature}
    (ha : κ a = some (.prod sortNat sortNat)) (hb : κ b = some B) (hf : CaseArrow κ a b f) :
    HasQuadrantTail B
      (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :=
  hasQuadrantTail_of_isPMFunction (isPMFunction_of_caseArrow ha hb hf)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
