import Experiments.CaseTyped.Naturals.Exactness
import Experiments.CaseTyped.Naturals.PMQuadrant

/-!
# R_c⁺ with N: the exact sorts, N, N + N, 1 + N, 2 × N, the finite types, and lists over 2

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two positive targets of P3's item 2
(`CaseTyped.Naturals.Targets`), `exactNaturalSorts` and `exactListsOverTwo`, in P3's fifth proof
wave (the review of #531, 6165264900, item 8: "P1 exact positive sorts/lists results"). Each is
read off the base's exactness theorem (`exactness_holds`, IC7), whose proof is not restated: at a
sort, Theorem 2's formula holds for every set of points exactly when no term of the sort repeats
a variable of an infinite sort, its condition (iii), and (iii) is checked sort by sort.

**What it proves.**
- *Finite sorts* (`natFiniteSort_one`, `natFiniteSort_sum`, `natFiniteSort_sum_inv`,
  `natFiniteSort_prod_inv`), over any sort signature: `1` is finite; a sum of two finite sorts is
  finite; the summands of a finite sum, and the factors of a finite product of inhabited sorts,
  are finite, a value of a summand or of a factor being read off a value of the sum or of the
  product (`natArg`).
- *The variables of a term of a finite type of `M_c^N` have finite sorts*
  (`natFiniteSort_of_hasVar`), by induction on the term: a variable has the type itself, an
  injection and a pair go to a summand and to the factors, and `N` is not finite
  (`not_finiteSort_nat`). In every signature, the variables of a term of `2` have the sorts `2`
  and `1` (`natFiniteSort_of_hasVar_two`).
- *Terms with at most one variable occurrence* (`natVarOccurrences_length_one`,
  `natVarOccurrences_length_sum`, `natVarOccurrences_length_nat`): a term of `1` is `⋆` or a
  variable; a term of a sum is a variable or an injection, so it has at most one occurrence when
  the summands' terms have; and a term of `N` is a numeral or a tail `sⁿ(y)`. A term with at most
  one variable occurrence repeats no variable (`natNotRepeats_of_length_le_one`).
- *Condition (iii) at each sort of the target*: at `N`, `N + N` and `1 + N` by the count of
  occurrences; at `2 × N` (`natNotRepeats_two_nat`), where a term is a variable or a pair
  `pair(a, n)`, the variables of `a` have finite sorts and `n` holds at most one variable
  occurrence, with no count of the pair's variables asked; at a finite type, every variable
  having a finite sort (`natNotRepeats_of_finiteSort`); and at lists over 2
  (`natList_count_le_one`), where each variable of an infinite sort occurs at most once: the
  heads `a` of `cons(a, l)` hold variables of the finite sorts `2` and `1` only, which may be
  shared and are not counted.
- *The targets* (`exactNaturalSorts_holds`, `exactListsOverTwo_holds`), from (iii) by the base's
  exactness theorem at N's and L2's signatures, which have finitely many constructors and
  inhabited base sorts (`natTheorem2Formula_of_not_repeats`).

**Source contract.** IF report §1.3, ll. 168–171 (the exactness theorem: "(i) Theorem 2's formula
holds for every set of τ-points; (ii) for every t, V_τ ∖ ⟦t⟧ is empty or realisable; (iii) no term
of T_τ has a variable of an infinite sort at two positions"), l. 191 ("Exact: N, N + N, 1 + N,
2 × N, L2, and every finite sort") and §1.7, l. 330 (lists over 2: "It is exact: each term has one
L2-position, and only variables of sort 2 are shared"); ll. 157–166, Theorem 2_N; VIF report
ll. 13–16, l. 86 and l. 238; IF record 7238256438 §2. Read-only in the Gate 0 notes
(reports/IF-final-report.md, reports/VIF-final-report.md). The review of #531 (6165264900),
item 8, quoted above. The targets' statements are `CaseTyped.Naturals.Targets`'.

**What is not claimed.**
- *Exactness at other sorts.* `N × N` is not exact (`notExactNatPair_holds`, proved in
  `CaseTyped.Naturals.Exactness`), nor are lists over `N` or trees (IF report l. 192), which are
  not signatures of this library. No classification of the exact sorts of `M_c^N` is stated: the
  target lists five cases, and those are proved.
- *Kleene's closed form, formation or recursion*: exactness is a statement about biorthogonals of
  sets of points, `X^⊥⊥`, at a sort's own site. It says nothing of `φ`, of fixed points, of a
  natural-number object or of an initial algebra, and nothing here infers one from the supplied
  constructors `z` and `s`.
- *The initial object, or the evaluation obstruction*: other targets, proved or stated elsewhere.
- *Theorem 2's formula at other locations* than `{o : τ}`, where the target states it.

**Choices made here.**
- *By the base's theorem.* (i) ⟸ (iii) is `exactness_holds`'s, through (ii); only (iii) is proved
  here, and no step of IC7 is repeated.
- *No carrier is enumerated.* The terms of `N` are read by `inT_nat_iff`, numerals and tails; no
  numeral is listed. A finite sort is one with a list of its values (`FiniteSort`), and the lists
  built here are for `1`, sums, summands and factors.
- *A value of a summand is read off a value of the sum by `natArg`*, the argument of an
  application at a position (the base's `argAt`), so that the list of a summand's values is the
  image of the sum's.
- *The general statements stay here*, with names in `nat` (candidates to move beside
  `CaseTyped.Patterns`' `FiniteSort`).

**Choice.** `exactNaturalSorts_holds`, `exactListsOverTwo_holds` and
`natTheorem2Formula_of_not_repeats` use `Classical.choice`, as the base's `exactness_holds` does
(Theorem 2's biorthogonals and the linear complements). Every other declaration here rests on
`propext` and `Quot.sound` alone: condition (iii) is proved with no choice at each sort.

**Ledger** (plan §4). Scope: naturals. Generated here: `exactNaturalSorts_holds` and
`exactListsOverTwo_holds` (G3.exact, given S0.* and S3.N). Support, proved:
`natTheorem2Formula_of_not_repeats`, `natNotRepeats_two_nat`, `natNotRepeats_of_finiteSort` and
`natList_count_le_one` (G3.exact); `natFiniteSort_one`, `natFiniteSort_sum`,
`natFiniteSort_sum_inv`, `natFiniteSort_prod_inv`, `natFiniteSort_of_hasVar` and
`natFiniteSort_of_hasVar_two` (S0.sorts); `natArg`, `natArg_ctorTerm`, `natArg_dot_zero`,
`natArg_dot_one`, `natVarOccurrences_length_one`, `natVarOccurrences_length_sum`,
`natVarOccurrences_length_nat` and `natNotRepeats_of_length_le_one` (S0.pres). The targets
`exactNaturalSorts` and `exactListsOverTwo` (G3.exact) are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.Exactness`, for `not_finiteSort_nat`, and through it
`CaseTyped.Exactness` (IF's exactness theorem `exactness_holds`, the inversions of values) and
`CaseTyped.Naturals.Constructors` (`inT_nat_iff`, `isValue_numeral`, `InTWith.one_cases`,
`InTWith.sum_cases`); `CaseTyped.Naturals.PMQuadrant`, for `varOccurrences_succIter_var`, and
through it `CaseTyped.NegativeGuardProofs` (`varOccurrences_pairTerm`),
`CaseTyped.Naturals.Linearisation` (`InTWith.prod_cases`) and `CaseTyped.Grounding` (`argAt`,
`hasVar_pairTerm`). No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Finite sorts -/

section Finite

variable {S : SortSignature} {a b : CaseSort S.Base}

/-- **The argument of an application at a position** (support; ledger S0.pres): the base's `argAt`
on a term, a variable staying as it is. It reads a summand's value off an injection, and a
factor's off a pair. -/
def natArg (i : Nat) : Term signature → Term signature
  | .var x => .var x
  | .app h args => argAt h args i

/-- (support; ledger S0.pres) The argument of an encoded constructor. -/
theorem natArg_ctorTerm {f : Nat} (hf : 6 ≤ f) (u : Term signature) :
    natArg 0 (ctorTerm f u) = u :=
  argAt_ctorTerm hf u

/-- (support; ledger S0.pres) The first component of `u·v`. -/
theorem natArg_dot_zero (u v : Term signature) : natArg 0 (dot u v) = u :=
  rfl

/-- (support; ledger S0.pres) The second component of `u·v`. -/
theorem natArg_dot_one (u v : Term signature) : natArg 1 (dot u v) = v :=
  rfl

/-- **`1` is a finite sort** (support; ledger S0.sorts), in every signature: its only value is
`⋆`. No choice. -/
theorem natFiniteSort_one : FiniteSort S .one :=
  ⟨[unitTerm], fun v hv => by rw [eq_unitTerm_of_isValue_one hv]; exact List.mem_singleton_self _⟩

/-- **A sum of two finite sorts is finite** (support; ledger S0.sorts): its values are the
injections of the summands' values. No choice. -/
theorem natFiniteSort_sum (ha : FiniteSort S a) (hb : FiniteSort S b) :
    FiniteSort S (.sum a b) := by
  obtain ⟨la, hla⟩ := ha
  obtain ⟨lb, hlb⟩ := hb
  refine ⟨la.map inlTerm ++ lb.map inrTerm, fun v hv => ?_⟩
  rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hla u hu, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, hlb u hu, rfl⟩)

/-- **The summands of a finite sum are finite** (support; ledger S0.sorts): a value of a summand
is the argument of its injection, a value of the sum (`natArg`). No choice. -/
theorem natFiniteSort_sum_inv (h : FiniteSort S (.sum a b)) : FiniteSort S a ∧ FiniteSort S b := by
  obtain ⟨l, hl⟩ := h
  exact ⟨⟨l.map (natArg 0), fun u hu => List.mem_map.mpr ⟨inlTerm u, hl _ (InTWith.inl hu),
      natArg_ctorTerm (GenCtor.six_le_symbol .inl) u⟩⟩,
    ⟨l.map (natArg 0), fun u hu => List.mem_map.mpr ⟨inrTerm u, hl _ (InTWith.inr hu),
      natArg_ctorTerm (GenCtor.six_le_symbol .inr) u⟩⟩⟩

/-- **The factors of a finite product of inhabited sorts are finite** (support; ledger S0.sorts):
a value of a factor is a component of its pair with a value of the other factor, a value of the
product (`natArg`). No choice. -/
theorem natFiniteSort_prod_inv (h : FiniteSort S (.prod a b)) (ha : SortInhabited S a)
    (hb : SortInhabited S b) : FiniteSort S a ∧ FiniteSort S b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨va, hva⟩ := ha
  obtain ⟨vb, hvb⟩ := hb
  refine ⟨⟨l.map fun v => natArg 0 (natArg 0 v), fun u hu => List.mem_map.mpr
      ⟨pairTerm u vb, hl _ (InTWith.pair hu hvb), ?_⟩⟩,
    ⟨l.map fun v => natArg 1 (natArg 0 v), fun u hu => List.mem_map.mpr
      ⟨pairTerm va u, hl _ (InTWith.pair hva hu), ?_⟩⟩⟩
  · show natArg 0 (natArg 0 (ctorTerm GenCtor.pair.symbol (dot u vb))) = u
    rw [natArg_ctorTerm (GenCtor.six_le_symbol .pair), natArg_dot_zero]
  · show natArg 1 (natArg 0 (ctorTerm GenCtor.pair.symbol (dot va u))) = u
    rw [natArg_ctorTerm (GenCtor.six_le_symbol .pair), natArg_dot_one]

/-- **The variables of a term of `2` have finite sorts** (support; ledger S0.sorts), in every
signature: the term is a variable of sort `2`, or an injection of `⋆` or of a variable of sort
`1`. No choice. -/
theorem natFiniteSort_of_hasVar_two {Γ : SortCtx S} {t : Term signature}
    (ht : InT S Γ sortTwo t) {x : Nat} {s : CaseSort S.Base} (hx : t.HasVar x)
    (hs : Γ x = some s) : FiniteSort S s := by
  have hone : ∀ {u : Term signature}, InT S Γ .one u → u.HasVar x → FiniteSort S s :=
    fun {u} hu hxu => by
      rcases InTWith.one_cases hu with ⟨y, rfl, hy⟩ | rfl
      · obtain rfl : y = x := hxu
        cases Option.some.inj (hy.1.symm.trans hs)
        exact natFiniteSort_one
      · obtain ⟨_, j, _⟩ := hxu
        exact j.elim0
  rcases InTWith.sum_cases ht with ⟨y, rfl, hy⟩ | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · obtain rfl : y = x := hx
    cases Option.some.inj (hy.1.symm.trans hs)
    exact natFiniteSort_sum natFiniteSort_one natFiniteSort_one
  · obtain ⟨_, hxu⟩ := hx
    exact hone hu hxu
  · obtain ⟨_, hxu⟩ := hx
    exact hone hu hxu

end Finite

/-- **The variables of a term of a finite type of `M_c^N` have finite sorts** (support; ledger
S0.sorts; IF report l. 191, "every finite sort"): by induction on the term. A variable has the
type itself; an injection is of a summand, and a pair of two factors, which are finite
(`natFiniteSort_sum_inv`, `natFiniteSort_prod_inv`, every type of `M_c^N` being inhabited); and
no term of a finite type is built with `z` or `s`, `N` being infinite (`not_finiteSort_nat`). No
choice, and no value of `N` is listed. -/
theorem natFiniteSort_of_hasVar {Γ : SortCtx natSignature} {τ : CaseSort natSignature.Base}
    {t : Term signature} (ht : InT natSignature Γ τ t) :
    FiniteSort natSignature τ → ∀ x s, t.HasVar x → Γ x = some s →
      FiniteSort natSignature s := by
  unfold InT at ht
  induction ht with
  | @var y s' hy =>
      intro hfin x s hx hs
      obtain rfl : y = x := hx
      cases Option.some.inj (hy.1.symm.trans hs)
      exact hfin
  | unit =>
      intro _ x s hx _
      obtain ⟨_, j, _⟩ := hx
      exact j.elim0
  | inl _ ih =>
      intro hfin x s hx hs
      obtain ⟨_, hx⟩ := hx
      exact ih (natFiniteSort_sum_inv hfin).1 x s hx hs
  | inr _ ih =>
      intro hfin x s hx hs
      obtain ⟨_, hx⟩ := hx
      exact ih (natFiniteSort_sum_inv hfin).2 x s hx hs
  | @pair a b u v _ _ ih₁ ih₂ =>
      intro hfin x s hx hs
      obtain ⟨fa, fb⟩ := natFiniteSort_prod_inv hfin
        (sortInhabited_of_bases basesInhabited_nat a) (sortInhabited_of_bases basesInhabited_nat b)
      rcases hasVar_pairTerm.mp hx with h | h
      · exact ih₁ fa x s h hs
      · exact ih₂ fb x s h hs
  | base _ _ =>
      intro hfin
      exact absurd hfin not_finiteSort_nat

/-! ## Terms with at most one variable occurrence -/

section OneOccurrence

variable {S : SortSignature}

/-- **A term with at most one variable occurrence repeats no variable** (support; ledger
S0.pres), of an infinite sort or of any. No choice. -/
theorem natNotRepeats_of_length_le_one {Γ : SortCtx S} {t : Term signature}
    (h : (varOccurrences t).length ≤ 1) : ¬ RepeatsInfiniteVar S Γ t := by
  rintro ⟨x, s, -, -, h2⟩
  have := List.count_le_length (a := x) (l := varOccurrences t)
  omega

/-- **A term of `1` has at most one variable occurrence** (support; ledger S0.pres): it is `⋆` or
a variable. -/
theorem natVarOccurrences_length_one {Γ : SortCtx S} {t : Term signature}
    (ht : InT S Γ .one t) : (varOccurrences t).length ≤ 1 := by
  rcases InTWith.one_cases ht with ⟨y, rfl, -⟩ | rfl
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

/-- **A term of a sum has at most one variable occurrence when the terms of its summands have**
(support; ledger S0.pres): it is a variable or an injection. -/
theorem natVarOccurrences_length_sum {a b : CaseSort S.Base} {Γ : SortCtx S}
    (ha : ∀ {u : Term signature}, InT S Γ a u → (varOccurrences u).length ≤ 1)
    (hb : ∀ {u : Term signature}, InT S Γ b u → (varOccurrences u).length ≤ 1)
    {t : Term signature} (ht : InT S Γ (.sum a b) t) : (varOccurrences t).length ≤ 1 := by
  rcases InTWith.sum_cases ht with ⟨y, rfl, -⟩ | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · exact Nat.le_refl 1
  · show (varOccurrences u ++ []).length ≤ 1
    rw [List.append_nil]
    exact ha hu
  · show (varOccurrences u ++ []).length ≤ 1
    rw [List.append_nil]
    exact hb hu

end OneOccurrence

/-- **A term of `N` has at most one variable occurrence** (support; ledger S0.pres; IF report
l. 15): it is a numeral `sⁿ(z)`, with none, or a tail `sⁿ(y)`, with one (`inT_nat_iff`). No
numeral is listed. -/
theorem natVarOccurrences_length_nat {Γ : SortCtx natSignature} {t : Term signature}
    (ht : InT natSignature Γ sortNat t) : (varOccurrences t).length ≤ 1 := by
  rcases inT_nat_iff.mp ht with ⟨n, rfl⟩ | ⟨n, y, -, rfl⟩
  · rw [varOccurrences_eq_nil_of_isValue (isValue_numeral n)]
    exact Nat.zero_le 1
  · rw [varOccurrences_succIter_var]
    exact Nat.le_refl 1

/-! ## Condition (iii), sort by sort -/

/-- **No term of `2 × N` repeats a variable of an infinite sort** (support; ledger G3.exact; IF
report l. 191): a term is a variable, or a pair `pair(a, n)` with `a ∈ T_2` and `n ∈ T_N`; the
variables of `a` have the finite sorts `2` and `1` (`natFiniteSort_of_hasVar_two`), and `n` holds
at most one variable (`natVarOccurrences_length_nat`). No choice. -/
theorem natNotRepeats_two_nat {Γ : SortCtx natSignature} {t : Term signature}
    (ht : InT natSignature Γ (.prod sortTwo sortNat) t) :
    ¬ RepeatsInfiniteVar natSignature Γ t := by
  rcases InTWith.prod_cases ht with ⟨y, rfl, -⟩ | ⟨u, v, rfl, hu, hv⟩
  · exact natNotRepeats_of_length_le_one (Nat.le_refl 1)
  · rintro ⟨x, s, hs, hinf, h2⟩
    have h0 : ¬ x ∈ varOccurrences u := fun hmem =>
      hinf (natFiniteSort_of_hasVar_two hu (mem_varOccurrences_iff.mp hmem) hs)
    have h1 := Nat.le_trans (List.count_le_length (a := x) (l := varOccurrences v))
      (natVarOccurrences_length_nat hv)
    rw [varOccurrences_pairTerm, List.count_append, List.count_eq_zero_of_not_mem h0] at h2
    omega

/-- **No term of a finite type of `M_c^N` repeats a variable of an infinite sort** (support;
ledger G3.exact; IF report l. 191, "every finite sort"): all its variables have finite sorts
(`natFiniteSort_of_hasVar`). No choice. -/
theorem natNotRepeats_of_finiteSort {τ : CaseSort natSignature.Base}
    (hfin : FiniteSort natSignature τ) {Γ : SortCtx natSignature} {t : Term signature}
    (ht : InT natSignature Γ τ t) : ¬ RepeatsInfiniteVar natSignature Γ t := by
  rintro ⟨x, s, hs, hinf, h2⟩
  exact hinf (natFiniteSort_of_hasVar ht hfin x s
    (mem_varOccurrences_iff.mp (List.count_pos_iff.mp (by omega))) hs)

/-- **A variable of an infinite sort occurs at most once in a term of `L2`** (support; ledger
G3.exact; IF report §1.7, l. 330: "each term has one L2-position, and only variables of sort 2
are shared"): by induction on the term. A variable occurs once; `nil` has none; and in
`cons(a, l)` the variables of the head `a ∈ T_2` have the finite sorts `2` and `1`
(`natFiniteSort_of_hasVar_two`), so the variable is counted in the tail `l` only. The statement
carries the sort as an equation, the induction passing through `T_2` and `T_1`. No choice. -/
theorem natList_count_le_one {Γ : SortCtx listTwoSignature} {x : Nat}
    {s : CaseSort listTwoSignature.Base} (hs : Γ x = some s)
    (hinf : ¬ FiniteSort listTwoSignature s) {τ : CaseSort listTwoSignature.Base}
    {t : Term signature} (ht : InT listTwoSignature Γ τ t) :
    τ = sortList → (varOccurrences t).count x ≤ 1 := by
  unfold InT at ht
  induction ht with
  | var _ =>
      intro _
      exact List.count_le_length
  | unit => intro e; cases e
  | inl _ _ => intro e; cases e
  | inr _ _ => intro e; cases e
  | pair _ _ _ _ => intro e; cases e
  | @base c us hus ih =>
      intro _
      cases c with
      | nil => exact Nat.zero_le 1
      | cons =>
          have h0 : ¬ x ∈ varOccurrences (us ⟨0, by decide⟩) := fun hmem =>
            hinf (natFiniteSort_of_hasVar_two (hus ⟨0, by decide⟩)
              (mem_varOccurrences_iff.mp hmem) hs)
          have h1 := ih ⟨1, by decide⟩ rfl
          show List.count x ((varOccurrences (us ⟨0, by decide⟩) ++
            (varOccurrences (us ⟨1, by decide⟩) ++ [])) ++ []) ≤ 1
          rw [List.append_nil, List.append_nil, List.count_append,
            List.count_eq_zero_of_not_mem h0]
          omega

/-! ## The targets -/

/-- **Theorem 2's formula at a sort of `M_c^N` none of whose terms repeats a variable of an
infinite sort** (support; ledger G3.exact; IF report §1.3, ll. 168–171): the base's exactness
theorem (`exactness_holds`, IC7) at N's signature, which has finitely many constructors and an
inhabited base sort, read from (iii) to (i). -/
theorem natTheorem2Formula_of_not_repeats {τ : CaseSort natSignature.Base} (o : StableSite)
    (h : ∀ Γ t, InT natSignature Γ τ t → ¬ RepeatsInfiniteVar natSignature Γ t) :
    theorem2Formula natSignature τ o :=
  have hex := exactness_holds natSignature τ o finiteCtors_nat basesInhabited_nat
  hex.1.mpr (hex.2.mpr h)

/-- **`exactNaturalSorts`, proved: Theorem 2's formula holds at N, N + N, 1 + N, 2 × N and every
finite type** (generated; ledger G3.exact, given S0.* and S3.N; IF report §1.3, l. 191: "Exact: N,
N + N, 1 + N, 2 × N, L2, and every finite sort"; ll. 157–166, Theorem 2_N; VIF report ll. 13–16
and l. 86): at every site. By the base's exactness theorem, each case is its condition (iii): at
`N`, `N + N` and `1 + N` a term holds at most one variable occurrence
(`natVarOccurrences_length_nat`, `natVarOccurrences_length_sum`, `natVarOccurrences_length_one`);
at `2 × N` the variables of a pair's first component have finite sorts, and its second
component holds at most one variable occurrence (`natNotRepeats_two_nat`); at a finite type
every variable has a finite sort
(`natNotRepeats_of_finiteSort`). Exactness only: nothing about Kleene's closed form, formation or
recursion follows from it here. -/
theorem exactNaturalSorts_holds : exactNaturalSorts := fun o =>
  ⟨natTheorem2Formula_of_not_repeats o fun _ _ ht =>
      natNotRepeats_of_length_le_one (natVarOccurrences_length_nat ht),
    natTheorem2Formula_of_not_repeats o fun _ _ ht => natNotRepeats_of_length_le_one
      (natVarOccurrences_length_sum natVarOccurrences_length_nat natVarOccurrences_length_nat ht),
    natTheorem2Formula_of_not_repeats o fun _ _ ht => natNotRepeats_of_length_le_one
      (natVarOccurrences_length_sum natVarOccurrences_length_one natVarOccurrences_length_nat ht),
    natTheorem2Formula_of_not_repeats o fun _ _ ht => natNotRepeats_two_nat ht,
    fun _ hfin => natTheorem2Formula_of_not_repeats o fun _ _ ht =>
      natNotRepeats_of_finiteSort hfin ht⟩

/-- **`exactListsOverTwo`, proved: Theorem 2's formula holds at lists over 2** (generated; ledger
G3.exact, given S0.* and S3.N; IF report l. 191 and §1.7, l. 330: "It is exact: each term has one
L2-position, and only variables of sort 2 are shared"; VIF report l. 86 and l. 238): at every
site. By the base's exactness theorem at L2's signature, which has finitely many constructors and
an inhabited base sort, from its condition (iii): a variable of an infinite sort occurs at most
once in a term of `L2` (`natList_count_le_one`). -/
theorem exactListsOverTwo_holds : exactListsOverTwo := fun o =>
  have hex := exactness_holds listTwoSignature sortList o finiteCtors_listTwo
    basesInhabited_listTwo
  hex.1.mpr (hex.2.mpr fun _ _ ht ⟨_, _, hs, hinf, h2⟩ =>
    absurd (natList_count_le_one hs hinf ht rfl) (by omega))

end TranscendentalSyntax.MLL.CaseTyped.Naturals
