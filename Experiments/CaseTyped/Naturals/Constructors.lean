import Experiments.CaseTyped.Naturals.Targets
import Experiments.CaseTyped.Grounding

/-!
# R_c⁺ with N: constructor inversion at N and at lists over 2

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the term-level facts about the supplied
sorts of the naturals extension E-N that P3's later proofs read (the review of #506,
issuecomment-7339544419: "Prioritize conservativity, constructor inversion and generalized
grounding/IC, …"): the constructors are injective and apart, every term of `N` or of `L2` is built
from them or is a variable, and the values and instance sets are the expected ones.

**What it proves.**
- *N's constructors* (`succTerm_injective`, `zeroTerm_ne_succTerm`, `numeral_injective`,
  `succIter_add`): `z` and `s` are injective and apart, so the numerals are pairwise distinct.
- *Inversion at a constructor head* (`InTWith.inv_zeroTerm`, `InTWith.inv_succTerm`,
  `InTWith.inv_nilTerm`, `InTWith.inv_consTerm`): a term headed by `z` or `s(u)` has the sort `N`,
  and `u` too; `nil` and `cons(a, l)` have the sort `L2`, with `a` of sort `2` and `l` of `L2`.
- *Inversion at the sort* (`InTWith.nat_cases`, `InTWith.list_cases`): a term of sort `N` is a
  variable, `z`, or `s(u)` with `u` of sort `N`; one of sort `L2` is a variable, `nil`, or
  `cons(a, l)`.
- *The terms and values of `N`* (`isValue_nat_iff`, `inT_nat_iff`): the values are the numerals
  `sⁿ(z)`, and the terms of `T_N` the numerals and the tails `sⁿ(y)`, `y` of sort `N` (IF report
  l. 15). *Their instance sets* (`instanceSet_numeral_iff`, `instanceSet_succIter_var_iff`):
  `⟦sⁿ(z)⟧ = {n}` and `⟦sⁿ(y)⟧ = ↑n` (IF report l. 15).
- *The values of `2` and of `L2`, and the terms of `L2`* (`isValue_two_iff`, `isValue_list_iff`,
  `inT_list_iff`): `2` has the values `a` and `b`; a value of `L2` is a spine of values of `2`
  ending in `nil`, and a term of `T_{L2}` a spine of terms of `T_2` ending in `nil` or in a variable
  of sort `L2` (IF report ll. 329–330).
- *A closed sorted substitution for every context of N's signature*, without choice
  (`closedSorted_natValueSubst`), from the values `caseValue` gives once `N` has `z`.

**Source contract.** IK report l. 24 ("(S-N1). N is a base sort inside nested sorts, with H's
constants 0 and s and N-sorted variables"); IF report l. 13 ("The sort N with fresh constructors z
(nullary) and s (unary), N-sorted variables and sorted constructors") and l. 15 ("⟦sⁿ(z)⟧ = {n},
and ⟦sⁿ(y)⟧ = ↑n"); IF report l. 14 and ll. 329–330, lists over 2 ("spines cons(t₁, …, cons(t_k,
e)), with t_i ∈ T_2 (sharing allowed) and e = nil or w : L2"), read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/IF-final-report.md).

**What is not claimed.** Anything about verdicts or arrows: these are facts about terms. Unification
at N (the split lemma's ingredients) is left to the split lemma.

**Choices made here.** None beyond #506's codes (`NatCtor.code`, `ListCtor.code`).

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Support, proved, every declaration here (S3.N, and S0.pres
for the values and instance sets): the term level of the supplied sorts, which the targets' later
proofs read.

**Imports.** `CaseTyped.Naturals.Targets`, for the lists' `spine` and the values `valueA` and
`valueB`, and through it `CaseTyped.Naturals.Sorts` and the base's term languages;
`CaseTyped.Grounding`, for `caseValue` and `isValue_caseValue` and `ground_of_isValue`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## N's constructors -/

/-- **`s` is injective** (support; ledger S3.N). -/
theorem succTerm_injective {t u : Term signature} (h : succTerm t = succTerm u) : t = u :=
  (ctorTerm_inj (six_le_baseSymbol _) h).2

/-- **`z` is no `s(t)`** (support; ledger S3.N). -/
theorem zeroTerm_ne_succTerm (t : Term signature) : zeroTerm ≠ succTerm t :=
  ctorTerm_ne_of_ne (six_le_baseSymbol _) (by decide)

/-- (support; ledger S3.N) -/
theorem succIter_succ (n : Nat) (t : Term signature) :
    succIter (n + 1) t = succTerm (succIter n t) :=
  rfl

/-- (support; ledger S3.N) -/
theorem succIter_add (m n : Nat) (t : Term signature) :
    succIter m (succIter n t) = succIter (m + n) t := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, succIter_succ, succIter_succ, ih]

/-- **The numerals are pairwise distinct** (support; ledger S3.N). -/
theorem numeral_injective : ∀ {m n : Nat}, numeral m = numeral n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (zeroTerm_ne_succTerm _)
  | _ + 1, 0, h => absurd h.symm (zeroTerm_ne_succTerm _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (numeral_injective (succTerm_injective h))

/-! ## L2's constructors -/

/-- **`cons(a, l)` is `h_cons(a·l)`** (support; ledger S3.N). -/
theorem consTerm_eq (a l : Term signature) :
    consTerm a l = ctorTerm (baseSymbol (ListCtor.code .cons)) (dot a l) :=
  rfl

/-- **`cons` is injective** (support; ledger S3.N). -/
theorem consTerm_injective {a l a' l' : Term signature} (h : consTerm a l = consTerm a' l') :
    a = a' ∧ l = l' := by
  rw [consTerm_eq, consTerm_eq] at h
  exact dot_inj (ctorTerm_inj (six_le_baseSymbol _) h).2

/-- **`nil` is no `cons(a, l)`** (support; ledger S3.N). -/
theorem nilTerm_ne_consTerm (a l : Term signature) : nilTerm ≠ consTerm a l :=
  ctorTerm_ne_of_ne (six_le_baseSymbol _) (by decide)

/-! ## Inversion at a constructor head -/

section Inversion

variable {V : Nat → CaseSort natSignature.Base → Prop}

/-- **`z` has the sort `N`** (support; ledger S3.N). -/
theorem InTWith.inv_zeroTerm {τ : CaseSort natSignature.Base}
    (h : InTWith natSignature V τ zeroTerm) : τ = sortNat := by
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, _, -, -, rfl, -⟩
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · rfl

/-- **`s(u)` has the sort `N`, and so has `u`** (support; ledger S3.N). -/
theorem InTWith.inv_succTerm {τ : CaseSort natSignature.Base} {u : Term signature}
    (h : InTWith natSignature V τ (succTerm u)) :
    τ = sortNat ∧ InTWith natSignature V sortNat u := by
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, us, e, hu, rfl, hus⟩
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · have hc : c = .succ := natSignature.code_injective (baseSymbol_injective e).symm
    subst hc
    refine ⟨rfl, ?_⟩
    have hu0 : u = us ⟨0, by decide⟩ := hu
    rw [hu0]
    exact hus ⟨0, by decide⟩

end Inversion

section ListInversion

variable {V : Nat → CaseSort listTwoSignature.Base → Prop}

/-- **`nil` has the sort `L2`** (support; ledger S3.N). -/
theorem InTWith.inv_nilTerm {τ : CaseSort listTwoSignature.Base}
    (h : InTWith listTwoSignature V τ nilTerm) : τ = sortList := by
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, _, -, -, rfl, -⟩
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · rfl

/-- **`cons(a, l)` has the sort `L2`, with `a` of sort `2` and `l` of sort `L2`** (support; ledger
S3.N). -/
theorem InTWith.inv_consTerm {τ : CaseSort listTwoSignature.Base} {a l : Term signature}
    (h : InTWith listTwoSignature V τ (consTerm a l)) :
    τ = sortList ∧ InTWith listTwoSignature V sortTwo a ∧
      InTWith listTwoSignature V sortList l := by
  rw [consTerm_eq] at h
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, us, e, hu, rfl, hus⟩
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
  · have hc : c = .cons := listTwoSignature.code_injective (baseSymbol_injective e).symm
    subst hc
    obtain ⟨ha, hl⟩ := dot_inj hu
    refine ⟨rfl, ?_, ?_⟩
    · rw [ha]
      exact hus ⟨0, by decide⟩
    · have hl' : l = us ⟨1, by decide⟩ := hl
      rw [hl']
      exact hus ⟨1, by decide⟩

end ListInversion

/-! ## Inversion at the sort -/

/-- **A term of sort `N` is a variable, `z` or `s(u)`** (support; ledger S3.N). -/
theorem InTWith.nat_cases {V : Nat → CaseSort natSignature.Base → Prop} {t : Term signature}
    (h : InTWith natSignature V sortNat t) :
    (∃ x, t = .var x ∧ V x sortNat) ∨ t = zeroTerm ∨
      ∃ u, t = succTerm u ∧ InTWith natSignature V sortNat u := by
  cases h with
  | var hv => exact .inl ⟨_, rfl, hv⟩
  | @base c us hus =>
      cases c with
      | zero =>
          refine .inr (.inl ?_)
          show baseTerm natSignature .zero us = baseTerm natSignature .zero Fin.elim0
          exact congrArg _ (funext fun i => i.elim0)
      | succ =>
          refine .inr (.inr ⟨us ⟨0, by decide⟩, ?_, hus ⟨0, by decide⟩⟩)
          show baseTerm natSignature .succ us = baseTerm natSignature .succ fun _ => us ⟨0, _⟩
          refine congrArg _ (funext fun i => ?_)
          match i with
          | ⟨0, _⟩ => rfl

/-- **A term of sort `L2` is a variable, `nil` or `cons(a, l)`** (support; ledger S3.N). -/
theorem InTWith.list_cases {V : Nat → CaseSort listTwoSignature.Base → Prop}
    {t : Term signature} (h : InTWith listTwoSignature V sortList t) :
    (∃ x, t = .var x ∧ V x sortList) ∨ t = nilTerm ∨
      ∃ a l, t = consTerm a l ∧ InTWith listTwoSignature V sortTwo a ∧
        InTWith listTwoSignature V sortList l := by
  cases h with
  | var hv => exact .inl ⟨_, rfl, hv⟩
  | @base c us hus =>
      cases c with
      | nil =>
          refine .inr (.inl ?_)
          show baseTerm listTwoSignature .nil us = baseTerm listTwoSignature .nil Fin.elim0
          exact congrArg _ (funext fun i => i.elim0)
      | cons =>
          refine .inr (.inr ⟨us ⟨0, by decide⟩, us ⟨1, by decide⟩, ?_, hus ⟨0, by decide⟩,
            hus ⟨1, by decide⟩⟩)
          show baseTerm listTwoSignature .cons us = baseTerm listTwoSignature .cons fun i =>
            if i.val = 0 then us ⟨0, _⟩ else us ⟨1, _⟩
          refine congrArg _ (funext fun i => ?_)
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl

/-! ## The terms, values and instance sets of `N` -/

/-- **`z` is a value of `N`** (support; ledger S0.pres). -/
theorem isValue_zeroTerm : IsValue natSignature sortNat zeroTerm :=
  InTWith.base (S := natSignature) (c := NatCtor.zero) fun i => i.elim0

/-- **`s(t)` is a term of `N` when `t` is** (support; ledger S3.N). -/
theorem inTWith_succTerm {V : Nat → CaseSort natSignature.Base → Prop} {t : Term signature}
    (h : InTWith natSignature V sortNat t) : InTWith natSignature V sortNat (succTerm t) :=
  InTWith.base (S := natSignature) (c := NatCtor.succ) fun
    | ⟨0, _⟩ => h

/-- **The numerals are values of `N`** (support; ledger S0.pres). -/
theorem isValue_numeral : ∀ n : Nat, IsValue natSignature sortNat (numeral n)
  | 0 => isValue_zeroTerm
  | n + 1 => inTWith_succTerm (isValue_numeral n)

/-- (support; ledger S3.N) -/
private theorem baseTerm_succ_eq
    (us : Fin (natSignature.args NatCtor.succ).length → Term signature) :
    baseTerm natSignature .succ us = succTerm (us ⟨0, by decide⟩) :=
  congrArg _ (funext fun i => match i with | ⟨0, _⟩ => rfl)

/-- (support; ledger S3.N) -/
private theorem inT_nat_aux {Γ : SortCtx natSignature} :
    ∀ {τ : CaseSort natSignature.Base} {t : Term signature}, InT natSignature Γ τ t →
      τ = sortNat →
      (∃ n, t = numeral n) ∨ ∃ n y, Γ y = some sortNat ∧ t = succIter n (.var y) := by
  intro τ t h
  unfold InT at h
  induction h with
  | var hv =>
      intro e
      subst e
      exact .inr ⟨0, _, hv.1, rfl⟩
  | unit => intro e; cases e
  | inl _ _ => intro e; cases e
  | inr _ _ => intro e; cases e
  | pair _ _ _ _ => intro e; cases e
  | @base c us _ ih =>
      intro _
      cases c with
      | zero =>
          exact .inl ⟨0, show baseTerm natSignature .zero us = baseTerm natSignature .zero
            Fin.elim0 from congrArg _ (funext fun i => i.elim0)⟩
      | succ =>
          rw [baseTerm_succ_eq]
          rcases ih ⟨0, by decide⟩ rfl with ⟨n, hn⟩ | ⟨n, y, hy, hn⟩
          · exact .inl ⟨n + 1, by rw [hn]; rfl⟩
          · exact .inr ⟨n + 1, y, hy, by rw [hn]; rfl⟩

/-- **The terms of `T_N` are the numerals `sⁿ(z)` and the tails `sⁿ(y)`, `y` of sort `N`**
(support; ledger S3.N; IF report l. 15). -/
theorem inT_nat_iff {Γ : SortCtx natSignature} {t : Term signature} :
    InT natSignature Γ sortNat t ↔
      (∃ n, t = numeral n) ∨ ∃ n y, Γ y = some sortNat ∧ t = succIter n (.var y) := by
  constructor
  · intro h
    exact inT_nat_aux h rfl
  · rintro (⟨n, rfl⟩ | ⟨n, y, hy, rfl⟩)
    · exact InTWith.mono (fun _ _ h => h.elim) (isValue_numeral n)
    · induction n with
      | zero => exact InTWith.var ⟨hy, sortInhabited_of_bases basesInhabited_nat _⟩
      | succ n ih => exact inTWith_succTerm ih

/-- **The values of `N` are the numerals** (support; ledger S0.pres; IF report l. 15). -/
theorem isValue_nat_iff {v : Term signature} :
    IsValue natSignature sortNat v ↔ ∃ n, v = numeral n := by
  constructor
  · intro h
    rcases inT_nat_iff.mp (isValue_iff_inT_none.mp h) with h' | ⟨_, _, hy, -⟩
    · exact h'
    · cases hy
  · rintro ⟨n, rfl⟩
    exact isValue_numeral n

/-- **A closed sorted substitution for every context of N's signature** (support; ledger S0.pres):
at each sorted variable the value `caseValue` gives its sort, `z` at `N`; no choice. -/
def natValueSubst (Γ : SortCtx natSignature) : Nat → Term signature :=
  fun x => match Γ x with
    | some s => caseValue (fun _ => zeroTerm) s
    | none => .var x

/-- (support; ledger S0.pres) -/
theorem closedSorted_natValueSubst (Γ : SortCtx natSignature) :
    ClosedSorted natSignature Γ (natValueSubst Γ) := fun x s hx => by
  show IsValue natSignature s (match Γ x with | some s => caseValue _ s | none => .var x)
  rw [hx]
  exact isValue_caseValue (fun b => by cases b; exact isValue_zeroTerm) s

/-- (support; ledger S3.N) -/
theorem subst_succTerm (θ : Nat → Term signature) (t : Term signature) :
    Term.subst θ (succTerm t) = succTerm (Term.subst θ t) :=
  rfl

/-- (support; ledger S3.N) -/
theorem subst_succIter (θ : Nat → Term signature) (n : Nat) (t : Term signature) :
    Term.subst θ (succIter n t) = succIter n (Term.subst θ t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succIter_succ, subst_succTerm, ih]; rfl

/-- **`⟦sⁿ(z)⟧ = {n}`** (support; ledger S0.pres; IF report l. 15). -/
theorem instanceSet_numeral_iff {Γ : SortCtx natSignature} {n : Nat} {v : Term signature} :
    InstanceSet natSignature Γ (numeral n) v ↔ v = numeral n := by
  have hg : Term.Ground (numeral n) := ground_of_isValue (isValue_numeral n)
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Term.subst_of_ground hg θ
  · rintro rfl
    exact ⟨natValueSubst Γ, closedSorted_natValueSubst Γ, Term.subst_of_ground hg _⟩

/-- **`⟦sⁿ(y)⟧ = ↑n`**, `y` of sort `N` (support; ledger S0.pres; IF report l. 15). -/
theorem instanceSet_succIter_var_iff {Γ : SortCtx natSignature} {n y : Nat}
    (hy : Γ y = some sortNat) {v : Term signature} :
    InstanceSet natSignature Γ (succIter n (.var y)) v ↔ ∃ m, v = numeral (n + m) := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨m, hm⟩ := isValue_nat_iff.mp (hθ y _ hy)
    refine ⟨m, ?_⟩
    rw [subst_succIter]
    show succIter n (θ y) = numeral (n + m)
    rw [hm]
    exact succIter_add n m zeroTerm
  · rintro ⟨m, rfl⟩
    refine ⟨fun x => if x = y then numeral m else natValueSubst Γ x, fun x s hx => ?_, ?_⟩
    · show IsValue natSignature s (if x = y then numeral m else natValueSubst Γ x)
      by_cases hxy : x = y
      · subst hxy
        rw [hy] at hx
        cases hx
        rw [ite_eq_left rfl]
        exact isValue_numeral m
      · rw [ite_eq_right hxy]
        exact closedSorted_natValueSubst Γ x s hx
    · rw [subst_succIter]
      show succIter n (if y = y then numeral m else natValueSubst Γ y) = _
      rw [ite_eq_left rfl]
      exact succIter_add n m zeroTerm

/-! ## The values of `2`, and the terms and values of `L2` -/

/-- **A term of `1` is a variable or `⋆`** (support; ledger S0.sorts). -/
theorem InTWith.one_cases {S : SortSignature} {V : Nat → CaseSort S.Base → Prop}
    {t : Term signature} (h : InTWith S V .one t) :
    (∃ x, t = .var x ∧ V x .one) ∨ t = unitTerm := by
  generalize hτ : (CaseSort.one : CaseSort S.Base) = τ at h
  cases h with
  | var hv => subst hτ; exact .inl ⟨_, rfl, hv⟩
  | unit => exact .inr rfl
  | inl _ => cases hτ
  | inr _ => cases hτ
  | pair _ _ => cases hτ
  | base _ => cases hτ

/-- **A term of `a + b` is a variable, an `inl` or an `inr`** (support; ledger S0.sorts). -/
theorem InTWith.sum_cases {S : SortSignature} {V : Nat → CaseSort S.Base → Prop}
    {a b : CaseSort S.Base} {t : Term signature} (h : InTWith S V (.sum a b) t) :
    (∃ x, t = .var x ∧ V x (.sum a b)) ∨ (∃ u, t = inlTerm u ∧ InTWith S V a u) ∨
      ∃ u, t = inrTerm u ∧ InTWith S V b u := by
  generalize hτ : CaseSort.sum a b = τ at h
  cases h with
  | var hv => subst hτ; exact .inl ⟨_, rfl, hv⟩
  | unit => cases hτ
  | inl hu => injection hτ with ha _; subst ha; exact .inr (.inl ⟨_, rfl, hu⟩)
  | inr hu => injection hτ with _ hb; subst hb; exact .inr (.inr ⟨_, rfl, hu⟩)
  | pair _ _ => cases hτ
  | base _ => cases hτ

/-- **The values of `2` are `a = inl ⋆` and `b = inr ⋆`** (support; ledger S0.pres), in every
signature. -/
theorem isValue_two_iff {S : SortSignature} {v : Term signature} :
    IsValue S sortTwo v ↔ v = valueA ∨ v = valueB := by
  constructor
  · intro h
    rcases InTWith.sum_cases h with ⟨_, -, hv⟩ | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · exact hv.elim
    · rcases InTWith.one_cases hu with ⟨_, -, hv⟩ | rfl
      · exact hv.elim
      · exact .inl rfl
    · rcases InTWith.one_cases hu with ⟨_, -, hv⟩ | rfl
      · exact hv.elim
      · exact .inr rfl
  · rintro (rfl | rfl)
    · exact InTWith.inl InTWith.unit
    · exact InTWith.inr InTWith.unit

/-- (support; ledger S3.N) -/
private theorem baseTerm_cons_eq
    (us : Fin (listTwoSignature.args ListCtor.cons).length → Term signature) :
    baseTerm listTwoSignature .cons us = consTerm (us ⟨0, by decide⟩) (us ⟨1, by decide⟩) :=
  congrArg _ (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

/-- **`cons(a, l)` is a term of `L2` when `a` is one of `2` and `l` one of `L2`** (support; ledger
S3.N). -/
theorem inTWith_consTerm {V : Nat → CaseSort listTwoSignature.Base → Prop} {a l : Term signature}
    (ha : InTWith listTwoSignature V sortTwo a) (hl : InTWith listTwoSignature V sortList l) :
    InTWith listTwoSignature V sortList (consTerm a l) :=
  InTWith.base (S := listTwoSignature) (c := ListCtor.cons) fun
    | ⟨0, _⟩ => ha
    | ⟨1, _⟩ => hl

/-- **`nil` is a value of `L2`** (support; ledger S0.pres). -/
theorem isValue_nilTerm : IsValue listTwoSignature sortList nilTerm :=
  InTWith.base (S := listTwoSignature) (c := ListCtor.nil) fun i => i.elim0

/-- (support; ledger S3.N) -/
private theorem inT_list_aux {Γ : SortCtx listTwoSignature} :
    ∀ {τ : CaseSort listTwoSignature.Base} {t : Term signature}, InT listTwoSignature Γ τ t →
      τ = sortList → ∃ ts : List (Term signature),
        (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧
          (t = spine ts nilTerm ∨ ∃ w, Γ w = some sortList ∧ t = spine ts (.var w)) := by
  intro τ t h
  unfold InT at h
  induction h with
  | var hv =>
      intro e
      subst e
      exact ⟨[], (fun _ h => nomatch h), .inr ⟨_, hv.1, rfl⟩⟩
  | unit => intro e; cases e
  | inl _ _ => intro e; cases e
  | inr _ _ => intro e; cases e
  | pair _ _ _ _ => intro e; cases e
  | @base c us hus ih =>
      intro _
      cases c with
      | nil =>
          exact ⟨[], (fun _ h => nomatch h), .inl (show baseTerm listTwoSignature .nil us =
            baseTerm listTwoSignature .nil Fin.elim0 from congrArg _ (funext fun i => i.elim0))⟩
      | cons =>
          rw [baseTerm_cons_eq]
          obtain ⟨ts, hts, hend⟩ := ih ⟨1, by decide⟩ rfl
          refine ⟨us ⟨0, by decide⟩ :: ts, fun a ha => ?_, ?_⟩
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact hus ⟨0, by decide⟩
            · exact hts a ha
          · rcases hend with hn | ⟨w, hw, hn⟩
            · exact .inl (by rw [hn]; rfl)
            · exact .inr ⟨w, hw, by rw [hn]; rfl⟩

/-- **The terms of `T_{L2}` are the spines of terms of `T_2` ending in `nil` or in a variable of
sort `L2`** (support; ledger S3.N; IF report ll. 329–330, "spines cons(t₁, …, cons(t_k, e)), with
t_i ∈ T_2 (sharing allowed) and e = nil or w : L2"). -/
theorem inT_list_iff {Γ : SortCtx listTwoSignature} {t : Term signature} :
    InT listTwoSignature Γ sortList t ↔ ∃ ts : List (Term signature),
      (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧
        (t = spine ts nilTerm ∨ ∃ w, Γ w = some sortList ∧ t = spine ts (.var w)) := by
  constructor
  · intro h
    exact inT_list_aux h rfl
  · rintro ⟨ts, hts, hend⟩
    induction ts generalizing t with
    | nil =>
        rcases hend with rfl | ⟨w, hw, rfl⟩
        · exact InTWith.mono (fun _ _ h => h.elim) isValue_nilTerm
        · exact InTWith.var ⟨hw, sortInhabited_of_bases basesInhabited_listTwo _⟩
    | cons a ts ih =>
        rcases hend with rfl | ⟨w, hw, rfl⟩
        · exact inTWith_consTerm (hts a List.mem_cons_self)
            (ih (fun b hb => hts b (List.mem_cons_of_mem _ hb)) (.inl rfl))
        · exact inTWith_consTerm (hts a List.mem_cons_self)
            (ih (fun b hb => hts b (List.mem_cons_of_mem _ hb)) (.inr ⟨w, hw, rfl⟩))

/-- **The values of `L2` are the spines of values of `2` ending in `nil`** (support; ledger
S0.pres; IF report l. 14). -/
theorem isValue_list_iff {v : Term signature} :
    IsValue listTwoSignature sortList v ↔ ∃ ts : List (Term signature),
      (∀ a ∈ ts, IsValue listTwoSignature sortTwo a) ∧ v = spine ts nilTerm := by
  constructor
  · intro h
    obtain ⟨ts, hts, hend⟩ := inT_list_iff.mp (isValue_iff_inT_none.mp h)
    refine ⟨ts, fun a ha => isValue_iff_inT_none.mpr (hts a ha), ?_⟩
    rcases hend with h' | ⟨_, hw, -⟩
    · exact h'
    · cases hw
  · rintro ⟨ts, hts, rfl⟩
    exact isValue_iff_inT_none.mpr (inT_list_iff.mpr
      ⟨ts, fun a ha => isValue_iff_inT_none.mp (hts a ha), .inl rfl⟩)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
