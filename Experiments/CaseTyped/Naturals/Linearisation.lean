import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺ with N: Lemma L, linearisation, and the term lemma

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the second step of P3's third proof wave, in the
order the reviews of #521 and #524 set (6157090302, item 6, and 6157092229, item 7:
"linearisation/term separation"): IK's Lemma L, `linearisation`, and the term lemma, `termLemma`.

**What it proves.**
- *The other guards of an exhaustive family realise a guard's complement*
  (`complement_of_exhaustiveFamily`), over any sort signature: in a well-sorted, pairwise
  non-unifiable, exhaustive family, the complement `V_τ ∖ ⟦g⟧` of each guard is empty, when the
  guard is alone, or is `⟦G ∖ g⟧`.
- *Lemma L over a sort signature with inhabited bases*
  (`not_repeatsInfiniteVar_of_exhaustiveFamily`): no guard of such a family repeats a variable of
  an infinite sort. It is IF's corollary of the exactness theorem (IF report l. 193): the base's
  Ramsey step at one term (`CaseTyped.Exactness`' `not_repeatsInfiniteVar_at_of_complement`),
  applied to each guard with the complement above.
- *Lemma L at N* (`linearisation_holds`, the target `linearisation`): its instance at N's
  signature, whose base sort is inhabited.
- *The term lemma* (`termLemma_holds`, the target `termLemma`): two terms of one type of `M_c^N`,
  all of whose variables have the sort `N`, that agree under every closed sorted substitution are
  equal. At `N` itself (`termLemma_nat`) the two terms are numerals or tails, and a substitution
  that sends one variable to `0` and another above the first term's numeral separates two
  different ones; at the other types the induction on the first term reads the second by its head
  (`InTWith.one_cases`, `InTWith.sum_cases`, `InTWith.prod_cases`), a variable of sort `N` being at
  no position of sort `1`, of a sum or of a product.

**Source contract.** IK report §1.5, ll. 288–297, Lemma L ("In a finite exhaustive family of
pairwise non-unifiable patterns of τ, no pattern repeats a variable of infinite sort"), and §1.2,
l. 188, the term lemma ("terms over N-sorted variables that agree on every closed instance are
equal. At N positions, s^a(x) and s^b(y) are separated by some instance"); VIK report l. 19 and
§1.1, ll. 53–69 (Lemma L's five steps), and l. 104 ("Step 4, the term lemma: a guard's instances are
arbitrary ground substitutions of its variables, so repeated variables do no harm"); IF report
§1.3, ll. 182–188 (the Ramsey step), and l. 193 ("IK's Lemma L is a corollary"). Read-only in the
Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md,
reports/IF-final-report.md).

**What is not claimed.**
- IK's own proof of Lemma L, by large coordinates (IK report ll. 290–295): the proof here is IF's
  route, through the base's exactness theorem. Its corollary, that every arrow is `≃_c` to one with
  linear guards, is not stated: on relations it is `pmAdequacy`'s image clause
  (`CaseTyped.Naturals.PM`).
- IK's route to Result S through η-refinement and the term lemma: `separationNat` is proved by the
  base's route, D1-b (`CaseTyped.Naturals.Instances`). The term lemma is proved for its own sake,
  and for the uniqueness of the canonical grid form, which stays stated.
- The term lemma at a variable of another sort: at a variable of sort `1` or of a finite type, two
  different terms may have the same instances (`x : 1` and `⋆`).

**Choices made here.**
- *The general form of Lemma L stays here*, with its one lemma on complements, though both are
  stated over any sort signature: they have no second consumer yet (candidates to move to
  `CaseTyped.Exactness`, beside `not_repeatsInfiniteVar_at_of_complement`).
- *"Agree on every closed instance"* is the target's hypothesis: equality of the two substituted
  terms under every closed sorted substitution of the context.
- *No value of `N` is enumerated*: the separating substitutions use `0` and one numeral above a
  given one.

**Choice.** `not_repeatsInfiniteVar_of_exhaustiveFamily` and `linearisation_holds` use
`Classical.choice`, as the base's Ramsey step does. The complement lemma, the term lemma and its
support use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `complement_of_exhaustiveFamily` and
`not_repeatsInfiniteVar_of_exhaustiveFamily` (G3.exact, given S0.*), `linearisation_holds` and
`termLemma_holds` (G3.PM, given S0.* and S3.N). Support, proved: `InTWith.prod_cases` (S0.sorts),
`succIter_numeral`, `subst_numeral`, `closedSorted_update`, `subst_update_succIter_self`,
`subst_update_succIter_of_ne` and `termLemma_nat` (S3.N). The targets `linearisation` and
`termLemma` (G3.PM) are proved here.

**Imports.** `CaseTyped.Naturals.Constructors`, for the terms of `N` (`inT_nat_iff`), a closed
sorted substitution of every context (`natValueSubst`) and the inversions at `1` and at a sum;
`CaseTyped.Exactness`, for the Ramsey step at one term and the injectivity of `inl`, and through it
`CaseTyped.PointBiorthogonals` (`unifiable_of_instanceSet_instanceSet`, `pairTerm_inj`) and
`CaseTyped.Naturals.Sorts` (`basesInhabited_nat`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Lemma L, over a sort signature -/

section General

variable {S : SortSignature} {τ : CaseSort S.Base} {G : GuardFamily S}

/-- **In an exhaustive family of pairwise non-unifiable guards, the complement of each guard is
empty or realised by the others** (generated; ledger G3.exact, given S0.*; IF report §1.3, l. 170,
condition (ii), read at a guard of a split): over any sort signature. A value outside `⟦g⟧` is
covered by another guard, and a value that another guard covers is outside `⟦g⟧`, a common
instance being a unifier. When `g` is the only guard, every value is its instance. -/
theorem complement_of_exhaustiveFamily (hws : WellSortedFamily S τ G) (hdis : DisjointFamily S G)
    (hex : ExhaustiveFamily S τ G) {g : SortCtx S × Term signature} (hg : g ∈ G) :
    ComplementEmptyOrRealisable S g.1 τ g.2 := by
  obtain ⟨G₁, G₂, rfl⟩ := List.append_of_mem hg
  obtain ⟨hp₁, hp₂, hcross⟩ := List.pairwise_append.mp hdis
  obtain ⟨hhead, hp₂⟩ := List.pairwise_cons.mp hp₂
  have hcover : ∀ v, IsValue S τ v → ¬ InstanceSet S g.1 g.2 v →
      FamilyCovers S (G₁ ++ G₂) v := by
    intro v hv hn
    obtain ⟨g', hg', hinst⟩ := hex v hv
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact ⟨g', List.mem_append_left _ hg', hinst⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact absurd hinst hn
      · exact ⟨g', List.mem_append_right _ hg', hinst⟩
  cases hrest : G₁ ++ G₂ with
  | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hrest
      refine .inl fun v hv => ?_
      obtain ⟨g', hg', hinst⟩ := hex v hv
      rw [List.mem_singleton.mp hg'] at hinst
      exact hinst
  | cons g₁ G' =>
      refine .inr ⟨G₁ ++ G₂, (fun h => by rw [h] at hrest; cases hrest), fun g' hg' => ?_, ?_,
        fun v => ⟨fun ⟨hv, hn⟩ => ⟨hv, hcover v hv hn⟩, fun ⟨hv, g', hg', hinst⟩ => ⟨hv, ?_⟩⟩⟩
      · exact hws g' ((List.mem_append.mp hg').elim (fun h => List.mem_append_left _ h)
          fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · exact List.pairwise_append.mpr ⟨hp₁, hp₂, fun x hx y hy =>
          hcross x hx y (List.mem_cons_of_mem _ hy)⟩
      · intro hinst'
        have hu := unifiable_of_instanceSet_instanceSet hinst hinst'
        rcases List.mem_append.mp hg' with hg' | hg'
        · exact hcross g' hg' g List.mem_cons_self hu
        · exact hhead g' hg' hu.symm

/-- **Lemma L over a sort signature with inhabited bases: no guard of an exhaustive family of
pairwise non-unifiable guards repeats a variable of an infinite sort** (generated; ledger G3.exact,
given S0.*; IK report §1.5, ll. 288–289, Lemma L; IF report l. 193, "IK's Lemma L is a corollary" of
the exactness theorem): each guard's complement is empty or realisable
(`complement_of_exhaustiveFamily`), so the base's Ramsey step at one term
(`not_repeatsInfiniteVar_at_of_complement`) applies to it. -/
theorem not_repeatsInfiniteVar_of_exhaustiveFamily (hB : BasesInhabited S)
    (hws : WellSortedFamily S τ G) (hdis : DisjointFamily S G) (hex : ExhaustiveFamily S τ G) :
    ∀ g ∈ G, ¬ RepeatsInfiniteVar S g.1 g.2 :=
  fun g hg => not_repeatsInfiniteVar_at_of_complement hB (hws g hg)
    (complement_of_exhaustiveFamily hws hdis hex hg)

/-- **A term of `a × b` is a variable or a pair** (support; ledger S0.sorts), beside
`InTWith.one_cases` and `InTWith.sum_cases`. -/
theorem InTWith.prod_cases {V : Nat → CaseSort S.Base → Prop} {a b : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V (.prod a b) t) :
    (∃ x, t = .var x ∧ V x (.prod a b)) ∨
      ∃ u v, t = pairTerm u v ∧ InTWith S V a u ∧ InTWith S V b v := by
  generalize hτ : CaseSort.prod a b = τ at h
  cases h with
  | var hv => subst hτ; exact .inl ⟨_, rfl, hv⟩
  | unit => cases hτ
  | inl _ => cases hτ
  | inr _ => cases hτ
  | pair hu hv => injection hτ with ha hb; subst ha hb; exact .inr ⟨_, _, rfl, hu, hv⟩
  | base _ => cases hτ

end General

/-- **`linearisation`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.5,
ll. 288–295, Lemma L; VIK report l. 19 and §1.1, ll. 53–69; IF report l. 193): at every type of
`M_c^N`, no guard of a well-sorted, exhaustive family of pairwise non-unifiable guards repeats a
variable of an infinite sort. The instance at N's signature, whose base sort is inhabited, of
`not_repeatsInfiniteVar_of_exhaustiveFamily`: the base's exactness theorem, its Ramsey step, read
at each guard. No value of `N` is enumerated. -/
theorem linearisation_holds : linearisation :=
  fun _ _ hws hdis hex => not_repeatsInfiniteVar_of_exhaustiveFamily basesInhabited_nat hws hdis hex

/-! ## The term lemma -/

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

/-- **The term lemma at `N`** (support; ledger S3.N; IK report l. 188: "At N positions, s^a(x) and
s^b(y) are separated by some instance"): two terms of `T_N` that agree under every closed sorted
substitution are equal. Each is a numeral or a tail (`inT_nat_iff`). Two numerals are their own
instances. A numeral `n` and a tail `s^n'(y)` differ at `y ↦ n + 1`. Two tails over one variable
agree at `y ↦ 0` only with the same number of successors, and two over different variables differ
at `y ↦ 0`, `y' ↦ n + 1`. -/
theorem termLemma_nat {Γ : SortCtx natSignature} {t t' : Term signature}
    (ht : InT natSignature Γ sortNat t) (ht' : InT natSignature Γ sortNat t')
    (h : ∀ σ, ClosedSorted natSignature Γ σ → Term.subst σ t = Term.subst σ t') : t = t' := by
  have hσ₀ := closedSorted_natValueSubst Γ
  rcases inT_nat_iff.mp ht with ⟨n, rfl⟩ | ⟨n, y, hy, rfl⟩ <;>
    rcases inT_nat_iff.mp ht' with ⟨n', rfl⟩ | ⟨n', y', hy', rfl⟩
  · have e := h _ hσ₀
    rwa [subst_numeral, subst_numeral] at e
  · exfalso
    have e := h _ (closedSorted_update hσ₀ hy' (n + 1))
    rw [subst_numeral, subst_update_succIter_self] at e
    exact absurd (numeral_injective e) (by omega)
  · exfalso
    have e := h _ (closedSorted_update hσ₀ hy (n' + 1))
    rw [subst_numeral, subst_update_succIter_self] at e
    exact absurd (numeral_injective e) (by omega)
  · by_cases hyy : y = y'
    · subst hyy
      have e := h _ (closedSorted_update hσ₀ hy 0)
      rw [subst_update_succIter_self, subst_update_succIter_self] at e
      have hnn : n = n' := by
        have := numeral_injective e
        omega
      rw [hnn]
    · exfalso
      have e := h _ (closedSorted_update (closedSorted_update hσ₀ hy' (n + 1)) hy 0)
      rw [subst_update_succIter_self, subst_update_succIter_of_ne _ fun e => hyy e.symm,
        subst_update_succIter_self] at e
      exact absurd (numeral_injective e) (by omega)

/-- **`termLemma`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.2, l. 188:
"terms over N-sorted variables that agree on every closed instance are equal"; VIK report l. 104):
two terms of one type of `M_c^N`, all of whose variables have the sort `N`, with the same instance
under every closed sorted substitution, are equal. By induction on the first term. A variable, or a
term built by `z` or `s`, has the sort `N`, where the lemma is `termLemma_nat`. At `1`, at a sum
and at a product the second term is no variable, a variable of sort `N` being at no such position,
so it is `⋆`, an injection or a pair; two different injections have different instances under any
closed sorted substitution, of which there is one (`natValueSubst`), and the components agree by
the induction hypothesis. -/
theorem termLemma_holds : termLemma := by
  intro Γ τ t t' ht
  unfold InT at ht
  induction ht generalizing t' with
  | @var x s hv =>
      intro ht' hvars h
      have hs : s = sortNat := Option.some.inj (hv.1.symm.trans (hvars x (.inl rfl)))
      subst hs
      exact termLemma_nat (InTWith.var hv) ht' h
  | unit =>
      intro ht' hvars _
      rcases InTWith.one_cases ht' with ⟨y, rfl, hy⟩ | rfl
      · exact nomatch hy.1.symm.trans (hvars y (.inr rfl))
      · rfl
  | @inl a b u _ ih =>
      intro ht' hvars h
      rcases InTWith.sum_cases ht' with ⟨y, rfl, hy⟩ | ⟨u', rfl, hu'⟩ | ⟨u', rfl, -⟩
      · exact nomatch hy.1.symm.trans (hvars y (.inr rfl))
      · rw [ih _ hu' (fun x hx => hvars x (hx.imp (fun h => ⟨⟨0, by decide⟩, h⟩)
          fun h => ⟨⟨0, by decide⟩, h⟩)) fun σ hσ => inlTerm_inj (h σ hσ)]
      · exact absurd (h _ (closedSorted_natValueSubst Γ)) inlTerm_ne_inrTerm
  | @inr a b u _ ih =>
      intro ht' hvars h
      rcases InTWith.sum_cases ht' with ⟨y, rfl, hy⟩ | ⟨u', rfl, -⟩ | ⟨u', rfl, hu'⟩
      · exact nomatch hy.1.symm.trans (hvars y (.inr rfl))
      · exact absurd (h _ (closedSorted_natValueSubst Γ)).symm inlTerm_ne_inrTerm
      · rw [ih _ hu' (fun x hx => hvars x (hx.imp (fun h => ⟨⟨0, by decide⟩, h⟩)
          fun h => ⟨⟨0, by decide⟩, h⟩)) fun σ hσ => inrTerm_inj (h σ hσ)]
  | @pair a b u v _ _ ih₁ ih₂ =>
      intro ht' hvars h
      rcases InTWith.prod_cases ht' with ⟨y, rfl, hy⟩ | ⟨u', v', rfl, hu', hv'⟩
      · exact nomatch hy.1.symm.trans (hvars y (.inr rfl))
      · have hpair : ∀ σ, ClosedSorted natSignature Γ σ →
            Term.subst σ u = Term.subst σ u' ∧ Term.subst σ v = Term.subst σ v' := fun σ hσ => by
          have e := h σ hσ
          rw [subst_pairTerm, subst_pairTerm] at e
          exact pairTerm_inj e
        rw [ih₁ _ hu' (fun x hx => hvars x (hx.imp
            (fun h => ⟨⟨0, by decide⟩, ⟨0, by decide⟩, h⟩)
            fun h => ⟨⟨0, by decide⟩, ⟨0, by decide⟩, h⟩)) fun σ hσ => (hpair σ hσ).1,
          ih₂ _ hv' (fun x hx => hvars x (hx.imp
            (fun h => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, h⟩)
            fun h => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, h⟩)) fun σ hσ => (hpair σ hσ).2]
  | @base c us hus _ =>
      intro ht' _ h
      exact termLemma_nat (InTWith.base hus) ht' h

end TranscendentalSyntax.MLL.CaseTyped.Naturals
