import Experiments.CaseTyped.Naturals.UnaryArrows
import Experiments.CaseTyped.Naturals.Normalisation
import Experiments.CaseTyped.Naturals.Members

/-!
# R_c⁺ with N: parity is no fold, the parity obstruction

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the fourth step of P3's third proof wave, in the
order the reviews of #521 and #524 set (6157090302, item 6: "Parity no-member needs semantic
determinacy, not just failure of a particular syntactic presentation"; 6157092229, item 7: "parity
obstruction (including no functional member via #521)"): IK's K5.1, the target `parityNoMember`.

**What it proves.**
- *A2 for every functional member* (`isUnaryNormalForm_of_functionalMember`): the relation of a
  member of `⊢ N^⊥, B`, R_c-admissible or not, whose relation is functional, has A2's shape, `k`
  constants and one tail. A member is R_c-shaped and exhaustive (D1-a at N,
  `arrowMembersRcShapedNat_holds`), so with a functional relation it is `≃_c` to a case-defined
  arrow with its relation (semantic determinacy at N, `semanticDeterminacyNat_holds`, #521), to
  which A2 applies (`arrowsOutOfNat_holds`).
- *A relation of A2's shape into `2` is eventually constant*
  (`IsUnaryNormalForm.eventuallyConstant_two`): a term of `T_2` over one variable of sort `N` is
  closed, `a` or `b` (`eq_valueA_or_valueB_of_tail`), the variable being at no position of `2`. So
  parity's graph, which changes at every step, has not A2's shape
  (`not_isUnaryNormalForm_parityGraph`).
- *No case-defined arrow computes parity* (`parity_no_caseArrow`), by A2 alone.
- *No member computes parity* (`parityNoMember_holds`, the target `parityNoMember`): a member with
  parity's graph as its relation would have a functional relation (`parityGraph_functional`), so
  A2's shape, through semantic determinacy.

**Source contract.** IK report §1.8, K5.1, ll. 404–407 ("Suppose h ∈ M_c^N(N, 2) and h∘[z, s] ≃_c
[a, not]∘(1+h). By S, h̄(0) = a and h̄(n+1) = not h̄(n), so h̄ is parity. But h̄ is eventually
constant (A2). Contradiction"), and ll. 409–412 ("Among members … Every member of ⊢ N^⊥, 2 has an
eventually constant relation: its tail output cannot mention x. So no member is the mediator"); IK
report l. 103 and ll. 232–235 (D1-c's realisation clause, false at N); VIK report l. 37 and §1.7
("S forces h̄ = parity, and A2 forces h̄ eventually constant"); the review of #506
(issuecomment-7339544419), its P1, and the reviews of #521 and #524 above. Read-only in the Gate 0
notes (reports/IK-final-report.md, reports/VIK-final-report.md).

**What is not claimed.**
- The algebra equation `h ∘ [z, s] ≃_c [a, not] ∘ (1 + h)`: it needs copairing and `1 + h` as
  syntax (P1's S1.syntax), which the base does not define; by Result S it says that `R_h` is
  parity's graph, which is what is refuted (`CaseTyped.Naturals.Targets`, its reading choices).
- That `[z, s]` is no initial algebra as a categorical statement, a recursion principle or its
  failure in general, or anything about folds other than parity: only this mediating map is
  excluded. The category bundled in `CaseTyped.Naturals.Category` states no algebra.
- That every member of `⊢ N^⊥, 2` has an eventually constant relation (IK's argument for all
  members, its ll. 409–411, on the tail output of any member): the proof here covers the
  functional members, which is all the target needs, parity's graph being functional.
- That a member that is not functional has A2's shape: `[x ↦ w]`, `w : N` fresh, has not
  (`CaseTyped.Naturals.NormalisationCalibration`).

**Choices made here.**
- *The route is semantic determinacy*, as the reviews ask: no syntactic presentation of a member
  is inspected. The member is replaced by a case-defined arrow with the same relation, and A2 is
  applied to that arrow; what is used of the member is its relation.
- *"Eventually constant" at `2`* is stated with the constant value named: from some `k` on, the
  relation holds exactly at one closed value of `2`.

**Choice.** `isUnaryNormalForm_of_functionalMember`, `parity_no_caseArrow` and
`parityNoMember_holds` use `Classical.choice`, through D1-a, semantic determinacy and A2, each of
which uses IC6. The lemmas on A2's shape and on parity's graph use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `isUnaryNormalForm_of_functionalMember`
(G3.PM, given S0.* and S3.N), `parity_no_caseArrow` and `parityNoMember_holds` (G3.noinit, given
S0.* and S3.N). Support, proved: `eq_valueA_or_valueB_of_tail` (S0.sorts),
`IsUnaryNormalForm.eventuallyConstant_two` (G3.PM), `valueA_ne_valueB`, `parityGraph_functional`
and `not_isUnaryNormalForm_parityGraph` (G3.noinit). The target `parityNoMember` (G3.noinit, its
second result, the initial algebra) is proved here.

**Imports.** `CaseTyped.Naturals.UnaryArrows`, for A2 (`arrowsOutOfNat_holds`,
`IsUnaryNormalForm`); `CaseTyped.Naturals.Normalisation`, for semantic determinacy at N
(`semanticDeterminacyNat_holds`); `CaseTyped.Naturals.Members`, for D1-a at N
(`arrowMembersRcShapedNat_holds`); and through them `CaseTyped.Naturals.Constructors`
(`InTWith.sum_cases`, `InTWith.one_cases`, `isValue_two_iff`) and the naturals' targets
(`parityGraph`, `valueA`, `valueB`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## A2 for every functional member -/

/-- **The relation of a functional member of `⊢ N^⊥, B` has A2's shape** (generated; ledger G3.PM,
given S0.* and S3.N; IK report §1.2, ll. 192–199, A2, and §1.3, A3: "DT's D4 equivalences hold up
to ≃_c"; the review of #524, 6157092229, item 7, "including no functional member via #521"): every
member of `⊢ N^⊥, B`, R_c-admissible or not, whose relation has fibres of at most one element,
computes `k` constants followed by one tail. The member is R_c-shaped and exhaustive (D1-a at N),
so it is `≃_c` to a case-defined arrow with its relation (semantic determinacy at N, #521), whose
relation has A2's shape. No presentation of the member is read. -/
theorem isUnaryNormalForm_of_functionalMember {κ : Nat → Option (CaseSort natSignature.Base)}
    {a b : Nat} {B : CaseSort natSignature.Base} {h : RawConstellation signature}
    (ha : κ a = some sortNat) (hb : κ b = some B) (hmem : arrowSequent κ a b h)
    (hfun : ∀ x y y',
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y' → y = y') :
    IsUnaryNormalForm B
      (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h) := by
  obtain ⟨hshape, hex⟩ := arrowMembersRcShapedNat_holds κ a b sortNat B ha hb h hmem
  obtain ⟨g, hg, hrel, -⟩ := semanticDeterminacyNat_holds κ a b sortNat B ha hb h hshape hex hfun
  exact (isUnaryNormalForm_of_caseArrow ha hb hg).congr hrel

/-! ## A2's shape at `2` is eventually constant -/

/-- **A term of `T_2` over one variable of sort `N` is closed** (support; ledger S0.sorts; IK report
l. 411, "its tail output cannot mention x"): it is `a = inl ⋆` or `b = inr ⋆`, a variable of sort
`N` being at no position of `2 = 1 + 1`. -/
theorem eq_valueA_or_valueB_of_tail {Γ : SortCtx natSignature} (hΓ : Γ 0 = some sortNat)
    {t : Term signature} (ht : InT natSignature Γ sortTwo t) (hvars : ∀ x, t.HasVar x → x = 0) :
    t = valueA ∨ t = valueB := by
  rcases InTWith.sum_cases ht with ⟨x, rfl, hx⟩ | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · obtain rfl := hvars x rfl
    exact nomatch hΓ.symm.trans hx.1
  · rcases InTWith.one_cases hu with ⟨x, rfl, hx⟩ | rfl
    · obtain rfl := hvars x ⟨⟨0, by decide⟩, rfl⟩
      exact nomatch hΓ.symm.trans hx.1
    · exact .inl rfl
  · rcases InTWith.one_cases hu with ⟨x, rfl, hx⟩ | rfl
    · obtain rfl := hvars x ⟨⟨0, by decide⟩, rfl⟩
      exact nomatch hΓ.symm.trans hx.1
    · exact .inr rfl

/-- **A relation of A2's shape into `2` is eventually constant** (support; ledger G3.PM; IK report
l. 197, "M(N, F), for F finite: the eventually constant maps", at `F = 2`, and l. 407, "h̄ is
eventually constant (A2)"): from some `k` on it holds exactly at one closed value of `2`, the
tail's term, which is closed (`eq_valueA_or_valueB_of_tail`). -/
theorem IsUnaryNormalForm.eventuallyConstant_two {R : Term signature → Term signature → Prop}
    (hR : IsUnaryNormalForm sortTwo R) :
    ∃ (k : Nat) (v : Term signature), (v = valueA ∨ v = valueB) ∧
      ∀ m, k ≤ m → ∀ z, R (numeral m) z ↔ z = v := by
  obtain ⟨k, heads, Γ, t, -, hΓ, ht, hvars, hrel⟩ := hR
  have htv := eq_valueA_or_valueB_of_tail hΓ ht hvars
  have hclosed : ∀ θ : Nat → Term signature, Term.subst θ t = t := fun θ =>
    Term.subst_of_ground (ground_of_isValue (S := natSignature)
      (isValue_two_iff.mpr htv)) θ
  refine ⟨k, t, htv, fun m hm z => ?_⟩
  rw [hrel]
  constructor
  · rintro (⟨i, hi, e, -⟩ | ⟨n, -, rfl⟩)
    · exact absurd (numeral_injective e) (by omega)
    · exact hclosed _
  · rintro rfl
    exact .inr ⟨m - k, by rw [Nat.add_sub_cancel' hm], (hclosed _).symm⟩

/-! ## Parity -/

/-- **`a` and `b` are two values of `2`** (support; ledger G3.noinit). -/
theorem valueA_ne_valueB : valueA ≠ valueB :=
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)

/-- **Parity's graph is functional** (support; ledger G3.noinit): the numerals are pairwise
distinct. -/
theorem parityGraph_functional {x y y' : Term signature} (h : parityGraph x y)
    (h' : parityGraph x y') : y = y' := by
  obtain ⟨n, rfl, rfl⟩ := h
  obtain ⟨n', e, rfl⟩ := h'
  rw [numeral_injective e]

/-- **Parity's graph has not A2's shape** (support; ledger G3.noinit; IK report l. 407, "h̄ is
parity. But h̄ is eventually constant (A2). Contradiction"): a relation of that shape into `2` is
constant from some `k` on, and parity differs at `k` and `k + 1`. -/
theorem not_isUnaryNormalForm_parityGraph : ¬ IsUnaryNormalForm sortTwo parityGraph := by
  intro h
  obtain ⟨k, v, -, hk⟩ := h.eventuallyConstant_two
  have h₀ : (if k % 2 = 0 then valueA else valueB) = v :=
    (hk k (Nat.le_refl k) _).mp ⟨k, rfl, rfl⟩
  have h₁ : (if (k + 1) % 2 = 0 then valueA else valueB) = v :=
    (hk (k + 1) (Nat.le_succ k) _).mp ⟨k + 1, rfl, rfl⟩
  by_cases hpar : k % 2 = 0
  · rw [ite_eq_left hpar] at h₀
    rw [ite_eq_right (by omega)] at h₁
    exact valueA_ne_valueB (h₀.trans h₁.symm)
  · rw [ite_eq_right hpar] at h₀
    rw [ite_eq_left (by omega)] at h₁
    exact valueA_ne_valueB (h₁.trans h₀.symm)

/-- **No case-defined arrow `N → 2` computes parity** (generated; ledger G3.noinit, given S0.* and
S3.N; IK report §1.8, K5.1, ll. 404–407): its relation has A2's shape
(`isUnaryNormalForm_of_caseArrow`), which parity's graph has not. This is the obstruction on the
arrows of `M_c^N`; `parityNoMember_holds` is the obstruction on every member. -/
theorem parity_no_caseArrow {κ : Nat → Option (CaseSort natSignature.Base)} {n t : Nat}
    {g : RawConstellation signature} (hn : κ n = some sortNat) (ht : κ t = some sortTwo)
    (hg : CaseArrow κ n t g) :
    ¬ ∀ x y, ArrowRel natSignature (arrowLocation κ n t) (rootSite 0) (rootSite 1) g x y ↔
      parityGraph x y :=
  fun hpar =>
    not_isUnaryNormalForm_parityGraph ((isUnaryNormalForm_of_caseArrow hn ht hg).congr hpar)

/-- **`parityNoMember`, proved** (generated; ledger G3.noinit, its second result, the initial
*algebra*, given S0.* and S3.N; IK report §1.8, K5.1, ll. 404–412; VIK report l. 37 and §1.7; the
reviews of #506, its P1, of #521, item 6, and of #524, item 7): the relation of a member of
`⊢ N^⊥, 2`, R_c-admissible or not, is never parity's graph. Were it, the member's relation would be
functional (`parityGraph_functional`), so it would have A2's shape, by D1-a at N, semantic
determinacy at N and A2 (`isUnaryNormalForm_of_functionalMember`); and parity's graph has not
(`not_isUnaryNormalForm_parityGraph`). The route is semantic, as the reviews ask: no presentation
of the member is read, only its relation. No value of `N` is enumerated, and no recursion principle
is claimed or refuted beyond this mediating map. -/
theorem parityNoMember_holds : parityNoMember := by
  intro κ n t hn ht h hmem hpar
  refine not_isUnaryNormalForm_parityGraph
    ((isUnaryNormalForm_of_functionalMember hn ht hmem fun x y y' hxy hxy' => ?_).congr hpar)
  exact parityGraph_functional ((hpar x y).mp hxy) ((hpar x y').mp hxy')

end TranscendentalSyntax.MLL.CaseTyped.Naturals
