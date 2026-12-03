import Experiments.CaseTyped.Naturals.UnaryArrows
import Experiments.CaseTyped.Naturals.Linearisation

/-!
# R_c⁺ with N: PM adequacy, K2's image and objects

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the fifth step of P3's third proof wave, in the
order the reviews of #521 and #524 set (6157090302, item 6, and 6157092229, item 7: "PM
adequacy"): IK's K2, the target `pmAdequacy`, its three clauses.

**What it proves.**
- *Injective on objects* (`sort_eq_of_values_eq`): two types of `M_c^N` with the same closed
  values are equal. A value's head symbol tells `1`, a sum, a product and `N` apart, and the
  values of a sum or a product determine those of its components, every type having a value.
- *Image ⊆ PM* (`isPMFunction_of_caseArrow`): the relation of a case-defined arrow `A → B` is a
  function of `PM(A, B)`. The arrow's cells (`exists_cells_of_caseArrow`) have pairwise
  non-unifiable, exhaustive guards, so by Lemma L (`not_repeatsInfiniteVar_of_exhaustiveFamily`)
  no guard repeats a variable of an infinite sort; a repeated variable of a finite sort is
  replaced, value by value, by the values of its sort (`exists_linear_cells`), which leaves
  linear guards, pairwise non-unifiable, with the same relation.
- *PM ⊆ image* (`exists_caseArrow_of_isPMFunction`): a function of `PM(A, B)` is the relation of a
  case-defined arrow, the split of its presentation (`caseArrow_cellSplit`,
  `arrowRel_cellSplit_iff`): "a PM presentation is admissible and exhaustive, hence a member (A1)".
- *The target* (`pmAdequacy_holds`): `pmAdequacy`.
- *A function of PM out of `N` has A2's shape* (`isUnaryNormalForm_of_isPMFunction`), by
  `PM ⊆ image` and A2.
- *The linearisation, apart from the arrow* (P3's fourth proof wave; the review of #525,
  6164060826, item 6): a list of cells whose guards repeat only variables of finite sorts has a
  linear refinement, over any sort signature (`exists_linear_presentation`), so, its guards being
  exhaustive, the relation of a function of PM (`isPMFunction_of_cells`). The image clause is this
  step at the arrow's cells, with Lemma L. Being a function of PM is a property of the relation
  (`IsPMFunction.congr`).

Its support, over any sort signature: instances of non-unifiable terms do not unify
(`not_unifiable_subst`); the relation of two lists of cells (`cellRel_append`); refining each item
of a list by cells whose guards are instances of the item's pattern keeps the guards pairwise
non-unifiable (`exists_refinement`); a finite sort's values, listed without repetition
(`exists_values_nodup`); and the expansion of the repeated variables of finite sorts
(`exists_linear_cells`), by induction on the guard's variable occurrences, as the base's
`exists_lpats_at` expands a term into linear patterns, here with the output carried along.

**Source contract.** IK report ll. 78–79 (K2; "PM(A, B) is the set of functions V_A → V_B given by a
finite partition of V_A into instance sets of linear patterns, with output terms over each
pattern's variables") and §1.5, ll. 297–304 (Lemma L's corollary, "Arrow guards repeat only
finite-sort variables, which η-ref refines into closed values"; Theorem K2: "injective on objects:
V_τ determines τ. Its image is PM. Image ⊆ PM is Lemma L. PM ⊆ image holds because a PM
presentation is admissible and exhaustive, hence a member (A1)"); VIK report l. 18 and ll. 89–95
("Image ⊆ PM: Lemma L, plus η-ref for finite-sort repeats. PM ⊆ image: A1. Φ is injective on
objects: V_{A+B} and V_{A×B} determine their factors, since every type is inhabited"); IK record
7238107856 §1. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/VIK-final-report.md).

**What is not claimed.**
- *An isomorphism or equivalence of categories.* No category is bundled here, PM is no category
  (it is a predicate on relations, `IsPMFunction`), and no functor is constructed. The three
  clauses are K2's image and objects; with `separationNat` (faithful) and `compositionLemmaANat`
  (composition computes relational composition), both proved, they are the content of IK's
  `M_c^N ≅ PM`. The category `M_c^N` is bundled, under `HMGU`, in `CaseTyped.Naturals.Category`,
  where these clauses are its comparison with PM (`natArrowCategoryComparison`); an isomorphism of
  categories is not stated as one theorem.
- *That every function `V_A → V_B` is realised*: only the functions of PM, from their finite
  presentations. The split of a presentation is no table over the values of `N`: its guards are
  the presentation's patterns. Parity is no function of PM (`parityNoMember`).
- *Exponentials, formation, recursion*: `pmExponentials` and `pmEvaluationMisses` stay stated.
- *`≃_c` between an arrow and the split of its linear presentation*: the image clause is about the
  relation; that the two are `≃_c` follows from `separationNat`, and is not stated.

**Choices made here.**
- *The expansion is on relations, not by η-refinement.* IK refines the arrow by η-ref (a `≃_c`
  step); the target's image clause asks the relation only, so the cells are expanded as lists,
  with no constellation.
- *A repeated variable is replaced by every value of its sort*, whether or not the guard is
  otherwise linear, one variable at a time; a variable that occurs once is kept.
- *The finite sort's values are listed classically*: `FiniteSort` gives a list that holds them,
  which is filtered and pruned by excluded middle. No value of `N` is listed: only variables of
  finite sorts are expanded, Lemma L excluding the others.
- *The general statements stay here* (candidates to move beside `CaseTyped.Exactness`'
  `exists_lpats_at`).

**Choice.** `exists_values_nodup`, `exists_linear_cells`, `exists_linear_presentation`,
`isPMFunction_of_cells`, `isPMFunction_of_caseArrow`, `exists_caseArrow_of_isPMFunction` and
`pmAdequacy_holds` use `Classical.choice`: the first two by excluded middle on values, the next
two through them, the image clause through them, Lemma L (the base's Ramsey step) and IC6, and
the realisation clause through IC6; `isUnaryNormalForm_of_isPMFunction` uses it through the
realisation clause and A2. Injectivity on objects, `not_unifiable_subst`, `cellRel_append`,
`exists_refinement`, `subst_subst_closed`, `nodup_or_two_le_count` and `IsPMFunction.congr` use
none.

**Ledger** (plan §4). Scope: naturals. Generated here: `sort_eq_of_values_eq`,
`isPMFunction_of_caseArrow`, `exists_caseArrow_of_isPMFunction`,
`isUnaryNormalForm_of_isPMFunction`, `isPMFunction_of_cells` and `pmAdequacy_holds` (G3.PM, given
S0.* and S3.N), and `exists_linear_cells` and `exists_linear_presentation` (G3.PM, given S0.*).
Support, proved: `IsPMFunction.congr` (G3.PM),
`not_unifiable_subst` (S0.H3c), `cellRel_append` and `exists_refinement` (S0.sequent),
`exists_values_nodup` (S0.pres), `subst_subst_closed` (S0.sorts) and `nodup_or_two_le_count` (no
ledger item). The kinds of types and of head symbols (`sortKind`, `symbolKind`, `isValue_head`,
`sortKind_eq_of_values_eq`) are private, with no row. The target `pmAdequacy` (G3.PM) is proved
here.

**Imports.** `CaseTyped.Naturals.UnaryArrows`, for A2's shape (`IsUnaryNormalForm`,
`isUnaryNormalForm_of_caseArrow`), and through it `CaseTyped.Naturals.Presentations` (the cells of
an arrow and the split of a list of cells) and `CaseTyped.Naturals.InternalCompletenessAt` (N's
values `natValue`, `isValue_natValue`); `CaseTyped.Naturals.Linearisation`, for Lemma L, and
through it `CaseTyped.Exactness` (`varOccurrences_subst_closed`, `exists_nodup_mem`, the inversions
of values).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Injective on objects -/

/-- The kind of a type of `M_c^N`: `1`, a sum, a product or `N`. -/
private def sortKind : CaseSort natSignature.Base → Nat
  | .one => 0
  | .sum _ _ => 1
  | .prod _ _ => 2
  | .base _ => 3

/-- The kind of the types whose values have the head symbol `f`. -/
private def symbolKind (f : Nat) : Nat :=
  if f = 6 then 0 else if f = 8 ∨ f = 10 then 1 else if f = 12 then 2 else 3

/-- A value's head symbol tells the kind of its type. -/
private theorem isValue_head {τ : CaseSort natSignature.Base} {v : Term signature}
    (h : IsValue natSignature τ v) :
    ∃ f u, v = ctorTerm f u ∧ 6 ≤ f ∧ symbolKind f = sortKind τ := by
  cases h with
  | var hv => exact hv.elim
  | unit => exact ⟨6, _, rfl, by decide, rfl⟩
  | inl _ => exact ⟨8, _, rfl, by decide, rfl⟩
  | inr _ => exact ⟨10, _, rfl, by decide, rfl⟩
  | pair _ _ => exact ⟨12, _, rfl, by decide, rfl⟩
  | @base c us _ =>
      exact ⟨baseSymbol (natSignature.code c), _, rfl, six_le_baseSymbol _, by cases c <;> rfl⟩

/-- **Two types of `M_c^N` with the same values are of one kind** (support; ledger S3.N; VIK report
l. 92): `1`, a sum, a product or `N`. A value of the first, which every type has, is a value of
the second, and its head symbol, `⋆`, an injection, `pair`, or `z` or `s`, tells the kind. -/
private theorem sortKind_eq_of_values_eq {τ τ' : CaseSort natSignature.Base}
    (h : ∀ v, IsValue natSignature τ v ↔ IsValue natSignature τ' v) :
    sortKind τ = sortKind τ' := by
  obtain ⟨f, u, e, -, hk⟩ := isValue_head (isValue_natValue τ)
  obtain ⟨f', u', e', hf', hk'⟩ := isValue_head ((h _).mp (isValue_natValue τ))
  rw [← hk, ← hk', (ctorTerm_inj hf' (e.symm.trans e')).1]

/-- **`V_τ` determines `τ`** (generated; ledger G3.PM, given S0.* and S3.N; IK report l. 302,
"injective on objects: V_τ determines τ"; VIK report l. 92, "V_{A+B} and V_{A×B} determine their
factors, since every type is inhabited"): two types of `M_c^N` with the same closed values are
equal. They are of one kind, `1`, a sum, a product or `N`, a value's head symbol telling the
kinds apart; the values of a sum are the injections of its components' values, and the values of a
product the pairs, each component having a value (`natValue`). No choice. -/
theorem sort_eq_of_values_eq : ∀ τ τ' : CaseSort natSignature.Base,
    (∀ v, IsValue natSignature τ v ↔ IsValue natSignature τ' v) → τ = τ'
  | .one, .one, _ => rfl
  | .sum a b, .sum a' b', h => by
      rw [sort_eq_of_values_eq a a' fun v =>
          ⟨fun hv => isValue_inl_inv ((h _).mp (InTWith.inl hv)),
            fun hv => isValue_inl_inv ((h _).mpr (InTWith.inl hv))⟩,
        sort_eq_of_values_eq b b' fun v =>
          ⟨fun hv => isValue_inr_inv ((h _).mp (InTWith.inr hv)),
            fun hv => isValue_inr_inv ((h _).mpr (InTWith.inr hv))⟩]
  | .prod a b, .prod a' b', h => by
      rw [sort_eq_of_values_eq a a' fun v =>
          ⟨fun hv => (isValue_pair_inv ((h _).mp (InTWith.pair hv (isValue_natValue b)))).1,
            fun hv => (isValue_pair_inv ((h _).mpr (InTWith.pair hv (isValue_natValue b')))).1⟩,
        sort_eq_of_values_eq b b' fun v =>
          ⟨fun hv => (isValue_pair_inv ((h _).mp (InTWith.pair (isValue_natValue a) hv))).2,
            fun hv => (isValue_pair_inv ((h _).mpr (InTWith.pair (isValue_natValue a') hv))).2⟩]
  | .base .nat, .base .nat, _ => rfl
  | .one, .sum _ _, h | .one, .prod _ _, h | .one, .base _, h | .sum _ _, .one, h
  | .sum _ _, .prod _ _, h | .sum _ _, .base _, h | .prod _ _, .one, h | .prod _ _, .sum _ _, h
  | .prod _ _, .base _, h | .base _, .one, h | .base _, .sum _ _, h | .base _, .prod _ _, h =>
      absurd (sortKind_eq_of_values_eq h) (by simp [sortKind])

/-! ## Refining a list of cells -/

section Refinement

variable {S : SortSignature}

/-- **Instances of two terms that do not unify do not unify** (support; ledger S0.H3c). -/
theorem not_unifiable_subst {t t' : Term signature} (h : ¬ LocalisedStellar.Unifiable t t')
    (ρ ρ' : Nat → Term signature) :
    ¬ LocalisedStellar.Unifiable (Term.subst ρ t) (Term.subst ρ' t') := by
  rintro ⟨α, β, e⟩
  rw [SourceDualDescent.subst_subst, SourceDualDescent.subst_subst] at e
  exact h ⟨_, _, e⟩

/-- **The relation of two lists of cells** (support; ledger S0.sequent): the union. -/
theorem cellRel_append {cells cells' : List (SortCtx S × Term signature × Term signature)}
    {x y : Term signature} :
    CellRel S (cells ++ cells') x y ↔ CellRel S cells x y ∨ CellRel S cells' x y := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl ⟨c, hc, h⟩
    · exact .inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · exact ⟨c, List.mem_append_right _ hc, h⟩

/-- **Refining each item of a list by cells** (support; ledger S0.sequent): if the items' patterns
are pairwise non-unifiable, and each item's relation is that of a list of cells with the property
`Q`, pairwise non-unifiable guards, each an instance of the item's pattern, then the lists, put
end to end, have `Q`, pairwise non-unifiable guards (`not_unifiable_subst` across two items), each
an instance of an item's pattern, and the union of the items' relations. No choice. -/
theorem exists_refinement {ι : Type} (Q : SortCtx S × Term signature × Term signature → Prop)
    (pat : ι → Term signature) (Rel : ι → Term signature → Term signature → Prop) :
    ∀ items : List ι,
      items.Pairwise (fun a a' => ¬ LocalisedStellar.Unifiable (pat a) (pat a')) →
      (∀ a ∈ items, ∃ cells : List (SortCtx S × Term signature × Term signature),
        (∀ c ∈ cells, Q c ∧ ∃ ρ, c.2.1 = Term.subst ρ (pat a)) ∧
        cells.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
        ∀ x y, Rel a x y ↔ CellRel S cells x y) →
      ∃ cells : List (SortCtx S × Term signature × Term signature),
        (∀ c ∈ cells, Q c ∧ ∃ a ∈ items, ∃ ρ, c.2.1 = Term.subst ρ (pat a)) ∧
        cells.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
        ∀ x y, (∃ a ∈ items, Rel a x y) ↔ CellRel S cells x y
  | [], _, _ => ⟨[], (fun _ h => nomatch h), List.Pairwise.nil, fun _ _ =>
      ⟨(fun ⟨_, h, _⟩ => nomatch h), fun ⟨_, h, _⟩ => nomatch h⟩⟩
  | a :: items, hpw, hall => by
      obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hpw
      obtain ⟨cells₁, h₁, hp₁, hr₁⟩ := hall a List.mem_cons_self
      obtain ⟨cells₂, h₂, hp₂, hr₂⟩ := exists_refinement Q pat Rel items hpw'
        fun a' ha' => hall a' (List.mem_cons_of_mem _ ha')
      refine ⟨cells₁ ++ cells₂, fun c hc => ?_, ?_, fun x y => ?_⟩
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨hq, ρ, e⟩ := h₁ c hc
          exact ⟨hq, a, List.mem_cons_self, ρ, e⟩
        · obtain ⟨hq, a', ha', ρ, e⟩ := h₂ c hc
          exact ⟨hq, a', List.mem_cons_of_mem _ ha', ρ, e⟩
      · refine List.pairwise_append.mpr ⟨hp₁, hp₂, fun c hc c' hc' => ?_⟩
        obtain ⟨-, ρ, e⟩ := h₁ c hc
        obtain ⟨-, a', ha', ρ', e'⟩ := h₂ c' hc'
        rw [e, e']
        exact not_unifiable_subst (ha a' ha') ρ ρ'
      · rw [cellRel_append, ← hr₁, ← hr₂]
        constructor
        · rintro ⟨a', ha', h⟩
          rcases List.mem_cons.mp ha' with rfl | ha'
          · exact .inl h
          · exact .inr ⟨a', ha', h⟩
        · rintro (h | ⟨a', ha', h⟩)
          · exact ⟨a, List.mem_cons_self, h⟩
          · exact ⟨a', List.mem_cons_of_mem _ ha', h⟩

end Refinement

/-! ## Expanding the repeated variables of finite sorts -/

section Linear

variable {S : SortSignature}

/-- **A list of numbers has no repetition, or some number occurs twice in it** (support; no ledger
item), decided along the list. -/
theorem nodup_or_two_le_count : ∀ l : List Nat, l.Nodup ∨ ∃ y, 2 ≤ l.count y
  | [] => .inl List.nodup_nil
  | a :: l => by
      rcases nodup_or_two_le_count l with hnd | ⟨y, hy⟩
      · by_cases ha : a ∈ l
        · refine .inr ⟨a, ?_⟩
          rw [List.count_cons_self]
          exact Nat.succ_le_succ (List.count_pos_iff.mpr ha)
        · exact .inl (List.nodup_cons.mpr ⟨ha, hnd⟩)
      · exact .inr ⟨y, Nat.le_trans hy List.count_le_count_cons⟩

open Classical in
/-- **The values of a finite sort, listed without repetition** (support; ledger S0.pres),
classically: `FiniteSort` gives a list that holds them, which is filtered and pruned. -/
theorem exists_values_nodup {s : CaseSort S.Base} (hfin : FiniteSort S s) :
    ∃ l : List (Term signature), l.Nodup ∧ ∀ v, v ∈ l ↔ IsValue S s v := by
  obtain ⟨l₀, hl₀⟩ := hfin
  obtain ⟨l₁, hnd, hmem⟩ := exists_nodup_mem (l₀.filter fun v => decide (IsValue S s v))
  refine ⟨l₁, hnd, fun v => ?_⟩
  rw [hmem, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hl₀ v h, h⟩⟩

/-- **A substitution after a closed value put for `y`** (support; ledger S0.sorts): it is the
substitution with that value at `y`. -/
theorem subst_subst_closed {y : Nat} {c : Term signature} (hc : Term.Ground c)
    (σ : Nat → Term signature) (u : Term signature) :
    Term.subst σ (Term.subst (fun z => if z = y then c else .var z) u) =
      Term.subst (fun z => if z = y then c else σ z) u := by
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun z _ => ?_
  show Term.subst σ (if z = y then c else .var z) = if z = y then c else σ z
  by_cases hzy : z = y
  · rw [ite_eq_left hzy, ite_eq_left hzy]
    exact LocalisedStellar.subst_eq_self_of_ground hc σ
  · rw [ite_eq_right hzy, ite_eq_right hzy]
    rfl

/-- **A cell whose guard repeats only variables of finite sorts is a finite list of cells with
linear guards** (generated; ledger G3.PM, given S0.*; IK report §1.5, l. 297, "Arrow guards repeat
only finite-sort variables, which η-ref refines into closed values. So every arrow is ≃_c to a
presentation with linear, N-sorted guards"; VIK report l. 90, "η-ref for finite-sort repeats"; IF
report §1.3, l. 180), over any sort signature: for `π ∈ T_A` and `t ∈ T_B` under `Γ`, `t` over the
variables of `π`, a list of cells with linear guards in `T_A`, outputs in `T_B` over their guards'
variables, the guards pairwise non-unifiable and instances of `π`, whose relation is the cell's.
By induction on the guard's variable occurrences, as the base's `exists_lpats_at`: a repeated
variable `y`, of a finite sort, is replaced in the guard and in the output by each value of its
sort (`exists_values_nodup`); two different values give guards that do not unify, `y` occurring in
`π`; and the lists of the values are put end to end (`exists_refinement`). -/
theorem exists_linear_cells {A B : CaseSort S.Base} {Γ : SortCtx S} :
    ∀ (n : Nat) (π t : Term signature), (varOccurrences π).length ≤ n → InT S Γ A π →
      InT S Γ B t → (∀ x, t.HasVar x → π.HasVar x) →
      (∀ y s, Γ y = some s → 2 ≤ (varOccurrences π).count y → FiniteSort S s) →
      ∃ cells : List (SortCtx S × Term signature × Term signature),
        (∀ c ∈ cells, (InT S c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 B c.2.2 ∧
          ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧ ∃ ρ, c.2.1 = Term.subst ρ π) ∧
        cells.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
        ∀ x y, (∃ σ, ClosedSorted S Γ σ ∧ Term.subst σ π = x ∧ Term.subst σ t = y) ↔
          CellRel S cells x y
  | n, π, t, hlen, hπ, ht, hvars, hfin => by
      rcases nodup_or_two_le_count (varOccurrences π) with hlin | ⟨y, hy⟩
      · refine ⟨[(Γ, π, t)], fun c hc => ?_, List.pairwise_singleton _ _, fun x y => ?_⟩
        · rw [List.mem_singleton.mp hc]
          exact ⟨⟨hπ, hlin, ht, hvars⟩, fun z => .var z, (Term.subst_var π).symm⟩
        · exact ⟨fun h => ⟨_, List.mem_singleton_self _, h⟩, fun ⟨c, hc, h⟩ => by
            rw [List.mem_singleton.mp hc] at h
            exact h⟩
      · have hyπ : π.HasVar y := mem_varOccurrences_iff.mp (List.count_pos_iff.mp (by omega))
        obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hπ hyπ
        obtain ⟨l, hnd, hl⟩ := exists_values_nodup (hfin y s hs.1 hy)
        have hcl := List.count_le_length (a := y) (l := varOccurrences π)
        -- a closed value put for `y`
        have hsub : ∀ {τ : CaseSort S.Base} {u : Term signature} (c : Term signature),
            IsValue S s c → InT S Γ τ u →
            InT S Γ τ (Term.subst (fun z => if z = y then c else .var z) u) :=
          fun {τ u} c hc hu => InTWith.subst hu fun z s' hz => by
            show InTWith S _ s' (if z = y then c else .var z)
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_left rfl]
              cases Option.some.inj (hs.1.symm.trans hz.1)
              exact InTWith.mono (fun _ _ h => h.elim) hc
            · rw [ite_eq_right hzy]
              exact .var hz
        have hocc : ∀ (c : Term signature), IsValue S s c → ∀ (u : Term signature) (x : Nat),
            x ∈ varOccurrences (Term.subst (fun z => if z = y then c else .var z) u) ↔
              x ∈ varOccurrences u ∧ x ≠ y := fun c hc u x => by
          rw [varOccurrences_subst_closed (varOccurrences_eq_nil_of_isValue hc), List.mem_filter]
          exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun e => by rw [e] at h₂; simp at h₂⟩,
            fun ⟨h₁, h₂⟩ => ⟨h₁, by simpa using h₂⟩⟩
        have hlenc : ∀ c, IsValue S s c →
            (varOccurrences (Term.subst (fun z => if z = y then c else .var z) π)).length ≤
              n - 1 := fun c hc => by
          rw [varOccurrences_subst_closed (varOccurrences_eq_nil_of_isValue hc)]
          have : ((varOccurrences π).filter fun z => !(z == y)).length <
              (varOccurrences π).length :=
            List.length_filter_lt_length_iff_exists.mpr
              ⟨y, mem_varOccurrences_iff.mpr hyπ, by simp⟩
          omega
        have hfinc : ∀ c, IsValue S s c → ∀ y' s', Γ y' = some s' →
            2 ≤ (varOccurrences (Term.subst (fun z => if z = y then c else .var z) π)).count y' →
            FiniteSort S s' := fun c hc y' s' hy' h2 =>
          hfin y' s' hy' (Nat.le_trans h2 (by
            rw [varOccurrences_subst_closed (varOccurrences_eq_nil_of_isValue hc)]
            exact List.filter_sublist.count_le y'))
        have hvarsc : ∀ c, IsValue S s c → ∀ x,
            (Term.subst (fun z => if z = y then c else .var z) t).HasVar x →
            (Term.subst (fun z => if z = y then c else .var z) π).HasVar x := fun c hc x hx => by
          obtain ⟨h₁, h₂⟩ := (hocc c hc t x).mp (mem_varOccurrences_iff.mpr hx)
          exact mem_varOccurrences_iff.mp ((hocc c hc π x).mpr
            ⟨mem_varOccurrences_iff.mpr (hvars x (mem_varOccurrences_iff.mp h₁)), h₂⟩)
        -- two values give guards that do not unify
        have hpat : l.Pairwise fun c c' => ¬ LocalisedStellar.Unifiable
            (Term.subst (fun z => if z = y then c else .var z) π)
            (Term.subst (fun z => if z = y then c' else .var z) π) := by
          refine List.Pairwise.imp_of_mem (fun {c c'} hc hc' hne => ?_) hnd
          rintro ⟨α, β, e⟩
          rw [subst_subst_closed (ground_of_isValue ((hl c).mp hc)),
            subst_subst_closed (ground_of_isValue ((hl c').mp hc'))] at e
          have e' := eq_of_subst_eq_of_hasVar e hyπ
          rw [show (if y = y then c else α y) = c from ite_eq_left rfl,
            show (if y = y then c' else β y) = c' from ite_eq_left rfl] at e'
          exact hne e'
        obtain ⟨cells, hcells, hpw, hrel⟩ := exists_refinement
          (Q := fun c : SortCtx S × Term signature × Term signature =>
            InT S c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 B c.2.2 ∧
              ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
          (pat := fun c => Term.subst (fun z => if z = y then c else .var z) π)
          (Rel := fun c x y' => ∃ σ, ClosedSorted S Γ σ ∧
            Term.subst σ (Term.subst (fun z => if z = y then c else .var z) π) = x ∧
            Term.subst σ (Term.subst (fun z => if z = y then c else .var z) t) = y')
          l hpat fun c hc =>
            have hcv := (hl c).mp hc
            exists_linear_cells (n - 1) _ _ (hlenc c hcv) (hsub c hcv hπ) (hsub c hcv ht)
              (hvarsc c hcv) (hfinc c hcv)
        refine ⟨cells, fun c hc => ?_, hpw, fun x y' => ?_⟩
        · obtain ⟨hq, c₀, -, ρ, e⟩ := hcells c hc
          exact ⟨hq, _, by rw [e, SourceDualDescent.subst_subst]⟩
        · rw [← hrel]
          constructor
          · rintro ⟨σ, hσ, rfl, rfl⟩
            have hσy : IsValue S s (σ y) := hσ y s hs.1
            have hself : ∀ u : Term signature,
                Term.subst σ (Term.subst (fun z => if z = y then σ y else .var z) u) =
                  Term.subst σ u := fun u => by
              rw [subst_subst_closed (ground_of_isValue hσy)]
              refine Term.subst_congr_hasVar _ _ fun z _ => ?_
              by_cases hzy : z = y
              · rw [ite_eq_left hzy, hzy]
              · rw [ite_eq_right hzy]
            exact ⟨σ y, (hl _).mpr hσy, σ, hσ, hself π, hself t⟩
          · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
            have hcv := (hl c).mp hc
            refine ⟨fun z => if z = y then c else σ z, fun z s' hz => ?_,
              (subst_subst_closed (ground_of_isValue hcv) σ π).symm,
              (subst_subst_closed (ground_of_isValue hcv) σ t).symm⟩
            show IsValue S s' (if z = y then c else σ z)
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_left rfl]
              cases Option.some.inj (hs.1.symm.trans hz)
              exact hcv
            · rw [ite_eq_right hzy]
              exact hσ z s' hz
  termination_by n => n
  decreasing_by omega

/-- **A list of cells whose guards repeat only variables of finite sorts has a linear refinement**
(generated; ledger G3.PM, given S0.*; IK report §1.5, l. 297: "Arrow guards repeat only finite-sort
variables, which η-ref refines into closed values. So every arrow is ≃_c to a presentation with
linear, N-sorted guards"; VIK report l. 90, "η-ref for finite-sort repeats"), over any sort
signature: for cells `(Γ, π, t)` with `π ∈ T_A` and `t ∈ T_B` under `Γ`, `t` over the variables of
`π`, the guards pairwise non-unifiable, in which a variable that a guard repeats has a finite sort,
a list of cells with linear guards, each an instance of a guard of the list, pairwise
non-unifiable, across the cells of the list too, and with the same relation. Each cell is expanded
by `exists_linear_cells`, and the lists are put end to end (`exists_refinement`). The guards need
not be exhaustive, and no arrow is read. -/
theorem exists_linear_presentation {A B : CaseSort S.Base}
    {cells : List (SortCtx S × Term signature × Term signature)}
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (hfin : ∀ c ∈ cells, ∀ y s, c.1 y = some s → 2 ≤ (varOccurrences c.2.1).count y →
      FiniteSort S s)
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1))) :
    ∃ cells' : List (SortCtx S × Term signature × Term signature),
      (∀ c ∈ cells', (InT S c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 B c.2.2 ∧
          ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧
        ∃ c₀ ∈ cells, ∃ ρ, c.2.1 = Term.subst ρ c₀.2.1) ∧
      cells'.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
      ∀ x y, CellRel S cells x y ↔ CellRel S cells' x y :=
  exists_refinement
    (Q := fun c : SortCtx S × Term signature × Term signature =>
      InT S c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 B c.2.2 ∧
        ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (pat := fun c : SortCtx S × Term signature × Term signature => c.2.1)
    (Rel := fun c x y => ∃ σ, ClosedSorted S c.1 σ ∧ Term.subst σ c.2.1 = x ∧
      Term.subst σ c.2.2 = y)
    cells (List.pairwise_map.mp hdis) fun c hc =>
      exists_linear_cells _ c.2.1 c.2.2 (Nat.le_refl _) (hcells c hc).1 (hcells c hc).2.1
        (hcells c hc).2.2 (hfin c hc)

end Linear

/-! ## K2: the image and the objects -/

section Adequacy

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B : CaseSort natSignature.Base}

/-- **Being a function of PM is a property of the relation** (support; ledger G3.PM): a relation
with the pairs of a function of `PM(A, B)` is one, by the same presentation. No choice. -/
theorem IsPMFunction.congr {R R' : Term signature → Term signature → Prop}
    (h : ∀ x y, R x y ↔ R' x y) (hR : IsPMFunction A B R) : IsPMFunction A B R' :=
  let ⟨cells, h₁, h₂, h₃, h₄⟩ := hR
  ⟨cells, h₁, h₂, h₃, fun x y => (h x y).symm.trans (h₄ x y)⟩

/-- **A presentation whose guards repeat only variables of finite sorts presents a function of PM**
(generated; ledger G3.PM, given S0.* and S3.N; IK report §1.5, l. 297: "Arrow guards repeat only
finite-sort variables, which η-ref refines into closed values. So every arrow is ≃_c to a
presentation with linear, N-sorted guards"; VIK report l. 90, "η-ref for finite-sort repeats"): a
list of cells `(Γ, π, t)`, with `π ∈ T_A` and `t ∈ T_B` under `Γ`, `t` over the variables of `π`,
the guards pairwise non-unifiable and exhaustive, in which a variable that a guard repeats has a
finite sort, has the relation of a function of `PM(A, B)`: its linear refinement
(`exists_linear_presentation`) has pairwise non-unifiable guards and the same relation, so it is
still exhaustive. The linearisation step of K2's image clause, apart from the arrow: the guards
need not be linear, and no arrow is read. -/
theorem isPMFunction_of_cells
    {cells : List (SortCtx natSignature × Term signature × Term signature)}
    (hcells : ∀ c ∈ cells, InT natSignature c.1 A c.2.1 ∧ InT natSignature c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (hfin : ∀ c ∈ cells, ∀ y s, c.1 y = some s → 2 ≤ (varOccurrences c.2.1).count y →
      FiniteSort natSignature s)
    (hdis : DisjointFamily natSignature (cells.map fun c => (c.1, c.2.1)))
    (hex : ExhaustiveFamily natSignature A (cells.map fun c => (c.1, c.2.1))) :
    IsPMFunction A B (CellRel natSignature cells) := by
  obtain ⟨cells', hcells', hpw', hsame⟩ := exists_linear_presentation hcells hfin hdis
  refine ⟨cells', fun c hc => (hcells' c hc).1, List.pairwise_map.mpr hpw', ?_, hsame⟩
  intro v hv
  obtain ⟨g, hg, θ, hθ, rfl⟩ := hex v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨c', hc', σ, hσ, e, -⟩ := (hsame _ _).mp ⟨c, hc, θ, hθ, rfl, rfl⟩
  exact ⟨(c'.1, c'.2.1), List.mem_map.mpr ⟨c', hc', rfl⟩, σ, hσ, e⟩

/-- **Image ⊆ PM: the relation of a case-defined arrow is a function of PM** (generated; ledger
G3.PM, given S0.* and S3.N; IK report §1.5, ll. 297–304: "Arrow guards repeat only finite-sort
variables, which η-ref refines into closed values … Image ⊆ PM is Lemma L"; VIK report l. 90): the
arrow's cells (`exists_cells_of_caseArrow`) have guards in `T_A`, pairwise non-unifiable and
exhaustive, so none repeats a variable of an infinite sort (Lemma L,
`not_repeatsInfiniteVar_of_exhaustiveFamily`); each cell is then a finite list of cells with
linear guards (`exists_linear_cells`), and the lists, put end to end (`exists_refinement`), are a
presentation of the relation: linear, pairwise non-unifiable guards, still exhaustive, the
relation being the same. No value of `N` is enumerated: only variables of finite sorts are
expanded. -/
theorem isPMFunction_of_caseArrow {f : RawConstellation signature} (ha : κ a = some A)
    (hb : κ b = some B) (hf : CaseArrow κ a b f) :
    IsPMFunction A B
      (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) := by
  obtain ⟨cells, hcells, hdis, hex, hrel⟩ := exists_cells_of_caseArrow isValue_natValue ha hb hf
  have hws : WellSortedFamily natSignature A (cells.map fun c => (c.1, c.2.1)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact (hcells c hc).1
  have hL := not_repeatsInfiniteVar_of_exhaustiveFamily basesInhabited_nat hws hdis hex
  refine (isPMFunction_of_cells (fun c hc => ?_) (fun c hc y s hy h2 => ?_) hdis hex).congr
    fun x y => (hrel x y).symm
  · obtain ⟨hπ, ht, hctx⟩ := hcells c hc
    exact ⟨hπ, ht, fun x hx => let ⟨s, hs⟩ := InTWith.exists_of_hasVar ht hx; hctx x s hs.1⟩
  · exact Classical.byContradiction fun hinf =>
      hL (c.1, c.2.1) (List.mem_map.mpr ⟨c, hc, rfl⟩) ⟨y, s, hy, hinf, h2⟩

/-- **PM ⊆ image: a function of PM is the relation of a case-defined arrow** (generated; ledger
G3.PM, given S0.* and S3.N; IK report §1.5, l. 304: "PM ⊆ image holds because a PM presentation is
admissible and exhaustive, hence a member (A1)"; A2 (c), l. 195; VIK report l. 90): the split of
the presentation's cells (`cellSplit`), one star `[+i(π), −o(t)]` for each cell, is a case-defined
arrow (`caseArrow_cellSplit`) with the function as its relation (`arrowRel_cellSplit_iff`). The
guards are the presentation's patterns, finitely many: no table over the values of `N` is built,
and the linearity of the patterns is not used. -/
theorem exists_caseArrow_of_isPMFunction (ha : κ a = some A) (hb : κ b = some B)
    {R : Term signature → Term signature → Prop} (hR : IsPMFunction A B R) :
    ∃ f, CaseArrow κ a b f ∧
      ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        R x y := by
  obtain ⟨cells, hcells, hdis, hex, hrel⟩ := hR
  have hc' : ∀ c ∈ cells, InT natSignature c.1 A c.2.1 ∧ InT natSignature c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x :=
    fun c hc => ⟨(hcells c hc).1, (hcells c hc).2.2.1, (hcells c hc).2.2.2⟩
  exact ⟨cellSplit cells, caseArrow_cellSplit isValue_natValue ha hb hc' hdis hex,
    fun x y => (arrowRel_cellSplit_iff isValue_natValue ha hb hc').trans (hrel x y).symm⟩

/-- **A function of PM out of `N` has A2's shape** (generated; ledger G3.PM, given S0.* and S3.N; IK
report §1.2, ll. 192–199, A2, with K2's `PM ⊆ image`, l. 304): it is the relation of a case-defined
arrow `N → B` (`exists_caseArrow_of_isPMFunction`, at an assignment of `N` and `B` to two atoms),
which has it (`isUnaryNormalForm_of_caseArrow`). So A2 and K5 are read on PM: parity is no function
of PM (`CaseTyped.Naturals.PMCalibration`). -/
theorem isUnaryNormalForm_of_isPMFunction {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction sortNat B R) : IsUnaryNormalForm B R := by
  let κ₀ : Nat → Option (CaseSort natSignature.Base) :=
    fun i => if i = 0 then some sortNat else some B
  have ha : κ₀ 0 = some sortNat := ite_eq_left rfl
  have hb : κ₀ 1 = some B := ite_eq_right (by decide)
  obtain ⟨f, hf, hrel⟩ := exists_caseArrow_of_isPMFunction (κ := κ₀) (a := 0) (b := 1) ha hb hR
  exact (isUnaryNormalForm_of_caseArrow (κ := κ₀) (a := 0) (b := 1) ha hb hf).congr hrel

end Adequacy

/-- **`pmAdequacy`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report l. 78 and
§1.5, ll. 299–304, Theorem K2; VIK report l. 18, "confirmed", and ll. 89–95; IK record 7238107856
§1): K2's image and objects. Two types of `M_c^N` with the same values are equal
(`sort_eq_of_values_eq`); the relation of every case-defined arrow `A → B` is a function of
`PM(A, B)` (`isPMFunction_of_caseArrow`, by Lemma L); and every function of `PM(A, B)` is the
relation of a case-defined arrow (`exists_caseArrow_of_isPMFunction`, by IC6). No category is
bundled here and no isomorphism of categories is constructed: with `separationNat` and
`compositionLemmaANat`, both proved, these clauses are the content of IK's `M_c^N ≅ PM`, and on
the category bundled in `CaseTyped.Naturals.Category` they are its comparison with PM. -/
theorem pmAdequacy_holds : pmAdequacy :=
  ⟨sort_eq_of_values_eq, fun _ _ _ _ _ ha hb =>
    ⟨fun _ hf => isPMFunction_of_caseArrow ha hb hf,
      fun _ hR => exists_caseArrow_of_isPMFunction ha hb hR⟩⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
