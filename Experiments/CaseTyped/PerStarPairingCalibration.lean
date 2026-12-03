import Experiments.CaseTyped.ProductPairing
import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.PerStarCalibration

/-!
# R_c⁺: calibrations of the pairing by execution, for per-star factors

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds the regressions that the review of #527,
item 6, asks of the pairing by execution for per-star factors (`CaseTyped.ProductPairing`'s
`pairing_keys_perStar`, `pairing_execution_perStarArrow` and `pairing_splitsWellShaped_iff`): a
duplicated star, overlapping branches with equal relations, an ill-split result, and the pair of
the product-context note (7357204609), separated by a context with pairing. Each fixture states
existence, under `HMGU`, apart from its clauses about every execution, which take none. Nothing
imports this module.

**What it proves.**
- *A duplicated star* (`calPairing_duplicatedStar`): `f` is the star `[+i(inl ⋆), −o(⋆)]` twice
  (`calDupRows`), `g` the same star once (`calInlRow`), at `2 → 1`. Every `f × g` has exactly two
  occurrences with one relation, and every pairing execution has exactly two occurrences, each
  relating `inl ⋆` to `pair(⋆, ⋆)`: the keyed correspondence has two keys with one relation. The
  pairing's splits are not well-shaped, and no bijection of its occurrences with the compatible
  pairs is characterised by relations: the conclusion of `pairing_bijection` is false there.
- *Overlapping branches with equal relations* (`calPairing_overlappingBranches`): `f` is the two
  stars `[+i(⋆), −o(⋆)]` and `[+i(x), −o(⋆)]` (`calOverlapRows`), `g` the first alone
  (`calUnitRow`), at `1 → 1`. It differs from the duplicated star: `f` repeats no star, its
  guards `⋆` and `x` not being variants, and only the two stars' relations are equal. Every
  pairing execution has exactly two occurrences, each relating `⋆` to `pair(⋆, ⋆)`; its splits
  are not well-shaped, and the conclusion of `pairing_bijection` is false there too. Both
  fixtures are read through one private lemma, two keys with one relation.
- *The pairings of the note's pair with the identity, and an ill-split result*
  (`calPairing_illSplit`): `⟨F, id⟩` has exactly two occurrences, relating each `x` to
  `pair(x, x)` and `inl ⋆` to `pair(inr ⋆, inl ⋆)`; `⟨F′, id⟩` has exactly three, relating `inl ⋆`
  to `pair(inl ⋆, inl ⋆)`, `inl ⋆` to `pair(inr ⋆, inl ⋆)` and `inr ⋆` to `pair(inr ⋆, inr ⋆)`.
  Each has two occurrences with unifiable guards and different relations, and splits that are not
  well-shaped: an ill-split factor gives an ill-split pairing. Both pairings exist under `HMGU`.
- *The pair of the product-context note, separated* (`calPairing_diagonalContext`): with `F` the
  identity star with the star `inl ⋆ ↦ inr ⋆` (`calDiagSplit`) and `F′` the three stars
  `inl ⋆ ↦ inl ⋆`, `inl ⋆ ↦ inr ⋆` and `inr ⋆ ↦ inr ⋆` (`calTriple`), paired with the identity
  (`calIdRow`), then composed, by selected composition, with the guard `[+i(pair(y, y)), −o(⋆)]`
  (`calDiagGuard`) after the generic point `[+i(⋆), −o(x)]` (`calPoint`). For `F` every such
  composite has exactly one occurrence and is a member of `⊢ 1^⊥, 1`; for `F′` every such
  composite has exactly two occurrences with one guard, `+(0)(⋆)` literally, and fails every
  test. The three executions exist under `HMGU` (`exists_calDiagonalContext`).
- *The context reads the diagonal* (`calDiagonalContext`): for any per-star `F : 2 → 2` with a
  star, the occurrences of every such composite are keyed, injectively, by the stars of `F` that
  relate some value to itself, each relating `⋆` to `⋆` only, and every guard of the composite
  is `⋆`, literally. The two cases are its instances. The guards are read through
  `composite_guard_of_closedGuards`: a composite by execution keeps a closed guard of its first
  factor, and the generic point's guard is `⋆`.
- *Tables typed row by row* (`rayTyped_row`, `perStarArrow_rowTable`, `starJointRel_row_iff`,
  `starJointRel_idRow_iff`, `starAt_rowTable`, `rowTable_single_eq_some`,
  `starJointRel_constRow_iff`, `pairStarRel_closedRows_iff`, `pairStarRel_closedRow_idRow_iff`,
  `pairStarRel_idRows_iff`): a table of `CaseTyped.CutDischarge`'s `rowTable` whose rows are
  typed, each under its own context, is a per-star arrow, with the tuples of each row's star; the
  operands here are such tables, with open rows (`(x, x)`, `(x, ⋆)`, `(⋆, x)`,
  `(pair(y, y), ⋆)`) and closed ones. And `exists_unifiable_guards`: two occurrences of a
  per-star arrow that realise one input have unifiable guards.

**Source contract.**
- The review of #527 (6164192233), item 6: "Do not generalize pairing_bijection verbatim to
  arbitrary per-star factors: relation-based uniqueness is FALSE for duplicated or overlapping
  equal-relation branches"; "an ill-split factor may give an ill-split result"; "Add duplicated
  identical stars and the #526 diagonal-vs-split pair as regressions; the latter should
  distinguish joint-pattern hits despite equal rectangle hits. Pairing in the function quotient
  remains sound; no cartesian product for all relational members or ContextEquiv congruence for
  pairing claimed."
- The product-context note, #58 comment 7357204609, "A smallest separated pair": "F: the identity
  star x ↦ x, with the star l ↦ r. F′: the three stars l ↦ l, l ↦ r and r ↦ r. Both are ill-split,
  and every context by composition gives one verdict on both. The context that separates them:
  pair with the identity; then one star whose guard is pair(y, y) and whose output is ⋆; all after
  the generic star ⋆ ↦ x from 1. With F the result has one occurrence, relating ⋆ to ⋆. With F′
  it has two occurrences with one guard, so it fails every test." The note computes in an abstract
  model, which is not Lean; this module is the Lean side of that one pair and that one context.
- The review of #526 (6164129859), item 9: "Formalize SameHitting and a separating paired context
  once per-star pairing (including ill-split factors and empty case) is proved. Do NOT assert
  general pairing congruence, arbitrary joint-pattern closure or exact class counts from C1."

**What is not claimed.**
- That `F` and `F′` agree on every rectangle of typed patterns, so that composition alone does not
  separate them: that is #526's `SameHitting`, proved on that branch, whose definitions are not
  restated here.
- A congruence of any contextual equivalence for pairing, an invariant on joint patterns, or the
  abstract model's class counts: `calDiagonalContext` is about one context.
- A product among relational members, or any universal property outside the case-defined arrows.
- The literal form of the pairings' stars, or of the composites' beyond their guards: the
  pairings' two occurrences at `inl ⋆` are stated with unifiable guards, not with their guards.
- Anything about empty factors: `CaseTyped.ProductPairing`'s `not_pairingExecution_of_empty` and
  `selectedPairingExecution_eq_empty` are general theorems, and need no fixture.

**Choices made here.**
- *The operands are tables* (`rowTable`): one star `[+i(c), −o(d)]` per row, the rows open or
  closed, so that `F′`'s two stars at `inl ⋆` with different outputs, which a ground split
  (`groundSplit`, whose output is a function of the guard) cannot hold, are rows.
- *The identity is the table of the row `(x, x)`* (`calIdRow`), read with the open rows' lemmas,
  rather than `Fixtures.idArrow`, whose star is a list star.
- *The context's bracketing*: the generic point is composed with the pairing first, and the guard
  after; both composites are selected (`SelectedCompositeExecution`), and are ordinary ones, their
  factors having a star.
- *The context's typing* (`calCtxTyping`): the atoms `0 : 2`, `1 : 2 × 2` and `2 : 1`, so that the
  pairing's atoms are the factors' (`0` and `1`), and the composite stands at `⊢ 1^⊥, 1` with the
  one atom `2`.
- *Counts are of actual occurrences*, as distinct witnesses that cover, through the keyed
  correspondences; not of shadows or of distinct residual terms.

**Choice.** `Classical.choice` is used by every theorem that mentions an execution, through
`ProdOf`, `PairingExecution`, `SelectedCompositeExecution` and the keyed correspondences:
`calPairing_duplicatedStar`, `calPairing_overlappingBranches`, `composite_guard_of_closedGuards`,
`calDiagonalContext`, `calPairing_illSplit`, `exists_calDiagonalContext` and
`calPairing_diagonalContext`. The tables,
their typing and their stars' tuples, `pairStarRel_closedRows_iff`,
`pairStarRel_closedRow_idRow_iff`, `pairStarRel_idRows_iff` and `exists_unifiable_guards` use
none.

**Ledger** (plan §4). Scope: base. Calibration: the nine operands and `calCtxTyping` (data), the
five operands' `_perStarArrow` theorems (G1.comp, given S0.*), and the fixtures
`calPairing_duplicatedStar`, `calPairing_overlappingBranches`, `calPairing_illSplit`,
`calDiagonalContext`, `exists_calDiagonalContext` and `calPairing_diagonalContext` (G1.comp, given
S0.*, S1.syntax and S1.wire, with L.hMGU where existence is stated); support: the rows' lemmas
(S0.universe, S0.sequent), `exists_unifiable_guards` (S0.H3c) and
`composite_guard_of_closedGuards` (S0.exec). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ProductPairing`, for the per-star pairing (`pairing_keys_perStar`,
`pairing_execution_perStarArrow`, `pairing_exists_execution_perStar`,
`pairing_splitsWellShaped_iff`, `prodOf_keys_perStar`); through it `CaseTyped.CutDischarge`
(`rowTable` and its lemmas, `SelectedCompositeExecution`, `selectedConservativeNonempty_holds`,
`PlainArrowShape.of_perStarArrow`), `CaseTyped.Composition` (`composite_perStarArrows`,
`solvablePair_iff_intermediateValue`, `compositeRelocations_root`, `composite_line_perStar`,
`composite_outputStar_payloads_perStar`), `CaseTyped.ProductExecutions`
(`eq_of_starJointRel_of_splits`, `exists_arrowRel_of_occurs_perStar`), `CaseTyped.Realisation`
(`groundStar`), `CaseTyped.ArrowPlacement` (`PerStarArrow`, `rcShaped_of_arrowShape`) and IC6 on
R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`). `CaseTyped.AnchoredProbes`, for
`not_psh_of_not_splitsWellShaped`. `CaseTyped.PerStarCalibration`, a calibration module, for
`starJointRel_groundStar_iff`, the tuples of a closed row. It is a calibration module: nothing
imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Tables of arrow stars, typed row by row -/

section Rows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **The rays of a row's star are typed** (support; ledger S0.universe): `[+i(c), −o(d)]` at the
arrows' location, under any context that puts `c` in `T_A` and `d` in `T_B`.
`CaseTyped.Realisation`'s `rayTyped_groundStar` with an open guard. -/
theorem rayTyped_row (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx genSignature}
    {c d : Term signature} (hc : InT genSignature Γ A c) (hd : InT genSignature Γ B d)
    (j : Fin (groundStar c d).1) :
    RayTyped genSignature (arrowLocation κ a b) Γ ((groundStar c d).2 j) := by
  show RayTyped genSignature _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, c, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hc⟩⟩
  · exact .inl ⟨false, rootSite 1, d, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, hd⟩⟩

/-- **A table whose rows are typed is a per-star arrow** (support; ledger S0.sequent): finite,
typed row by row, and of the arrow shape (`plainArrowShape_rowTable`). No condition between the
rows: two guards may unify, or be equal. -/
theorem perStarArrow_rowTable (ha : κ a = some A) (hb : κ b = some B)
    {F : List (Term signature × Term signature)}
    (hF : ∀ r ∈ F, ∃ Γ : SortCtx genSignature, InT genSignature Γ A r.1 ∧
      InT genSignature Γ B r.2) : PerStarArrow κ a b (rowTable F) where
  support := ⟨F.length, fun _ hk => occurs_rowTable.mp hk⟩
  typed k s hs := by
    rw [rowTable_apply] at hs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨Γ, hc, hd⟩ := hF r (List.mem_of_getElem? hr)
    exact ⟨Γ, rayTyped_row ha hb hc hd⟩
  shape := (plainArrowShape_rowTable fun r hr => by
    obtain ⟨Γ, hc, hd⟩ := hF r hr
    exact ⟨hc.plainTerm, hd.plainTerm⟩).shape

/-- **The tuples of a row's star** (support; ledger S0.sequent): `[+i(c), −o(d)]` relates `x` to
`y` exactly when a closed sorted substitution, under a context typing the row, sends `c` to `x`
and `d` to `y`. -/
theorem starJointRel_row_iff (ha : κ a = some A) (hb : κ b = some B) {c d : Term signature}
    (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar c d)
        (pairValues x y) ↔
      ∃ (Γ : SortCtx genSignature) (σ : Nat → Term signature), InT genSignature Γ A c ∧
        InT genSignature Γ B d ∧ ClosedSorted genSignature Γ σ ∧ Term.subst σ c = x ∧
        Term.subst σ d = y := by
  constructor
  · rintro ⟨Γ, hΓ, σ, hσ, hin, hout⟩
    have h0 : RayTyped genSignature (arrowLocation κ a b) Γ
        (LocalisedStellar.siteRay true (rootSite 0) c) := hΓ ⟨0, Nat.zero_lt_two⟩
    have h1 : RayTyped genSignature (arrowLocation κ a b) Γ
        (LocalisedStellar.siteRay false (rootSite 1) d) := hΓ ⟨1, Nat.one_lt_two⟩
    exact ⟨Γ, σ, inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) h0,
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) h1, hσ,
      hin ⟨0, Nat.zero_lt_two⟩ c rfl, hout 0 (by decide) ⟨1, Nat.one_lt_two⟩ d rfl⟩
  · rintro ⟨Γ, σ, hc, hd, hσ, rfl, rfl⟩
    refine ⟨Γ, rayTyped_row ha hb hc hd, σ, hσ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
    · revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        rfl
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        rfl

/-- **The tuples of the identity row** (support; ledger S0.sequent): `[+i(x), −o(x)]` relates each
value of `A` to itself, and nothing else. -/
theorem starJointRel_idRow_iff (ha : κ a = some A) (hb : κ b = some A) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar X X)
        (pairValues x y) ↔ x = y ∧ IsValue genSignature A x := by
  rw [starJointRel_row_iff ha hb]
  constructor
  · rintro ⟨Γ, σ, hc, -, hσ, rfl, rfl⟩
    exact ⟨rfl, isValue_subst_of_closedSorted hσ hc⟩
  · rintro ⟨rfl, hx⟩
    refine ⟨fun n => if n = 0 then some A else none, fun _ => x, inT_X (sortInhabited_gen A),
      inT_X (sortInhabited_gen A), fun n s hn => ?_, rfl, rfl⟩
    have hn' : (if n = 0 then some A else none) = some s := hn
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at hn'
      cases hn'
      exact hx
    · rw [ite_eq_right h0] at hn'
      cases hn'

/-- **The star of a table at an occurrence is its row's** (support; ledger S0.sequent). -/
theorem starAt_rowTable {F : List (Term signature × Term signature)}
    (k : (rowTable F).Occurrence) :
    ∃ r, F[k.val]? = some r ∧ (rowTable F).starAt k = groundStar r.1 r.2 := by
  obtain ⟨r, hr⟩ := exists_row_of_occurs k.property
  exact ⟨r, hr, starAt_eq_of_eq_some (by rw [rowTable_apply, hr]; rfl)⟩

/-- **The joint relation of two closed rows** (support; ledger S0.sequent): the stars
`[+i(c₁), −o(d₁)]` and `[+i(c₂), −o(d₂)]`, of closed values, are compatible exactly when
`c₁ = c₂`, and then relate that guard to `pair(d₁, d₂)` only
(`CaseTyped.PerStarCalibration`'s `starJointRel_groundStar_iff`, on each). -/
theorem pairStarRel_closedRows_iff {κ₁ κ₂ : Nat → Option (CaseSort genSignature.Base)}
    {C : CaseSort genSignature.Base} (ha₁ : κ₁ a = some A) (hb₁ : κ₁ b = some B)
    (ha₂ : κ₂ a = some A) (hb₂ : κ₂ b = some C) {c₁ d₁ c₂ d₂ : Term signature}
    (hc₁ : IsValue genSignature A c₁) (hd₁ : IsValue genSignature B d₁)
    (hc₂ : IsValue genSignature A c₂) (hd₂ : IsValue genSignature C d₂)
    (v : Nat → Term signature) :
    PairStarRel genSignature (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (groundStar c₁ d₁)
        (groundStar c₂ d₂) v ↔ v 0 = c₁ ∧ v 0 = c₂ ∧ v 1 = pairTerm d₁ d₂ := by
  constructor
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    obtain ⟨h₁x, rfl⟩ := (starJointRel_groundStar_iff ha₁ hb₁ hc₁ hd₁ _ _).mp h₁
    obtain ⟨h₂x, rfl⟩ := (starJointRel_groundStar_iff ha₂ hb₂ hc₂ hd₂ _ _).mp h₂
    exact ⟨h₁x, h₂x, hv1⟩
  · rintro ⟨h₁, h₂, hv1⟩
    exact ⟨d₁, d₂, hv1, (starJointRel_groundStar_iff ha₁ hb₁ hc₁ hd₁ _ _).mpr ⟨h₁, rfl⟩,
      (starJointRel_groundStar_iff ha₂ hb₂ hc₂ hd₂ _ _).mpr ⟨h₂, rfl⟩⟩

end Rows

/-! ## Counting occurrences through an injective key onto a listed set -/

private theorem exists_one_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ : β} (hall : ∀ b, b = b₀) :
    ∃ a₀, fw a₀ = b₀ ∧ ∀ a, a = a₀ := by
  obtain ⟨a₀, h₀⟩ := hsurj b₀
  exact ⟨a₀, h₀, fun a => hinj ((hall (fw a)).trans h₀.symm)⟩

private theorem exists_two_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ b₁ : β} (hne : b₀ ≠ b₁) (hall : ∀ b, b = b₀ ∨ b = b₁) :
    ∃ a₀ a₁, fw a₀ = b₀ ∧ fw a₁ = b₁ ∧ a₀ ≠ a₁ ∧ ∀ a, a = a₀ ∨ a = a₁ := by
  obtain ⟨a₀, h₀⟩ := hsurj b₀
  obtain ⟨a₁, h₁⟩ := hsurj b₁
  refine ⟨a₀, a₁, h₀, h₁, fun h => hne (by rw [← h₀, ← h₁, h]), fun a => ?_⟩
  rcases hall (fw a) with h | h
  · exact .inl (hinj (h.trans h₀.symm))
  · exact .inr (hinj (h.trans h₁.symm))

private theorem exists_three_of_keys {α β : Type} {fw : α → β} (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) {b₀ b₁ b₂ : β} (h₀₁ : b₀ ≠ b₁) (h₀₂ : b₀ ≠ b₂)
    (h₁₂ : b₁ ≠ b₂) (hall : ∀ b, b = b₀ ∨ b = b₁ ∨ b = b₂) :
    ∃ a₀ a₁ a₂, fw a₀ = b₀ ∧ fw a₁ = b₁ ∧ fw a₂ = b₂ ∧ a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
      ∀ a, a = a₀ ∨ a = a₁ ∨ a = a₂ := by
  obtain ⟨a₀, e₀⟩ := hsurj b₀
  obtain ⟨a₁, e₁⟩ := hsurj b₁
  obtain ⟨a₂, e₂⟩ := hsurj b₂
  refine ⟨a₀, a₁, a₂, e₀, e₁, e₂, fun h => h₀₁ (by rw [← e₀, ← e₁, h]),
    fun h => h₀₂ (by rw [← e₀, ← e₂, h]), fun h => h₁₂ (by rw [← e₁, ← e₂, h]), fun a => ?_⟩
  rcases hall (fw a) with h | h | h
  · exact .inl (hinj (h.trans e₀.symm))
  · exact .inr (.inl (hinj (h.trans e₁.symm)))
  · exact .inr (.inr (hinj (h.trans e₂.symm)))

/-! ## Two keys with one relation -/

/-- Two keys with one relation, the computation that the duplicated star and the overlapping
branches share: `f` has exactly two stars and `g` one, and both pairs have the one joint relation
`{(c, e)}`. Then every execution of the pairing's cut has exactly two occurrences, each with that
relation; its splits are not well-shaped; and no bijection of its occurrences with the compatible
pairs is characterised by relations, which is the conclusion of `pairing_bijection`. -/
private theorem pairing_twoKeys_oneRelation {A B C : CaseSort genSignature.Base}
    {f g : RawConstellation signature} (hf : PerStarArrow (arrowTyping A B) 0 1 f)
    (hg : PerStarArrow (arrowTyping A C) 0 1 g) {k₀ k₁ : f.Occurrence} {l₀ : g.Occurrence}
    (hk₀₁ : k₀ ≠ k₁) (hk : ∀ k, k = k₀ ∨ k = k₁) (hlall : ∀ l, l = l₀) {c e : Term signature}
    (hpair : ∀ (kl : f.Occurrence × g.Occurrence) (v : Nat → Term signature),
      PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
        (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1) (g.starAt kl.2) v ↔
      v 0 = c ∧ v 1 = e)
    {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
      (∀ (o : E.Occurrence) (x y : Term signature),
        StarJointRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1) (rootSite 0)
            [rootSite 1] (E.starAt o) (pairValues x y) ↔ x = c ∧ y = e) ∧
      ¬ SplitsWellShaped (arrowLocation (arrowTyping A (.prod B C)) 0 1) E ∧
      ¬ ∃ b : IndexBijection E.Occurrence
          {kl : f.Occurrence × g.Occurrence //
            ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
              (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1) (g.starAt kl.2) v},
        ∀ o, (∀ v, StarJointRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1)
              (rootSite 0) [rootSite 1] (E.starAt o) v ↔
            PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
              (arrowLocation (arrowTyping A C) 0 1) (f.starAt (b.forward o).1.1)
              (g.starAt (b.forward o).1.2) v) ∧
          ∀ kl, b.forward o = kl ↔
            ∀ v, (StarJointRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1)
                (rootSite 0) [rootSite 1] (E.starAt o) v ↔
              PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
                (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1.1) (g.starAt kl.1.2) v) := by
  have hfne : ∃ k, Occurs f k := ⟨k₀.val, k₀.property⟩
  have hgne : ∃ k, Occurs g k := ⟨l₀.val, l₀.property⟩
  obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
    sortInhabited_gen rfl rfl hf hfne rfl rfl hg hgne (κ := arrowTyping A (.prod B C)) rfl rfl
    hF hE
  have hcompat : ∀ kl : f.Occurrence × g.Occurrence,
      PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
        (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1) (g.starAt kl.2) (pairValues c e) :=
    fun kl => (hpair kl _).mpr ⟨rfl, rfl⟩
  have hsp : ¬ SplitsWellShaped (arrowLocation (arrowTyping A (.prod B C)) 0 1) E := fun hsp =>
    hk₀₁ (congrArg Prod.fst ((pairing_splitsWellShaped_iff SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hf hfne rfl rfl hg hgne (κ := arrowTyping A (.prod B C)) rfl rfl
      hF hE).mp hsp (k₀, l₀) (k₁, l₀) _ _ (hcompat _) (hcompat _) rfl))
  refine ⟨?_, fun o x y => ?_, hsp, ?_⟩
  · obtain ⟨o₀, o₁, -, -, hne, hall⟩ := exists_two_of_keys hinj hsurj
      (b₀ := ⟨(k₀, l₀), _, hcompat _⟩) (b₁ := ⟨(k₁, l₀), _, hcompat _⟩)
      (fun h => hk₀₁ (congrArg (fun p => p.1.1) h)) fun p => by
        rcases hk p.1.1 with h | h
        · exact .inl (Subtype.ext (Prod.ext h (hlall _)))
        · exact .inr (Subtype.ext (Prod.ext h (hlall _)))
    exact ⟨o₀, o₁, hne, hall⟩
  · rw [hrel o, hpair]
    rfl
  · rintro ⟨b, hb⟩
    let p₀ : {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
          (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1) (g.starAt kl.2) v} :=
      ⟨(k₀, l₀), _, hcompat _⟩
    let p₁ : {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping A B) 0 1)
          (arrowLocation (arrowTyping A C) 0 1) (f.starAt kl.1) (g.starAt kl.2) v} :=
      ⟨(k₁, l₀), _, hcompat _⟩
    have h01 : b.forward (b.backward p₀) = p₁ :=
      ((hb (b.backward p₀)).2 p₁).mpr fun v => by
        rw [(hb (b.backward p₀)).1 v, hpair, hpair]
    rw [b.rightInv] at h01
    exact hk₀₁ (congrArg (fun p => p.1.1) h01)

/-! ## A duplicated star: two keys with one relation -/

/-- **The star `[+i(inl ⋆), −o(⋆)]` twice**, at `2 → 1` (calibration; ledger G1.comp; the review
of #527, item 6: "Add duplicated identical stars … as regressions"): the table of the row
`(inl ⋆, ⋆)` twice. A per-star arrow, not R_c-shaped: its two guards are equal. -/
def calDupRows : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, unitTerm), (inlTerm unitTerm, unitTerm)]

/-- **The one star `[+i(inl ⋆), −o(⋆)]`**, at `2 → 1` (calibration; ledger G1.comp): the table of
the one row `(inl ⋆, ⋆)`. -/
def calInlRow : RawConstellation signature := rowTable [(inlTerm unitTerm, unitTerm)]

/-- **A duplicated star: the keyed correspondence has two keys with one relation, and uniqueness
by relation fails** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #527, item 6: "Do not generalize pairing_bijection verbatim to arbitrary per-star
factors: relation-based uniqueness is FALSE for duplicated or overlapping equal-relation
branches"), with `f = [+i(inl ⋆), −o(⋆)] ⊎ [+i(inl ⋆), −o(⋆)]`, one star twice, and
`g = [+i(inl ⋆), −o(⋆)]`, at `2 → 1`.
- *The factors*: both are per-star arrows, and `f` is not R_c-shaped, its two guards being equal.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`pairing_exists_execution_perStar`).
- *Every `f × g`* has exactly two occurrences, with one relation (`prodOf_keys_perStar`): the keys
  `(0, 0)` and `(1, 0)`.
- *Every pairing execution*, for every `f × g`, has exactly two occurrences, each relating
  `inl ⋆` to `pair(⋆, ⋆)` and nothing else: two keys, both compatible, with one joint relation
  (`pairing_keys_perStar`). Its splits are not well-shaped (`pairing_splitsWellShaped_iff`): an
  ill-split result. And no bijection of its occurrences with the compatible pairs is
  characterised by relations: the conclusion of `pairing_bijection` is false here, the two pairs
  having one relation.
No `HMGU` but for existence. -/
theorem calPairing_duplicatedStar :
    (PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calDupRows ∧
        ¬ RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calDupRows ∧
        PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calInlRow) ∧
      (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calDupRows calInlRow F) ∧
        ∃ P, PairingExecution 0 calDupRows calInlRow P) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
          calDupRows calInlRow F →
        ∃ c₀ c₁ : F.Occurrence, c₀ ≠ c₁ ∧ (∀ c, c = c₀ ∨ c = c₁) ∧
          ∀ v, StarJointRel genSignature (prodOfLoc Fixtures.two (.prod .one .one)) (rootSite 5)
              [rootSite 1] (F.starAt c₀) v ↔
            StarJointRel genSignature (prodOfLoc Fixtures.two (.prod .one .one)) (rootSite 5)
              [rootSite 1] (F.starAt c₁) v) ∧
      ∀ F E, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calDupRows calInlRow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E →
        (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
          (∀ (o : E.Occurrence) (x y : Term signature),
            StarJointRel genSignature
                (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                [rootSite 1] (E.starAt o) (pairValues x y) ↔
              x = inlTerm unitTerm ∧ y = pairTerm unitTerm unitTerm) ∧
          ¬ SplitsWellShaped (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) E ∧
          ¬ ∃ e : IndexBijection E.Occurrence
              {kl : calDupRows.Occurrence × calInlRow.Occurrence //
                ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (calDupRows.starAt kl.1)
                  (calInlRow.starAt kl.2) v},
            ∀ o, (∀ v, StarJointRel genSignature
                  (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                  [rootSite 1] (E.starAt o) v ↔
                PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                  (calDupRows.starAt (e.forward o).1.1) (calInlRow.starAt (e.forward o).1.2) v) ∧
              ∀ kl, e.forward o = kl ↔
                ∀ v, (StarJointRel genSignature
                    (arrowLocation (arrowTyping Fixtures.two (.prod .one .one)) 0 1) (rootSite 0)
                    [rootSite 1] (E.starAt o) v ↔
                  PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                    (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
                    (calDupRows.starAt kl.1.1) (calInlRow.starAt kl.1.2) v) := by
  have h0 : arrowTyping Fixtures.two .one 0 = some Fixtures.two := rfl
  have h1 : arrowTyping Fixtures.two .one 1 = some (.one : CaseSort genSignature.Base) := rfl
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hu : IsValue genSignature .one unitTerm := .unit
  have hrow : ∀ r ∈ [(inlTerm unitTerm, unitTerm), (inlTerm unitTerm, unitTerm)],
      r = (inlTerm unitTerm, unitTerm) := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
    exact hr
  have hf : PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calDupRows :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rw [hrow r hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hl, isValue_iff_inT_none.mp hu⟩
  have hg : PerStarArrow (arrowTyping Fixtures.two .one) 0 1 calInlRow :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hl, isValue_iff_inT_none.mp hu⟩
  have hfne : ∃ k, Occurs calDupRows k := ⟨0, rfl⟩
  have hgne : ∃ k, Occurs calInlRow k := ⟨0, rfl⟩
  have hnrc : ¬ RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calDupRows :=
    fun hrc => arrow_guards_apart h0 hrc (k := 0) (k' := 1) (by decide)
      (rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩)
      (rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩) ⟨fun z => .var z, fun z => .var z, rfl⟩
  -- the stars, and the occurrences, of the two factors
  have hfstar : ∀ k : calDupRows.Occurrence,
      calDupRows.starAt k = groundStar (inlTerm unitTerm) unitTerm := fun k => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable k
    exact hs.trans (by rw [hrow r (List.mem_of_getElem? hr)])
  have hgstar : ∀ l : calInlRow.Occurrence,
      calInlRow.starAt l = groundStar (inlTerm unitTerm) unitTerm := fun l => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable l
    exact hs.trans (by rw [List.mem_singleton.mp (List.mem_of_getElem? hr)])
  let k₀ : calDupRows.Occurrence := ⟨0, rfl⟩
  let k₁ : calDupRows.Occurrence := ⟨1, rfl⟩
  let l₀ : calInlRow.Occurrence := ⟨0, rfl⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hk : ∀ k : calDupRows.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    have hlt : k.val < 2 := occurs_rowTable.mp k.property
    have hc : k.val = 0 ∨ k.val = 1 := by omega
    exact hc.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have hlall : ∀ l : calInlRow.Occurrence, l = l₀ := fun l =>
    Subtype.ext (Nat.lt_one_iff.mp (occurs_rowTable.mp l.property))
  refine ⟨⟨hf, hnrc, hg⟩, fun hMGU => ?_, fun F hF => ?_, fun F E hF hE => ?_⟩
  · obtain ⟨hF, -, hP⟩ := pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne
    exact ⟨hF, hP⟩
  · obtain ⟨fw, hinj, hsurj, hrel, -⟩ := prodOf_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne hF
    obtain ⟨c₀, c₁, e₀, e₁, hne, hall⟩ := exists_two_of_keys hinj hsurj
      (b₀ := (k₀, l₀)) (b₁ := (k₁, l₀)) (fun h => hk₀₁ (congrArg Prod.fst h)) fun kl => by
        rcases hk kl.1 with h | h
        · exact .inl (Prod.ext h (hlall _))
        · exact .inr (Prod.ext h (hlall _))
    refine ⟨c₀, c₁, hne, hall, fun v => ?_⟩
    rw [hrel c₀ v, hrel c₁ v, hfstar, hfstar, hgstar, hgstar]
  · exact pairing_twoKeys_oneRelation hf hg hk₀₁ hk hlall (fun kl v => by
      rw [hfstar, hgstar, pairStarRel_closedRows_iff h0 h1 h0 h1 hl hu hl hu]
      exact ⟨fun ⟨h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h, h'⟩⟩) hF hE

/-! ## The product-context pair: pairing reads the diagonal -/

/-- **The identity `[+i(x), −o(x)]`**, as a table of one row (calibration; ledger G1.comp). -/
def calIdRow : RawConstellation signature := rowTable [(X, X)]

/-- **`F`: the identity star with the star `inl ⋆ ↦ inr ⋆`**, at `2 → 2` (calibration; ledger
G1.comp; the product-context note 7357204609, "A smallest separated pair": "F: the identity star
x ↦ x, with the star l ↦ r"). Ill-split: both stars admit `inl ⋆`. -/
def calDiagSplit : RawConstellation signature :=
  rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)]

/-- **`F′`: the three stars `inl ⋆ ↦ inl ⋆`, `inl ⋆ ↦ inr ⋆` and `inr ⋆ ↦ inr ⋆`**, at `2 → 2`
(calibration; ledger G1.comp; the product-context note 7357204609: "F′: the three stars l ↦ l,
l ↦ r and r ↦ r"). Ill-split: its first two stars admit `inl ⋆`. -/
def calTriple : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
    (inrTerm unitTerm, inrTerm unitTerm)]

/-- **The generic point `[+i(⋆), −o(x)]`**, at `1 → 2` (calibration; ledger G1.comp; the note:
"the generic star ⋆ ↦ x from 1"). -/
def calPoint : RawConstellation signature := rowTable [(unitTerm, X)]

/-- **The diagonal guard `[+i(pair(y, y)), −o(⋆)]`**, at `2 × 2 → 1` (calibration; ledger G1.comp;
the note: "one star whose guard is pair(y, y) and whose output is ⋆"). -/
def calDiagGuard : RawConstellation signature := rowTable [(pairTerm X X, unitTerm)]

/-- **The typing of the context** (calibration; ledger G1.comp): the atom `0` of sort `2`, `1` of
sort `2 × 2` and `2` of sort `1`; so the pairing stands at the atoms `0` and `1`, the point at `2`
and `0`, the guard at `1` and `2`, and the whole composite at `2` and `2`, in `⊢ 1^⊥, 1`. -/
def calCtxTyping : Nat → Option (CaseSort genSignature.Base)
  | 0 => some Fixtures.two
  | 1 => some (.prod Fixtures.two Fixtures.two)
  | 2 => some .one
  | _ => none

/-- **A table of one row has one star** (support; ledger S0.sequent). -/
theorem rowTable_single_eq_some {r : Term signature × Term signature} {k : Nat}
    {s : RawStar signature} (h : rowTable [r] k = some s) : k = 0 ∧ s = groundStar r.1 r.2 := by
  have hk : k < 1 := occurs_rowTable.mp (by unfold Occurs; rw [h]; rfl)
  obtain rfl : k = 0 := by omega
  exact ⟨rfl, (Option.some.inj h).symm⟩

section Context

/-- The context of an open row: the variable `x` of sort `τ`. -/
private def xCtx (τ : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun n => if n = 0 then some τ else none

private theorem closedSorted_xCtx {τ : CaseSort genSignature.Base} {c : Term signature}
    (hc : IsValue genSignature τ c) : ClosedSorted genSignature (xCtx τ) fun _ => c :=
  fun n s hn => by
    have hn' : (if n = 0 then some τ else none) = some s := hn
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at hn'
      cases hn'
      exact hc
    · rw [ite_eq_right h0] at hn'
      cases hn'

/-- **The identity is a per-star arrow `2 → 2`** (calibration; ledger G1.comp). -/
theorem calIdRow_perStarArrow :
    PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 calIdRow :=
  perStarArrow_rowTable rfl rfl fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨xCtx Fixtures.two, inT_X (sortInhabited_gen _), inT_X (sortInhabited_gen _)⟩

/-- **The generic point is a per-star arrow `1 → 2`** (calibration; ledger G1.comp). -/
theorem calPoint_perStarArrow : PerStarArrow calCtxTyping 2 0 calPoint :=
  perStarArrow_rowTable rfl rfl fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨xCtx Fixtures.two, InTWith.mono (fun _ _ h => h.elim) (.unit : IsValue _ .one unitTerm),
      inT_X (sortInhabited_gen _)⟩

/-- **The diagonal guard is a per-star arrow `2 × 2 → 1`** (calibration; ledger G1.comp). -/
theorem calDiagGuard_perStarArrow : PerStarArrow calCtxTyping 1 2 calDiagGuard :=
  perStarArrow_rowTable rfl rfl fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨xCtx Fixtures.two,
      .pair (inT_X (sortInhabited_gen _)) (inT_X (sortInhabited_gen _)),
      InTWith.mono (fun _ _ h => h.elim) (.unit : IsValue _ .one unitTerm)⟩

/-- **The tuples of the generic point** (support; ledger S0.sequent): `[+i(⋆), −o(x)]` relates
`⋆` to every value of `2`, and nothing else. -/
theorem starJointRel_calPoint_iff (x y : Term signature) :
    StarJointRel genSignature (arrowLocation calCtxTyping 2 0) (rootSite 0) [rootSite 1]
        (groundStar unitTerm X) (pairValues x y) ↔
      x = unitTerm ∧ IsValue genSignature Fixtures.two y := by
  rw [starJointRel_row_iff (A := .one) (B := Fixtures.two) rfl rfl]
  constructor
  · rintro ⟨Γ, σ, -, hd, hσ, rfl, rfl⟩
    exact ⟨LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (.unit : IsValue genSignature .one unitTerm)) σ,
      isValue_subst_of_closedSorted hσ hd⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨xCtx Fixtures.two, fun _ => y,
      InTWith.mono (fun _ _ h => h.elim) (.unit : IsValue _ .one unitTerm),
      inT_X (sortInhabited_gen _), closedSorted_xCtx hy,
      LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (.unit : IsValue genSignature .one unitTerm)) _, rfl⟩

/-- **The tuples of the diagonal guard** (support; ledger S0.sequent):
`[+i(pair(y, y)), −o(⋆)]` relates `pair(c, c)` to `⋆`, for every value `c` of `2`, and nothing
else: it reads the diagonal of `2 × 2`. -/
theorem starJointRel_calDiagGuard_iff (x y : Term signature) :
    StarJointRel genSignature (arrowLocation calCtxTyping 1 2) (rootSite 0) [rootSite 1]
        (groundStar (pairTerm X X) unitTerm) (pairValues x y) ↔
      (∃ c, IsValue genSignature Fixtures.two c ∧ x = pairTerm c c) ∧ y = unitTerm := by
  rw [starJointRel_row_iff (A := .prod Fixtures.two Fixtures.two) (B := .one) rfl rfl]
  have hunit : ∀ σ : Nat → Term signature, Term.subst σ unitTerm = unitTerm := fun σ =>
    LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (.unit : IsValue genSignature .one unitTerm)) σ
  constructor
  · rintro ⟨Γ, σ, hc, -, hσ, rfl, rfl⟩
    exact ⟨⟨Term.subst σ X,
      isValue_subst_of_closedSorted hσ (InTWith.prod_pairTerm_inv hc).1, subst_pairTerm σ X X⟩,
      hunit σ⟩
  · rintro ⟨⟨c, hc, rfl⟩, rfl⟩
    exact ⟨xCtx Fixtures.two, fun _ => c,
      .pair (inT_X (sortInhabited_gen _)) (inT_X (sortInhabited_gen _)),
      InTWith.mono (fun _ _ h => h.elim) (.unit : IsValue _ .one unitTerm), closedSorted_xCtx hc,
      (subst_pairTerm _ X X).trans rfl, hunit _⟩

/-- **A composite keeps a closed guard** (support; ledger S0.exec): if every guard of a per-star
arrow `f` is the closed term `t`, every guard of every composite `g ∘ f` by execution is `t`,
literally. A star of the composite is, up to renaming, the output star of a class through a star
of `f`, whose guard it carries under the class's solution
(`composite_outputStar_payloads_perStar`); a closed term is fixed by both. -/
theorem composite_guard_of_closedGuards {κ : Nat → Option (CaseSort genSignature.Base)}
    {a b c : Nat} {B : CaseSort genSignature.Base} {f g E : RawConstellation signature}
    {t : Term signature} (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (ht : Term.Ground t)
    (hguards : ∀ k p π,
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = t)
    (hE : CompositeExecution b f g E) {k p : Nat} {π : Term signature}
    (hπ : E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) : π = t := by
  obtain ⟨ρ₀, ρ₁, hρ, rep, hcs, -, -, hvar⟩ := hE
  have hk : (E k).isSome = true := RawConstellation.isSome_of_rayRef hπ
  let o : E.Occurrence := ⟨k, hk⟩
  obtain ⟨i, hi, -⟩ : ∃ i : Fin (E.starAt o).1,
      (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) π ∧ i.val = p :=
    exists_of_starRayAt ((rayRef_eq_rayAt (Option.some_get o.property).symm p).symm.trans hπ)
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨u, e, ρ, hρ'⟩ := hvar o
  have hO : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 (e.forward i) =
      LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward π) :=
    (hρ' i).symm.trans ((congrArg (Term.rename ρ.forward) hi).trans
      (LocalisedStellar.rename_siteRay _ _ _ _))
  obtain ⟨v₀, v₁, v₂, kf, j, hv₀, hkf, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne (hcs o).2
  obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input kf hkf
  obtain ⟨q₁, s₀, hq₁⟩ := hg.shape.output j hj
  have h := (composite_outputStar_payloads_perStar hρ hf hfne hB hg hgne (hcs o) u hcut₀ hcut₁
    hv₀ hv₁ hv₂ hcases hp₀ hq₁).1 _ _ hO
  rw [hguards kf p₀ π₀ hp₀, LocalisedStellar.subst_eq_self_of_ground ht] at h
  rw [← Term.rename_backward_forward ρ π, h]
  exact LocalisedStellar.rename_eq_self_of_ground ht

/-- **The context `h ∘ ⟨F, id⟩ ∘ p` reads the stars of `F` that meet the diagonal** (calibration;
ledger G1.comp, given S0.*, S1.syntax, S1.wire; the product-context note 7357204609: "The context
reads the diagonal of 2 × 2"): for a per-star arrow `F : 2 → 2` with a star, every pairing
execution `P` of `F` with the identity, every selected composite `Q` of the generic point then
`P`, and every selected composite `E` of `Q` then the diagonal guard:
- `E` is a per-star arrow `1 → 1`;
- every guard of `E` is `⋆`, literally (`composite_guard_of_closedGuards`, twice: the generic
  point's guard is `⋆`);
- its occurrences are keyed, injectively, by the stars of `F` that relate some value to itself,
  each such star once;
- each occurrence relates `⋆` to `⋆`, and nothing else.
Through the pairing's keyed correspondence (`pairing_keys_perStar`) and the two composites' pairs
(`composite_perStarArrows`, with `solvablePair_iff_intermediateValue`), the selected composites
being ordinary ones, their factors having a star (`selectedConservativeNonempty_holds`). A
calibration of this one context: nothing is claimed of other contexts, of a congruence, or of an
invariant on joint patterns. No `HMGU`. -/
theorem calDiagonalContext {F P Q E : RawConstellation signature}
    (hF : PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 F) (hFne : ∃ k, Occurs F k)
    (hP : PairingExecution 0 F calIdRow P) (hQ : SelectedCompositeExecution 0 calPoint P Q)
    (hE : SelectedCompositeExecution 1 Q calDiagGuard E) :
    PerStarArrow calCtxTyping 2 2 E ∧
      (∀ k p π,
        E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = unitTerm) ∧
      ∃ key : E.Occurrence → F.Occurrence, Function.Injective key ∧
        (∀ k, (∃ o, key o = k) ↔ ∃ c, StarJointRel genSignature
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
          (F.starAt k) (pairValues c c)) ∧
        ∀ o x z, StarJointRel genSignature (arrowLocation calCtxTyping 2 2) (rootSite 0)
            [rootSite 1] (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := by
  have hid := calIdRow_perStarArrow
  have hidne : ∃ k, Occurs calIdRow k := ⟨0, rfl⟩
  have hpoint := calPoint_perStarArrow
  have hguard := calDiagGuard_perStarArrow
  have hidstar : ∀ l : calIdRow.Occurrence, calIdRow.starAt l = groundStar X X := fun l => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable l
    exact hs.trans (by rw [List.mem_singleton.mp (List.mem_of_getElem? hr)])
  have hidall : ∀ l l' : calIdRow.Occurrence, l = l' := fun l l' =>
    Subtype.ext ((Nat.lt_one_iff.mp (occurs_rowTable.mp l.property)).trans
      (Nat.lt_one_iff.mp (occurs_rowTable.mp l'.property)).symm)
  -- a tuple of a star of `F` has a value of `2` for input
  have hFval : ∀ (k : F.Occurrence) {x e : Term signature}, StarJointRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
      (F.starAt k) (pairValues x e) → IsValue genSignature Fixtures.two x := fun k {x e} h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl)
      ((jointRel_singleton_iff hF.shape (pairValues x e)).mp
        ⟨k.val, F.starAt k, (Option.some_get k.property).symm, h⟩)).1
  -- the pairing: a per-star arrow, keyed by the stars of `F`
  obtain ⟨hPper, hPrel⟩ := pairing_execution_perStarArrow SortOracle.gen SortCode.gen
    sortInhabited_gen rfl rfl hF hFne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl hP
  obtain ⟨F', hF', hEP⟩ := hP
  obtain ⟨fwP, hinjP, hsurjP, hrelP⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
    sortInhabited_gen rfl rfl hF hFne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl hF' hEP
  have hrelP' : ∀ (m : P.Occurrence) (y z : Term signature),
      StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0) [rootSite 1]
          (P.starAt m) (pairValues y z) ↔
        ∃ e₁, z = pairTerm e₁ y ∧ StarJointRel genSignature
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
          (F.starAt (fwP m).1.1) (pairValues y e₁) := fun m y z => by
    rw [hrelP m, hidstar]
    constructor
    · rintro ⟨e₁, e₂, hz, h₁, h₂⟩
      obtain ⟨rfl, -⟩ := (starJointRel_idRow_iff rfl rfl _ _).mp h₂
      exact ⟨e₁, hz, h₁⟩
    · rintro ⟨e₁, hz, h₁⟩
      exact ⟨e₁, y, hz, h₁, (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, hFval _ h₁⟩⟩
  have hkP : ∀ m m' : P.Occurrence, (fwP m).1.1 = (fwP m').1.1 → m = m' := fun m m' h =>
    hinjP (Subtype.ext (Prod.ext h (hidall _ _)))
  have hsurjP' : ∀ (k : F.Occurrence) (c : Term signature), StarJointRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
      (F.starAt k) (pairValues c c) → ∃ m, (fwP m).1.1 = k := fun k c hc => by
    obtain ⟨m, hm⟩ := hsurjP ⟨(k, ⟨0, rfl⟩), pairValues c (pairTerm c c), c, c, rfl, hc, by
      rw [hidstar]
      exact (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, hFval k hc⟩⟩
    exact ⟨m, congrArg (fun p => p.1.1) hm⟩
  -- every occurrence of the pairing has a tuple
  have hPtuple : ∀ m : P.Occurrence, ∃ y z, StarJointRel genSignature
      (arrowLocation calCtxTyping 0 1) (rootSite 0) [rootSite 1] (P.starAt m)
      (pairValues y z) := fun m => by
    obtain ⟨v, e₁, e₂, hv1, h₁, h₂⟩ := (fwP m).2
    rw [hidstar] at h₂
    obtain ⟨he, -⟩ := (starJointRel_idRow_iff rfl rfl _ _).mp h₂
    exact ⟨v 0, pairTerm e₁ (v 0), (hrelP' m _ _).mpr ⟨e₁, rfl, h₁⟩⟩
  have hPne : ∃ k, (P k).isSome = true := by
    obtain ⟨k, hk⟩ := hFne
    obtain ⟨c, e, hce⟩ := exists_arrowRel_of_occurs_perStar SortOracle.gen hF hk
    have hc := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) hce).1
    obtain ⟨k', s, -, hs, -⟩ := (hPrel c (pairTerm e c)).mpr ⟨e, c, rfl, hce,
      (jointRel_singleton_iff hid.shape (pairValues c c)).mp ⟨0, groundStar X X, rfl,
        (starJointRel_idRow_iff rfl rfl c c).mpr ⟨rfl, hc⟩⟩⟩
    exact ⟨k', by rw [hs]; rfl⟩
  -- the composite of the point then the pairing
  have hQ' : CompositeExecution 0 calPoint P Q :=
    ((selectedConservativeNonempty_holds 0 calPoint P (.of_perStarArrow hpoint)
      (.of_perStarArrow hPper) ⟨0, rfl⟩ hPne).2 Q).mp hQ
  obtain ⟨hQper, hQrel, pairQ, hinjQ, hsolvQ, hrelsQ⟩ :=
    (composite_perStarArrows (κ := calCtxTyping) (a := 2) (b := 0) (c := 1) rfl rfl rfl hpoint
      ⟨0, rfl⟩ hPper hPne).2 Q hQ'
  have hmQ : ∀ q : Q.Occurrence, (P (pairQ q).2).isSome = true := fun q => by
    obtain ⟨_, sg, _, hsg, _⟩ := hrelsQ q
    rw [hsg]
    rfl
  have hQ1 : ∀ q : Q.Occurrence, (pairQ q).1 = 0 := fun q => by
    obtain ⟨sf, _, hsf, _, _⟩ := hrelsQ q
    exact (rowTable_single_eq_some hsf).1
  have hrelQ' : ∀ (q : Q.Occurrence) (x z : Term signature),
      StarJointRel genSignature (arrowLocation calCtxTyping 2 1) (rootSite 0) [rootSite 1]
          (Q.starAt q) (pairValues x z) ↔
        x = unitTerm ∧ ∃ y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1)
          (rootSite 0) [rootSite 1] (P.starAt ⟨(pairQ q).2, hmQ q⟩) (pairValues y z) :=
    fun q x z => by
      obtain ⟨sf, sg, hsf, hsg, hw⟩ := hrelsQ q
      obtain ⟨-, rfl⟩ := rowTable_single_eq_some hsf
      rw [hw, starAt_eq_of_eq_some hsg]
      constructor
      · rintro ⟨y, h₁, h₂⟩
        exact ⟨((starJointRel_calPoint_iff _ _).mp h₁).1, y, h₂⟩
      · rintro ⟨rfl, y, h₂⟩
        obtain ⟨e₁, -, he₁⟩ := (hrelP' ⟨(pairQ q).2, hmQ q⟩ y z).mp (by
          rw [starAt_eq_of_eq_some hsg]
          exact h₂)
        exact ⟨y, (starJointRel_calPoint_iff _ _).mpr ⟨rfl, hFval _ he₁⟩, h₂⟩
  have hinjQ' : ∀ q q' : Q.Occurrence, (pairQ q).2 = (pairQ q').2 → q = q' := fun q q' h =>
    hinjQ q q' (Prod.ext ((hQ1 q).trans (hQ1 q').symm) h)
  have hsurjQ' : ∀ m : P.Occurrence, ∃ q : Q.Occurrence, (pairQ q).2 = m.val := fun m => by
    obtain ⟨y, z, hyz⟩ := hPtuple m
    obtain ⟨e₁, -, he₁⟩ := (hrelP' m y z).mp hyz
    obtain ⟨q, hq⟩ := (hsolvQ 0 m.val).mp ((solvablePair_iff_intermediateValue
      (κ := calCtxTyping) (a := 2) (b := 0) (c := 1) rfl hpoint hPper).mpr
      ⟨groundStar unitTerm X, P.starAt m, rfl, (Option.some_get m.property).symm, y,
        hFval _ he₁, ⟨unitTerm, (starJointRel_calPoint_iff _ _).mpr ⟨rfl, hFval _ he₁⟩⟩,
        z, hyz⟩)
    exact ⟨q, congrArg Prod.snd hq⟩
  have hQne : ∃ k, (Q k).isSome = true := by
    obtain ⟨k, hk⟩ := hPne
    obtain ⟨q, -⟩ := hsurjQ' ⟨k, hk⟩
    exact ⟨q.val, q.property⟩
  -- the composite of that then the diagonal guard
  have hE' : CompositeExecution 1 Q calDiagGuard E :=
    ((selectedConservativeNonempty_holds 1 Q calDiagGuard (.of_perStarArrow hQper)
      (.of_perStarArrow hguard) hQne ⟨0, rfl⟩).2 E).mp hE
  obtain ⟨hEper, hErel, pairE, hinjE, hsolvE, hrelsE⟩ :=
    (composite_perStarArrows (κ := calCtxTyping) (a := 2) (b := 1) (c := 2) rfl rfl rfl hQper
      hQne hguard ⟨0, rfl⟩).2 E hE'
  have hqE : ∀ o : E.Occurrence, (Q (pairE o).1).isSome = true := fun o => by
    obtain ⟨sf, _, hsf, _, _⟩ := hrelsE o
    rw [hsf]
    rfl
  have hE2 : ∀ o : E.Occurrence, (pairE o).2 = 0 := fun o => by
    obtain ⟨_, sg, _, hsg, _⟩ := hrelsE o
    exact (rowTable_single_eq_some hsg).1
  have hrelE' : ∀ (o : E.Occurrence) (x z : Term signature),
      StarJointRel genSignature (arrowLocation calCtxTyping 2 2) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔
        z = unitTerm ∧ ∃ c, IsValue genSignature Fixtures.two c ∧ StarJointRel genSignature
          (arrowLocation calCtxTyping 2 1) (rootSite 0) [rootSite 1]
          (Q.starAt ⟨(pairE o).1, hqE o⟩) (pairValues x (pairTerm c c)) := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, hw⟩ := hrelsE o
    obtain ⟨-, rfl⟩ := rowTable_single_eq_some hsg
    rw [hw, starAt_eq_of_eq_some hsf]
    constructor
    · rintro ⟨y, h₁, h₂⟩
      obtain ⟨⟨c, hc, rfl⟩, hz⟩ := (starJointRel_calDiagGuard_iff _ _).mp h₂
      exact ⟨hz, c, hc, h₁⟩
    · rintro ⟨rfl, c, hc, h₁⟩
      exact ⟨pairTerm c c, h₁, (starJointRel_calDiagGuard_iff _ _).mpr ⟨⟨c, hc, rfl⟩, rfl⟩⟩
  have hinjE' : ∀ o o' : E.Occurrence, (pairE o).1 = (pairE o').1 → o = o' := fun o o' h =>
    hinjE o o' (Prod.ext h ((hE2 o).trans (hE2 o').symm))
  -- the three keys, composed
  let qOf : E.Occurrence → Q.Occurrence := fun o => ⟨(pairE o).1, hqE o⟩
  let mOf : Q.Occurrence → P.Occurrence := fun q => ⟨(pairQ q).2, hmQ q⟩
  let key : E.Occurrence → F.Occurrence := fun o => (fwP (mOf (qOf o))).1.1
  -- the relation of an occurrence, through the three layers
  have hchain : ∀ (o : E.Occurrence) (x z : Term signature),
      StarJointRel genSignature (arrowLocation calCtxTyping 2 2) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔
        x = unitTerm ∧ z = unitTerm ∧ ∃ c, StarJointRel genSignature
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
          (F.starAt (key o)) (pairValues c c) := fun o x z => by
    rw [hrelE' o x z]
    constructor
    · rintro ⟨hz, c, -, hq⟩
      obtain ⟨hx, y, hm⟩ := (hrelQ' (qOf o) x _).mp hq
      obtain ⟨e₁, he, hk⟩ := (hrelP' (mOf (qOf o)) y _).mp hm
      obtain ⟨rfl, rfl⟩ := pairTerm_inj he
      exact ⟨hx, hz, c, hk⟩
    · rintro ⟨rfl, rfl, c, hk⟩
      exact ⟨rfl, c, hFval _ hk, (hrelQ' (qOf o) _ _).mpr ⟨rfl, c,
        (hrelP' (mOf (qOf o)) c _).mpr ⟨c, rfl, hk⟩⟩⟩
  -- every occurrence has a tuple, so its star of `F` meets the diagonal
  have hdiag : ∀ o : E.Occurrence, ∃ c, StarJointRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
      (F.starAt (key o)) (pairValues c c) := fun o => by
    obtain ⟨sf, sg, hsf, hsg, y, -, ⟨x, hx⟩, z, hz⟩ :=
      (solvablePair_iff_intermediateValue (κ := calCtxTyping) (a := 2) (b := 1) (c := 2) rfl
        hQper hguard).mp ((hsolvE (pairE o).1 (pairE o).2).mpr ⟨o, rfl⟩)
    obtain ⟨-, rfl⟩ := rowTable_single_eq_some hsg
    obtain ⟨⟨c, hc, rfl⟩, rfl⟩ := (starJointRel_calDiagGuard_iff _ _).mp hz
    exact ((hchain o x unitTerm).mp ((hrelE' o x unitTerm).mpr ⟨rfl, c, hc, by
      rw [starAt_eq_of_eq_some hsf]
      exact hx⟩)).2.2
  -- the guards, literally: every guard of the point, so of `Q`, so of `E`, is `⋆`
  have hground : Term.Ground unitTerm :=
    ground_of_isValue (.unit : IsValue genSignature .one unitTerm)
  have hQguard : ∀ k p π,
      Q.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = unitTerm :=
    fun k p π h => composite_guard_of_closedGuards (κ := calCtxTyping) (a := 2) (b := 0) (c := 1)
      (B := Fixtures.two) hpoint ⟨0, rfl⟩ rfl hPper hPne hground (fun k' p' π' h' => by
        obtain ⟨r, hr, ⟨-, hx⟩ | ⟨-, hx⟩⟩ := rayRef_rowTable.mp h'
        · rw [(LocalisedStellar.siteRay_inj hx).2.2,
            List.mem_singleton.mp (List.mem_of_getElem? hr)]
        · exact absurd (LocalisedStellar.siteRay_inj hx).1 (by decide)) hQ' h
  have hEguard : ∀ k p π,
      E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = unitTerm :=
    fun k p π h => composite_guard_of_closedGuards (κ := calCtxTyping) (a := 2) (b := 1) (c := 2)
      (B := .prod Fixtures.two Fixtures.two) hQper hQne rfl hguard ⟨0, rfl⟩ hground hQguard hE' h
  refine ⟨hEper, hEguard, key, fun o o' h => ?_,
    fun k => ⟨fun ⟨o, ho⟩ => ho ▸ hdiag o, fun ⟨c, hc⟩ => ?_⟩, fun o x z => ?_⟩
  · have h₁ : mOf (qOf o) = mOf (qOf o') := hkP _ _ h
    have h₂ : qOf o = qOf o' := hinjQ' _ _ (congrArg Subtype.val h₁)
    exact hinjE' _ _ (congrArg Subtype.val h₂)
  · obtain ⟨m, hm⟩ := hsurjP' k c hc
    obtain ⟨q, hq⟩ := hsurjQ' m
    have hmq : mOf q = m := Subtype.ext hq
    have hqt : StarJointRel genSignature (arrowLocation calCtxTyping 2 1) (rootSite 0)
        [rootSite 1] (Q.starAt q) (pairValues unitTerm (pairTerm c c)) :=
      (hrelQ' q _ _).mpr ⟨rfl, c, (hrelP' (mOf q) c _).mpr ⟨c, rfl, by rw [hmq, hm]; exact hc⟩⟩
    obtain ⟨o, ho⟩ := (hsolvE q.val 0).mp ((solvablePair_iff_intermediateValue
      (κ := calCtxTyping) (a := 2) (b := 1) (c := 2) rfl hQper hguard).mpr
      ⟨Q.starAt q, groundStar (pairTerm X X) unitTerm, (Option.some_get q.property).symm, rfl,
        pairTerm c c, .pair (hFval k hc) (hFval k hc), ⟨unitTerm, hqt⟩, unitTerm,
        (starJointRel_calDiagGuard_iff _ _).mpr ⟨⟨c, hFval k hc, rfl⟩, rfl⟩⟩)
    have hqo : qOf o = q := Subtype.ext (congrArg Prod.fst ho)
    exact ⟨o, by show (fwP (mOf (qOf o))).1.1 = k; rw [hqo, hmq, hm]⟩
  · rw [hchain o x z]
    exact ⟨fun ⟨hx, hz, _⟩ => ⟨hx, hz⟩, fun ⟨hx, hz⟩ => ⟨hx, hz, hdiag o⟩⟩

end Context

/-! ## The pair of the product-context note -/

section ContextPair

private theorem hInl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit

private theorem hInr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit

/-- **`F` is a per-star arrow `2 → 2`** (calibration; ledger G1.comp). -/
theorem calDiagSplit_perStarArrow :
    PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 calDiagSplit :=
  perStarArrow_rowTable rfl rfl fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun n => if n = 0 then some Fixtures.two else none, inT_X (sortInhabited_gen _),
        inT_X (sortInhabited_gen _)⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hInl, isValue_iff_inT_none.mp hInr⟩

/-- **`F′` is a per-star arrow `2 → 2`** (calibration; ledger G1.comp). -/
theorem calTriple_perStarArrow :
    PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 calTriple :=
  perStarArrow_rowTable rfl rfl fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun _ => none, isValue_iff_inT_none.mp hInl, isValue_iff_inT_none.mp hInl⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨fun _ => none, isValue_iff_inT_none.mp hInl, isValue_iff_inT_none.mp hInr⟩
      · rw [List.mem_singleton.mp hr]
        exact ⟨fun _ => none, isValue_iff_inT_none.mp hInr, isValue_iff_inT_none.mp hInr⟩

/-- **The joint relation of a closed row with the identity row** (support; ledger S0.sequent):
`[+i(c), −o(d)]` and `[+i(x), −o(x)]` relate `c` to `pair(d, c)`, and nothing else. -/
theorem pairStarRel_closedRow_idRow_iff {c d : Term signature}
    (hc : IsValue genSignature Fixtures.two c) (hd : IsValue genSignature Fixtures.two d)
    (x y : Term signature) :
    PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (groundStar c d)
        (groundStar X X) (pairValues x y) ↔ x = c ∧ y = pairTerm d c := by
  constructor
  · rintro ⟨e₁, e₂, hy, h₁, h₂⟩
    obtain ⟨hx, rfl⟩ := (starJointRel_groundStar_iff rfl rfl hc hd _ _).mp h₁
    obtain ⟨he, -⟩ := (starJointRel_idRow_iff rfl rfl _ _).mp h₂
    have hx' : x = c := hx
    subst hx'
    exact ⟨rfl, hy.trans (by rw [← he]; rfl)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨d, x, rfl, (starJointRel_groundStar_iff rfl rfl hc hd _ _).mpr ⟨rfl, rfl⟩,
      (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, hc⟩⟩

/-- **The joint relation of the identity row with itself** (support; ledger S0.sequent): it
relates each value `x` of `2` to `pair(x, x)`, and nothing else. -/
theorem pairStarRel_idRows_iff (x y : Term signature) :
    PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (groundStar X X)
        (groundStar X X) (pairValues x y) ↔
      IsValue genSignature Fixtures.two x ∧ y = pairTerm x x := by
  constructor
  · rintro ⟨e₁, e₂, hy, h₁, h₂⟩
    obtain ⟨he₁, hx⟩ := (starJointRel_idRow_iff rfl rfl _ _).mp h₁
    obtain ⟨he₂, -⟩ := (starJointRel_idRow_iff rfl rfl _ _).mp h₂
    have e₁x : x = e₁ := he₁
    have e₂x : x = e₂ := he₂
    subst e₁x e₂x
    exact ⟨hx, hy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, x, rfl, (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, hx⟩,
      (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, hx⟩⟩

/-- **Two occurrences of a per-star arrow that realise one input have unifiable guards**
(support; ledger S0.H3c): each guard has the input for a closed instance. -/
theorem exists_unifiable_guards {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {E : RawConstellation signature} (hE : PerStarArrow κ a b E) {o o' : E.Occurrence}
    {v v' : Nat → Term signature}
    (h : StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v)
    (h' : StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      (E.starAt o') v') (h0 : v 0 = v' 0) :
    ∃ p p' π π', E.rayRef o.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      E.rayRef o'.val p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
      LocalisedStellar.Unifiable π π' := by
  obtain ⟨p, π, hp⟩ := hE.shape.input o.val o.property
  obtain ⟨p', π', hp'⟩ := hE.shape.input o'.val o'.property
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt
    ((rayRef_eq_rayAt (Option.some_get o.property).symm p).symm.trans hp)
  obtain ⟨i', hi', -⟩ := exists_of_starRayAt
    ((rayRef_eq_rayAt (Option.some_get o'.property).symm p').symm.trans hp')
  obtain ⟨-, -, θ, -, hin, -⟩ := h
  obtain ⟨-, -, θ', -, hin', -⟩ := h'
  exact ⟨p, p', π, π', hp, hp', θ, θ', by rw [hin i π hi, hin' i' π' hi', h0]⟩

/-- **The pairings of `F` and of `F′` with the identity: their occurrences, their relations, and
an ill-split result** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
the review of #527, item 6: "an ill-split factor may give an ill-split result"; the
product-context note 7357204609, "pair with the identity"), at `2 → 2 × 2`. *Existence*, with
principal unifiers: a pairing execution of `F` with the identity, and one of `F′`. And for every
`f × id` and every execution of its cut against `Diag_A`:
- *`⟨F, id⟩`* has exactly two occurrences: one relates each value `x` of `2` to `pair(x, x)`, the
  identity star's; the other relates `inl ⋆` to `pair(inr ⋆, inl ⋆)`, and nothing else.
- *`⟨F′, id⟩`* has exactly three occurrences, relating `inl ⋆` to `pair(inl ⋆, inl ⋆)`, `inl ⋆` to
  `pair(inr ⋆, inl ⋆)`, and `inr ⋆` to `pair(inr ⋆, inr ⋆)`, and nothing else.
- Both are *ill-split*: two occurrences relate `inl ⋆`, so their guards unify, and the pairing's
  splits are not well-shaped. Unlike the duplicated star's, the two occurrences have different
  relations.
The keys are the pairing's keyed correspondence (`pairing_keys_perStar`). No `HMGU` but for
existence. -/
theorem calPairing_illSplit :
    (HMGU → (∃ P, PairingExecution 0 calDiagSplit calIdRow P) ∧
        ∃ P, PairingExecution 0 calTriple calIdRow P) ∧
      (∀ F P, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calDiagSplit calIdRow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F P →
        (∃ o₀ o₁ : P.Occurrence, o₀ ≠ o₁ ∧ (∀ o, o = o₀ ∨ o = o₁) ∧
          (∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
              [rootSite 1] (P.starAt o₀) (pairValues x y) ↔
            IsValue genSignature Fixtures.two x ∧ y = pairTerm x x) ∧
          (∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
              [rootSite 1] (P.starAt o₁) (pairValues x y) ↔
            x = inlTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) ∧
          ∃ p p' π π',
            P.rayRef o₀.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
            P.rayRef o₁.val p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
            LocalisedStellar.Unifiable π π') ∧
          ¬ SplitsWellShaped (arrowLocation calCtxTyping 0 1) P) ∧
      ∀ F P, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
          calTriple calIdRow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F P →
        (∃ o₀ o₁ o₂ : P.Occurrence, o₀ ≠ o₁ ∧ o₀ ≠ o₂ ∧ o₁ ≠ o₂ ∧
          (∀ o, o = o₀ ∨ o = o₁ ∨ o = o₂) ∧
          (∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
              [rootSite 1] (P.starAt o₀) (pairValues x y) ↔
            x = inlTerm unitTerm ∧ y = pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) ∧
          (∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
              [rootSite 1] (P.starAt o₁) (pairValues x y) ↔
            x = inlTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) ∧
          (∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
              [rootSite 1] (P.starAt o₂) (pairValues x y) ↔
            x = inrTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) ∧
          ∃ p p' π π',
            P.rayRef o₀.val p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
            P.rayRef o₁.val p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
            LocalisedStellar.Unifiable π π') ∧
          ¬ SplitsWellShaped (arrowLocation calCtxTyping 0 1) P := by
  have hid := calIdRow_perStarArrow
  have hidne : ∃ k, Occurs calIdRow k := ⟨0, rfl⟩
  have hidstar : ∀ l : calIdRow.Occurrence, calIdRow.starAt l = groundStar X X := fun l => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable l
    exact hs.trans (by rw [List.mem_singleton.mp (List.mem_of_getElem? hr)])
  have hidall : ∀ l : calIdRow.Occurrence, l = ⟨0, rfl⟩ := fun l =>
    Subtype.ext (Nat.lt_one_iff.mp (occurs_rowTable.mp l.property))
  -- an ill-split pairing, from two occurrences that realise one input
  have hill : ∀ {P : RawConstellation signature}, PerStarArrow calCtxTyping 0 1 P →
      ∀ {o o' : P.Occurrence} {v v' : Nat → Term signature}, o ≠ o' →
      StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0) [rootSite 1]
        (P.starAt o) v →
      StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0) [rootSite 1]
        (P.starAt o') v' → v 0 = v' 0 →
      ¬ SplitsWellShaped (arrowLocation calCtxTyping 0 1) P := fun {P} hP {o o' v v'} hne h h' h0
        hsp => hne (Subtype.ext (eq_of_starJointRel_of_splits hsp hP.shape.jointShape
          (arrowLocation_isCaseTyped (κ := calCtxTyping) (a := 0) (b := 1) rfl rfl).1
          (Option.some_get o.property).symm (Option.some_get o'.property).symm h h' h0))
  refine ⟨fun hMGU => ⟨(pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl calDiagSplit_perStarArrow ⟨0, rfl⟩ rfl rfl hid hidne).2.2,
    (pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
      calTriple_perStarArrow ⟨0, rfl⟩ rfl rfl hid hidne).2.2⟩,
    fun F P hF hE => ?_, fun F P hF hE => ?_⟩
  · have hf := calDiagSplit_perStarArrow
    have hfne : ∃ k, Occurs calDiagSplit k := ⟨0, rfl⟩
    obtain ⟨hPper, -⟩ := pairing_execution_perStarArrow SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hf hfne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl
      ⟨F, hF, hE⟩
    obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hf hfne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl hF hE
    let k₀ : calDiagSplit.Occurrence := ⟨0, rfl⟩
    let k₁ : calDiagSplit.Occurrence := ⟨1, rfl⟩
    have hs₀ : calDiagSplit.starAt k₀ = groundStar X X := rfl
    have hs₁ : calDiagSplit.starAt k₁ = groundStar (inlTerm unitTerm) (inrTerm unitTerm) := rfl
    have hk : ∀ k : calDiagSplit.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
      have hlt : k.val < 2 := occurs_rowTable.mp k.property
      have hc : k.val = 0 ∨ k.val = 1 := by omega
      exact hc.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
    have hc₀ : PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calDiagSplit.starAt k₀)
        (calIdRow.starAt ⟨0, rfl⟩)
        (pairValues (inlTerm unitTerm) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))) := by
      rw [hs₀, hidstar]
      exact (pairStarRel_idRows_iff _ _).mpr ⟨hInl, rfl⟩
    have hc₁ : PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calDiagSplit.starAt k₁)
        (calIdRow.starAt ⟨0, rfl⟩)
        (pairValues (inlTerm unitTerm) (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) := by
      rw [hs₁, hidstar]
      exact (pairStarRel_closedRow_idRow_iff hInl hInr _ _).mpr ⟨rfl, rfl⟩
    obtain ⟨o₀, o₁, e₀, e₁, hne, hall⟩ := exists_two_of_keys hinj hsurj
      (b₀ := ⟨(k₀, ⟨0, rfl⟩), _, hc₀⟩) (b₁ := ⟨(k₁, ⟨0, rfl⟩), _, hc₁⟩)
      (fun h => absurd (congrArg (fun p => p.1.1.val) h) (show (0 : Nat) ≠ 1 by decide))
      fun p => by
        rcases hk p.1.1 with h | h
        · exact .inl (Subtype.ext (Prod.ext h (hidall _)))
        · exact .inr (Subtype.ext (Prod.ext h (hidall _)))
    have hr₀ : ∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
        [rootSite 1] (P.starAt o₀) (pairValues x y) ↔
        IsValue genSignature Fixtures.two x ∧ y = pairTerm x x := fun x y => by
      rw [hrel o₀, e₀]
      show PairStarRel genSignature _ _ (calDiagSplit.starAt k₀) (calIdRow.starAt ⟨0, rfl⟩) _ ↔ _
      rw [hs₀, hidstar]
      exact pairStarRel_idRows_iff x y
    have hr₁ : ∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
        [rootSite 1] (P.starAt o₁) (pairValues x y) ↔
        x = inlTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm) := fun x y => by
      rw [hrel o₁, e₁]
      show PairStarRel genSignature _ _ (calDiagSplit.starAt k₁) (calIdRow.starAt ⟨0, rfl⟩) _ ↔ _
      rw [hs₁, hidstar]
      exact pairStarRel_closedRow_idRow_iff hInl hInr x y
    have t₀ := (hr₀ (inlTerm unitTerm) _).mpr ⟨hInl, rfl⟩
    have t₁ := (hr₁ (inlTerm unitTerm) _).mpr ⟨rfl, rfl⟩
    exact ⟨⟨o₀, o₁, hne, hall, hr₀, hr₁, exists_unifiable_guards hPper t₀ t₁ rfl⟩,
      hill hPper hne t₀ t₁ rfl⟩
  · have hf := calTriple_perStarArrow
    have hfne : ∃ k, Occurs calTriple k := ⟨0, rfl⟩
    obtain ⟨hPper, -⟩ := pairing_execution_perStarArrow SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hf hfne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl
      ⟨F, hF, hE⟩
    obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hf hfne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl hF hE
    let k₀ : calTriple.Occurrence := ⟨0, rfl⟩
    let k₁ : calTriple.Occurrence := ⟨1, rfl⟩
    let k₂ : calTriple.Occurrence := ⟨2, rfl⟩
    have hs₀ : calTriple.starAt k₀ = groundStar (inlTerm unitTerm) (inlTerm unitTerm) := rfl
    have hs₁ : calTriple.starAt k₁ = groundStar (inlTerm unitTerm) (inrTerm unitTerm) := rfl
    have hs₂ : calTriple.starAt k₂ = groundStar (inrTerm unitTerm) (inrTerm unitTerm) := rfl
    have hk : ∀ k : calTriple.Occurrence, k = k₀ ∨ k = k₁ ∨ k = k₂ := fun k => by
      have hlt : k.val < 3 := occurs_rowTable.mp k.property
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hc with h | h | h
      · exact .inl (Subtype.ext h)
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr (Subtype.ext h))
    have hc₀ : PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calTriple.starAt k₀)
        (calIdRow.starAt ⟨0, rfl⟩)
        (pairValues (inlTerm unitTerm) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))) := by
      rw [hs₀, hidstar]
      exact (pairStarRel_closedRow_idRow_iff hInl hInl _ _).mpr ⟨rfl, rfl⟩
    have hc₁ : PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calTriple.starAt k₁)
        (calIdRow.starAt ⟨0, rfl⟩)
        (pairValues (inlTerm unitTerm) (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) := by
      rw [hs₁, hidstar]
      exact (pairStarRel_closedRow_idRow_iff hInl hInr _ _).mpr ⟨rfl, rfl⟩
    have hc₂ : PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calTriple.starAt k₂)
        (calIdRow.starAt ⟨0, rfl⟩)
        (pairValues (inrTerm unitTerm) (pairTerm (inrTerm unitTerm) (inrTerm unitTerm))) := by
      rw [hs₂, hidstar]
      exact (pairStarRel_closedRow_idRow_iff hInr hInr _ _).mpr ⟨rfl, rfl⟩
    obtain ⟨o₀, o₁, o₂, e₀, e₁, e₂, h₀₁, h₀₂, h₁₂, hall⟩ := exists_three_of_keys hinj hsurj
      (b₀ := ⟨(k₀, ⟨0, rfl⟩), _, hc₀⟩) (b₁ := ⟨(k₁, ⟨0, rfl⟩), _, hc₁⟩)
      (b₂ := ⟨(k₂, ⟨0, rfl⟩), _, hc₂⟩)
      (fun h => absurd (congrArg (fun p => p.1.1.val) h) (show (0 : Nat) ≠ 1 by decide))
      (fun h => absurd (congrArg (fun p => p.1.1.val) h) (show (0 : Nat) ≠ 2 by decide))
      (fun h => absurd (congrArg (fun p => p.1.1.val) h) (show (1 : Nat) ≠ 2 by decide))
      fun p => by
        rcases hk p.1.1 with h | h | h
        · exact .inl (Subtype.ext (Prod.ext h (hidall _)))
        · exact .inr (.inl (Subtype.ext (Prod.ext h (hidall _))))
        · exact .inr (.inr (Subtype.ext (Prod.ext h (hidall _))))
    have hr₀ : ∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
        [rootSite 1] (P.starAt o₀) (pairValues x y) ↔
        x = inlTerm unitTerm ∧ y = pairTerm (inlTerm unitTerm) (inlTerm unitTerm) := fun x y => by
      rw [hrel o₀, e₀]
      show PairStarRel genSignature _ _ (calTriple.starAt k₀) (calIdRow.starAt ⟨0, rfl⟩) _ ↔ _
      rw [hs₀, hidstar]
      exact pairStarRel_closedRow_idRow_iff hInl hInl x y
    have hr₁ : ∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
        [rootSite 1] (P.starAt o₁) (pairValues x y) ↔
        x = inlTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm) := fun x y => by
      rw [hrel o₁, e₁]
      show PairStarRel genSignature _ _ (calTriple.starAt k₁) (calIdRow.starAt ⟨0, rfl⟩) _ ↔ _
      rw [hs₁, hidstar]
      exact pairStarRel_closedRow_idRow_iff hInl hInr x y
    have hr₂ : ∀ x y, StarJointRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0)
        [rootSite 1] (P.starAt o₂) (pairValues x y) ↔
        x = inrTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inrTerm unitTerm) := fun x y => by
      rw [hrel o₂, e₂]
      show PairStarRel genSignature _ _ (calTriple.starAt k₂) (calIdRow.starAt ⟨0, rfl⟩) _ ↔ _
      rw [hs₂, hidstar]
      exact pairStarRel_closedRow_idRow_iff hInr hInr x y
    have t₀ := (hr₀ (inlTerm unitTerm) _).mpr ⟨rfl, rfl⟩
    have t₁ := (hr₁ (inlTerm unitTerm) _).mpr ⟨rfl, rfl⟩
    exact ⟨⟨o₀, o₁, o₂, h₀₁, h₀₂, h₁₂, hall, hr₀, hr₁, hr₂,
      exists_unifiable_guards hPper t₀ t₁ rfl⟩, hill hPper h₀₁ t₀ t₁ rfl⟩

end ContextPair

/-! ## The context that separates the pair -/

section Separation

/-- **The context's three executions exist, with principal unifiers** (calibration; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): under `HMGU`, for a per-star arrow `F : 2 → 2` with a
star, a pairing execution `P` of `F` with the identity, a selected composite `Q` of the generic
point then `P`, and a selected composite `E` of `Q` then the diagonal guard. Each factor has a
star, so the selected composites are ordinary ones (`selectedConservativeNonempty_holds`), which
exist (`composite_perStarArrows`). `HMGU` enters here only. -/
theorem exists_calDiagonalContext (hMGU : HMGU) {F : RawConstellation signature}
    (hF : PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 F) (hFne : ∃ k, Occurs F k) :
    ∃ P Q E, PairingExecution 0 F calIdRow P ∧ SelectedCompositeExecution 0 calPoint P Q ∧
      SelectedCompositeExecution 1 Q calDiagGuard E := by
  have hid := calIdRow_perStarArrow
  have hidne : ∃ k, Occurs calIdRow k := ⟨0, rfl⟩
  have hpoint := calPoint_perStarArrow
  have hguard := calDiagGuard_perStarArrow
  obtain ⟨-, -, P, hP⟩ := pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen
    sortInhabited_gen rfl rfl hF hFne rfl rfl hid hidne
  obtain ⟨hPper, hPrel⟩ := pairing_execution_perStarArrow SortOracle.gen SortCode.gen
    sortInhabited_gen rfl rfl hF hFne rfl rfl hid hidne (κ := calCtxTyping) rfl rfl hP
  -- a pair of the pairing's relation
  obtain ⟨k, hk⟩ := hFne
  obtain ⟨c, e, hce⟩ := exists_arrowRel_of_occurs_perStar SortOracle.gen hF hk
  have hc := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
    (arrowLocation_sortAt_output.trans rfl) hce).1
  have hPt : ArrowRel genSignature (arrowLocation calCtxTyping 0 1) (rootSite 0) (rootSite 1) P c
      (pairTerm e c) := (hPrel c (pairTerm e c)).mpr ⟨e, c, rfl, hce,
    (jointRel_singleton_iff hid.shape (pairValues c c)).mp ⟨0, groundStar X X, rfl,
      (starJointRel_idRow_iff rfl rfl c c).mpr ⟨rfl, hc⟩⟩⟩
  have hPne : ∃ k, (P k).isSome = true := by
    obtain ⟨k', s, -, hs, -⟩ := hPt
    exact ⟨k', by rw [hs]; rfl⟩
  -- the composite of the point then the pairing
  obtain ⟨hexQ, hallQ⟩ := composite_perStarArrows (κ := calCtxTyping) (a := 2) (b := 0) (c := 1)
    rfl rfl rfl hpoint ⟨0, rfl⟩ hPper hPne
  obtain ⟨Q, hQw⟩ := hexQ hMGU _ _ compositeRelocations_root
  have hQ' : CompositeExecution 0 calPoint P Q := ⟨_, _, compositeRelocations_root, hQw⟩
  obtain ⟨hQper, hQrel, -⟩ := hallQ Q hQ'
  have hQne : ∃ k, (Q k).isSome = true := by
    obtain ⟨k', s, -, hs, -⟩ := (hQrel unitTerm (pairTerm e c)).mpr ⟨c,
      (jointRel_singleton_iff hpoint.shape (pairValues unitTerm c)).mp
        ⟨0, groundStar unitTerm X, rfl, (starJointRel_calPoint_iff _ _).mpr ⟨rfl, hc⟩⟩, hPt⟩
    exact ⟨k', by rw [hs]; rfl⟩
  -- the composite of that then the diagonal guard
  obtain ⟨E, hEw⟩ := (composite_perStarArrows (κ := calCtxTyping) (a := 2) (b := 1) (c := 2)
    rfl rfl rfl hQper hQne hguard ⟨0, rfl⟩).1 hMGU _ _ compositeRelocations_root
  exact ⟨P, Q, E, hP,
    ((selectedConservativeNonempty_holds 0 calPoint P (.of_perStarArrow hpoint)
      (.of_perStarArrow hPper) ⟨0, rfl⟩ hPne).2 Q).mpr hQ',
    ((selectedConservativeNonempty_holds 1 Q calDiagGuard (.of_perStarArrow hQper)
      (.of_perStarArrow hguard) hQne ⟨0, rfl⟩).2 E).mpr
      ⟨_, _, compositeRelocations_root, hEw⟩⟩

/-- **The pair of the product-context note, separated by pairing with the identity and testing
with the guard `pair(y, y)`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #527, item 6: "Add … the #526 diagonal-vs-split pair as regressions; the
latter should distinguish joint-pattern hits despite equal rectangle hits"; the product-context
note 7357204609, "A smallest separated pair"), at `2 → 2`, with `F` the identity star with the
star `inl ⋆ ↦ inr ⋆`, and `F′` the three stars `inl ⋆ ↦ inl ⋆`, `inl ⋆ ↦ inr ⋆` and
`inr ⋆ ↦ inr ⋆`. The context: pair with the identity (`PairingExecution`); then the one-star
arrow whose guard is `pair(y, y)` and whose output is `⋆`, after the generic point `⋆ ↦ x` from
`1`, both by selected composition (`SelectedCompositeExecution`).
- *Existence*, with principal unifiers, for `F` and for `F′`: the three executions
  (`exists_calDiagonalContext`).
- *For `F`*, every such composite has exactly one occurrence, relating `⋆` to `⋆`, and is a member
  of `⊢ 1^⊥, 1`: one star of `F`, the identity, meets the diagonal.
- *For `F′`*, every such composite has exactly two occurrences with one guard, `+(0)(⋆)`
  literally, each relating `⋆` to `⋆`; so its splits are not well-shaped, and it fails every
  test: two stars of `F′` meet the diagonal.
So the two are separated by a context with pairing: one composite is a member, and the other
passes no test, so they are not `≃_c`. That `F` and `F′` agree on every rectangle of typed
patterns, so that no context by composition alone separates them, is #526's `SameHitting`, proved
on that branch; it is not restated here. Nothing is claimed of a congruence for pairing, or of an
invariant on joint patterns: this is one context, on one pair. -/
theorem calPairing_diagonalContext :
    (HMGU → (∃ P Q E, PairingExecution 0 calDiagSplit calIdRow P ∧
          SelectedCompositeExecution 0 calPoint P Q ∧
          SelectedCompositeExecution 1 Q calDiagGuard E) ∧
        ∃ P Q E, PairingExecution 0 calTriple calIdRow P ∧
          SelectedCompositeExecution 0 calPoint P Q ∧
          SelectedCompositeExecution 1 Q calDiagGuard E) ∧
      (∀ P Q E, PairingExecution 0 calDiagSplit calIdRow P →
        SelectedCompositeExecution 0 calPoint P Q →
        SelectedCompositeExecution 1 Q calDiagGuard E →
        (∃ o₀ : E.Occurrence, ∀ o, o = o₀) ∧
          (∀ (o : E.Occurrence) (x z : Term signature),
            StarJointRel genSignature (arrowLocation calCtxTyping 2 2) (rootSite 0) [rootSite 1]
              (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
          arrowSequent calCtxTyping 2 2 E) ∧
      ∀ P Q E, PairingExecution 0 calTriple calIdRow P →
        SelectedCompositeExecution 0 calPoint P Q →
        SelectedCompositeExecution 1 Q calDiagGuard E →
        (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ (∀ o, o = o₀ ∨ o = o₁) ∧
          ∃ p p',
            E.rayRef o₀.val p = some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∧
            E.rayRef o₁.val p' = some (LocalisedStellar.siteRay true (rootSite 0) unitTerm)) ∧
          (∀ (o : E.Occurrence) (x z : Term signature),
            StarJointRel genSignature (arrowLocation calCtxTyping 2 2) (rootSite 0) [rootSite 1]
              (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
          ¬ SplitsWellShaped (arrowLocation calCtxTyping 2 2) E ∧
          ∀ T, ¬ PSh (arrowLocation calCtxTyping 2 2) E T := by
  refine ⟨fun hMGU => ⟨exists_calDiagonalContext hMGU calDiagSplit_perStarArrow ⟨0, rfl⟩,
    exists_calDiagonalContext hMGU calTriple_perStarArrow ⟨0, rfl⟩⟩, fun P Q E hP hQ hE => ?_,
    fun P Q E hP hQ hE => ?_⟩
  · obtain ⟨hEper, hEguard, key, hinj, himg, hrel⟩ :=
      calDiagonalContext calDiagSplit_perStarArrow ⟨0, rfl⟩ hP hQ hE
    let k₀ : calDiagSplit.Occurrence := ⟨0, rfl⟩
    let k₁ : calDiagSplit.Occurrence := ⟨1, rfl⟩
    have hk : ∀ k : calDiagSplit.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
      have hlt : k.val < 2 := occurs_rowTable.mp k.property
      have hc : k.val = 0 ∨ k.val = 1 := by omega
      exact hc.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
    have hd₀ : ∃ c, StarJointRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
        (calDiagSplit.starAt k₀) (pairValues c c) :=
      ⟨inlTerm unitTerm, (starJointRel_idRow_iff rfl rfl _ _).mpr ⟨rfl, .inl .unit⟩⟩
    have hd₁ : ¬ ∃ c, StarJointRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
        (calDiagSplit.starAt k₁) (pairValues c c) := fun ⟨c, hc⟩ => by
      obtain ⟨h₁, h₂⟩ := (starJointRel_groundStar_iff rfl rfl (.inl .unit) (.inr .unit) c c).mp hc
      exact inlTerm_ne_inrTerm (h₁.symm.trans h₂)
    obtain ⟨o₀, ho₀⟩ := (himg k₀).mpr hd₀
    have hall : ∀ o, o = o₀ := fun o => by
      rcases hk (key o) with h | h
      · exact hinj (h.trans ho₀.symm)
      · exact absurd ((himg k₁).mp ⟨o, h⟩) hd₁
    have hshaped : RcShaped calCtxTyping (arrowPlacement 2 2) E :=
      rcShaped_of_arrowShape (a := 2) (b := 2) (A := .one) (B := .one) rfl rfl hEper.shape
        hEper.typed hEper.support ⟨o₀.val, o₀.property⟩ fun hne h h' _ => hne
          ((congrArg Subtype.val (hall ⟨_, RawConstellation.isSome_of_rayRef h⟩)).trans
            (congrArg Subtype.val (hall ⟨_, RawConstellation.isSome_of_rayRef h'⟩)).symm)
    refine ⟨⟨o₀, hall⟩, hrel, (arrowSequent_iff_exhaustiveAt (A := .one) (B := .one) rfl rfl
      hshaped).mpr ((exhaustiveAt_iff_arrowRel hEper.shape).mpr fun x hx => ⟨unitTerm, ?_⟩)⟩
    rw [eq_unitTerm_of_isValue_one hx]
    exact (jointRel_singleton_iff hEper.shape (pairValues unitTerm unitTerm)).mp
      ⟨o₀.val, E.starAt o₀, (Option.some_get o₀.property).symm, (hrel o₀ _ _).mpr ⟨rfl, rfl⟩⟩
  · obtain ⟨hEper, hEguard, key, hinj, himg, hrel⟩ :=
      calDiagonalContext calTriple_perStarArrow ⟨0, rfl⟩ hP hQ hE
    let k₀ : calTriple.Occurrence := ⟨0, rfl⟩
    let k₁ : calTriple.Occurrence := ⟨1, rfl⟩
    let k₂ : calTriple.Occurrence := ⟨2, rfl⟩
    have hk : ∀ k : calTriple.Occurrence, k = k₀ ∨ k = k₁ ∨ k = k₂ := fun k => by
      have hlt : k.val < 3 := occurs_rowTable.mp k.property
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hc with h | h | h
      · exact .inl (Subtype.ext h)
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr (Subtype.ext h))
    have hd₀ : ∃ c, StarJointRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
        (calTriple.starAt k₀) (pairValues c c) :=
      ⟨inlTerm unitTerm, (starJointRel_groundStar_iff rfl rfl (.inl .unit) (.inl .unit) _ _).mpr
        ⟨rfl, rfl⟩⟩
    have hd₁ : ¬ ∃ c, StarJointRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
        (calTriple.starAt k₁) (pairValues c c) := fun ⟨c, hc⟩ => by
      obtain ⟨h₁, h₂⟩ := (starJointRel_groundStar_iff rfl rfl (.inl .unit) (.inr .unit) c c).mp hc
      exact inlTerm_ne_inrTerm (h₁.symm.trans h₂)
    have hd₂ : ∃ c, StarJointRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0) [rootSite 1]
        (calTriple.starAt k₂) (pairValues c c) :=
      ⟨inrTerm unitTerm, (starJointRel_groundStar_iff rfl rfl (.inr .unit) (.inr .unit) _ _).mpr
        ⟨rfl, rfl⟩⟩
    obtain ⟨o₀, ho₀⟩ := (himg k₀).mpr hd₀
    obtain ⟨o₁, ho₁⟩ := (himg k₂).mpr hd₂
    have hne : o₀ ≠ o₁ := fun h => by
      have e : (key o₀).val = (key o₁).val := by rw [h]
      rw [ho₀, ho₁] at e
      exact absurd e (show (0 : Nat) ≠ 2 by decide)
    have hall : ∀ o, o = o₀ ∨ o = o₁ := fun o => by
      rcases hk (key o) with h | h | h
      · exact .inl (hinj (h.trans ho₀.symm))
      · exact absurd ((himg k₁).mp ⟨o, h⟩) hd₁
      · exact .inr (hinj (h.trans ho₁.symm))
    have t₀ := (hrel o₀ unitTerm unitTerm).mpr ⟨rfl, rfl⟩
    have t₁ := (hrel o₁ unitTerm unitTerm).mpr ⟨rfl, rfl⟩
    have hsp : ¬ SplitsWellShaped (arrowLocation calCtxTyping 2 2) E := fun hsp =>
      hne (Subtype.ext (eq_of_starJointRel_of_splits hsp hEper.shape.jointShape
        (arrowLocation_isCaseTyped (κ := calCtxTyping) (a := 2) (b := 2) rfl rfl).1
        (Option.some_get o₀.property).symm (Option.some_get o₁.property).symm t₀ t₁ rfl))
    obtain ⟨p, π, hp⟩ := hEper.shape.input o₀.val o₀.property
    obtain ⟨p', π', hp'⟩ := hEper.shape.input o₁.val o₁.property
    obtain rfl := hEguard _ _ _ hp
    obtain rfl := hEguard _ _ _ hp'
    exact ⟨⟨o₀, o₁, hne, hall, p, p', hp, hp'⟩, hrel, hsp,
      fun _ => not_psh_of_not_splitsWellShaped hsp⟩

end Separation

/-! ## Overlapping branches with equal relations: two keys with one relation, no star repeated -/

section Overlap

/-- **The stars `[+i(⋆), −o(⋆)]` and `[+i(x), −o(⋆)]`**, at `1 → 1` (calibration; ledger G1.comp;
the review of #527, item 6: "duplicated or overlapping equal-relation branches"): the table of
the rows `(⋆, ⋆)` and `(x, ⋆)`. Two different stars, whose guards overlap, each relating `⋆` to
`⋆`. A per-star arrow, not R_c-shaped. -/
def calOverlapRows : RawConstellation signature :=
  rowTable [(unitTerm, unitTerm), (X, unitTerm)]

/-- **The one star `[+i(⋆), −o(⋆)]`**, at `1 → 1` (calibration; ledger G1.comp): the table of the
one row `(⋆, ⋆)`. -/
def calUnitRow : RawConstellation signature := rowTable [(unitTerm, unitTerm)]

/-- **The tuples of a constant row with a generic guard** (support; ledger S0.sequent):
`[+i(x), −o(d)]`, for a closed value `d` of `B`, relates every value of `A` to `d`, and nothing
else. -/
theorem starJointRel_constRow_iff {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {A B : CaseSort genSignature.Base} (ha : κ a = some A) (hb : κ b = some B)
    {d : Term signature} (hd : IsValue genSignature B d) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar X d)
        (pairValues x y) ↔ IsValue genSignature A x ∧ y = d := by
  rw [starJointRel_row_iff ha hb]
  constructor
  · rintro ⟨Γ, σ, hc, -, hσ, rfl, rfl⟩
    exact ⟨isValue_subst_of_closedSorted hσ hc,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) σ⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨xCtx A, fun _ => x, inT_X (sortInhabited_gen A),
      InTWith.mono (fun _ _ h => h.elim) hd, closedSorted_xCtx hx, rfl,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) _⟩

/-- **Overlapping branches with equal relations: two keys with one relation, and no star is
repeated** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of
#527, item 6: "relation-based uniqueness is FALSE for duplicated or overlapping equal-relation
branches"), with `f = [+i(⋆), −o(⋆)] ⊎ [+i(x), −o(⋆)]` and `g = [+i(⋆), −o(⋆)]`, at `1 → 1`.
It differs from the duplicated star in that `f` repeats no star: its guards are `⋆` and `x`,
which are not variants, and only the two stars' relations are equal.
- *The factors*: both are per-star arrows; `f` is not R_c-shaped, its guards `⋆` and `x`
  unifying.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`pairing_exists_execution_perStar`).
- *Every pairing execution*, for every `f × g`, has exactly two occurrences, each relating `⋆` to
  `pair(⋆, ⋆)` and nothing else: two keys, both compatible, with one joint relation
  (`pairing_keys_perStar`). Its splits are not well-shaped, and no bijection of its occurrences
  with the compatible pairs is characterised by relations: the conclusion of `pairing_bijection`
  is false here too.
No `HMGU` but for existence. -/
theorem calPairing_overlappingBranches :
    (PerStarArrow (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1 calOverlapRows ∧
        ¬ RcShaped (arrowTyping (.one : CaseSort genSignature.Base) .one) (arrowPlacement 0 1)
          calOverlapRows ∧
        calOverlapRows.rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∧
        calOverlapRows.rayRef 1 0 = some (LocalisedStellar.siteRay true (rootSite 0) X) ∧
        PerStarArrow (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1 calUnitRow) ∧
      (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calOverlapRows calUnitRow F) ∧
        ∃ P, PairingExecution 0 calOverlapRows calUnitRow P) ∧
      ∀ F E, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calOverlapRows calUnitRow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E →
        (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
          (∀ (o : E.Occurrence) (x y : Term signature),
            StarJointRel genSignature
                (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) (.prod .one .one))
                  0 1) (rootSite 0) [rootSite 1] (E.starAt o) (pairValues x y) ↔
              x = unitTerm ∧ y = pairTerm unitTerm unitTerm) ∧
          ¬ SplitsWellShaped
            (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) (.prod .one .one))
              0 1) E ∧
          ¬ ∃ e : IndexBijection E.Occurrence
              {kl : calOverlapRows.Occurrence × calUnitRow.Occurrence //
                ∃ v, PairStarRel genSignature
                  (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                  (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                  (calOverlapRows.starAt kl.1) (calUnitRow.starAt kl.2) v},
            ∀ o, (∀ v, StarJointRel genSignature
                  (arrowLocation
                    (arrowTyping (.one : CaseSort genSignature.Base) (.prod .one .one)) 0 1)
                  (rootSite 0) [rootSite 1] (E.starAt o) v ↔
                PairStarRel genSignature
                  (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                  (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                  (calOverlapRows.starAt (e.forward o).1.1) (calUnitRow.starAt (e.forward o).1.2)
                  v) ∧
              ∀ kl, e.forward o = kl ↔
                ∀ v, (StarJointRel genSignature
                    (arrowLocation
                      (arrowTyping (.one : CaseSort genSignature.Base) (.prod .one .one)) 0 1)
                    (rootSite 0) [rootSite 1] (E.starAt o) v ↔
                  PairStarRel genSignature
                    (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                    (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
                    (calOverlapRows.starAt kl.1.1) (calUnitRow.starAt kl.1.2) v) := by
  have h0 : arrowTyping (.one : CaseSort genSignature.Base) .one 0 = some .one := rfl
  have h1 : arrowTyping (.one : CaseSort genSignature.Base) .one 1 = some .one := rfl
  have hu : IsValue genSignature .one unitTerm := .unit
  have hf : PerStarArrow (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1
      calOverlapRows :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨fun _ => none, isValue_iff_inT_none.mp hu, isValue_iff_inT_none.mp hu⟩
      · rw [List.mem_singleton.mp hr]
        exact ⟨xCtx .one, inT_X (sortInhabited_gen _), InTWith.mono (fun _ _ h => h.elim) hu⟩
  have hg : PerStarArrow (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1 calUnitRow :=
    perStarArrow_rowTable h0 h1 fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp hu, isValue_iff_inT_none.mp hu⟩
  have hfne : ∃ k, Occurs calOverlapRows k := ⟨0, rfl⟩
  have hgne : ∃ k, Occurs calUnitRow k := ⟨0, rfl⟩
  have hg₀ : calOverlapRows.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) :=
    rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  have hg₁ : calOverlapRows.rayRef 1 0 = some (LocalisedStellar.siteRay true (rootSite 0) X) :=
    rayRef_rowTable.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  have hnrc : ¬ RcShaped (arrowTyping (.one : CaseSort genSignature.Base) .one)
      (arrowPlacement 0 1) calOverlapRows :=
    fun hrc => arrow_guards_apart h0 hrc (k := 0) (k' := 1) (by decide) hg₀ hg₁
      ⟨fun z => .var z, fun _ => unitTerm,
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hu) _⟩
  -- the stars, and the occurrences, of the two factors
  let k₀ : calOverlapRows.Occurrence := ⟨0, rfl⟩
  let k₁ : calOverlapRows.Occurrence := ⟨1, rfl⟩
  let l₀ : calUnitRow.Occurrence := ⟨0, rfl⟩
  have hs₀ : calOverlapRows.starAt k₀ = groundStar unitTerm unitTerm := rfl
  have hs₁ : calOverlapRows.starAt k₁ = groundStar X unitTerm := rfl
  have hgstar : ∀ l : calUnitRow.Occurrence,
      calUnitRow.starAt l = groundStar unitTerm unitTerm := fun l => by
    obtain ⟨r, hr, hs⟩ := starAt_rowTable l
    exact hs.trans (by rw [List.mem_singleton.mp (List.mem_of_getElem? hr)])
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (show (0 : Nat) ≠ 1 by decide)
  have hk : ∀ k : calOverlapRows.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    have hlt : k.val < 2 := occurs_rowTable.mp k.property
    have hc : k.val = 0 ∨ k.val = 1 := by omega
    exact hc.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have hlall : ∀ l : calUnitRow.Occurrence, l = l₀ := fun l =>
    Subtype.ext (Nat.lt_one_iff.mp (occurs_rowTable.mp l.property))
  -- the one joint relation of both pairs
  have hpair : ∀ (kl : calOverlapRows.Occurrence × calUnitRow.Occurrence)
      (v : Nat → Term signature),
      PairStarRel genSignature
        (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
        (arrowLocation (arrowTyping (.one : CaseSort genSignature.Base) .one) 0 1)
        (calOverlapRows.starAt kl.1) (calUnitRow.starAt kl.2) v ↔
      v 0 = unitTerm ∧ v 1 = pairTerm unitTerm unitTerm := fun kl v => by
    rcases hk kl.1 with h | h
    · rw [h, hs₀, hgstar, pairStarRel_closedRows_iff h0 h1 h0 h1 hu hu hu hu]
      exact ⟨fun ⟨h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h, h'⟩⟩
    · rw [h, hs₁, hgstar]
      constructor
      · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
        obtain ⟨-, rfl⟩ := (starJointRel_constRow_iff h0 h1 hu _ _).mp h₁
        obtain ⟨h₂x, rfl⟩ := (starJointRel_groundStar_iff h0 h1 hu hu _ _).mp h₂
        exact ⟨h₂x, hv1⟩
      · rintro ⟨hv0, hv1⟩
        exact ⟨unitTerm, unitTerm, hv1,
          (starJointRel_constRow_iff h0 h1 hu _ _).mpr ⟨by rw [hv0]; exact hu, rfl⟩,
          (starJointRel_groundStar_iff h0 h1 hu hu _ _).mpr ⟨hv0, rfl⟩⟩
  refine ⟨⟨hf, hnrc, hg₀, hg₁, hg⟩, fun hMGU => ?_, fun F E hF hE =>
    pairing_twoKeys_oneRelation hf hg hk₀₁ hk hlall hpair hF hE⟩
  obtain ⟨hF, -, hP⟩ := pairing_exists_execution_perStar hMGU SortOracle.gen SortCode.gen
    sortInhabited_gen h0 h1 hf hfne h0 h1 hg hgne
  exact ⟨hF, hP⟩

end Overlap

end TranscendentalSyntax.MLL.CaseTyped
