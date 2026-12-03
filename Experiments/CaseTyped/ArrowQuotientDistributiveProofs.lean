import Experiments.CaseTyped.ArrowQuotientDistributive
import Experiments.CaseTyped.ArrowQuotientUniversalProofs

/-!
# R_c⁺: distributivity at the quotient owner, and no equaliser of the injections `1 → 2`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.ArrowQuotientDistributive` at the quotient owner, over any sort signature `S` with the
raw signature of terms fixed: the review of #555's item 6 (a) and (c) (6176968952).

**What it proves.**
- *The distribution's relation* is a bijection between the closed values of `(A × B) + (A × C)` and
  those of `A × (B + C)`: its pairs are values (`distRel_isValue`), it is total
  (`distRel_total`), onto (`distRel_onto`), functional (`distRel_functional`) and injective
  (`distRel_injective`). Term-level facts, with no choice.
- *The written-out inverse*: its stars (`undistArrow_apply`, `undistArrow_toNat`) and rays
  (`rayRef_undistArrow`); it has the arrow shape (`arrowShape_undistArrow`), is typed star by star
  under `x : A`, `y : B` or `y : C` (`undistStar_rayTyped`, `typed_undistArrow`), and its guards
  `pair(x, inl y)` and `pair(x, inr y)` do not unify, so it is R_c-shaped
  (`rcShaped_undistArrow`); its relation is the converse of `distRel` (`arrowRel_undistArrow`),
  total, so it is a member by IC6 (`undistArrow_member`), with no determinacy; determinacy apart,
  each output's variables being its guard's (`determinate_undistArrow`); so it is a representative
  (`caseArrow_undistArrow`, `undist_at`). Together the target `inverseArrow_holds`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for typing (Z2 asks
inhabited sorts) and IC6.

**Source contract.** `CaseTyped.ArrowQuotientDistributive`'s, whose targets these prove: the review
of #555 (6176968952), item 6 (a) and (c); IK's report, l. 88 and l. 333; VIK's report, ll. 184 and
191. The proofs of the inverse follow `CaseTyped.ConstantArrowsAt`'s one-star arrows
(`caseArrow_twoRayStar_at`) and `CaseTyped.Realisation`'s ground split (`rayRef_groundSplit`,
`arrowShape_groundSplit`) for two stars whose guards need not be closed, as
`CaseTyped.Naturals.Presentations`' `cellSplit` does at any signature in the naturals' scope, which
the base may not import.

**What is not claimed.** What `CaseTyped.ArrowQuotientDistributive` does not state: no exponentials,
no cartesian closure, no initial object, nothing without a closed value of each sort, and nothing
about comprehension, dependent types, identity types or univalence.

**Choices made here.**
- *The inverse's lemmas are written for its two stars*, indexed by the side `c`, and not for a list
  of cells: the general split is `Naturals.cellSplit`'s, out of the base's reach.
- *The typing context of the `c`-th star is #555's `projArrowCtx A (side c B C)`*, `x : A` and
  `y : B` or `y : C`.

**Choice.** No `Classical.choice` in the relation's lemmas (`distRel_isValue`, `distRel_total`,
`distRel_onto`, `distRel_functional`, `distRel_injective`) nor in the inverse's shape and typing
(`undistArrow_apply`, `undistArrow_toNat`, `rayRef_undistArrow`, `arrowShape_undistArrow`,
`undistStar_rayTyped`, `typed_undistArrow`, `determinate_undistArrow`); IC6
(`arrowSequent_iff_exhaustiveAt_at`) and the shape converse's disjointness bring it into the
others, by the axiom probe.

**Ledger** (plan §4). Scope: base. Generated here: `inverseArrow_holds`, `caseArrow_undistArrow`
and `undist_at` (G1.comp, given S0.*). Support, proved: `distRel_isValue`, `distRel_total`,
`distRel_onto`, `distRel_functional` and `distRel_injective` (S0.pres); `undistArrow_apply`,
`undistArrow_toNat`, `rayRef_undistArrow`, `arrowShape_undistArrow`, `rcShaped_undistArrow`,
`arrowRel_undistArrow`, `undistArrow_member` and `determinate_undistArrow` (S0.sequent);
`undistStar_rayTyped` and `typed_undistArrow` (S0.universe). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientDistributive`, for the statements; and
`CaseTyped.ArrowQuotientUniversalProofs`, for #555's lemmas (`isValue_of_rel`, `projArrowCtx`,
`closedSorted_projArrowCtx`, `side`, `inTWith_injTerm_iff`), and through it the one-star typing
(`twoRayStar_rayTyped`, `CaseTyped.ConstantArrowsAt`), the shape converse
(`rcShaped_of_arrowShape`, `CaseTyped.ArrowPlacement`), IC6 (`arrowSequent_iff_exhaustiveAt_at`),
`exhaustiveAt_iff_arrowRel`, `determinate_iff_outputs` and the term lemmas (`subst_injTerm`,
`injTerm_inj`, `hasVar_injTerm`, `subst_pairTerm`, `hasVar_pairTerm`, `pairTerm_inj`,
`isValue_sum_inv`, `isValue_prod_inv`, `InTWith.prod_pairTerm_inv`, `inlTerm_inj`, `inrTerm_inj`,
`inlTerm_ne_inrTerm`). No module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt side)

namespace ArrowQuotientDistributive

/-! ## The distribution's relation, a bijection of the closed values -/

section Relation

variable {S : SortSignature} {A B C : CaseSort S.Base}

/-- **The pairs of the distribution's relation are closed values** (support; ledger S0.pres): of
`(A × B) + (A × C)` on the left and of `A × (B + C)` on the right. No choice. -/
theorem distRel_isValue {x y : Term signature} (h : distRel S A B C x y) :
    IsValue S (.sum (.prod A B) (.prod A C)) x ∧ IsValue S (.prod A (.sum B C)) y := by
  rcases h with ⟨u, v, hu, hv, rfl, rfl⟩ | ⟨u, w, hu, hw, rfl, rfl⟩
  · exact ⟨.inl (.pair hu hv), .pair hu (.inl hv)⟩
  · exact ⟨.inr (.pair hu hw), .pair hu (.inr hw)⟩

/-- **The distribution's relation is total on the closed values of `(A × B) + (A × C)`** (support;
ledger S0.pres): a closed value is `inl(pair(u, v))` or `inr(pair(u, w))` (`isValue_sum_inv`,
`isValue_prod_inv`). No choice. -/
theorem distRel_total {x : Term signature} (hx : IsValue S (.sum (.prod A B) (.prod A C)) x) :
    ∃ y, distRel S A B C x y := by
  rcases isValue_sum_inv hx with ⟨p, rfl, hp⟩ | ⟨p, rfl, hp⟩
  · obtain ⟨u, v, rfl, hu, hv⟩ := isValue_prod_inv hp
    exact ⟨_, .inl ⟨u, v, hu, hv, rfl, rfl⟩⟩
  · obtain ⟨u, w, rfl, hu, hw⟩ := isValue_prod_inv hp
    exact ⟨_, .inr ⟨u, w, hu, hw, rfl, rfl⟩⟩

/-- **The distribution's relation is onto the closed values of `A × (B + C)`** (support; ledger
S0.pres): a closed value is `pair(u, inl v)` or `pair(u, inr w)`. No choice. -/
theorem distRel_onto {y : Term signature} (hy : IsValue S (.prod A (.sum B C)) y) :
    ∃ x, distRel S A B C x y := by
  obtain ⟨u, s, rfl, hu, hs⟩ := isValue_prod_inv hy
  rcases isValue_sum_inv hs with ⟨v, rfl, hv⟩ | ⟨w, rfl, hw⟩
  · exact ⟨_, .inl ⟨u, v, hu, hv, rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨u, w, hu, hw, rfl, rfl⟩⟩

/-- **The distribution's relation is functional** (support; ledger S0.pres): `inl` and `inr` clash,
and `inl`, `inr` and `pair` are injective. No choice. -/
theorem distRel_functional {x y y' : Term signature} (h : distRel S A B C x y)
    (h' : distRel S A B C x y') : y = y' := by
  rcases h with ⟨u, v, -, -, rfl, rfl⟩ | ⟨u, w, -, -, rfl, rfl⟩ <;>
    rcases h' with ⟨u', v', -, -, e, rfl⟩ | ⟨u', w', -, -, e, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pairTerm_inj (inlTerm_inj e)
    rfl
  · exact absurd e inlTerm_ne_inrTerm
  · exact absurd e.symm inlTerm_ne_inrTerm
  · obtain ⟨rfl, rfl⟩ := pairTerm_inj (inrTerm_inj e)
    rfl

/-- **The distribution's relation is injective** (support; ledger S0.pres): `pair(u, inl v)` and
`pair(u', inr w)` differ in their second component. No choice. -/
theorem distRel_injective {x x' y : Term signature} (h : distRel S A B C x y)
    (h' : distRel S A B C x' y) : x = x' := by
  rcases h with ⟨u, v, -, -, rfl, rfl⟩ | ⟨u, w, -, -, rfl, rfl⟩ <;>
    rcases h' with ⟨u', v', -, -, rfl, e⟩ | ⟨u', w', -, -, rfl, e⟩
  · obtain ⟨rfl, e₂⟩ := pairTerm_inj e
    rw [inlTerm_inj e₂]
  · exact absurd (pairTerm_inj e).2 inlTerm_ne_inrTerm
  · exact absurd (pairTerm_inj e).2.symm inlTerm_ne_inrTerm
  · obtain ⟨rfl, e₂⟩ := pairTerm_inj e
    rw [inrTerm_inj e₂]

end Relation

/-! ## The written-out inverse

Its two stars, the `c`-th `[+(0)(pair(x, inj_c y)), −(1)(inj_c(pair(x, y)))]`; its shape, its
typing and its relation; its membership by IC6, with no determinacy; its determinacy apart. -/

section Inverse

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The inverse has two stars** (support; ledger S0.sequent): the `c`-th at the index `c.toNat`.
No choice. -/
theorem undistArrow_apply {k : Nat} {s : RawStar signature} (h : undistArrow k = some s) :
    ∃ c : Bool, k = c.toNat ∧ s = undistStar c := by
  match k, h with
  | 0, h => exact ⟨false, rfl, (Option.some.inj h).symm⟩
  | 1, h => exact ⟨true, rfl, (Option.some.inj h).symm⟩
  | k + 2, h => simp [undistArrow, RawConstellation.ofList] at h

/-- **The `c`-th star of the inverse is at the index `c.toNat`** (support; ledger S0.sequent). No
choice. -/
theorem undistArrow_toNat (c : Bool) : undistArrow c.toNat = some (undistStar c) := by
  cases c <;> rfl

/-- **The rays of the inverse** (support; ledger S0.sequent): the `c`-th star has
`+(0)(pair(x, inj_c y))` at `0` and `−(1)(inj_c(pair(x, y)))` at `1`, and no other ray. No
choice. -/
theorem rayRef_undistArrow {k p : Nat} {r : Term signature}
    (h : undistArrow.rayRef k p = some r) :
    ∃ c : Bool, k = c.toNat ∧
      ((p = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (injTerm c (.var 1)))) ∨
        (p = 1 ∧
          r = LocalisedStellar.siteRay false (rootSite 1) (injTerm c (pairTerm X (.var 1))))) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨c, rfl, rfl⟩ := undistArrow_apply hs
  rw [LocalisedStellar.rayRef_of_some hs] at h
  refine ⟨c, rfl, ?_⟩
  match p, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | n + 2, h =>
      rw [dite_eq_right (show ¬ n + 2 < (undistStar c).1 from
        Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
      cases h

/-- **The inverse has the arrow shape** (support; ledger S0.sequent; B19): each star holds one `+`
ray at the input and one `−` ray at the output, and nothing else. No choice. -/
theorem arrowShape_undistArrow : ArrowShape (rootSite 0) (rootSite 1) undistArrow where
  sign h := by
    obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_undistArrow h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, rfl⟩ := undistArrow_apply hs
    exact ⟨0, pairTerm X (injTerm c (.var 1)), by rw [LocalisedStellar.rayRef_of_some hs]; rfl⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, rfl⟩ := undistArrow_apply hs
    exact ⟨1, injTerm c (pairTerm X (.var 1)), by rw [LocalisedStellar.rayRef_of_some hs]; rfl⟩
  uniq h h' := by
    obtain ⟨c, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_undistArrow h <;>
      obtain ⟨c', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_undistArrow h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The `c`-th star of the inverse is typed at `⊢ (A × (B + C))^⊥, (A × B) + (A × C)`, over a
signature with a closed value of each sort** (support; ledger S0.universe): under #555's
`projArrowCtx A (side c B C)`, `x : A` and `y` of the summand, its guard `pair(x, inj_c y)` is in
`T_{A × (B + C)}` and its output `inj_c(pair(x, y))` in `T_{(A × B) + (A × C)}`, the variables'
sorts being inhabited (Z2). No choice. -/
theorem undistStar_rayTyped (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) (c : Bool) :
    ∀ j, RayTyped S (arrowLocation (arrowQuotientTyping (.prod A (.sum B C))
        (.sum (.prod A B) (.prod A C))) 0 1)
      (ArrowQuotientUniversal.projArrowCtx A (side c B C)) ((undistStar c).2 j) := by
  cases c
  · exact twoRayStar_rayTyped rfl rfl
      (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.inl (.var ⟨rfl, ⟨d B, hd B⟩⟩)))
      (.inl (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.var ⟨rfl, ⟨d B, hd B⟩⟩)))
  · exact twoRayStar_rayTyped rfl rfl
      (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.inr (.var ⟨rfl, ⟨d C, hd C⟩⟩)))
      (.inr (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.var ⟨rfl, ⟨d C, hd C⟩⟩)))

/-- **The inverse is typed** (support; ledger S0.universe): each star under its own context
(`undistStar_rayTyped`). No choice. -/
theorem typed_undistArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    Typed S (arrowLocation (arrowQuotientTyping (.prod A (.sum B C))
      (.sum (.prod A B) (.prod A C))) 0 1) undistArrow := by
  intro k s hs
  obtain ⟨c, -, rfl⟩ := undistArrow_apply hs
  exact ⟨_, undistStar_rayTyped hd A B C c⟩

/-- **The inverse is R_c-shaped, over a signature with a closed value of each sort** (support;
ledger S0.sequent; B19): arrow-shaped, typed, with two stars below `2`, and its guards
`pair(x, inl y)` and `pair(x, inr y)` do not unify, `inl` and `inr` clashing under every
substitution (`injTerm_inj`); so the shape converse `rcShaped_of_arrowShape` applies. -/
theorem rcShaped_undistArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    RcShaped (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)))
      (arrowPlacement 0 1) undistArrow := by
  refine rcShaped_of_arrowShape rfl rfl arrowShape_undistArrow (typed_undistArrow hd A B C)
    ⟨2, fun k hk => ?_⟩ ⟨0, rfl⟩ fun {k k' p p' π π'} hne h h' => ?_
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, -⟩ := undistArrow_apply hs
    cases c <;> decide
  · obtain ⟨c, rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_undistArrow h
    · obtain ⟨c', rfl, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_undistArrow h'
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        rintro ⟨α, β, e⟩
        rw [subst_pairTerm, subst_pairTerm, subst_injTerm, subst_injTerm] at e
        exact hne (congrArg Bool.toNat (injTerm_inj (pairTerm_inj e).2).1)
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The relation of the inverse is the converse of the distribution's, over a signature with a
closed value of each sort** (support; ledger S0.sequent): it relates `pair(u, inl v)` to
`inl(pair(u, v))` and `pair(u, inr w)` to `inr(pair(u, w))`, for closed values, and nothing else.
A pair of its relation is a star's guard and output under a closed substitution, a value of
`A × (B + C)` on the left (`isValue_of_rel`), so the substitution's two values are of `A` and of
the summand; conversely the `c`-th star relates them under #555's
`closedSorted_projArrowCtx`. An equality of relations. -/
theorem arrowRel_undistArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base)
    (x y : Term signature) :
    arrowQuotientRel (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)) undistArrow x y ↔
      distRel S A B C y x := by
  constructor
  · intro h
    have hv := (ArrowQuotientUniversal.isValue_of_rel h).1
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, rfl, rfl⟩ := h
    obtain ⟨c, rfl, rfl⟩ := undistArrow_apply hs
    have hπ : π = pairTerm X (injTerm c (.var 1)) := by
      match p, hp with
      | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
      | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
      | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [undistStar, listStar])
    have ht : t = injTerm c (pairTerm X (.var 1)) := by
      match q, hq with
      | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
      | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
      | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [undistStar, listStar])
    subst hπ ht
    simp only [subst_pairTerm, subst_injTerm] at hv ⊢
    obtain ⟨ha, hb⟩ := InTWith.prod_pairTerm_inv hv
    have hb' := (ArrowQuotientUniversal.inTWith_injTerm_iff c).mp hb
    cases c
    · exact .inl ⟨_, _, ha, hb', rfl, rfl⟩
    · exact .inr ⟨_, _, ha, hb', rfl, rfl⟩
  · have key : ∀ (c : Bool) (u v : Term signature), IsValue S A u → IsValue S (side c B C) v →
        arrowQuotientRel (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)) undistArrow
          (pairTerm u (injTerm c v)) (injTerm c (pairTerm u v)) := fun c u v hu hv =>
      ⟨c.toNat, undistStar c, _, undistArrow_toNat c, undistStar_rayTyped hd A B C c,
        ⟨0, by simp [undistStar, listStar]⟩, ⟨1, by simp [undistStar, listStar]⟩, _, _, rfl, rfl,
        _, ArrowQuotientUniversal.closedSorted_projArrowCtx hu hv,
        by rw [subst_pairTerm, subst_injTerm]; rfl, by rw [subst_injTerm, subst_pairTerm]; rfl⟩
    rintro (⟨u, v, hu, hv, rfl, rfl⟩ | ⟨u, w, hu, hw, rfl, rfl⟩)
    · exact key false u v hu hv
    · exact key true u w hu hw

/-- **Membership: the inverse is a member of `⊢ (A × (B + C))^⊥, (A × B) + (A × C)`, over a
signature with a closed value of each sort** (support; ledger S0.sequent): R_c-shaped
(`rcShaped_undistArrow`) and exhaustive, its relation being total (`exhaustiveAt_iff_arrowRel`,
`distRel_onto`), so a member by IC6 over any signature (`arrowSequent_iff_exhaustiveAt_at`).
Determinacy is neither asked nor used. -/
theorem undistArrow_member (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    arrowSequent (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C))) 0 1
      undistArrow :=
  (arrowSequent_iff_exhaustiveAt_at hd rfl rfl (rcShaped_undistArrow hd A B C)).mpr
    ((exhaustiveAt_iff_arrowRel arrowShape_undistArrow).mpr fun _ hv =>
      let ⟨x, hx⟩ := distRel_onto hv
      ⟨x, (arrowRel_undistArrow hd A B C _ x).mpr hx⟩)

/-- **Determinacy: the inverse is determinate** (support; ledger S0.sequent; B19), at every
location: the variables of each star's output `inj_c(pair(x, y))` are those of its guard
`pair(x, inj_c y)`, `x` and `y`. No choice. -/
theorem determinate_undistArrow {L : Location S} :
    Determinate L (arrowPlacement 0 1) undistArrow := by
  intro k s hs Γ _ x τ j _ hx
  obtain ⟨c, -, rfl⟩ := undistArrow_apply hs
  have hg : (pairTerm X (injTerm c (.var 1))).HasVar x := by
    match j, hx with
    | ⟨0, _⟩, hx =>
        obtain ⟨_, hx⟩ := hx
        exact hx
    | ⟨1, _⟩, hx =>
        obtain ⟨_, hx⟩ := hx
        exact hasVar_pairTerm.mpr ((hasVar_pairTerm.mp (hasVar_injTerm.mp hx)).imp id
          hasVar_injTerm.mpr)
    | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [undistStar, listStar])
  exact ⟨⟨0, by simp [undistStar, listStar]⟩, rootSite 0, _, inputSite_arrow_iff.mpr rfl, rfl, hg⟩

/-- **The inverse is a case-defined arrow, over a signature with a closed value of each sort**
(generated; ledger G1.comp, given S0.*; VIK report l. 184): R_c-shaped and a member
(`rcShaped_undistArrow`, `undistArrow_member`), determinate (`determinate_undistArrow`). -/
theorem caseArrow_undistArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    CaseArrow (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C))) 0 1
      undistArrow :=
  ⟨⟨rcShaped_undistArrow hd A B C, determinate_undistArrow⟩, undistArrow_member hd A B C⟩

/-- **The inverse is a representative at every three sorts, over a signature with a closed value of
each sort** (generated; ledger G1.comp, given S0.*): `UndistAt S`, by `caseArrow_undistArrow`. -/
theorem undist_at (hd : ∀ s, IsValue S s (d s)) : UndistAt S :=
  caseArrow_undistArrow hd

end Inverse

/-- **`inverseArrow`, proved** (generated; ledger G1.comp, given S0.*): R_c-shaped and a member
(`rcShaped_undistArrow`, `undistArrow_member`), determinate apart (`determinate_undistArrow`), so a
representative (`undist_at`), with the converse relation of `distRel` (`arrowRel_undistArrow`). -/
theorem inverseArrow_holds : inverseArrow :=
  fun _ _ hd => ⟨fun A B C => ⟨rcShaped_undistArrow hd A B C, undistArrow_member hd A B C⟩,
    fun _ _ _ => determinate_undistArrow, undist_at hd,
    fun A B C x y => arrowRel_undistArrow hd A B C x y⟩

end ArrowQuotientDistributive

end TranscendentalSyntax.MLL.CaseTyped
