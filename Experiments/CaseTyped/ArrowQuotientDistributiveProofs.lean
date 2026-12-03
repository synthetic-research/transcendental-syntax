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
- *The canonical arrow, by actual constructions.* The cut of `π₂` against `ι_c` in a branch is a
  representative with the relational composite (`branchCut_caseArrow`, Lemma A); a branch
  `⟨π₁, ι_c ∘ π₂⟩` by execution is an R_c-shaped member with the relation
  `pair(a, b) ↦ pair(a, inj_c b)` (`branch_rcShaped_member`, `branchRel_iff`), its determinacy apart
  (`branch_determinate`); so every actual construction is an R_c-shaped member with the relation
  `distRel` (`distributionExecution_rcShaped_member`, `distRel_iff_branches`), its determinacy apart
  (`distributionExecution_determinate`), case-defined (`distributionExecution_caseArrow`); and one
  exists with `HMGU` (`exists_distributionExecution`).
- *On the classes.* The relations of #555's copairing and chosen pairing of classes (`rel_copair`,
  `rel_pair`); the class `dist` has the relation `distRel` (`rel_dist`), and every actual
  construction lies in it, construction by construction (`dist_ofRep`). Together the target
  `canonicalArrow_holds`.
- *The inverse laws.* For a case-defined arrow with the relation `distRel`, every execution of its
  cut against the inverse, and of the inverse's against it, is `≃_c` to the identity star
  (`undist_comp_of_rel`, `comp_undist_of_rel`): Lemma A gives the relational composite, the
  diagonal of the closed values, and D1-b `≃_c`; so for every actual construction
  (`distributionExecution_inverse`). On the classes, `undist ∘ dist = 1` and `dist ∘ undist = 1`
  (`dist_undist`, `undist_dist`), the relation of a class being injective; so `dist` is an
  isomorphism in the owner's category (`isIso_dist`). Together the targets `inverseLaws_holds` and,
  with `HMGU`, `distributive_holds`.
- *No equaliser of the injections `1 → 2`, in this inhabited owner.* The injections are distinct
  classes (`inl_ne_inr`); for every class `e : E → 1`, `ι₁ ∘ e ≠ ι₂ ∘ e`, since `e` relates the
  closed value `d E`, the review's point `1 → E`, to something (`comp_inl_ne_comp_inr`); so the
  injections have no equaliser (`no_equaliser`, written out on the hom-types), no cone from any
  object, the two legs of a cone being the arrow into `1` (`noCone_injections`), and no pullback
  (`not_hasPullback_injections`). Together the target `noEqualiser_holds`. An obstruction in this
  inhabited owner, which motivates a separately admitted family or an extension with an empty type;
  nothing about every category with families.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for typing (Z2 asks
inhabited sorts) and IC6; a sort oracle `O`, for D1-b (`arrowQuotientSeparation_at`); a code of the
sorts `K`, for #555's pairing lemmas and Lemma A (`arrowQuotientLemmaA_at`); Lemma A at the fixed
typing, `hA`, where the targets take it; and the statements that the operations on classes read.
`HMGU` is taken by `exists_distributionExecution`, an existence statement, and by
`distributive_holds` through the category `arrowQuotientCategory`; by no law.

**Source contract.** `CaseTyped.ArrowQuotientDistributive`'s, whose targets these prove: the review
of #555 (6176968952), item 6 (a) and (c); IK's report, l. 88 and l. 333; VIK's report, ll. 184 and
191. The proofs of the inverse follow `CaseTyped.ConstantArrowsAt`'s one-star arrows
(`caseArrow_twoRayStar_at`) and `CaseTyped.Realisation`'s ground split (`rayRef_groundSplit`,
`arrowShape_groundSplit`) for two stars whose guards need not be closed, as
`CaseTyped.Naturals.Presentations`' `cellSplit` does at any signature in the naturals' scope, which
the base may not import. The canonical arrow's are #555's closure lemmas
(`CaseTyped.ArrowQuotientUniversalProofs`: `pairing_rcShaped_member`, `pairing_determinate`,
`copairOf_rcShaped_member`, `copairOf_determinate`, `arrowRel_copairOf`, `pairing_caseArrow`,
`pairings_at`, `pair_ofRep`, `copair_ofRep`), as they stand; the laws read Lemma A and D1-b at the
fixed typing, as #555's β and η do.

**What is not claimed.** What `CaseTyped.ArrowQuotientDistributive` does not state: no exponentials,
no cartesian closure, no initial object, nothing without a closed value of each sort, and nothing
about comprehension, dependent types, identity types or univalence.

**Choices made here.**
- *The inverse's lemmas are written for its two stars*, indexed by the side `c`, and not for a list
  of cells: the general split is `Naturals.cellSplit`'s, out of the base's reach.
- *The typing context of the `c`-th star is #555's `projArrowCtx A (side c B C)`*, `x : A` and
  `y : B` or `y : C`.
- *The branches are indexed by the side `c`*, at the sorts `A × side c B C`, so that one lemma
  serves both; `side false B C` is `B` and `side true B C` is `C` by definition.
- *The existence of an actual construction is shown at the sorts `1`*: the syntax reads no sort,
  and every construction is one at every three sorts.
- *The inverse laws on the classes are proved on the classes' relations*, which are injective by
  D1-b, so that they hold at every proof of `PairingClassesAt`, the chosen pairing being a pairing
  of some representatives only; that the class of every actual construction is `dist` is proved
  construction by construction (`dist_ofRep`), with no relation computed.

**Choice.** By the axiom probe, no `Classical.choice` in the relation's lemmas (`distRel_isValue`,
`distRel_total`, `distRel_onto`, `distRel_functional`, `distRel_injective`,
`distRel_iff_branches`), in the inverse's shape, typing, R_c-shape, relation and determinacy
(`undistArrow_apply`, `undistArrow_toNat`, `rayRef_undistArrow`, `arrowShape_undistArrow`,
`undistStar_rayTyped`, `typed_undistArrow`, `rcShaped_undistArrow`, `arrowRel_undistArrow`,
`determinate_undistArrow`), nor in `branchRel_iff` and `rel_copair`. IC6
(`arrowSequent_iff_exhaustiveAt_at`, so the inverse's membership), D1-b, the mention of
`CompositeExecution` and `PairingExecution`, and #555's other lemmas bring it into the others.

**Ledger** (plan §4). Scope: base. Generated here: `inverseArrow_holds`, `caseArrow_undistArrow`
and `undist_at` (G1.comp, given S0.*); `canonicalArrow_holds`, `distributive_holds` and
`exists_distributionExecution` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`inverseLaws_holds`, `branch_rcShaped_member`, `branch_determinate`,
`distributionExecution_rcShaped_member`, `distributionExecution_determinate`,
`distributionExecution_caseArrow`, `dist_ofRep`, `rel_dist`, `distributionExecution_inverse`,
`dist_undist`, `undist_dist` and `isIso_dist` (G1.comp, given S0.*, S1.syntax and S1.wire; the
statements on classes take the existence of pairings on the classes, not `HMGU`); `inl_ne_inr`
(G1.comp, given S0.* and S1.syntax); `noEqualiser_holds`, `comp_inl_ne_comp_inr`, `no_equaliser`,
`noCone_injections` and `not_hasPullback_injections` (G1.comp, given S0.*, S1.syntax and S1.wire).
Support, proved:
`distRel_isValue`, `distRel_total`, `distRel_onto`, `distRel_functional`, `distRel_injective` and
`distRel_iff_branches` (S0.pres); `undistArrow_apply`, `undistArrow_toNat`, `rayRef_undistArrow`,
`arrowShape_undistArrow`, `rcShaped_undistArrow`, `arrowRel_undistArrow`, `undistArrow_member`,
`determinate_undistArrow` and `branchRel_iff` (S0.sequent); `undistStar_rayTyped` and
`typed_undistArrow` (S0.universe); `rel_copair` (G1.comp, given S0.* and S1.syntax); `rel_pair`,
`branchCut_caseArrow`, `undist_comp_of_rel` and `comp_undist_of_rel` (G1.comp, given S0.*, S1.syntax
and S1.wire). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientDistributive`, for the statements; and
`CaseTyped.ArrowQuotientUniversalProofs`, for #555's lemmas (`isValue_of_rel`, `projArrowCtx`,
`closedSorted_projArrowCtx`, `side`, `inTWith_injTerm_iff`, `caseArrow_projArrow`,
`arrowRel_projArrow`, `caseArrow_injArrow`, `arrowRel_injArrow`, `arrowRel_copairOf`,
`copairOf_rcShaped_member`, `copairOf_determinate`, `copair_ofRep`, `pairing_rcShaped_member`,
`pairing_determinate`, `pairing_caseArrow`, `pairings_at`, `pair_ofRep`), and through it the owner
(`CaseTyped.ArrowQuotientProofs`: `arrowQuotientLemmaA_at`, `arrowQuotientSeparation_at`,
`arrowQuotientIdentity_at`, `arrowQuotientExecutions_at`, `arrowQuotientUnits_at`,
`arrowQuotientAssoc_at`, `arrowQuotientClassLaws_at`, `arrowQuotientRel_idArrow`, and
`ArrowQuotientHom`'s `comp_ofRep`, `rel_comp`, `rel_id` and `rel_injective`), the one-star typing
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

/-! ## The canonical arrow, by actual constructions

A branch `⟨π₁, ι_c ∘ π₂⟩` by execution is an R_c-shaped member with the relation
`pair(a, b) ↦ pair(a, inj_c b)`, its determinacy apart, by Lemma A on the cut of `π₂` against `ι_c`
and #555's pairing closure; the copairing of the two branches is then an R_c-shaped member with
the relation `distRel`, by #555's copairing closure, its determinacy apart. -/

section Canonical

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The relation `⟨R_{π₁}, R_{ι_c} ∘ R_{π₂}⟩` on `A × B` or `A × C`, computed** (support; ledger
S0.sequent): the pairs `(pair(a, b), y)` with an `e₁` that `π₁` gives and an `e₂` that `ι_c` gives
from what `π₂` gives, `y = pair(e₁, e₂)`, are those with `y = pair(a, inj_c b)`, for closed values
`a` of `A` and `b` of the summand (#555's `arrowRel_projArrow`, `arrowRel_injArrow`). An equality
of relations. -/
theorem branchRel_iff (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) (c : Bool)
    (u y : Term signature) :
    (∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
        arrowQuotientRel (.prod A (side c B C)) A (projArrow false) u e₁ ∧
        ∃ m, arrowQuotientRel (.prod A (side c B C)) (side c B C) (projArrow true) u m ∧
          arrowQuotientRel (side c B C) (.sum B C) (injArrow c) m e₂) ↔
      ∃ a b, u = pairTerm a b ∧ IsValue S A a ∧ IsValue S (side c B C) b ∧
        y = pairTerm a (injTerm c b) := by
  constructor
  · rintro ⟨e₁, e₂, rfl, h₁, m, h₂, h₃⟩
    obtain ⟨a, b, rfl, ha, hb, rfl⟩ :=
      (ArrowQuotientUniversal.arrowRel_projArrow hd false A (side c B C) _ _).mp h₁
    obtain ⟨a', b', e, -, -, rfl⟩ :=
      (ArrowQuotientUniversal.arrowRel_projArrow hd true A (side c B C) _ _).mp h₂
    obtain ⟨rfl, rfl⟩ := pairTerm_inj e
    obtain ⟨-, rfl⟩ := (ArrowQuotientUniversal.arrowRel_injArrow hd c B C _ _).mp h₃
    exact ⟨_, _, rfl, ha, hb, rfl⟩
  · rintro ⟨a, b, rfl, ha, hb, rfl⟩
    exact ⟨a, injTerm c b, rfl,
      (ArrowQuotientUniversal.arrowRel_projArrow hd false A (side c B C) _ _).mpr
        ⟨a, b, rfl, ha, hb, rfl⟩,
      b, (ArrowQuotientUniversal.arrowRel_projArrow hd true A (side c B C) _ _).mpr
        ⟨a, b, rfl, ha, hb, rfl⟩,
      (ArrowQuotientUniversal.arrowRel_injArrow hd c B C _ _).mpr ⟨hb, rfl⟩⟩

/-- **The distribution's relation, branch by branch** (support; ledger S0.pres): `distRel` is the
copairing of the branches' relations `pair(a, b) ↦ pair(a, inj_c b)`, under `inl` and under `inr`.
An equality of relations. No choice. -/
theorem distRel_iff_branches {A B C : CaseSort S.Base} (x y : Term signature) :
    distRel S A B C x y ↔
      (∃ u, x = inlTerm u ∧ ∃ a b, u = pairTerm a b ∧ IsValue S A a ∧
        IsValue S (side false B C) b ∧ y = pairTerm a (injTerm false b)) ∨
      (∃ u, x = inrTerm u ∧ ∃ a b, u = pairTerm a b ∧ IsValue S A a ∧
        IsValue S (side true B C) b ∧ y = pairTerm a (injTerm true b)) := by
  constructor
  · rintro (⟨u, v, hu, hv, rfl, rfl⟩ | ⟨u, w, hu, hw, rfl, rfl⟩)
    · exact .inl ⟨_, rfl, u, v, rfl, hu, hv, rfl⟩
    · exact .inr ⟨_, rfl, u, w, rfl, hu, hw, rfl⟩
  · rintro (⟨_, rfl, a, b, rfl, ha, hb, rfl⟩ | ⟨_, rfl, a, b, rfl, ha, hb, rfl⟩)
    · exact .inl ⟨a, b, ha, hb, rfl, rfl⟩
    · exact .inr ⟨a, b, ha, hb, rfl, rfl⟩

/-- **The cut of `π₂` against `ι_c` in a branch is a representative, with the relational composite,
over a signature with a sort oracle, a code of its sorts and a closed value of each sort**
(support; ledger G1.comp, given S0.*, S1.syntax and S1.wire): Lemma A at the fixed typing
(`arrowQuotientLemmaA_at`), `π₂` and `ι_c` being representatives (#555's `caseArrow_projArrow`,
`caseArrow_injArrow`). -/
theorem branchCut_caseArrow (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (A B C : CaseSort S.Base) {c : Bool} {E : RawConstellation signature}
    (hE : CompositeExecution 1 (projArrow true) (injArrow c) E) :
    CaseArrow (arrowQuotientTyping (.prod A (side c B C)) (.sum B C)) 0 1 E ∧
      ∀ u e, arrowQuotientRel (.prod A (side c B C)) (.sum B C) E u e ↔
        ∃ m, arrowQuotientRel (.prod A (side c B C)) (side c B C) (projArrow true) u m ∧
          arrowQuotientRel (side c B C) (.sum B C) (injArrow c) m e :=
  arrowQuotientLemmaA_at O K hd (.prod A (side c B C)) (side c B C) (.sum B C)
    ⟨_, ArrowQuotientUniversal.caseArrow_projArrow hd true A (side c B C)⟩
    ⟨_, ArrowQuotientUniversal.caseArrow_injArrow hd c B C⟩ E hE

/-- **Typing, membership and relation: a branch `⟨π₁, ι_c ∘ π₂⟩` by execution is an R_c-shaped
member of `⊢ (A × B)^⊥, A × (B + C)`, or of `⊢ (A × C)^⊥, A × (B + C)`, over a signature with a sort
oracle, a code of its sorts and a closed value of each sort** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire): #555's pairing closure (`pairing_rcShaped_member`), its operands
`π₁` and the cut of `π₂` against `ι_c` (`branchCut_caseArrow`) being R_c-shaped members; its
relation `pair(a, b) ↦ pair(a, inj_c b)` (`branchRel_iff`). Determinacy is neither asked nor
given. -/
theorem branch_rcShaped_member (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (A B C : CaseSort S.Base) {c : Bool} {P : RawConstellation signature}
    (hP : BranchExecution c P) :
    RcShaped (arrowQuotientTyping (.prod A (side c B C)) (.prod A (.sum B C))) (arrowPlacement 0 1)
        P ∧
      arrowSequent (arrowQuotientTyping (.prod A (side c B C)) (.prod A (.sum B C))) 0 1 P ∧
      ∀ u y, arrowQuotientRel (.prod A (side c B C)) (.prod A (.sum B C)) P u y ↔
        ∃ a b, u = pairTerm a b ∧ IsValue S A a ∧ IsValue S (side c B C) b ∧
          y = pairTerm a (injTerm c b) := by
  obtain ⟨E, hE, hPE⟩ := hP
  obtain ⟨hEc, hErel⟩ := branchCut_caseArrow O K hd A B C hE
  have hπ₁ : CaseArrow (arrowQuotientTyping (.prod A (side c B C)) A) 0 1 (projArrow false) :=
    ArrowQuotientUniversal.caseArrow_projArrow hd false A (side c B C)
  obtain ⟨hs, hm, hrel⟩ := ArrowQuotientUniversal.pairing_rcShaped_member O K hd
    hπ₁.1.toRcShaped hπ₁.2 hEc.1.toRcShaped hEc.2 hPE
  refine ⟨hs, hm, fun u y => (hrel u y).trans (Iff.trans ?_ (branchRel_iff hd A B C c u y))⟩
  exact exists_congr fun e₁ => exists_congr fun e₂ => and_congr_right fun _ =>
    and_congr Iff.rfl (hErel u e₂)

/-- **Determinacy: a branch by execution is determinate, over such a signature** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire): #555's `pairing_determinate`, `π₁` and the cut of
`π₂` against `ι_c` being case-defined (`branchCut_caseArrow`). -/
theorem branch_determinate (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (A B C : CaseSort S.Base) {c : Bool} {P : RawConstellation signature}
    (hP : BranchExecution c P) :
    Determinate (arrowLocation (arrowQuotientTyping (.prod A (side c B C))
      (.prod A (.sum B C))) 0 1) (arrowPlacement 0 1) P := by
  obtain ⟨E, hE, hPE⟩ := hP
  exact ArrowQuotientUniversal.pairing_determinate O K hd
    (ArrowQuotientUniversal.caseArrow_projArrow hd false A (side c B C))
    (branchCut_caseArrow O K hd A B C hE).1 hPE

/-- **Typing, membership and relation: every actual construction of the canonical arrow is an
R_c-shaped member of `⊢ ((A × B) + (A × C))^⊥, A × (B + C)`, with the relation `distRel`, over a
signature with a sort oracle, a code of its sorts and a closed value of each sort** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; IK report l. 333): #555's copairing closure
(`copairOf_rcShaped_member`), its two branches being R_c-shaped members
(`branch_rcShaped_member`); its relation the copairing of theirs (`arrowRel_copairOf`), which is
`distRel` (`distRel_iff_branches`). Determinacy is neither asked nor given. -/
theorem distributionExecution_rcShaped_member (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) {F : RawConstellation signature}
    (hF : DistributionExecution F) :
    RcShaped (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
        (arrowPlacement 0 1) F ∧
      arrowSequent (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1 F ∧
      ∀ x y, arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) F x y ↔
        distRel S A B C x y := by
  obtain ⟨P₀, P₁, h₀, h₁, hcop⟩ := hF
  obtain ⟨hs₀, hm₀, hr₀⟩ := branch_rcShaped_member O K hd A B C h₀
  obtain ⟨hs₁, hm₁, hr₁⟩ := branch_rcShaped_member O K hd A B C h₁
  obtain ⟨hs, hm⟩ := ArrowQuotientUniversal.copairOf_rcShaped_member hd hs₀ hm₀ hs₁ hm₁ hcop
  refine ⟨hs, hm, fun x y => (ArrowQuotientUniversal.arrowRel_copairOf
    (perStarArrow_of_rcShaped rfl hs₀) (perStarArrow_of_rcShaped rfl hs₁) hcop x y).trans ?_⟩
  rw [distRel_iff_branches]
  exact or_congr (exists_congr fun u => and_congr_right fun _ => hr₀ u y)
    (exists_congr fun u => and_congr_right fun _ => hr₁ u y)

/-- **Determinacy: every actual construction of the canonical arrow is determinate, over such a
signature** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): #555's
`copairOf_determinate`, its two branches being determinate (`branch_determinate`). -/
theorem distributionExecution_determinate (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) {F : RawConstellation signature}
    (hF : DistributionExecution F) :
    Determinate (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
      (.prod A (.sum B C))) 0 1) (arrowPlacement 0 1) F := by
  obtain ⟨P₀, P₁, h₀, h₁, hcop⟩ := hF
  exact ArrowQuotientUniversal.copairOf_determinate (branch_rcShaped_member O K hd A B C h₀).1
    (branch_rcShaped_member O K hd A B C h₁).1 hcop (branch_determinate O K hd A B C h₀)
    (branch_determinate O K hd A B C h₁)

/-- **Every actual construction of the canonical arrow is a case-defined arrow
`(A × B) + (A × C) → A × (B + C)`, with the relation `distRel`, over such a signature** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): `distributionExecution_rcShaped_member` and
`distributionExecution_determinate`. -/
theorem distributionExecution_caseArrow (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) {F : RawConstellation signature}
    (hF : DistributionExecution F) :
    CaseArrow (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1 F ∧
      ∀ x y, arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) F x y ↔
        distRel S A B C x y :=
  let h := distributionExecution_rcShaped_member O K hd A B C hF
  ⟨⟨⟨h.1, distributionExecution_determinate O K hd A B C hF⟩, h.2.1⟩, h.2.2⟩

/-- **An actual construction of the canonical arrow exists, with principal unifiers, over a
signature with a sort oracle, a code of its sorts and a closed value of each sort** (generated;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU): the cuts of `π₂` against `ι₁` and `ι₂`
have executions (`arrowQuotientExecutions_at`), which are representatives by Lemma A; their pairing
executions with `π₁` exist (#555's `pairings_at`); the copairing is written out
(`copairOf_copairing`). `HMGU` enters here only. The syntax reads no sort: the representatives are
taken at `1`, and the construction is one at every three sorts (`distributionExecution_caseArrow`).
-/
theorem exists_distributionExecution (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) : ∃ F, DistributionExecution F := by
  have hbranch : ∀ c : Bool, ∃ P, BranchExecution c P := fun c => by
    obtain ⟨E, hE⟩ := arrowQuotientExecutions_at (S := S) hMGU (.prod .one (side c .one .one))
      (side c .one .one) (.sum .one .one)
      ⟨_, ArrowQuotientUniversal.caseArrow_projArrow hd true .one (side c .one .one)⟩
      ⟨_, ArrowQuotientUniversal.caseArrow_injArrow hd c .one .one⟩
    obtain ⟨P, hP⟩ := ArrowQuotientUniversal.pairings_at hMGU O K hd
      (.prod .one (side c .one .one)) .one (.sum .one .one)
      ⟨_, ArrowQuotientUniversal.caseArrow_projArrow hd false .one (side c .one .one)⟩
      ⟨E, (branchCut_caseArrow O K hd .one .one .one hE).1⟩
    exact ⟨P, E, hE, hP⟩
  obtain ⟨P₀, h₀⟩ := hbranch false
  obtain ⟨P₁, h₁⟩ := hbranch true
  exact ⟨_, P₀, P₁, h₀, h₁, copairOf_copairing (rootSite 0) P₀ P₁⟩

end Canonical

/-! ## The canonical arrow on the classes

The relation of #555's copairing and pairing on the classes; the class `dist` is that of every
actual construction, and its relation is `distRel`. -/

section Classes

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The relation of a copairing of classes** (support; ledger G1.comp, given S0.* and S1.syntax):
where Result S holds, the relation of #555's `copair p q` relates `inl u` to what `p` relates `u`
to, `inr u` to what `q` relates `u` to, and nothing else: #555's `arrowRel_copairOf` on the
written-out copairing of two representatives. An equality of relations. -/
theorem rel_copair (hs : arrowQuotientSeparationAt S) (hk : CopairingsAt S)
    (hkc : CopairCongrAt S) {A B C : CaseSort S.Base} (p : ArrowQuotientHom B A)
    (q : ArrowQuotientHom C A) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.copair hk hkc p q) x y ↔
      (∃ u, x = inlTerm u ∧ ArrowQuotientHom.rel hs p u y) ∨
        (∃ u, x = inrTerm u ∧ ArrowQuotientHom.rel hs q u y) :=
  Quotient.inductionOn₂ p q fun f g =>
    ArrowQuotientUniversal.arrowRel_copairOf (perStarArrow_of_rcShaped rfl f.2.1.toRcShaped)
      (perStarArrow_of_rcShaped rfl g.2.1.toRcShaped) (copairOf_copairing (rootSite 0) f.1 g.1) x y

/-- **The relation of the chosen pairing of classes, over a signature with a sort oracle, a code of
its sorts and a closed value of each sort** (support; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): where Result S holds, the relation of #555's `pair p q` relates `x` to `pair(e₁, e₂)`
exactly when `p` relates `x` to `e₁` and `q` relates `x` to `e₂`: the chosen pairing is a pairing
execution of representatives of `p` and `q` (`PairingClassesAt`), whose relation #555's
`pairing_caseArrow` gives. An equality of relations. -/
theorem rel_pair (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hs : arrowQuotientSeparationAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    {A B C : CaseSort S.Base} (p : ArrowQuotientHom A B) (q : ArrowQuotientHom A C)
    (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.pair hpc hpk p q) x y ↔
      ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧ ArrowQuotientHom.rel hs p x e₁ ∧
        ArrowQuotientHom.rel hs q x e₂ := by
  obtain ⟨f, g, hfp, hgq, hP⟩ := Classical.choose_spec (hpc A B C p q)
  refine ((ArrowQuotientUniversal.pairing_caseArrow O K hd f.2 g.2 hP).2 x y).trans ?_
  rw [← hfp, ← hgq]
  rfl

/-- **The relation of the canonical arrow's class is `distRel`, over a signature with a sort
oracle, a code of its sorts and a closed value of each sort** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the existence of pairings on the classes is a hypothesis, not `HMGU`):
at every proof of the statements that `dist` reads, its relation is the copairing (`rel_copair`) of
the chosen pairings' (`rel_pair`), whose second components are composites of classes, related by
Lemma A on the chosen execution (`ArrowQuotientHom.rel_comp`); so it is `distRel`
(`branchRel_iff`, `distRel_iff_branches`). An equality of relations. -/
theorem rel_dist (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hs : arrowQuotientSeparationAt S) (hj : InjectionsAt S) (hk : CopairingsAt S)
    (hkc : CopairCongrAt S) (hπ : ProjectionsAt S) (hpc : PairingClassesAt S)
    (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (dist hj hk hkc hπ hpc hpk hex hA hc A B C) x y ↔
      distRel S A B C x y := by
  have hbr : ∀ (c : Bool) (ι : ArrowQuotientHom (side c B C) (.sum B C)),
      (∀ m e, ArrowQuotientHom.rel hs ι m e ↔
        arrowQuotientRel (side c B C) (.sum B C) (injArrow c) m e) →
      ∀ u y, ArrowQuotientHom.rel hs (ArrowQuotientUniversal.pair hpc hpk
          (ArrowQuotientUniversal.fst hπ A (side c B C))
          (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ A (side c B C)) ι)) u y ↔
        ∃ a b, u = pairTerm a b ∧ IsValue S A a ∧ IsValue S (side c B C) b ∧
          y = pairTerm a (injTerm c b) := by
    intro c ι hι u y
    rw [rel_pair O K hd hs hpc hpk]
    refine Iff.trans ?_ (branchRel_iff hd A B C c u y)
    refine exists_congr fun e₁ => exists_congr fun e₂ => and_congr_right fun _ =>
      and_congr Iff.rfl ?_
    rw [ArrowQuotientHom.rel_comp hs hex hA hc]
    exact exists_congr fun m => and_congr Iff.rfl (hι m e₂)
  unfold dist
  rw [rel_copair hs hk hkc, distRel_iff_branches]
  exact or_congr
    (exists_congr fun u => and_congr_right fun _ =>
      hbr false (ArrowQuotientUniversal.inl hj B C) (fun _ _ => Iff.rfl) u y)
    (exists_congr fun u => and_congr_right fun _ =>
      hbr true (ArrowQuotientUniversal.inr hj B C) (fun _ _ => Iff.rfl) u y)

/-- **Every actual construction computes the class `dist`, over a signature with a sort oracle, a
code of its sorts and a closed value of each sort** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): at every proof of the statements that `dist` reads, for every actual
construction that is a representative, the class of each of its cuts of `π₂` against an injection
is the composite class (`ArrowQuotientHom.comp_ofRep`), the class of each of its pairing executions
the chosen pairing (#555's `pair_ofRep`), and its own class the copairing (#555's `copair_ofRep`).
An equality of classes, construction by construction, with no relation computed. -/
theorem dist_ofRep (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
    (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base)
    (F : ArrowQuotientRep (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
    (hF : DistributionExecution F.1) :
    dist hj hk hkc hπ hpc hpk hex hA hc A B C = ArrowQuotientHom.ofRep F := by
  obtain ⟨P₀, P₁, ⟨E₀, hE₀, hP₀⟩, ⟨E₁, hE₁, hP₁⟩, hcop⟩ := hF
  have hE₀c := (hA (.prod A B) B (.sum B C) ⟨projArrow true, (hπ A B).2⟩
    ⟨injArrow false, (hj B C).1⟩ E₀ hE₀).1
  have hE₁c := (hA (.prod A C) C (.sum B C) ⟨projArrow true, (hπ A C).2⟩
    ⟨injArrow true, (hj B C).2⟩ E₁ hE₁).1
  have h₀ : ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ A B)
      (ArrowQuotientUniversal.inl hj B C) = ArrowQuotientHom.ofRep ⟨E₀, hE₀c⟩ :=
    ArrowQuotientHom.comp_ofRep hex hA hc ⟨projArrow true, (hπ A B).2⟩ ⟨injArrow false, (hj B C).1⟩
      hE₀
  have h₁ : ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ A C)
      (ArrowQuotientUniversal.inr hj B C) = ArrowQuotientHom.ofRep ⟨E₁, hE₁c⟩ :=
    ArrowQuotientHom.comp_ofRep hex hA hc ⟨projArrow true, (hπ A C).2⟩ ⟨injArrow true, (hj B C).2⟩
      hE₁
  have g₀ : ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientUniversal.fst hπ A B)
      (ArrowQuotientHom.ofRep ⟨E₀, hE₀c⟩) =
        ArrowQuotientHom.ofRep ⟨P₀, hpk _ _ _ ⟨projArrow false, (hπ A B).1⟩ ⟨E₀, hE₀c⟩ P₀ hP₀⟩ :=
    ArrowQuotientUniversal.pair_ofRep hpc hpk O K hd ⟨projArrow false, (hπ A B).1⟩ ⟨E₀, hE₀c⟩ hP₀
  have g₁ : ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientUniversal.fst hπ A C)
      (ArrowQuotientHom.ofRep ⟨E₁, hE₁c⟩) =
        ArrowQuotientHom.ofRep ⟨P₁, hpk _ _ _ ⟨projArrow false, (hπ A C).1⟩ ⟨E₁, hE₁c⟩ P₁ hP₁⟩ :=
    ArrowQuotientUniversal.pair_ofRep hpc hpk O K hd ⟨projArrow false, (hπ A C).1⟩ ⟨E₁, hE₁c⟩ hP₁
  unfold dist
  rw [h₀, h₁, g₀, g₁]
  exact ArrowQuotientUniversal.copair_ofRep hk hkc _ _ hcop

end Classes

/-! ## The inverse laws

Through actual cuts: Lemma A gives every execution of either cut its relation, the composite of
`distRel` and its converse, which is the diagonal of the closed values since `distRel` is a
bijection of them; D1-b at the fixed typing (`arrowQuotientSeparation_at`) makes the execution
`≃_c` to the identity star. On the classes: the same composite, read on the classes' relations,
which are injective. Not inferred from the universal properties. -/

section Laws

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **`undist ∘ F ≃_c 1`, for every actual cut, for a case-defined `F` with the relation `distRel`,
over a signature with a sort oracle and a closed value of each sort, given Lemma A** (support;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): every execution of the wired cut of `F` against
the inverse is a representative with the relation `R_undist ∘ distRel` (Lemma A), the diagonal of
the closed values of `(A × B) + (A × C)` (`distRel_injective`, `distRel_total`), which is the
identity star's (`arrowQuotientRel_idArrow`); D1-b gives `≃_c`. No `HMGU`: the execution is
supplied. -/
theorem undist_comp_of_rel (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hA : arrowQuotientLemmaAAt S) {A B C : CaseSort S.Base} {F E : RawConstellation signature}
    (hF : CaseArrow (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1 F)
    (hFrel : ∀ x y, arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) F x y ↔
      distRel S A B C x y)
    (hE : CompositeExecution 1 F undistArrow E) :
    EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
      (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow := by
  obtain ⟨hEc, hErel⟩ := hA _ _ _ ⟨F, hF⟩ ⟨undistArrow, caseArrow_undistArrow hd A B C⟩ E hE
  refine (arrowQuotientSeparation_at O _ _ ⟨E, hEc⟩
    ⟨_, arrowQuotientIdentity_at hd (.sum (.prod A B) (.prod A C))⟩).mpr fun x z => ?_
  rw [hErel, arrowQuotientRel_idArrow]
  constructor
  · rintro ⟨y, h₁, h₂⟩
    have h₁' := (hFrel x y).mp h₁
    exact ⟨distRel_injective h₁' ((arrowRel_undistArrow hd A B C y z).mp h₂),
      (distRel_isValue h₁').1⟩
  · rintro ⟨rfl, hx⟩
    obtain ⟨y, hy⟩ := distRel_total hx
    exact ⟨y, (hFrel x y).mpr hy, (arrowRel_undistArrow hd A B C y x).mpr hy⟩

/-- **`F ∘ undist ≃_c 1`, for every actual cut, for a case-defined `F` with the relation `distRel`,
over a signature with a sort oracle and a closed value of each sort, given Lemma A** (support;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): every execution of the wired cut of the inverse
against `F` has the relation `distRel ∘ R_undist` (Lemma A), the diagonal of the closed values of
`A × (B + C)` (`distRel_functional`, `distRel_onto`); D1-b gives `≃_c`. No `HMGU`. -/
theorem comp_undist_of_rel (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hA : arrowQuotientLemmaAAt S) {A B C : CaseSort S.Base} {F E : RawConstellation signature}
    (hF : CaseArrow (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1 F)
    (hFrel : ∀ x y, arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) F x y ↔
      distRel S A B C x y)
    (hE : CompositeExecution 1 undistArrow F E) :
    EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C)) (.prod A (.sum B C))) 0 1) E
      Fixtures.idArrow := by
  obtain ⟨hEc, hErel⟩ := hA _ _ _ ⟨undistArrow, caseArrow_undistArrow hd A B C⟩ ⟨F, hF⟩ E hE
  refine (arrowQuotientSeparation_at O _ _ ⟨E, hEc⟩
    ⟨_, arrowQuotientIdentity_at hd (.prod A (.sum B C))⟩).mpr fun y z => ?_
  rw [hErel, arrowQuotientRel_idArrow]
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h₁' := (arrowRel_undistArrow hd A B C y x).mp h₁
    exact ⟨distRel_functional h₁' ((hFrel x z).mp h₂), (distRel_isValue h₁').2⟩
  · rintro ⟨rfl, hy⟩
    obtain ⟨x, hx⟩ := distRel_onto hy
    exact ⟨x, (arrowRel_undistArrow hd A B C y x).mpr hx, (hFrel x y).mpr hx⟩

/-- **`undist ∘ F ≃_c 1` and `F ∘ undist ≃_c 1`, for every actual construction `F` of the canonical
arrow and every actual cut, over a signature with a sort oracle, a code of its sorts and a closed
value of each sort, given Lemma A** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire;
VIK report l. 191, "both composites equal the identity exactly"): an actual construction is
case-defined with the relation `distRel` (`distributionExecution_caseArrow`), so
`undist_comp_of_rel` and `comp_undist_of_rel`. No `HMGU`: the executions are supplied. -/
theorem distributionExecution_inverse (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hA : arrowQuotientLemmaAAt S) (A B C : CaseSort S.Base)
    {F E : RawConstellation signature} (hF : DistributionExecution F) :
    (CompositeExecution 1 F undistArrow E →
        EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
          (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow) ∧
      (CompositeExecution 1 undistArrow F E →
        EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C)) (.prod A (.sum B C))) 0 1)
          E Fixtures.idArrow) :=
  have h := distributionExecution_caseArrow O K hd A B C hF
  ⟨undist_comp_of_rel O hd hA h.1 h.2, comp_undist_of_rel O hd hA h.1 h.2⟩

variable (hu : UndistAt S) (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
  (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
  (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)

/-- **`undist ∘ dist = 1`, as an equation of classes, through the owner's composition** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the existence of pairings on the classes is a
hypothesis, not `HMGU`): at every proof of the statements that the operations read, over a signature
with a sort oracle, a code of its sorts and a closed value of each sort, the composite's relation
is `R_undist ∘ distRel` (`ArrowQuotientHom.rel_comp`, Lemma A on the chosen execution; `rel_dist`),
the diagonal, which is the identity class's (`ArrowQuotientHom.rel_id`); the relation of a class is
injective (`ArrowQuotientHom.rel_injective`, D1-b). -/
theorem dist_undist (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientHom.comp hex hA hc (dist hj hk hkc hπ hpc hpk hex hA hc A B C) (undist hu A B C) =
      ArrowQuotientHom.id hι (.sum (.prod A B) (.prod A C)) := by
  have hs := arrowQuotientSeparation_at O
  refine ArrowQuotientHom.rel_injective hs (funext fun x => funext fun z => propext ?_)
  rw [ArrowQuotientHom.rel_comp hs hex hA hc, ArrowQuotientHom.rel_id hs hι]
  constructor
  · rintro ⟨y, h₁, h₂⟩
    have h₁' := (rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x y).mp h₁
    exact ⟨distRel_injective h₁' ((arrowRel_undistArrow hd A B C y z).mp h₂),
      (distRel_isValue h₁').1⟩
  · rintro ⟨rfl, hx⟩
    obtain ⟨y, hy⟩ := distRel_total hx
    exact ⟨y, (rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x y).mpr hy,
      (arrowRel_undistArrow hd A B C y x).mpr hy⟩

/-- **`dist ∘ undist = 1`, as an equation of classes, through the owner's composition** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): as `dist_undist`, the composite's
relation being `distRel ∘ R_undist`, the diagonal of the closed values of `A × (B + C)`. -/
theorem undist_dist (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientHom.comp hex hA hc (undist hu A B C) (dist hj hk hkc hπ hpc hpk hex hA hc A B C) =
      ArrowQuotientHom.id hι (.prod A (.sum B C)) := by
  have hs := arrowQuotientSeparation_at O
  refine ArrowQuotientHom.rel_injective hs (funext fun y => funext fun z => propext ?_)
  rw [ArrowQuotientHom.rel_comp hs hex hA hc, ArrowQuotientHom.rel_id hs hι]
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h₁' := (arrowRel_undistArrow hd A B C y x).mp h₁
    exact ⟨distRel_functional h₁'
      ((rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x z).mp h₂),
      (distRel_isValue h₁').2⟩
  · rintro ⟨rfl, hy⟩
    obtain ⟨x, hx⟩ := distRel_onto hy
    exact ⟨x, (arrowRel_undistArrow hd A B C y x).mpr hx,
      (rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x y).mpr hx⟩

omit hu in
/-- **The canonical arrow is an isomorphism in the owner's category** (generated; ledger G1.comp,
given S0.*, S1.syntax and S1.wire): at every proof of the category's hypotheses, with
inverse the class of the written-out inverse (`undist_at`), by `undist_dist` and `dist_undist`;
`LocalisedStellar.CategoryData`'s `comp g f` is `g ∘ f`, the owner's composition with `f` first. -/
theorem isIso_dist (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (A B C : CaseSort S.Base) :
    (arrowQuotientCategoryOf hι hex hA hc hl).IsIso (dist hj hk hkc hπ hpc hpk hex hA hc A B C) :=
  ⟨undist (undist_at hd) A B C, undist_dist (undist_at hd) hj hk hkc hπ hpc hpk hex hA hc O K hd hι
      A B C, dist_undist (undist_at hd) hj hk hkc hπ hpc hpk hex hA hc O K hd hι A B C⟩

end Laws

/-- **`canonicalArrow`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): existence under `HMGU` (`exists_distributionExecution`); typing, membership and relation
(`distributionExecution_rcShaped_member`); determinacy (`distributionExecution_determinate`); the
class of every actual construction (`dist_ofRep`); and the relation of the class (`rel_dist`). -/
theorem canonicalArrow_holds : canonicalArrow :=
  fun _ => ⟨fun hMGU O K _ hd => exists_distributionExecution hMGU O K hd,
    fun O K _ hd => ⟨fun A B C _ hF => distributionExecution_rcShaped_member O K hd A B C hF,
      fun A B C _ hF => distributionExecution_determinate O K hd A B C hF,
      fun hj hk hkc hπ hpc hpk hex hA hc A B C F hF =>
        dist_ofRep O K hd hj hk hkc hπ hpc hpk hex hA hc A B C F hF,
      fun hs hj hk hkc hπ hpc hpk hex hA hc A B C x y =>
        rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x y⟩⟩

/-- **`inverseLaws`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
through actual cuts (`distributionExecution_inverse`); on the classes (`dist_undist`,
`undist_dist`); and in the owner's category (`isIso_dist`). -/
theorem inverseLaws_holds : inverseLaws :=
  fun _ O K _ hd hA => ⟨fun A B C _ _ hF => distributionExecution_inverse O K hd hA A B C hF,
    fun hu hι hj hk hkc hπ hpc hpk hex hc A B C =>
      ⟨dist_undist hu hj hk hkc hπ hpc hpk hex hA hc O K hd hι A B C,
        undist_dist hu hj hk hkc hπ hpc hpk hex hA hc O K hd hι A B C⟩,
    fun hj hk hkc hπ hpc hpk hι hex hc hl A B C =>
      isIso_dist hj hk hkc hπ hpc hpk hex hA hc O K hd hι hl A B C⟩

/-- **`distributive`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): `arrowQuotientCategory O K hd hMGU` is `arrowQuotientCategoryOf` at the owner's proofs, at
which `isIso_dist` holds. `HMGU` gives the existence of composites, and nothing else of it is used
here. -/
theorem distributive_holds : distributive :=
  fun _ O K _ hd _ hj hk hkc hπ hpc hpk hex hA hc A B C =>
    isIso_dist hj hk hkc hπ hpc hpk hex hA hc O K hd (arrowQuotientIdentity_at hd)
      (arrowQuotientClassLaws_at _ hex hA hc (arrowQuotientUnits_at O K hd)
        (arrowQuotientAssoc_at O K hd)) A B C

/-! ## No equaliser of the injections `1 → 2`

The review of #555's hand argument (item 6 (c)): `e : E → 1` is the terminal arrow, and a closed
value of `E` gives a point `1 → E`, so `ι₁ ∘ e` and `ι₂ ∘ e` differ as `ι₁` and `ι₂` do. Read on the
relations: `e` relates the closed value `d E` to `⋆` (IC6), so `ι₁ ∘ e` relates it to `inl ⋆` and
`ι₂ ∘ e` only to an `inr`. An obstruction in this inhabited owner, and nothing about every
category with families. -/

section Obstruction

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The injections `ι₁, ι₂ : 1 → 2` are distinct classes, over a signature with a sort oracle and
a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax; the review of
#555, 6176968952, item 6 (c), "the two injections i0,i1:1→2 are distinct"): `≃_c` representatives
have one relation (D1-b, `arrowQuotientSeparation_at`), and `ι₁` relates `⋆` to `inl ⋆`, which
`ι₂` does not (#555's `arrowRel_injArrow`, `inlTerm_ne_inrTerm`). An inequality of classes. No
`HMGU`: no composite enters. -/
theorem inl_ne_inr (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) (hj : InjectionsAt S) :
    ArrowQuotientUniversal.inl hj .one .one ≠ ArrowQuotientUniversal.inr hj .one .one := by
  intro h
  have hr := (arrowQuotientSeparation_at O .one (.sum .one .one) ⟨_, (hj .one .one).1⟩
    ⟨_, (hj .one .one).2⟩).mp (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp h)
  obtain ⟨-, he⟩ := (ArrowQuotientUniversal.arrowRel_injArrow hd true .one .one _ _).mp
    ((hr unitTerm (inlTerm unitTerm)).mp
      ((ArrowQuotientUniversal.arrowRel_injArrow hd false .one .one _ _).mpr ⟨.unit, rfl⟩))
  exact inlTerm_ne_inrTerm he

/-- **No arrow into `1` equalises the injections: `ι₁ ∘ e ≠ ι₂ ∘ e` for every class `e : E → 1`,
over a signature with a sort oracle and a closed value of each sort** (generated; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; the review of #555, 6176968952, item 6 (c), "hence i0∘e≠i1∘e
since a closed value supplies a point 1→E"): at every proof of the statements that composition
reads, `e` relates the closed value `d E` to some `y` (#555's `rel_total`, IC6), so `ι₁ ∘ e`
relates `d E` to `inl y` (`ArrowQuotientHom.rel_comp`, Lemma A on the chosen execution), while
every pair of `ι₂ ∘ e` has an `inr` on the right. The relation of a class being well defined
(D1-b), the two classes differ. The closed value `d E` is the review's point `1 → E`. An inequality
of classes, for every sort `E`. -/
theorem comp_inl_ne_comp_inr (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hj : InjectionsAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) {E : CaseSort S.Base} (e : ArrowQuotientHom E .one) :
    ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inl hj .one .one) ≠
      ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inr hj .one .one) := by
  intro h
  have hs := arrowQuotientSeparation_at O
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep e
  obtain ⟨y, hy⟩ := ArrowQuotientUniversal.rel_total hd f.2.1.toRcShaped f.2.2 (d E) (hd E)
  have h₁ : ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.ofRep f)
      (ArrowQuotientUniversal.inl hj .one .one)) (d E) (inlTerm y) :=
    (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
      ⟨y, hy, (ArrowQuotientUniversal.arrowRel_injArrow hd false .one .one y _).mpr
        ⟨(ArrowQuotientUniversal.isValue_of_rel hy).2, rfl⟩⟩
  rw [h] at h₁
  obtain ⟨y', -, hy'⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mp h₁
  obtain ⟨-, he⟩ := (ArrowQuotientUniversal.arrowRel_injArrow hd true .one .one y' _).mp hy'
  exact inlTerm_ne_inrTerm he

/-- **So the injections have no equaliser, written out on the hom-types** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #555, 6176968952, item 6 (c), "There is no
equalizer"): no class `e : E → 1` has `ι₁ ∘ e = ι₂ ∘ e` (`comp_inl_ne_comp_inr`), let alone one
through which every such class factors uniquely. `LocalisedStellar.CategoryData` has no equaliser,
and none is added: the property is written out, with the owner's composition, `f` first. -/
theorem no_equaliser (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) (hj : InjectionsAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) :
    ¬ ∃ (E : CaseSort S.Base) (e : ArrowQuotientHom E .one),
      ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inl hj .one .one) =
          ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inr hj .one .one) ∧
        ∀ (Z : CaseSort S.Base) (z : ArrowQuotientHom Z .one),
          ArrowQuotientHom.comp hex hA hc z (ArrowQuotientUniversal.inl hj .one .one) =
              ArrowQuotientHom.comp hex hA hc z (ArrowQuotientUniversal.inr hj .one .one) →
            ∃ m : ArrowQuotientHom Z E, ArrowQuotientHom.comp hex hA hc m e = z ∧
              ∀ m' : ArrowQuotientHom Z E, ArrowQuotientHom.comp hex hA hc m' e = z → m' = m :=
  fun ⟨_, e, he, _⟩ => comp_inl_ne_comp_inr O hd hj hex hA hc e he

/-- **No cone over `1 →ι₁ 2 ←ι₂ 1` in the owner's category, from any object** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire): at every proof of the category's hypotheses, the two
legs of a cone from `D` are classes `D → 1`, both the arrow `D → 1` (#555's `eq_toUnit`), so the
square would make `ι₁ ∘ e = ι₂ ∘ e` (`comp_inl_ne_comp_inr`). `LocalisedStellar.CategoryData`'s
`NoCone`, relative to every object. -/
theorem noCone_injections (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) (hj : InjectionsAt S)
    (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) :
    (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True)
      (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one) := by
  intro D _ c
  have hT : ArrowQuotientUniversal.ToUnitAt S := ArrowQuotientUniversal.caseArrow_toUnitArrow hd
  have hcomm : ArrowQuotientHom.comp hex hA hc c.fst (ArrowQuotientUniversal.inl hj .one .one) =
      ArrowQuotientHom.comp hex hA hc c.snd (ArrowQuotientUniversal.inr hj .one .one) := c.comm
  rw [ArrowQuotientUniversal.eq_toUnit O hd hT c.snd,
    ← ArrowQuotientUniversal.eq_toUnit O hd hT c.fst] at hcomm
  exact comp_inl_ne_comp_inr O hd hj hex hA hc c.fst hcomm

/-- **So the injections have no pullback in the owner's category** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the review of #555, 6176968952, item 6 (c), "nor pullback of the two
injections"): a pullback has a cone (`noCone_injections`). `LocalisedStellar.CategoryData`'s
`HasPullback`, relative to every object. An obstruction in this inhabited owner only. -/
theorem not_hasPullback_injections (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hj : InjectionsAt S) (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) :
    ¬ (arrowQuotientCategoryOf hι hex hA hc hl).HasPullback (fun _ => True)
      (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one) :=
  fun ⟨P, _, c, _⟩ => noCone_injections O hd hj hι hex hA hc hl P trivial c

end Obstruction

/-- **`noEqualiser`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): the
injections are distinct (`inl_ne_inr`); no arrow into `1` equalises them (`comp_inl_ne_comp_inr`);
so no equaliser (`no_equaliser`), no cone (`noCone_injections`) and no pullback
(`not_hasPullback_injections`). -/
theorem noEqualiser_holds : noEqualiser :=
  fun _ O _ hd hj => ⟨inl_ne_inr O hd hj,
    fun hex hA hc _ e => comp_inl_ne_comp_inr O hd hj hex hA hc e,
    fun hex hA hc => no_equaliser O hd hj hex hA hc,
    fun hι hex hA hc hl => ⟨noCone_injections O hd hj hι hex hA hc hl,
      not_hasPullback_injections O hd hj hι hex hA hc hl⟩⟩

end ArrowQuotientDistributive

end TranscendentalSyntax.MLL.CaseTyped
