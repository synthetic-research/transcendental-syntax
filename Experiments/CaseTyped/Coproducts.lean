import Experiments.CaseTyped.TerminalObject
import Experiments.CaseTyped.ProductExecutions

/-!
# R_c⁺: binary coproducts of the case-defined arrows

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the second half of what the review of #519 sets
next in its item 9: "sum coproduct with supplied injections/copairing realized by actual execution
or justified syntactic branch construction, closure, β/η and witness independence, then bundled
IsCoprod/IsTerminal and independent comparison … For coproducts explicitly tag guard branches,
preserve scope and pads as appropriate, prove disjointness/exhaustiveness/determinacy before
congruence." The sum `B + C`, with the two injections' classes, is a coproduct in #498's bundled
category of case-defined arrows up to `≃_c` (`CaseTyped.ArrowCategory`), read as
`LocalisedStellar.CategoryData`; the terminal object is `CaseTyped.TerminalObject`'s. The scope is
the review's, for products: "the case-defined EquivC quotient of inhabited generated types under
HMGU, not all members or Ex_sl, not initial/empty objects, not cartesian closure".

**What it proves.**
- *The supplied syntax.* The injections `ι₁ = [+(0)(x), −(1)(inl x)] : B → B + C` and
  `ι₂ = [+(0)(x), −(1)(inr x)] : C → B + C`, one star each (`injArrow`, with `injTerm`;
  `injArrow_false`, `injArrow_true`). The copairing, by the syntactic branch construction that
  the review allows (`CopairOf`): the stars of `[f, g]` are the stars of `f` with their guards
  under `inl` and the stars of `g` with their guards under `inr` (`tagRay`), a bijection of
  occurrences tagging each star with its branch and its source star. One copairing is written
  out (`copairing`, `copairOf_copairing`, `exists_copairOf`), with no unifier, no `HMGU` and no
  choice.
- *The injections are case-defined arrows* (`caseArrow_injArrow`, `caseArrow_injArrow_false`,
  `caseArrow_injArrow_true`), relating `x` to `inl x`, or `inr x`, only (`arrowRel_injArrow`).
- *The stars of a copairing* (`CopairOf.sides`, `CopairOf.supportBelow`, `rayRef_of_tagged`), and
  tagged rays (`tagRay_siteRay_true`, `tagRay_siteRay_false`, `tagRay_plain`, `ArrowRay`,
  `tagRay_eq_siteRay`, `PerStarArrow.arrowRay`): tagging keeps every ray's sign and site, changes
  the guard's payload only, and keeps the typing under the same sort context
  (`rayTyped_tagRay_iff`, with `rayTyped_siteRay_iff`, `rayTyped_plain_iff` and
  `inTWith_injTerm_iff`).
- *Closure, in separate steps, before any congruence.*
  - Shape, typing and support (`copairOf_perStarArrow`): a copairing of two per-star arrows is a
    per-star arrow `B + C → A`, each star typed under its source star's own sort context, with
    its source star's pads.
  - Disjointness (`copairOf_guards_apart`): the guards of two distinct stars do not unify, within
    a branch because the operand's do not, across the branches because `inl` and `inr` clash; so
    the copairing is R_c-shaped (`copairOf_rcShaped`).
  - Its relation (`arrowRel_copairOf`): `(inl u, y)` for `(u, y) ∈ R_f` and `(inr u, y)` for
    `(u, y) ∈ R_g`, an equality of relations.
  - Exhaustiveness (`copairOf_exhaustiveAt`), and membership without determinacy
    (`copairOf_rcShaped_member`).
  - Determinacy (`copairOf_determinate`).
  - So a copairing of two case-defined arrows is a case-defined arrow `B + C → A`
    (`copairOf_caseArrow`).
- *Witness independence* (`copairOf_congr`): for `f ≃_c f'` and `g ≃_c g'`, every copairing of
  `f` and `g` is `≃_c` to every copairing of `f'` and `g'`, however their stars are indexed.
- *β, by actual execution* (`copairOf_beta`): every composite of `ι₁` with a copairing of `f` and
  `g`, by execution (`CompositeExecution`), is `≃_c` to `f`, and of `ι₂` to `g`.
- *η, and its exact domain* (`copairOf_eta_member`, `copairOf_eta`): for every member `h` of
  `⊢ (B + C)^⊥, A`, determinate or not, every copairing of every composite of `ι₁` with `h` and
  every composite of `ι₂` with `h` is an R_c-shaped member and is `≃_c` to `h`; the case-defined
  arrows are the instance that the universal property uses. Unlike the product's η, which fails
  at a member that is no function (`CaseTyped.PairingCalibration`'s `calPairing_etaFails`), it
  needs no determinacy, so no fixture of a failure is given: there is none among members.
  `CaseTyped.CoproductCalibration` checks it at a member that is no function. It rests on Lemma A
  without determinacy at the fixed typing (`composite_shaped_arrowTyping`,
  `exists_composite_shaped_arrowTyping`).
- *Uniqueness on representatives* (`copairOf_unique`), from η and witness independence; and the
  universal property with the mediating arrow quantified (`injArrow_universal`), P3's target
  `Naturals.coproductsNat` read at the generated types and the fixed typing.
- *Existence, apart* (`copairOfLaws_executions`, `copairOfEta_member_executions`): under `HMGU`
  the laws' composites exist. A copairing exists with no hypothesis.
- *The bundle* (`CaseArrowRep.inl`, `CaseArrowRep.inr`, `CaseArrowRep.copair`,
  `CaseArrowRep.copair_spec`, `CaseHom.inl`, `CaseHom.inr`, `CaseHom.copair`,
  `CaseHom.copair_ofRep`, `CaseHom.copair_inl`, `CaseHom.copair_inr`, `CaseHom.copair_eta`,
  `CaseHom.eq_copair`, `caseArrowCategory_isCoprod`): copairing on the classes, well defined by
  witness independence and computed by every copairing; β and η as equations of classes; and
  `B + C` with `[ι₁]` and `[ι₂]` a coproduct relative to every object
  (`LocalisedStellar.CategoryData`'s `IsCoprod`, new there, the dual of `IsProd`).
- *The independent comparison, through FinSet* (`valueInl`, `valueInr`, `valueSum_bijective`,
  `CaseHom.toFun_inl`, `CaseHom.toFun_inr`, `CaseHom.toFun_copair_inl`,
  `CaseHom.toFun_copair_inr`, `caseArrowCategory_isCoprod_of_toFun`): `V_{B + C}` is the disjoint
  union `V_B ⊔ V_C`; the comparison sends the injections to the disjoint union's; and the same
  universal property is derived again without the copairing, from the comparison's functor law,
  faithfulness and fullness. The class it finds is the copairing's.

**Why the branch construction, and what justifies it.**
- It is the sources' copairing. They write it by its branches: IK's report, l. 336, "[z, s] =
  [inl(w) ↦ 0 | inr(x) ↦ s(x)]"; ET's report, l. 291, "p = [const_a, !] = [+p(inl w), −q(a)] … It
  is the copairing"; TFb's record lists it among the constructions "written down as syntax, so
  they are supplied" (7230026267 §2, l. 59).
- It is R_c's own case distinction. B10's split is the set of stars of one side holding a `+` ray
  at a case-typed site, with pairwise non-unifiable guards; the copairing's stars are the
  alternatives of one such split at the input of sort `B + C`, well-shaped exactly because each
  operand's split is and `inl` and `inr` clash (`copairOf_guards_apart`).
- Execution recovers each branch: cutting `ι₁` against it gives `f`, up to `≃_c`, for every
  execution (`copairOf_beta`). So the construction is checked by execution, though it is not one.
- No execution is used to build it, so it needs no principal unifier: existence takes no `HMGU`,
  and the copairing on classes takes none either.

**Source contract.** The #58 records by comment id, and the reports of the Gate 0 notes, cited by
the plan's labels (§0).
- TFb's record 7230026267, §2: l. 49, "C(A+B, C) ≅ C(A, C) × C(B, C) by copairing, unique up to
  ≃_c"; ll. 57–59, "The universal properties: product, coproduct, terminal 1. Existence is by
  membership, and uniqueness by separation. The constructions themselves (projections, pairing,
  injections, copairing, !) are written down as syntax, so they are supplied"; l. 64,
  "[f, g]∘inl ~ps f"; l. 65, "η by the repaired η-ref"; §3, l. 103, "with FinSet as an oracle
  only".
- IK's report, ll. 331–336: "A + B is a coproduct, with [f, g]"; "existence by membership (A1); β
  by execution ([f, g]∘inl ~ps f, and π_i∘⟨f, g⟩ ≃_c f_i); uniqueness by S"; "No initial object.
  Every type has a closed value"; the branch notation of `[z, s]`. ET's report, l. 291.
- The DT/GC record 7236434619, §2, l. 84: among members under GC's `Ex_sl`, "+ is a coproduct and
  1 is terminal". Not what is proved here: the arrows are the case-defined ones, under plain
  execution.
- P3's target `Naturals.coproductsNat` and P1b's `Sliced.slicedTerminalCoproduct`, which write the
  injections out and quantify the mediating arrow, "copairing … P1's supplied syntax (S1.syntax),
  which the base does not define": it is supplied here.
- The review of #519 (6156069189), item 9, quoted above, with its item 1 ("Use independently
  scoped variables even when the operands' external site labels and local variable names
  coincide") and item 7 (the bundled category's owner); the review of #500 (7338860782) for the
  boundary at empty types.

**What is not claimed.**
- An initial object, or anything about empty types: `B + C` is formed from inhabited generated
  types only, and no empty sum is taken (IK report l. 335, "No initial object"; the review of
  #500).
- A coproduct among all the members of the arrows' sequents, or under GC's `Ex_sl`. The hom-sets
  are the classes of case-defined arrows. `copairOf_eta_member` and `copairOf_rcShaped_member`
  are laws of the construction on members, whose composites with the injections stay members
  because the injections are functions; no category of members is defined or asserted, and plain
  composites of members that are no functions leave the R_c-shaped arrows
  (`CaseTyped.ProvenanceCalibration`, HD3d and HD3e).
- Distributivity of `×` over `+`; naturality of the copairing or of the injections, an associator
  or a symmetry of `+`; cocartesian or cartesian closure; extensivity or disjointness of
  coproducts as a categorical property.
- β on the nose or up to `~ps`, as the sources state it: only `≃_c`.
- A copairing closed under variants: `CopairOf` fixes the stars literally, and frees their
  indexing only. Nor a copairing of constellations that are no per-star arrows: `tagRay` tags
  every `+` ray at the input, and the lemmas ask one in each star.
- An `HMGU` discharge; anything unconditional or univalent. The bundled category takes `HMGU` as
  its parameter.

**Choices made here.**
- *The branch construction, not an execution*, justified above.
- *A relation, with a written-out instance.* `CopairOf` is a relation on constellations, as
  `ProdOf` is, so that the laws hold for every indexing; `copairing` interleaves the two tagged
  operands (`RawConstellation.disjointUnion`), and the bundled copairing is its class.
- *Scopes and pads.* Tagging is a map of rays (`RawStar.mapRays`), as a relocation is: it keeps
  each star's number of rays, their positions, every pad, and every variable, so a star keeps its
  scope, and two operands with the same variable names are kept apart by their stars.
- *The two branches are indexed by a `Bool`*, `false` for `inl` and `true` for `inr`, as
  `projArrow` indexes the projections, and the summand of a branch is read with the same selector,
  `projSort`.
- *Tagging is defined on every ray*, by its head, so the written-out copairing needs no choice of
  a guard's position; on an arrow's star it tags the one guard.
- *Closure is stated on three domains*, each as far as its proof goes: per-star arrows (shape,
  typing, relation, exhaustiveness), R_c-shaped arrows (disjointness, determinacy), and
  case-defined arrows (the closure itself).
- *η is stated on members first*, since its proof reads only membership; the case-defined form is
  its instance. η comes from D1-b, as for products, not from TFb's η-ref.
- *The fixed typing* `arrowTyping`, the bundled category's.
- *The check through FinSet is a second derivation*, as for products.

**Choice.** `Classical.choice` enters through IC6 and D1-a (`arrowSequent_iff_exhaustiveAt`,
`arrowMembersRcShaped_holds`), D1-b (`equivC_iff_arrowRel`), `exists_occurs_of_rcShaped`,
`CompositeExecution`, #498's comparison, and, in the check through FinSet, the function read off
the bijection (`Classical.choose`). Its users here: `caseArrow_injArrow`,
`caseArrow_injArrow_false`, `caseArrow_injArrow_true`, `copairOf_rcShaped`,
`copairOf_determinate`, `copairOf_rcShaped_member`, `copairOf_caseArrow`, `copairOf_congr`,
`copairOf_beta`, `composite_shaped_arrowTyping`,
`exists_composite_shaped_arrowTyping`, `copairOf_eta_member`, `copairOfEta_member_executions`,
`copairOf_eta`, `copairOf_unique`, `copairOfLaws_executions`, `injArrow_universal`, the bundle
(`CaseArrowRep.inl`, `CaseArrowRep.inr`, `CaseArrowRep.copair`, `CaseArrowRep.copair_spec`,
`CaseHom.inl`, `CaseHom.inr`, `CaseHom.copair`, `CaseHom.copair_ofRep`, `CaseHom.copair_inl`,
`CaseHom.copair_inr`, `CaseHom.copair_eta`, `CaseHom.eq_copair`, `caseArrowCategory_isCoprod`),
and the check (`CaseHom.toFun_inl`, `CaseHom.toFun_inr`, `CaseHom.toFun_copair_inl`,
`CaseHom.toFun_copair_inr`, `caseArrowCategory_isCoprod_of_toFun`). Choice-free: the supplied
syntax (`injTerm`, `injArrow`, `tagRay`, `CopairOf`, `copairing`), the constructors' lemmas
(`subst_injTerm`, `injTerm_inj`, `hasVar_injTerm`, `InTWith.sum_inlTerm_inv`,
`InTWith.sum_inrTerm_inv`, `inTWith_injTerm_iff`), `injArrow_false`, `injArrow_true`,
`arrowRel_injArrow`, the tagged rays (`tagRay_siteRay_true`, `tagRay_siteRay_false`,
`tagRay_plain`, `ArrowRay`, `tagRay_eq_siteRay`, `PerStarArrow.arrowRay`, `rayTyped_siteRay_iff`,
`rayTyped_plain_iff`, `rayTyped_tagRay_iff`), `copairOf_copairing`, `exists_copairOf`,
`CopairOf.sides`, `CopairOf.supportBelow`, `rayRef_of_tagged`, `copairOf_perStarArrow`,
`copairOf_guards_apart`, `arrowRel_copairOf`, `copairOf_exhaustiveAt`, `valueInl`, `valueInr` and
`valueSum_bijective`.

**Ledger** (plan §4). Scope: base.
- Supplied here (S1.syntax; TFb record 7230026267 §2, l. 59): `injTerm`, `injArrow`, `tagRay` and
  `CopairOf`.
- Generated here:
  - `caseArrow_injArrow`, `copairOf_rcShaped_member`, `copairOf_caseArrow` and `copairOf_congr`
    (G1.comp, given S0.* and S1.syntax);
  - `copairOf_beta`, `copairOf_eta_member`, `copairOf_eta`, `copairOf_unique` and
    `injArrow_universal` (G1.comp, given S0.*, S1.syntax and S1.wire);
  - `copairOfLaws_executions` and `copairOfEta_member_executions` (G1.comp, given S0.*, S1.syntax,
    S1.wire and L.hMGU);
  - `CaseHom.copair_ofRep` (G1.comp, given S0.* and S1.syntax); `CaseHom.copair_inl`,
    `CaseHom.copair_inr`, `CaseHom.copair_eta`, `CaseHom.eq_copair` and
    `caseArrowCategory_isCoprod` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
  - `valueSum_bijective` (G1.cmor, given S0.sorts and S0.pres); `CaseHom.toFun_inl`,
    `CaseHom.toFun_inr`, `CaseHom.toFun_copair_inl` and `CaseHom.toFun_copair_inr` (G1.cmor, given
    S0.* and S1.syntax); `caseArrowCategory_isCoprod_of_toFun` (G1.cmor, given S0.*, S1.syntax,
    S1.wire and L.hMGU).
- Support, proved:
  - `copairing`, `injArrow_false`, `injArrow_true`, `copairOf_copairing`, `exists_copairOf`,
    `CopairOf.sides`, `CopairOf.supportBelow`, `rayRef_of_tagged`, `tagRay_siteRay_true`,
    `tagRay_siteRay_false`, `tagRay_plain` and `tagRay_eq_siteRay` (S1.syntax);
  - `subst_injTerm`, `injTerm_inj` and `hasVar_injTerm` (L.encoding); `InTWith.sum_inlTerm_inv`,
    `InTWith.sum_inrTerm_inv` and `inTWith_injTerm_iff` (S0.sorts);
  - `ArrowRay`, `PerStarArrow.arrowRay`, `arrowRel_injArrow`, `copairOf_perStarArrow`,
    `copairOf_rcShaped`, `arrowRel_copairOf`, `copairOf_exhaustiveAt` and `copairOf_determinate`
    (S0.sequent); `copairOf_guards_apart` (S0.H3c); `rayTyped_siteRay_iff`, `rayTyped_plain_iff`
    and `rayTyped_tagRay_iff` (S0.universe);
  - `composite_shaped_arrowTyping` (S0.exec) and `exists_composite_shaped_arrowTyping` (S0.exec,
    given L.hMGU);
  - `caseArrow_injArrow_false`, `caseArrow_injArrow_true`, `CaseArrowRep.inl`, `CaseArrowRep.inr`,
    `CaseArrowRep.copair`, `CaseArrowRep.copair_spec`, `CaseHom.inl` and `CaseHom.inr` (G1.comp);
    `CaseHom.copair` (G1.comp, given S0.* and S1.syntax); `valueInl` and `valueInr` (S0.pres).

**Imports.** `CaseTyped.TerminalObject`, for the one-star arrows (`caseArrow_twoRayStar`,
`arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`); through it `CaseTyped.ArrowCategory`, #498's
bundled category and the laws at the fixed typing (`CaseArrowRep`, `CaseHom`, `CaseHom.comp`,
`CaseArrowRep.comp_spec`, `caseArrowCategory`, `ValueSet`, `CaseHom.toFun`,
`composite_arrowTyping`, `exists_composite_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`,
`valueFunction_arrowRel`, `rcShaped_arrow_congr`, `arrowSequent_congr`) and
`LocalisedStellar.CategoryData`'s `IsCoprod`; `CaseTyped.Composition` (`composite_execution_shaped`,
`composite_exists_execution`, `compositeRelocations_root`, `PerStarArrow.rays`);
`CaseTyped.Members` (D1-a); `CaseTyped.DeterminacyCriterion` (IC6 on R_c-shaped arrows);
`CaseTyped.ArrowRelations` (D1-b, `exhaustiveAt_iff_arrowRel`, `isValue_of_arrowRel`);
`CaseTyped.ArrowPlacement` (`PerStarArrow`, `perStarArrow_of_rcShaped`, `rcShaped_of_arrowShape`);
`CaseTyped.LiteralCopyLaw` (`determinate_iff_outputs`, `rayRef_of_lt`);
`CaseTyped.CopyLawExecutions` (`arrow_guards_apart`); `CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`, `starRayAt_mapRays`); `CaseTyped.Exactness` (`isValue_sum_inv`,
`inlTerm_inj`, `inrTerm_inj`, `inlTerm_ne_inrTerm`, the generic point's context).
`CaseTyped.ProductExecutions`, for `projSort`,
the selector of a factor, read here as that of a summand. The main library's
`RawConstellation.mapRays`, `RawConstellation.disjointUnion` with its occurrences, and
`IndexBijection`; R00's `LocalisedStellar.isSome_mapRays`, `LocalisedStellar.starAt_mapRays` and
`LocalisedStellar.exists_bound_family`.
Core's `Sum`, `Quotient` and `Function.Injective`, `Function.Surjective`. No calibration module is
imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The supplied syntax: the injections, and the copairing by tagged guards -/

/-- **`inl(u)` or `inr(u)`** (supplied; ledger S1.syntax): the payload `u` under the constructor of
the side `c`, `inl` for `c = false` and `inr` for `c = true`, as `projArrow` indexes the two
projections. -/
def injTerm : Bool → Term signature → Term signature
  | false, u => inlTerm u
  | true, u => inrTerm u

/-- **The injection `ι_c`**, `[+(0)(x), −(1)(inl x)]` for `c = false` and `[+(0)(x), −(1)(inr x)]`
for `c = true` (supplied; ledger S1.syntax; TFb record 7230026267 §2, l. 59: "The constructions
themselves (projections, pairing, injections, copairing, !) are written down as syntax, so they are
supplied"): one star, from a summand at `(0, [])` to the sum at `(1, [])`, at the arrows' placement.
Its variable takes the summand's sort, sorts being per star. -/
def injArrow (c : Bool) : RawConstellation signature :=
  twoRayStar (rootSite 0) X (rootSite 1) (injTerm c X)

/-- **A ray with its guard tagged** (supplied; ledger S1.syntax): a `+` ray at `i`, `+i(π)`, becomes
`+i(inl π)` for `c = false` and `+i(inr π)` for `c = true`; every other ray, a `−` ray, a ray at
another site or a pad, is kept as it is. The copairing tags its operands' guards with it. No
choice: the ray is read by its head. -/
def tagRay (c : Bool) (i : StableSite) : Term signature → Term signature
  | .app (.colour true f h) args =>
      if f = i.colour then .app (.colour true f h) fun j => injTerm c (args j)
      else .app (.colour true f h) args
  | r => r

/-- **`F` is a copairing `[f, g]`**, at the input `i` (supplied; ledger S1.syntax; TFb record
7230026267 §2, l. 59, the copairing among the constructions "written down as syntax"; IK report
l. 336, "[z, s] = [inl(w) ↦ 0 | inr(x) ↦ s(x)]"; ET report l. 291, "p = [const_a, !] = [+p(inl w),
−q(a)] … It is the copairing"): the stars of `F` are the stars of `f` with their guards under
`inl` and the stars of `g` with their guards under `inr`. Explicitly, a bijection `key` of the
occurrences of `F` with those of `f` and of `g` tags every star of `F` with its branch, `inl` or
`inr`, and its source star, and the star of `F` is the source star with its `+i` ray tagged
(`tagRay`), every other ray kept.
- *Scopes.* A star's variables are its own (`StarTyped`: one sort context for each star), and
  tagging changes no variable, so each star of `F` keeps the scope of its source star, and two
  operands that use the same variable names do not meet.
- *Pads.* A pad is not a `+i` ray, so it is kept, at its position.
- *Indexing.* Only the indexing of the stars is free; the stars themselves are fixed by `f` and
  `g`. It is a relation, as `ProdOf` is, so every statement about a copairing holds for every
  indexing; one copairing is written out (`copairing`), with no unifier and no choice. -/
def CopairOf (i : StableSite) (f g F : RawConstellation signature) : Prop :=
  ∃ key : IndexBijection F.Occurrence (f.Occurrence ⊕ g.Occurrence),
    ∀ c, F.starAt c = Sum.elim (fun k => (f.starAt k).mapRays (tagRay false i))
      (fun k => (g.starAt k).mapRays (tagRay true i)) (key.forward c)

/-- **The copairing, written out** (support; ledger S1.syntax): `f` with its guards under `inl`
beside `g` with its guards under `inr`, the stars interleaved (`RawConstellation.disjointUnion`).
A constellation, with no unifier and no choice. -/
def copairing (i : StableSite) (f g : RawConstellation signature) : RawConstellation signature :=
  (f.mapRays (tagRay false i)).disjointUnion (g.mapRays (tagRay true i))

/-! ## The constructors of a sum -/

section Constructors

/-- **Substitution goes under `inl` and `inr`** (support; ledger L.encoding). No axiom. -/
theorem subst_injTerm (θ : Nat → Term signature) (c : Bool) (u : Term signature) :
    Term.subst θ (injTerm c u) = injTerm c (Term.subst θ u) := by
  cases c <;> rfl

/-- **`inl` and `inr` are injective, and apart** (support; ledger L.encoding). -/
theorem injTerm_inj {c c' : Bool} {u u' : Term signature} (h : injTerm c u = injTerm c' u') :
    c = c' ∧ u = u' := by
  cases c <;> cases c'
  · exact ⟨rfl, inlTerm_inj h⟩
  · exact absurd h inlTerm_ne_inrTerm
  · exact absurd h.symm inlTerm_ne_inrTerm
  · exact ⟨rfl, inrTerm_inj h⟩

/-- **The variables of `inl(u)` and of `inr(u)` are those of `u`** (support; ledger
L.encoding). -/
theorem hasVar_injTerm {c : Bool} {u : Term signature} {x : Nat} :
    (injTerm c u).HasVar x ↔ u.HasVar x := by
  cases c
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .inl)⟩, h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .inr)⟩, h⟩⟩

variable {S : SortSignature}

/-- **A term `inl(u)` of a sum has `u` in the first summand** (support; ledger S0.sorts), through
`InTWith.inv_ctorTerm`: the sum's form of `InTWith.prod_pairTerm_inv`. -/
theorem InTWith.sum_inlTerm_inv {V : Nat → CaseSort S.Base → Prop} {a b : CaseSort S.Base}
    {u : Term signature} (h : InTWith S V (.sum a b) (inlTerm u)) : InTWith S V a u := by
  rcases InTWith.inv_ctorTerm h with ⟨hf, -⟩ | ⟨-, a', b', hτ, hu⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ |
      ⟨c, us, hf, -⟩
  · exact absurd hf (by decide)
  · cases hτ
    exact hu
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (GenCtor.symbol_ne_baseSymbol _ _)

/-- **A term `inr(u)` of a sum has `u` in the second summand** (support; ledger S0.sorts). -/
theorem InTWith.sum_inrTerm_inv {V : Nat → CaseSort S.Base → Prop} {a b : CaseSort S.Base}
    {u : Term signature} (h : InTWith S V (.sum a b) (inrTerm u)) : InTWith S V b u := by
  rcases InTWith.inv_ctorTerm h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, a', b', hτ, hu⟩ | ⟨hf, -⟩ |
      ⟨c, us, hf, -⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · cases hτ
    exact hu
  · exact absurd hf (by decide)
  · exact absurd hf (GenCtor.symbol_ne_baseSymbol _ _)

variable {B C : CaseSort genSignature.Base}

/-- **`inl(u)` or `inr(u)` is in `T_{B + C}` exactly when `u` is in the summand's language**
(support; ledger S0.sorts), under any condition on variables: `T_B` for `inl`, `T_C` for `inr`
(`projSort`, the selector that the projections use). -/
theorem inTWith_injTerm_iff {V : Nat → CaseSort genSignature.Base → Prop} (c : Bool)
    {u : Term signature} :
    InTWith genSignature V (.sum B C) (injTerm c u) ↔
      InTWith genSignature V (projSort c B C) u := by
  cases c
  · exact ⟨InTWith.sum_inlTerm_inv, .inl⟩
  · exact ⟨InTWith.sum_inrTerm_inv, .inr⟩

end Constructors

/-! ## The injections as case-defined arrows -/

section Injections

variable {B C : CaseSort genSignature.Base}

/-- **`ι₁`, written out** (support; ledger S1.syntax), by definition: the form in which P3's
`Naturals.coproductsNat` and P1b's `Sliced.slicedTerminalCoproduct` state it. No axiom. -/
theorem injArrow_false :
    injArrow false = RawConstellation.ofList [listStar
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) (inlTerm X)]] :=
  rfl

/-- **`ι₂`, written out** (support; ledger S1.syntax), by definition. No axiom. -/
theorem injArrow_true :
    injArrow true = RawConstellation.ofList [listStar
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) (inrTerm X)]] :=
  rfl

/-- **The injection `ι_c` is a case-defined arrow `B → B + C` or `C → B + C`** (generated; ledger
G1.comp, given S0.* and S1.syntax; TFb record 7230026267 §2, l. 58, "Existence is by membership"):
a one-star arrow (`caseArrow_twoRayStar`) whose guard `x` has every closed value of the summand as
an instance, and whose output `inl x`, or `inr x`, has the one variable `x`. -/
theorem caseArrow_injArrow (c : Bool) :
    CaseArrow (arrowTyping (projSort c B C) (.sum B C)) 0 1 (injArrow c) :=
  caseArrow_twoRayStar rfl rfl (inT_genericPoint (sortInhabited_gen _))
    ((inTWith_injTerm_iff c).mpr (inT_genericPoint (sortInhabited_gen _)))
    (fun _ hx => hasVar_injTerm.mp hx)
    fun v hv => (instanceSet_genericPoint_iff (sortInhabited_gen _) v).mpr hv

/-- **`ι₁` is a case-defined arrow `B → B + C`** (support; ledger G1.comp): `caseArrow_injArrow`
with `projSort` read off. -/
theorem caseArrow_injArrow_false : CaseArrow (arrowTyping B (.sum B C)) 0 1 (injArrow false) :=
  caseArrow_injArrow (C := C) false

/-- **`ι₂` is a case-defined arrow `C → B + C`** (support; ledger G1.comp): `caseArrow_injArrow`
with `projSort` read off. -/
theorem caseArrow_injArrow_true : CaseArrow (arrowTyping C (.sum B C)) 0 1 (injArrow true) :=
  caseArrow_injArrow (B := B) true

/-- **The relation of `ι_c`** (support; ledger S0.sequent): it relates every closed value `x` of
the summand to `inl x`, or `inr x`, and nothing else. An equality of relations. No choice. -/
theorem arrowRel_injArrow (c : Bool) (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping (projSort c B C) (.sum B C)) 0 1)
        (rootSite 0) (rootSite 1) (injArrow c) x y ↔
      IsValue genSignature (projSort c B C) x ∧ y = injTerm c x := by
  constructor
  · intro h
    have hv := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    exact ⟨hv, subst_injTerm σ c X⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen _) x).mpr hx
    have h := arrowRel_twoRayStar (κ := arrowTyping (projSort c B C) (.sum B C)) (a := 0) (b := 1)
      rfl rfl (inT_genericPoint (sortInhabited_gen _))
      ((inTWith_injTerm_iff c).mpr (inT_genericPoint (sortInhabited_gen _))) hσ
    rwa [subst_injTerm] at h

end Injections

/-! ## Tagged rays -/

section TagRays

/-- **A `+i` ray is tagged** (support; ledger S1.syntax): `+i(π)` becomes `+i(inl π)`, or
`+i(inr π)`. No choice. -/
theorem tagRay_siteRay_true (c : Bool) (i : StableSite) (π : Term signature) :
    tagRay c i (LocalisedStellar.siteRay true i π) =
      LocalisedStellar.siteRay true i (injTerm c π) := by
  show (if i.colour = i.colour then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

/-- **A `−` ray is kept** (support; ledger S1.syntax), at every site. No axiom. -/
theorem tagRay_siteRay_false (c : Bool) (i ℓ : StableSite) (t : Term signature) :
    tagRay c i (LocalisedStellar.siteRay false ℓ t) = LocalisedStellar.siteRay false ℓ t :=
  rfl

/-- **A pad is kept** (support; ledger S1.syntax): a plain ray is no `+i` ray. No choice. -/
theorem tagRay_plain (c : Bool) (i : StableSite) {r : Term signature} (hr : PlainTerm r) :
    tagRay c i r = r := by
  cases hr with
  | var x => rfl
  | app f args h => rfl

/-- **A ray of a single-leaf arrow's star, from `i` to `o`** (support; ledger S0.sequent): a `+` ray
at `i`, a `−` ray at `o`, or a pad; the three kinds of rays of a per-star arrow
(`PerStarArrow.arrowRay`), on which `tagRay` is read. -/
def ArrowRay (i o : StableSite) (r : Term signature) : Prop :=
  (∃ π, r = LocalisedStellar.siteRay true i π) ∨
    (∃ t, r = LocalisedStellar.siteRay false o t) ∨ PlainTerm r

/-- **A site ray that is a tagged ray of an arrow's star** (support; ledger S1.syntax): the tagged
guard, `+i(inl π)` or `+i(inr π)` from the guard `+i(π)`, or the output `−o(u)`, kept. So tagging
keeps the sign and the site of every ray, and changes the guard's payload only. No choice. -/
theorem tagRay_eq_siteRay {c : Bool} {i o : StableSite} {r : Term signature}
    (hr : ArrowRay i o r) {b : Bool} {ℓ : StableSite} {u : Term signature}
    (h : tagRay c i r = LocalisedStellar.siteRay b ℓ u) :
    (b = true ∧ ℓ = i ∧ ∃ π, r = LocalisedStellar.siteRay true i π ∧ u = injTerm c π) ∨
      (b = false ∧ ℓ = o ∧ r = LocalisedStellar.siteRay false o u) := by
  rcases hr with ⟨π, rfl⟩ | ⟨t, rfl⟩ | hp
  · rw [tagRay_siteRay_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
    exact .inl ⟨rfl, rfl, π, rfl, rfl⟩
  · rw [tagRay_siteRay_false] at h
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
    exact .inr ⟨rfl, rfl, rfl⟩
  · rw [tagRay_plain c i hp] at h
    exact absurd (h ▸ hp) LocalisedStellar.siteRay_not_plain

variable {S : SortSignature}

/-- **The rays of a per-star arrow are arrow rays** (support; ledger S0.sequent):
`PerStarArrow.rays`, without the payloads' plainness. -/
theorem PerStarArrow.arrowRay {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {f : RawConstellation signature} (hf : PerStarArrow κ a b f) {k p : Nat}
    {x : Term signature} (h : f.rayRef k p = some x) : ArrowRay (rootSite 0) (rootSite 1) x := by
  rcases hf.rays h with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
  · exact .inl ⟨π, rfl⟩
  · exact .inr (.inl ⟨t, rfl⟩)
  · exact .inr (.inr hp)

/-- **A site ray at a case-typed site is typed exactly when its payload is in the site's
language** (support; ledger S0.universe): `inT_of_rayTyped`, with its converse. No choice. -/
theorem rayTyped_siteRay_iff {L : Location S} {Γ : SortCtx S} {b : Bool} {ℓ : StableSite}
    {t : Term signature} {τ : CaseSort S.Base} (hℓ : L.sites ℓ) (hτ : L.sortAt ℓ = some τ) :
    RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t) ↔ InT S Γ τ t :=
  ⟨inT_of_rayTyped hτ, fun h => .inl ⟨b, ℓ, t, rfl, hℓ, .inl ⟨τ, hτ, h⟩⟩⟩

/-- **A pad is typed exactly when it is an R00 payload** (support; ledger S0.universe), at every
location. No choice. -/
theorem rayTyped_plain_iff {L : Location S} {Γ : SortCtx S} {r : Term signature}
    (hr : PlainTerm r) : RayTyped S L Γ r ↔ R00Payload S Γ r :=
  ⟨fun h => h.elim (fun ⟨_, _, _, he, _⟩ =>
    absurd (he ▸ hr) LocalisedStellar.siteRay_not_plain) id, .inr⟩

variable {A B C : CaseSort genSignature.Base}

/-- **Tagging keeps the typing of an arrow's ray, under the same sort context** (support; ledger
S0.universe): a ray of an arrow from the summand `B`, or `C`, to `A` is typed at `⊢ B^⊥, A`, or
`⊢ C^⊥, A`, exactly when the tagged ray is typed at `⊢ (B + C)^⊥, A`. The guard `+i(π)` has
`π ∈ T_B` iff `inl π ∈ T_{B + C}` (`inTWith_injTerm_iff`); the output and the pads are unchanged,
and the two locations agree on them. The sort context is one and the same: this is how a tagged
star keeps its scope. No choice. -/
theorem rayTyped_tagRay_iff (c : Bool) {Γ : SortCtx genSignature} {r : Term signature}
    (hr : ArrowRay (rootSite 0) (rootSite 1) r) :
    RayTyped genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) Γ
        (tagRay c (rootSite 0) r) ↔
      RayTyped genSignature (arrowLocation (arrowTyping (projSort c B C) A) 0 1) Γ r := by
  rcases hr with ⟨π, rfl⟩ | ⟨t, rfl⟩ | hp
  · rw [tagRay_siteRay_true,
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inl rfl))
        (arrowLocation_sortAt_input.trans rfl),
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inl rfl))
        (arrowLocation_sortAt_input.trans rfl)]
    exact inTWith_injTerm_iff c
  · rw [tagRay_siteRay_false,
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inr rfl))
        (arrowLocation_sortAt_output.trans rfl),
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inr rfl))
        (arrowLocation_sortAt_output.trans rfl)]
  · rw [tagRay_plain c _ hp, rayTyped_plain_iff hp, rayTyped_plain_iff hp]

end TagRays

/-! ## A copairing exists, and its stars -/

section Stars

variable {i : StableSite} {f g F : RawConstellation signature}

/-- **The written-out copairing is a copairing** (support; ledger S1.syntax): its occurrences are
those of the two tagged operands (`RawConstellation.disjointUnionOccurrences`), which are those of
`f` and `g`, and its stars are their tagged stars. No unifier, no `HMGU`, no choice. -/
theorem copairOf_copairing (i : StableSite) (f g : RawConstellation signature) :
    CopairOf i f g (copairing i f g) := by
  unfold copairing
  refine ⟨(RawConstellation.disjointUnionOccurrences (f.mapRays (tagRay false i))
    (g.mapRays (tagRay true i))).trans (RawConstellation.PresentationEquiv.sumBijection
      ⟨fun o => ⟨o.val, (LocalisedStellar.isSome_mapRays _ f o.val).symm.trans o.property⟩,
        fun o => ⟨o.val, (LocalisedStellar.isSome_mapRays _ f o.val).trans o.property⟩,
        fun _ => rfl, fun _ => rfl⟩
      ⟨fun o => ⟨o.val, (LocalisedStellar.isSome_mapRays _ g o.val).symm.trans o.property⟩,
        fun o => ⟨o.val, (LocalisedStellar.isSome_mapRays _ g o.val).trans o.property⟩,
        fun _ => rfl, fun _ => rfl⟩), fun c => ?_⟩
  rw [RawConstellation.disjointUnion_starAt]
  show _ = Sum.elim _ _ (Sum.map _ _ ((RawConstellation.disjointUnionOccurrences
    (f.mapRays (tagRay false i)) (g.mapRays (tagRay true i))).forward c))
  cases (RawConstellation.disjointUnionOccurrences (f.mapRays (tagRay false i))
    (g.mapRays (tagRay true i))).forward c with
  | inl o => exact LocalisedStellar.starAt_mapRays _ f o _
  | inr o => exact LocalisedStellar.starAt_mapRays _ g o _

/-- **A copairing exists** (support; ledger S1.syntax), for any two constellations: the written-out
one. The construction is syntactic, so it needs no principal unifier: no `HMGU`. -/
theorem exists_copairOf (i : StableSite) (f g : RawConstellation signature) :
    ∃ F, CopairOf i f g F :=
  ⟨_, copairOf_copairing i f g⟩

/-- **The stars of a copairing, by their branch** (support; ledger S1.syntax): every occurrence of
`F` has a branch tag, `false` for `inl` and `true` for `inr`, and the index of its source star in
`f` or in `g`; the tags and indices name the occurrences one to one; the star of `F` is its source
star with its guard tagged; and every star of `f` and of `g` is the source of one. `CopairOf`
unfolded onto indices, the two operands read as one family `cond c₀ g f`. No choice. -/
theorem CopairOf.sides (h : CopairOf i f g F) :
    ∃ src : F.Occurrence → Bool × Nat,
      (∀ c c', src c = src c' → c = c') ∧
      (∀ c c₀ k, src c = (c₀, k) → ∃ s, cond c₀ g f k = some s ∧
        F c.val = some (s.mapRays (tagRay c₀ i))) ∧
      ∀ c₀ k, (cond c₀ g f k).isSome → ∃ c, src c = (c₀, k) := by
  obtain ⟨key, hstar⟩ := h
  have hocc : ∀ (Φ : RawConstellation signature) (o : Φ.Occurrence),
      Φ o.val = some (Φ.starAt o) := fun Φ o => (Option.some_get o.property).symm
  let src : F.Occurrence → Bool × Nat := fun c =>
    Sum.elim (fun k => (false, k.val)) (fun k => (true, k.val)) (key.forward c)
  have hl : ∀ c k, key.forward c = .inl k → src c = (false, k.val) := fun c k hk => by
    show Sum.elim _ _ (key.forward c) = _
    rw [hk]
    rfl
  have hr : ∀ c k, key.forward c = .inr k → src c = (true, k.val) := fun c k hk => by
    show Sum.elim _ _ (key.forward c) = _
    rw [hk]
    rfl
  refine ⟨src, fun c c' hcc => ?_, fun c c₀ k hsrc => ?_, fun c₀ k hk => ?_⟩
  · have hkey : key.forward c = key.forward c' := by
      rcases hc : key.forward c with k | k <;> rcases hc' : key.forward c' with k' | k'
      · rw [hl c k hc, hl c' k' hc'] at hcc
        exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj hcc).2)
      · rw [hl c k hc, hr c' k' hc'] at hcc
        exact absurd (Prod.mk.inj hcc).1 (by decide)
      · rw [hr c k hc, hl c' k' hc'] at hcc
        exact absurd (Prod.mk.inj hcc).1 (by decide)
      · rw [hr c k hc, hr c' k' hc'] at hcc
        exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj hcc).2)
    exact (key.leftInv c).symm.trans ((congrArg key.backward hkey).trans (key.leftInv c'))
  · have hs := hstar c
    rcases hc : key.forward c with k' | k'
    · rw [hl c k' hc] at hsrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc
      rw [hc] at hs
      exact ⟨f.starAt k', hocc f k', (hocc F c).trans (congrArg some hs)⟩
    · rw [hr c k' hc] at hsrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc
      rw [hc] at hs
      exact ⟨g.starAt k', hocc g k', (hocc F c).trans (congrArg some hs)⟩
  · cases c₀ with
    | false => exact ⟨key.backward (.inl ⟨k, hk⟩), hl _ _ (key.rightInv _)⟩
    | true => exact ⟨key.backward (.inr ⟨k, hk⟩), hr _ _ (key.rightInv _)⟩

/-- **A copairing of two finite constellations is finite** (support; ledger S1.syntax): the
bijection's inverse names the star of the copairing for each star of `f` and of `g`, below their
bounds, so the largest such index bounds the copairing's support
(`LocalisedStellar.exists_bound_family`). No choice: whether an index of `f` or of `g` holds a star
is decidable. -/
theorem CopairOf.supportBelow (h : CopairOf i f g F) {Nf Ng : Nat} (hNf : f.SupportBelow Nf)
    (hNg : g.SupportBelow Ng) : ∃ N, F.SupportBelow N := by
  obtain ⟨key, -⟩ := h
  obtain ⟨bf, hbf⟩ := LocalisedStellar.exists_bound_family fun j : Fin Nf =>
    if hj : (f j.val).isSome = true then (key.backward (.inl ⟨j.val, hj⟩)).val else 0
  obtain ⟨bg, hbg⟩ := LocalisedStellar.exists_bound_family fun j : Fin Ng =>
    if hj : (g j.val).isSome = true then (key.backward (.inr ⟨j.val, hj⟩)).val else 0
  refine ⟨bf + bg + 1, fun n hn => ?_⟩
  have hc : key.backward (key.forward ⟨n, hn⟩) = ⟨n, hn⟩ := key.leftInv _
  rcases hk : key.forward ⟨n, hn⟩ with k | k
  · rw [hk] at hc
    have hb : (key.backward (.inl k)).val ≤ bf := by
      have hb' : (if hj : (f k.val).isSome = true then (key.backward (.inl ⟨k.val, hj⟩)).val
          else 0) ≤ bf := hbf ⟨k.val, hNf k.val k.property⟩
      rwa [dite_eq_left k.property] at hb'
    have e : (key.backward (.inl k)).val = n := congrArg Subtype.val hc
    omega
  · rw [hk] at hc
    have hb : (key.backward (.inr k)).val ≤ bg := by
      have hb' : (if hj : (g k.val).isSome = true then (key.backward (.inr ⟨k.val, hj⟩)).val
          else 0) ≤ bg := hbg ⟨k.val, hNg k.val k.property⟩
      rwa [dite_eq_left k.property] at hb'
    have e : (key.backward (.inr k)).val = n := congrArg Subtype.val hc
    omega

/-- **The rays of a tagged star, by reference** (support; ledger S1.syntax): where `F` holds a star
of `Φ` with its guard tagged, its ray at a position is the tagged ray of `Φ`'s at that position.
No choice. -/
theorem rayRef_of_tagged {Φ : RawConstellation signature} {n k : Nat} {s : RawStar signature}
    {c₀ : Bool} (hs : Φ k = some s) (hF : F n = some (s.mapRays (tagRay c₀ i))) (p : Nat) :
    F.rayRef n p = (Φ.rayRef k p).map (tagRay c₀ i) := by
  rw [rayRef_eq_rayAt hF, rayRef_eq_rayAt hs, starRayAt_mapRays]

end Stars

/-! ## Closure: the copairing of two arrows, before any congruence

Its shape, typing and support; the disjointness of its guards; its relation; exhaustiveness; and
determinacy, as separate steps; then the closure of the case-defined arrows. -/

section Closure

variable {A B C : CaseSort genSignature.Base} {f g F : RawConstellation signature}

/-- **A copairing of two per-star arrows is a per-star arrow `B + C → A`** (support; ledger
S0.sequent): for per-star arrows `f : B → A` and `g : C → A` (`PerStarArrow`: finite, typed, each
star with one `+` ray at the input and one `−` ray at the output, and pads), every copairing is one
at `⊢ (B + C)^⊥, A`.
- *Typed, with the scopes kept*: each star is typed under its source star's own sort context
  (`rayTyped_tagRay_iff`).
- *The arrow shape, with the pads kept*: tagging keeps every ray's sign and site
  (`tagRay_eq_siteRay`), so each star has its one `+` ray at the input, its one `−` ray at the
  output, and its source star's pads at their positions.
- *Finite support*: the bijection's inverse names its stars from those of the operands, below
  their bounds (`CopairOf.supportBelow`).
No split condition is asked or given: that is `copairOf_guards_apart`. No choice. -/
theorem copairOf_perStarArrow (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    PerStarArrow (arrowTyping (.sum B C) A) 0 1 F := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, -, hstar, -⟩ := hF.sides
  refine ⟨?_, fun n s' hs' => ?_, fun {n p c' ℓ u} h => ?_, fun n hn => ?_, fun n hn => ?_,
    fun {n p p' c' ℓ u u'} h h' => ?_⟩
  · obtain ⟨Nf, hNf⟩ := hf.support
    obtain ⟨Ng, hNg⟩ := hg.support
    exact hF.supportBelow hNf hNg
  · rcases hsc : src ⟨n, by rw [hs']; rfl⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain rfl : s.mapRays (tagRay c₀ (rootSite 0)) = s' := Option.some.inj (hFs.symm.trans hs')
    obtain ⟨Γ, hΓ⟩ := (hop c₀).typed k s hs
    exact ⟨Γ, fun j => (rayTyped_tagRay_iff c₀
      ((hop c₀).arrowRay (rayRef_of_lt hs j.isLt))).mpr (hΓ j)⟩
  · rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    rw [rayRef_of_tagged hs hFs] at h
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr) he with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · rcases hsc : src ⟨n, hn⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain ⟨p, π, hp⟩ := (hop c₀).shape.input k (by unfold Occurs; rw [hs]; rfl)
    refine ⟨p, injTerm c₀ π, ?_⟩
    rw [rayRef_of_tagged hs hFs, hp]
    exact congrArg some (tagRay_siteRay_true c₀ _ π)
  · rcases hsc : src ⟨n, hn⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain ⟨p, t, hp⟩ := (hop c₀).shape.output k (by unfold Occurs; rw [hs]; rfl)
    refine ⟨p, t, ?_⟩
    rw [rayRef_of_tagged hs hFs, hp]
    rfl
  · rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    rw [rayRef_of_tagged hs hFs] at h h'
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp h'
    rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr) he with ⟨rfl, rfl, π, rfl, -⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr') he' with ⟨hb, -, π', rfl, -⟩ |
        ⟨hb, -, rfl⟩
    · exact (hop c₀).shape.uniq hr hr'
    · cases hb
    · cases hb
    · exact (hop c₀).shape.uniq hr hr'

/-- **Disjointness: the guards of a copairing are pairwise non-unifiable** (support; ledger
S0.H3c; B10's split shape; the review of #519, item 9: "prove disjointness/exhaustiveness/
determinacy before congruence"): for R_c-shaped `f : B → A` and `g : C → A`, the guards of two
distinct stars of a copairing do not unify, their variables kept apart. Two stars of one branch
are tagged stars of two distinct stars of one operand, whose guards do not unify
(`arrow_guards_apart`), and `inl` and `inr` are injective; two stars of the two branches have
their guards under `inl` and under `inr`, which no substitutions make equal (`injTerm_inj`). So
the copairing's stars are the alternatives of one well-shaped split at its input, the case
distinction on `B + C`. -/
theorem copairOf_guards_apart (hf : RcShaped (arrowTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F) {n n' p p' : Nat} {π π' : Term signature} (hne : n ≠ n')
    (h : F.rayRef n p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : F.rayRef n' p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) :
    ¬ LocalisedStellar.Unifiable π π' := by
  have hop : ∀ c₀ : Bool,
      RcShaped (arrowTyping (projSort c₀ B C) A) (arrowPlacement 0 1) (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  have hps : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => perStarArrow_of_rcShaped rfl (hop c₀)
  obtain ⟨src, hinj, hstar, -⟩ := hF.sides
  rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
  rcases hsc' : src ⟨n', RawConstellation.isSome_of_rayRef h'⟩ with ⟨c₀', k'⟩
  obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
  obtain ⟨s', hs', hFs'⟩ := hstar _ c₀' k' hsc'
  rw [rayRef_of_tagged hs hFs] at h
  rw [rayRef_of_tagged hs' hFs'] at h'
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp h'
  rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr) he with ⟨-, -, π₀, rfl, rfl⟩ | ⟨hb, -⟩
  · rcases tagRay_eq_siteRay ((hps c₀').arrowRay hr') he' with ⟨-, -, π₀', rfl, rfl⟩ | ⟨hb, -⟩
    · rintro ⟨α, β, e⟩
      rw [subst_injTerm, subst_injTerm] at e
      obtain ⟨hcc, e₀⟩ := injTerm_inj e
      subst hcc
      have hkk : k ≠ k' := fun hkk => hne (by
        subst hkk
        exact congrArg Subtype.val (hinj _ _ (hsc.trans hsc'.symm)))
      exact arrow_guards_apart rfl (hop c₀) hkk hr hr' ⟨α, β, e₀⟩
    · cases hb
  · cases hb

/-- **A copairing of two R_c-shaped arrows is R_c-shaped** (support; ledger S0.sequent): a per-star
arrow (`copairOf_perStarArrow`) with a star and pairwise non-unifiable guards
(`copairOf_guards_apart`), so R_c-shaped at `⊢ (B + C)^⊥, A` (`rcShaped_of_arrowShape`). -/
theorem copairOf_rcShaped (hf : RcShaped (arrowTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F) :
    RcShaped (arrowTyping (.sum B C) A) (arrowPlacement 0 1) F := by
  have hp := copairOf_perStarArrow (perStarArrow_of_rcShaped rfl hf)
    (perStarArrow_of_rcShaped rfl hg) hF
  refine rcShaped_of_arrowShape rfl rfl hp.shape hp.typed hp.support ?_
    fun hne h h' => copairOf_guards_apart hf hg hF hne h h'
  obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hf
  obtain ⟨src, -, -, hsurj⟩ := hF.sides
  obtain ⟨c, -⟩ := hsurj false k hk
  exact ⟨c.val, c.property⟩

/-- **The relation of a copairing** (support; ledger S0.sequent; TFb record 7230026267 §2, l. 49:
"C(A+B, C) ≅ C(A, C) × C(B, C) by copairing"): for per-star arrows `f : B → A` and `g : C → A`,
every copairing relates `inl u` to the outputs that `f` relates `u` to, `inr u` to those that `g`
relates `u` to, and nothing else. An equality of relations. Each pair comes from one star, under
its source star's own sort context and substitution. No choice. -/
theorem arrowRel_copairOf (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) (rootSite 0) (rootSite 1)
        F x y ↔
      (∃ u, x = inlTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping B A) 0 1)
        (rootSite 0) (rootSite 1) f u y) ∨
      (∃ u, x = inrTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping C A) 0 1)
        (rootSite 0) (rootSite 1) g u y) := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, -, hstar, hsurj⟩ := hF.sides
  have key : ArrowRel genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) (rootSite 0)
      (rootSite 1) F x y ↔ ∃ c₀ u, x = injTerm c₀ u ∧
        ArrowRel genSignature (arrowLocation (arrowTyping (projSort c₀ B C) A) 0 1) (rootSite 0)
          (rootSite 1) (cond c₀ g f) u y := by
    constructor
    · rintro ⟨n, s', Γ, hs', hΓ', p, q, π', t, hp, hq, σ, hσ, rfl, rfl⟩
      rcases hsc : src ⟨n, by rw [hs']; rfl⟩ with ⟨c₀, k⟩
      obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
      obtain rfl : s.mapRays (tagRay c₀ (rootSite 0)) = s' :=
        Option.some.inj (hFs.symm.trans hs')
      have hray : ∀ j : Fin s.1, ArrowRay (rootSite 0) (rootSite 1) (s.2 j) := fun j =>
        (hop c₀).arrowRay (rayRef_of_lt hs j.isLt)
      have hΓ : ∀ j, RayTyped genSignature (arrowLocation (arrowTyping (projSort c₀ B C) A) 0 1)
          Γ (s.2 j) := fun j => (rayTyped_tagRay_iff c₀ (hray j)).mp (hΓ' j)
      rcases tagRay_eq_siteRay (hray p) hp with ⟨-, -, π, hπ, rfl⟩ | ⟨hb, -⟩
      · rcases tagRay_eq_siteRay (hray q) hq with ⟨hb, -⟩ | ⟨-, -, hq'⟩
        · cases hb
        · exact ⟨c₀, Term.subst σ π, subst_injTerm σ c₀ π,
            k, s, Γ, hs, hΓ, p, q, π, t, hπ, hq', σ, hσ, rfl, rfl⟩
      · cases hb
    · rintro ⟨c₀, u, rfl, k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
      obtain ⟨c, hsc⟩ := hsurj c₀ k (by rw [hs]; rfl)
      obtain ⟨s₂, hs₂, hFs⟩ := hstar c c₀ k hsc
      obtain rfl : s₂ = s := Option.some.inj (hs₂.symm.trans hs)
      have hray : ∀ j : Fin s₂.1, ArrowRay (rootSite 0) (rootSite 1) (s₂.2 j) := fun j =>
        (hop c₀).arrowRay (rayRef_of_lt hs j.isLt)
      refine ⟨c.val, _, Γ, hFs, fun j => (rayTyped_tagRay_iff c₀ (hray j)).mpr (hΓ j), p, q,
        injTerm c₀ π, t, ?_, ?_, σ, hσ, subst_injTerm σ c₀ π, rfl⟩
      · show tagRay c₀ (rootSite 0) (s₂.2 p) = _
        rw [hp, tagRay_siteRay_true]
      · show tagRay c₀ (rootSite 0) (s₂.2 q) = _
        rw [hq]
        rfl
  rw [key]
  constructor
  · rintro ⟨c₀, u, rfl, h⟩
    cases c₀
    · exact .inl ⟨u, rfl, h⟩
    · exact .inr ⟨u, rfl, h⟩
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · exact ⟨false, u, rfl, h⟩
    · exact ⟨true, u, rfl, h⟩

/-- **Exhaustiveness: a copairing of two exhaustive arrows is exhaustive** (support; ledger
S0.sequent; B19): for per-star arrows `f : B → A` and `g : C → A`, exhaustive at their inputs,
every copairing is exhaustive at `B + C`. A closed value of `B + C` is `inl u` or `inr u`, with `u`
a value of the summand (`isValue_sum_inv`), which `f`, or `g`, relates to something; so does the
copairing (`arrowRel_copairOf`, `exhaustiveAt_iff_arrowRel`). No choice. -/
theorem copairOf_exhaustiveAt (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (hfe : ExhaustiveAt genSignature (arrowLocation (arrowTyping B A) 0 1) (rootSite 0) B f)
    (hge : ExhaustiveAt genSignature (arrowLocation (arrowTyping C A) 0 1) (rootSite 0) C g) :
    ExhaustiveAt genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) (rootSite 0)
      (.sum B C) F := by
  refine (exhaustiveAt_iff_arrowRel (copairOf_perStarArrow hf hg hF).shape).mpr fun v hv => ?_
  rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · obtain ⟨d, hd⟩ := (exhaustiveAt_iff_arrowRel hf.shape).mp hfe u hu
    exact ⟨d, (arrowRel_copairOf hf hg hF _ d).mpr (.inl ⟨u, rfl, hd⟩)⟩
  · obtain ⟨d, hd⟩ := (exhaustiveAt_iff_arrowRel hg.shape).mp hge u hu
    exact ⟨d, (arrowRel_copairOf hf hg hF _ d).mpr (.inr ⟨u, rfl, hd⟩)⟩

/-- **Determinacy: a copairing of two determinate arrows is determinate** (support; ledger
S0.sequent; B19): for R_c-shaped `f : B → A` and `g : C → A`, both literally determinate, every
copairing is. Each star's output is its source star's, whose variables occur in the source guard
`π` (`determinate_iff_outputs`), so in the tagged guard `inl π`, or `inr π`
(`hasVar_injTerm`). -/
theorem copairOf_determinate (hf : RcShaped (arrowTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F)
    (hfd : Determinate (arrowLocation (arrowTyping B A) 0 1) (arrowPlacement 0 1) f)
    (hgd : Determinate (arrowLocation (arrowTyping C A) 0 1) (arrowPlacement 0 1) g) :
    Determinate (arrowLocation (arrowTyping (.sum B C) A) 0 1) (arrowPlacement 0 1) F := by
  have hout : ∀ c₀ : Bool, ∀ k p q π t,
      (cond c₀ g f).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      (cond c₀ g f).rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x := fun c₀ => by
    cases c₀
    · exact (determinate_iff_outputs rfl rfl hf).mp hfd
    · exact (determinate_iff_outputs rfl rfl hg).mp hgd
  have hps : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by
      cases c₀
      · exact perStarArrow_of_rcShaped rfl hf
      · exact perStarArrow_of_rcShaped rfl hg
  refine (determinate_iff_outputs rfl rfl (copairOf_rcShaped hf hg hF)).mpr
    fun n p q π t hp hq x hx => ?_
  obtain ⟨src, -, hstar, -⟩ := hF.sides
  rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef hp⟩ with ⟨c₀, k⟩
  obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
  rw [rayRef_of_tagged hs hFs] at hp hq
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp hq
  rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr) he with ⟨-, -, π₀, rfl, rfl⟩ | ⟨hb, -⟩
  · rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr') he' with ⟨hb, -⟩ | ⟨-, -, rfl⟩
    · cases hb
    · exact hasVar_injTerm.mpr (hout c₀ k p q π₀ t hr hr' x hx)
  · cases hb

/-- **A copairing of two R_c-shaped members is an R_c-shaped member of `⊢ (B + C)^⊥, A`**
(generated; ledger G1.comp, given S0.* and S1.syntax): R_c-shaped (`copairOf_rcShaped`) and
exhaustive (`copairOf_exhaustiveAt`, the operands being exhaustive, as members are by IC6), so a
member (IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`). Determinacy is neither asked
nor given: `copairOf_caseArrow` adds it. η's composites are read through this form
(`copairOf_eta_member`). -/
theorem copairOf_rcShaped_member (hf : RcShaped (arrowTyping B A) (arrowPlacement 0 1) f)
    (hfm : arrowSequent (arrowTyping B A) 0 1 f)
    (hg : RcShaped (arrowTyping C A) (arrowPlacement 0 1) g)
    (hgm : arrowSequent (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    RcShaped (arrowTyping (.sum B C) A) (arrowPlacement 0 1) F ∧
      arrowSequent (arrowTyping (.sum B C) A) 0 1 F := by
  have hFs := copairOf_rcShaped hf hg hF
  exact ⟨hFs, (arrowSequent_iff_exhaustiveAt rfl rfl hFs).mpr (copairOf_exhaustiveAt
    (perStarArrow_of_rcShaped rfl hf) (perStarArrow_of_rcShaped rfl hg) hF
    ((arrowSequent_iff_exhaustiveAt rfl rfl hf).mp hfm)
    ((arrowSequent_iff_exhaustiveAt rfl rfl hg).mp hgm))⟩

/-- **Closure: a copairing of two case-defined arrows is a case-defined arrow `B + C → A`, with
the relation `[R_f, R_g]`** (generated; ledger G1.comp, given S0.* and S1.syntax; TFb record
7230026267 §2, ll. 49 and 58, "Existence is by membership"; the review of #519, item 9): for
case-defined `f : B → A` and `g : C → A`, every copairing is R_c-shaped (`copairOf_rcShaped`, by
the disjointness of its guards), determinate (`copairOf_determinate`), and exhaustive
(`copairOf_exhaustiveAt`, `f` and `g` being members), so a member of `⊢ (B + C)^⊥, A`
(`copairOf_rcShaped_member`), and its relation is `arrowRel_copairOf`'s. No principal unifier, no
`HMGU`: the copairing is no execution. -/
theorem copairOf_caseArrow (hf : CaseArrow (arrowTyping B A) 0 1 f)
    (hg : CaseArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    CaseArrow (arrowTyping (.sum B C) A) 0 1 F ∧ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) (rootSite 0)
          (rootSite 1) F x y ↔
        (∃ u, x = inlTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping B A) 0 1)
          (rootSite 0) (rootSite 1) f u y) ∨
        (∃ u, x = inrTerm u ∧ ArrowRel genSignature (arrowLocation (arrowTyping C A) 0 1)
          (rootSite 0) (rootSite 1) g u y) := by
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  exact ⟨⟨⟨copairOf_rcShaped hfs hgs hF,
      copairOf_determinate hfs hgs hF hf.1.determinate hg.1.determinate⟩,
    (copairOf_rcShaped_member hfs hf.2 hgs hg.2 hF).2⟩,
    arrowRel_copairOf (perStarArrow_of_rcShaped rfl hfs) (perStarArrow_of_rcShaped rfl hgs) hF⟩

end Closure

/-! ## Witness independence, β and η

The copairing respects `≃_c` in each argument, whatever the indexing of its stars; every composite
of an injection with it, by execution, is `≃_c` to the corresponding arrow; and the copairing of
the composites of `h` with the two injections is `≃_c` to `h`. `HMGU` enters in the existence of
the composites only (`copairOfLaws_executions`). -/

section Laws

variable {A B C : CaseSort genSignature.Base} {f g h k F E E₁ E₂ : RawConstellation signature}

/-- **Witness independence: the copairing respects `≃_c` in each argument, and does not depend on
the representatives or on the indexing** (generated; ledger G1.comp, given S0.* and S1.syntax; the
review of #519, item 9: "closure, β/η and witness independence"): for case-defined `f ≃_c f'` and
`g ≃_c g'`, every copairing of `f` and `g` is `≃_c` to every copairing of `f'` and `g'`. Both are
case-defined (`copairOf_caseArrow`), with relations `[R_f, R_g]` and `[R_f', R_g']`, which are
equal, `≃_c` being equality of the relations (D1-b). With `f = f'` and `g = g'`: any two
copairings of one pair, however their stars are indexed, are `≃_c`. -/
theorem copairOf_congr {f' g' F' : RawConstellation signature}
    (hf : CaseArrow (arrowTyping B A) 0 1 f) (hf' : CaseArrow (arrowTyping B A) 0 1 f')
    (hg : CaseArrow (arrowTyping C A) 0 1 g) (hg' : CaseArrow (arrowTyping C A) 0 1 g')
    (hff : EquivC (arrowLocation (arrowTyping B A) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowTyping C A) 0 1) g g')
    (hF : CopairOf (rootSite 0) f g F) (hF' : CopairOf (rootSite 0) f' g' F') :
    EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) F F' := by
  obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hf hg hF
  obtain ⟨hFc', hFrel'⟩ := copairOf_caseArrow hf' hg' hF'
  have hfr := (equivC_iff_arrowRel_arrowTyping hf hf').mp hff
  have hgr := (equivC_iff_arrowRel_arrowTyping hg hg').mp hgg
  refine (equivC_iff_arrowRel_arrowTyping hFc hFc').mpr fun x y => ?_
  rw [hFrel, hFrel']
  exact or_congr (exists_congr fun u => and_congr_right fun _ => hfr u y)
    (exists_congr fun u => and_congr_right fun _ => hgr u y)

/-- **β: `[f, g] ∘ ι₁ ≃_c f` and `[f, g] ∘ ι₂ ≃_c g`, for every execution** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 64, "[f, g]∘inl ~ps f";
IK report l. 334, "β by execution ([f, g]∘inl ~ps f …)"): for case-defined `f : B → A` and
`g : C → A`, every copairing `F`, and every composite of `ι₁` (resp. `ι₂`) with `F`, by execution
(`CompositeExecution`), is `≃_c` to `f` (resp. `g`). Lemma A gives the composite's relation,
`R_F ∘ R_{ι₁} = {(u, y) : (inl u, y) ∈ R_F}`, which is `R_f` (`copairOf_caseArrow`); D1-b gives
`≃_c`. Only `≃_c` is claimed, not the sources' `~ps`. Existence is `copairOfLaws_executions`. -/
theorem copairOf_beta (hf : CaseArrow (arrowTyping B A) 0 1 f)
    (hg : CaseArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    (∀ E, CompositeExecution 1 (injArrow false) F E →
        EquivC (arrowLocation (arrowTyping B A) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 (injArrow true) F E →
        EquivC (arrowLocation (arrowTyping C A) 0 1) E g := by
  obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hf hg hF
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping (caseArrow_injArrow_false (C := C)) hFc hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hf).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow (C := C) false x y).mp hy
      rcases (hFrel _ z).mp hyz with ⟨u, hu, hz⟩ | ⟨u, hu, -⟩
      · rwa [← inlTerm_inj hu] at hz
      · exact absurd hu inlTerm_ne_inrTerm
    · intro hz
      have hx := ((valueFunction_arrowRel hf).1 x z hz).1
      exact ⟨inlTerm x, (arrowRel_injArrow (C := C) false x _).mpr ⟨hx, rfl⟩,
        (hFrel _ z).mpr (.inl ⟨x, rfl, hz⟩)⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping (caseArrow_injArrow_true (B := B)) hFc hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hg).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow (B := B) true x y).mp hy
      rcases (hFrel _ z).mp hyz with ⟨u, hu, -⟩ | ⟨u, hu, hz⟩
      · exact absurd hu.symm inlTerm_ne_inrTerm
      · rwa [← inrTerm_inj hu] at hz
    · intro hz
      have hx := ((valueFunction_arrowRel hg).1 x z hz).1
      exact ⟨inrTerm x, (arrowRel_injArrow (B := B) true x _).mpr ⟨hx, rfl⟩,
        (hFrel _ z).mpr (.inr ⟨x, rfl, hz⟩)⟩

/-- **Lemma A without determinacy, at the fixed typing** (support; ledger S0.exec): for an
R_c-shaped member `f : A → B` with a functional relation and an R_c-shaped member `g : B → C`,
every composite, by execution, is an R_c-shaped member of `⊢ A^⊥, C` with relation `R_g ∘ R_f`.
`CaseTyped.Composition`'s `composite_execution_shaped`, read at the typing `[A, B, C]` and carried
to the fixed typing, as `composite_arrowTyping` carries Lemma A. `g` need not be determinate. -/
theorem composite_shaped_arrowTyping
    (hfs : RcShaped (arrowTyping A B) (arrowPlacement 0 1) f)
    (hfm : arrowSequent (arrowTyping A B) 0 1 f)
    (hffun : ∀ x y y', ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0)
        (rootSite 1) f x y →
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
        f x y' → y = y')
    (hgs : RcShaped (arrowTyping B C) (arrowPlacement 0 1) g)
    (hgm : arrowSequent (arrowTyping B C) 0 1 g) (hE : CompositeExecution 1 f g E) :
    RcShaped (arrowTyping A C) (arrowPlacement 0 1) E ∧ arrowSequent (arrowTyping A C) 0 1 E ∧
      ∀ x z, ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0)
          (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0)
            (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation (arrowTyping B C) 0 1) (rootSite 0) (rootSite 1)
            g y z := by
  let κ : Nat → Option (CaseSort genSignature.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  have hsf : arrowSequent κ 0 1 = arrowSequent (arrowTyping A B) 0 1 :=
    arrowSequent_congr h0 rfl h1 rfl
  have hsg : arrowSequent κ 1 2 = arrowSequent (arrowTyping B C) 0 1 :=
    arrowSequent_congr h1 rfl h2 rfl
  have hsE : arrowSequent κ 0 2 = arrowSequent (arrowTyping A C) 0 1 :=
    arrowSequent_congr h0 rfl h2 rfl
  obtain ⟨ρ₀, ρ₁, hρ, hE'⟩ := hE
  rw [← arrowLocation_arrowTyping h0 h1] at hffun
  obtain ⟨hEs, hEm, hErel⟩ := composite_execution_shaped hρ h0 h1 h2
    ((rcShaped_arrow_congr (κ := κ) (κ' := arrowTyping A B) (a := 0) (b := 1) (a' := 0)
      (b' := 1) rfl rfl).mpr hfs) ((congrFun hsf f).mpr hfm) hffun
    ((rcShaped_arrow_congr (κ := κ) (κ' := arrowTyping B C) (a := 1) (b := 2) (a' := 0)
      (b' := 1) rfl rfl).mpr hgs) ((congrFun hsg g).mpr hgm) hE'
  refine ⟨(rcShaped_arrow_congr (κ := κ) (κ' := arrowTyping A C) (a := 0) (b := 2) (a' := 0)
    (b' := 1) rfl rfl).mp hEs, (congrFun hsE E).mp hEm, ?_⟩
  rw [← arrowLocation_arrowTyping h0 h2, ← arrowLocation_arrowTyping h0 h1,
    ← arrowLocation_arrowTyping h1 h2]
  exact hErel

/-- **Composites of R_c-shaped arrows exist, with principal unifiers, at the fixed typing**
(support; ledger S0.exec, given L.hMGU): `CaseTyped.Composition`'s `composite_exists_execution`,
at R00's root relocations and the typing `[A, B, C]`, as `exists_composite_arrowTyping` reads it
for case-defined arrows. Neither factor need be determinate or exhaustive. -/
theorem exists_composite_shaped_arrowTyping (hMGU : HMGU)
    (hfs : RcShaped (arrowTyping A B) (arrowPlacement 0 1) f)
    (hgs : RcShaped (arrowTyping B C) (arrowPlacement 0 1) g) :
    ∃ E, CompositeExecution 1 f g E := by
  let κ : Nat → Option (CaseSort genSignature.Base) := fun n => [A, B, C][n]?
  have hfs' : RcShaped κ (arrowPlacement 0 1) f :=
    (rcShaped_arrow_congr (κ := κ) (κ' := arrowTyping A B) (a := 0) (b := 1) (a' := 0)
      (b' := 1) rfl rfl).mpr hfs
  have hgs' : RcShaped κ (arrowPlacement 1 2) g :=
    (rcShaped_arrow_congr (κ := κ) (κ' := arrowTyping B C) (a := 1) (b := 2) (a' := 0)
      (b' := 1) rfl rfl).mpr hgs
  obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root (A := A) rfl hfs'
    (exists_occurs_of_rcShaped hfs') (B := B) rfl hgs' (exists_occurs_of_rcShaped hgs')
  exact ⟨E, _, _, compositeRelocations_root, hE⟩

/-- **η: `[h ∘ ι₁, h ∘ ι₂] ≃_c h`, for every member `h`** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): for every member `h` of `⊢ (B + C)^⊥, A`, determinate or not, every
composite `E₁` of `ι₁` with `h` and `E₂` of `ι₂` with `h`, by execution, and every copairing `F`
of `E₁` and `E₂`: `F` is an R_c-shaped member, and `F ≃_c h`. `h` is R_c-shaped (D1-a,
`arrowMembersRcShaped_holds`); `E₁` and `E₂` are R_c-shaped members with relations `R_h ∘ R_{ι₁}`
and `R_h ∘ R_{ι₂}`, the injections being functions (`composite_shaped_arrowTyping`); so `F` is an
R_c-shaped member (`copairOf_rcShaped_member`), with relation `{(inl u, y) : (inl u, y) ∈ R_h} ∪
{(inr u, y) : (inr u, y) ∈ R_h}`, which is `R_h`, a value of `B + C` being an `inl` or an `inr`
(`isValue_sum_inv`); D1-b for R_c-shaped arrows gives `≃_c`.

*Its exact domain.* This is where η holds, and where this proof works: all members, the
case-defined arrows among them (`copairOf_eta`). Determinacy and functionality of `h` are not
used, unlike the product's η, which fails at a member that is no function
(`CaseTyped.PairingCalibration`'s `calPairing_etaFails`): no fixture of a failure is given, there
being none among members. It is a law of the copairing with the two injections, whose composites
with a member stay members because the injections are functions. It is not a universal property
among members: no category of members is defined here, and none is claimed. -/
theorem copairOf_eta_member (hh : arrowSequent (arrowTyping (.sum B C) A) 0 1 h)
    (h₁ : CompositeExecution 1 (injArrow false) h E₁)
    (h₂ : CompositeExecution 1 (injArrow true) h E₂) (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    RcShaped (arrowTyping (.sum B C) A) (arrowPlacement 0 1) F ∧
      arrowSequent (arrowTyping (.sum B C) A) 0 1 F ∧
      EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) F h := by
  obtain ⟨hhs, -⟩ := arrowMembersRcShaped_holds (arrowTyping (.sum B C) A) 0 1 (.sum B C) A rfl
    rfl h hh
  have hι₁ := caseArrow_injArrow_false (B := B) (C := C)
  have hι₂ := caseArrow_injArrow_true (B := B) (C := C)
  obtain ⟨hE₁s, hE₁m, hE₁rel⟩ := composite_shaped_arrowTyping hι₁.1.toRcShaped hι₁.2
    (valueFunction_arrowRel hι₁).2.2 hhs hh h₁
  obtain ⟨hE₂s, hE₂m, hE₂rel⟩ := composite_shaped_arrowTyping hι₂.1.toRcShaped hι₂.2
    (valueFunction_arrowRel hι₂).2.2 hhs hh h₂
  obtain ⟨hFs, hFm⟩ := copairOf_rcShaped_member hE₁s hE₁m hE₂s hE₂m hF
  refine ⟨hFs, hFm, (equivC_iff_arrowRel SortOracle.gen rfl rfl hFs hhs
    (exists_occurs_of_rcShaped hFs) (exists_occurs_of_rcShaped hhs)).mpr fun x y => ?_⟩
  rw [arrowRel_copairOf (perStarArrow_of_rcShaped rfl hE₁s) (perStarArrow_of_rcShaped rfl hE₂s)
    hF]
  constructor
  · rintro (⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩)
    · obtain ⟨v, hv, hvy⟩ := (hE₁rel u y).mp hu
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow (C := C) false u v).mp hv
      exact hvy
    · obtain ⟨v, hv, hvy⟩ := (hE₂rel u y).mp hu
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow (B := B) true u v).mp hv
      exact hvy
  · intro hxy
    have hx := (isValue_of_arrowRel (S := genSignature)
      (arrowLocation_sortAt_input.trans rfl) (arrowLocation_sortAt_output.trans rfl) hxy).1
    rcases isValue_sum_inv hx with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · exact .inl ⟨u, rfl, (hE₁rel u y).mpr ⟨inlTerm u,
        (arrowRel_injArrow (C := C) false u _).mpr ⟨hu, rfl⟩, hxy⟩⟩
    · exact .inr ⟨u, rfl, (hE₂rel u y).mpr ⟨inrTerm u,
        (arrowRel_injArrow (B := B) true u _).mpr ⟨hu, rfl⟩, hxy⟩⟩

/-- **η's composites exist at every member, with principal unifiers** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): a member `h` of `⊢ (B + C)^⊥, A` has a composite with
each injection (`exists_composite_shaped_arrowTyping`, `h` being R_c-shaped by D1-a), and any two
constellations have a copairing (`exists_copairOf`); so `copairOf_eta_member`, quantified over
every composite and every copairing, does not hold by vacuity. `HMGU` enters here only. -/
theorem copairOfEta_member_executions (hMGU : HMGU)
    (hh : arrowSequent (arrowTyping (.sum B C) A) 0 1 h) :
    (∃ E₁, CompositeExecution 1 (injArrow false) h E₁) ∧
      ∃ E₂, CompositeExecution 1 (injArrow true) h E₂ := by
  obtain ⟨hhs, -⟩ := arrowMembersRcShaped_holds (arrowTyping (.sum B C) A) 0 1 (.sum B C) A rfl
    rfl h hh
  exact ⟨exists_composite_shaped_arrowTyping hMGU
      (caseArrow_injArrow_false (B := B) (C := C)).1.toRcShaped hhs,
    exists_composite_shaped_arrowTyping hMGU
      (caseArrow_injArrow_true (B := B) (C := C)).1.toRcShaped hhs⟩

/-- **η: `[h ∘ ι₁, h ∘ ι₂] ≃_c h`, for every execution** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; TFb record 7230026267 §2, l. 65, "η by the repaired η-ref"; the review of
#519, item 9): for a case-defined `h : B + C → A`, every composite `E₁` of `ι₁` with `h` and `E₂`
of `ι₂` with `h`, by execution, and every copairing of `E₁` and `E₂`, is `≃_c` to `h`:
`copairOf_eta_member` at a case-defined arrow, a member. As for products, η comes from D1-b, the
relations' equality, rather than from TFb's η-ref. Existence is `copairOfLaws_executions`, with
`exists_copairOf`. -/
theorem copairOf_eta (hh : CaseArrow (arrowTyping (.sum B C) A) 0 1 h)
    (h₁ : CompositeExecution 1 (injArrow false) h E₁)
    (h₂ : CompositeExecution 1 (injArrow true) h E₂) (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) F h :=
  (copairOf_eta_member hh.2 h₁ h₂ hF).2.2

/-- **Uniqueness of the mediating arrow, on representatives** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 49, "by copairing, unique up to ≃_c",
and l. 58, "uniqueness by separation"): a case-defined `k : B + C → A` with some composite with
`ι₁` that is `≃_c` to `f`, and some composite with `ι₂` that is `≃_c` to `g`, is `≃_c` to every
copairing of `f` and `g`. By η, `k` is `≃_c` to a copairing of its two composites
(`copairOf_eta`, `exists_copairOf`), which witness independence makes `≃_c` to every copairing of
`f` and `g` (`copairOf_congr`). -/
theorem copairOf_unique (hf : CaseArrow (arrowTyping B A) 0 1 f)
    (hg : CaseArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (hk : CaseArrow (arrowTyping (.sum B C) A) 0 1 k)
    (h₁ : CompositeExecution 1 (injArrow false) k E₁)
    (he₁ : EquivC (arrowLocation (arrowTyping B A) 0 1) E₁ f)
    (h₂ : CompositeExecution 1 (injArrow true) k E₂)
    (he₂ : EquivC (arrowLocation (arrowTyping C A) 0 1) E₂ g) :
    EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) k F := by
  obtain ⟨F', hF'⟩ := exists_copairOf (rootSite 0) E₁ E₂
  have hE₁c := (composite_arrowTyping (caseArrow_injArrow_false (C := C)) hk h₁).1
  have hE₂c := (composite_arrowTyping (caseArrow_injArrow_true (B := B)) hk h₂).1
  exact (copairOf_eta hk h₁ h₂ hF').symm.trans (copairOf_congr hE₁c hf hE₂c hg he₁ he₂ hF' hF)

/-- **The laws' composites exist, with principal unifiers** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): for case-defined `f`, `g` and `h`, every copairing of `f`
and `g` has a composite with each injection, and `h` has a composite with each injection; a
copairing of any two constellations exists with no hypothesis (`exists_copairOf`). So neither β nor
η, quantified over every execution and every copairing, holds by vacuity. `HMGU` enters here, in
the existence of composites, only. -/
theorem copairOfLaws_executions (hMGU : HMGU) (hf : CaseArrow (arrowTyping B A) 0 1 f)
    (hg : CaseArrow (arrowTyping C A) 0 1 g)
    (hh : CaseArrow (arrowTyping (.sum B C) A) 0 1 h) :
    (∀ F, CopairOf (rootSite 0) f g F →
        (∃ E, CompositeExecution 1 (injArrow false) F E) ∧
          ∃ E, CompositeExecution 1 (injArrow true) F E) ∧
      (∃ E₁, CompositeExecution 1 (injArrow false) h E₁) ∧
      (∃ E₂, CompositeExecution 1 (injArrow true) h E₂) ∧
      ∀ E₁ E₂, ∃ F, CopairOf (rootSite 0) E₁ E₂ F :=
  ⟨fun _ hF =>
      ⟨exists_composite_arrowTyping hMGU (caseArrow_injArrow_false (C := C))
          (copairOf_caseArrow hf hg hF).1,
        exists_composite_arrowTyping hMGU (caseArrow_injArrow_true (B := B))
          (copairOf_caseArrow hf hg hF).1⟩,
    exists_composite_arrowTyping hMGU (caseArrow_injArrow_false (C := C)) hh,
    exists_composite_arrowTyping hMGU (caseArrow_injArrow_true (B := B)) hh,
    fun E₁ E₂ => exists_copairOf (rootSite 0) E₁ E₂⟩

/-- **The universal property, on representatives, with the mediating arrow quantified** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; IK report l. 331, "A + B is a coproduct, with
[f, g]"): P3's target `Naturals.coproductsNat`, read at the generated types and the fixed typing,
its mediating arrow given by the copairing. For case-defined `f : B → A` and `g : C → A` there is
a case-defined `h : B + C → A` every composite of which with `ι₁` is `≃_c` to `f`, and with `ι₂`
to `g`, and every case-defined `k` with one such composite on each side is `≃_c` to `h`. No
`HMGU`: the mediating arrow is the written-out copairing, and the composites' existence is
`copairOfLaws_executions`. -/
theorem injArrow_universal (hf : CaseArrow (arrowTyping B A) 0 1 f)
    (hg : CaseArrow (arrowTyping C A) 0 1 g) :
    ∃ h, CaseArrow (arrowTyping (.sum B C) A) 0 1 h ∧
      (∀ E, CompositeExecution 1 (injArrow false) h E →
        EquivC (arrowLocation (arrowTyping B A) 0 1) E f) ∧
      (∀ E, CompositeExecution 1 (injArrow true) h E →
        EquivC (arrowLocation (arrowTyping C A) 0 1) E g) ∧
      ∀ k, CaseArrow (arrowTyping (.sum B C) A) 0 1 k →
        (∃ E, CompositeExecution 1 (injArrow false) k E ∧
          EquivC (arrowLocation (arrowTyping B A) 0 1) E f) →
        (∃ E, CompositeExecution 1 (injArrow true) k E ∧
          EquivC (arrowLocation (arrowTyping C A) 0 1) E g) →
        EquivC (arrowLocation (arrowTyping (.sum B C) A) 0 1) k h :=
  have hF := copairOf_copairing (rootSite 0) f g
  ⟨_, (copairOf_caseArrow hf hg hF).1, (copairOf_beta hf hg hF).1, (copairOf_beta hf hg hF).2,
    fun _ hk ⟨_, h₁, he₁⟩ ⟨_, h₂, he₂⟩ => copairOf_unique hf hg hF hk h₁ he₁ h₂ he₂⟩

end Laws

/-! ## The bundle: `B + C` is a coproduct in the bundled category -/

section Bundled

variable {A B C : CaseSort genSignature.Base}

namespace CaseArrowRep

/-- **The first injection, as a representative** (support; ledger G1.comp): `ι₁`, the case-defined
arrow `[+(0)(x), −(1)(inl x)] : B → B + C` (`caseArrow_injArrow_false`), whose proof of membership
uses `Classical.choice` (IC6). -/
def inl (B C : CaseSort genSignature.Base) : CaseArrowRep B (.sum B C) :=
  ⟨injArrow false, caseArrow_injArrow_false⟩

/-- **The second injection, as a representative** (support; ledger G1.comp): `ι₂`, the case-defined
arrow `[+(0)(x), −(1)(inr x)] : C → B + C` (`caseArrow_injArrow_true`), whose proof of membership
uses `Classical.choice` (IC6). -/
def inr (B C : CaseSort genSignature.Base) : CaseArrowRep C (.sum B C) :=
  ⟨injArrow true, caseArrow_injArrow_true⟩

/-- **The written-out copairing of two representatives** (support; ledger G1.comp): `copairing`, a
case-defined arrow `B + C → A` (`copairOf_caseArrow`). No copairing is chosen and no `HMGU` is
asked: the constellation is written out. Its proof of membership uses `Classical.choice` (IC6). -/
def copair (f : CaseArrowRep B A) (g : CaseArrowRep C A) : CaseArrowRep (.sum B C) A :=
  ⟨copairing (rootSite 0) f.1 g.1,
    (copairOf_caseArrow f.2 g.2 (copairOf_copairing (rootSite 0) f.1 g.1)).1⟩

/-- **The written-out copairing is a copairing** (support; ledger G1.comp). -/
theorem copair_spec (f : CaseArrowRep B A) (g : CaseArrowRep C A) :
    CopairOf (rootSite 0) f.1 g.1 (copair f g).1 :=
  copairOf_copairing (rootSite 0) f.1 g.1

end CaseArrowRep

namespace CaseHom

/-- **The first injection's class** (support; ledger G1.comp). -/
def inl (B C : CaseSort genSignature.Base) : CaseHom B (.sum B C) :=
  ofRep (CaseArrowRep.inl B C)

/-- **The second injection's class** (support; ledger G1.comp). -/
def inr (B C : CaseSort genSignature.Base) : CaseHom C (.sum B C) :=
  ofRep (CaseArrowRep.inr B C)

/-- **Copairing on the classes** (support; ledger G1.comp, given S0.* and S1.syntax): the class of
the written-out copairing of two representatives (`CaseArrowRep.copair`), the same for all
representatives, by witness independence (`copairOf_congr`). It takes no `HMGU`: the copairing is
no execution. -/
def copair : CaseHom B A → CaseHom C A → CaseHom (.sum B C) A :=
  Quotient.lift₂ (fun f g => ofRep (CaseArrowRep.copair f g)) fun f g f' g' hf hg =>
    Quotient.sound (copairOf_congr f.2 f'.2 g.2 g'.2 hf hg
      (CaseArrowRep.copair_spec f g) (CaseArrowRep.copair_spec f' g'))

/-- **Every copairing computes the copairing class** (generated; ledger G1.comp, given S0.* and
S1.syntax): for representatives `f` and `g`, every copairing of theirs, however its stars are
indexed, lies in the class `copair [f] [g]` (`copairOf_congr`). -/
theorem copair_ofRep (f : CaseArrowRep B A) (g : CaseArrowRep C A)
    {F : RawConstellation signature} (hF : CopairOf (rootSite 0) f.1 g.1 F) :
    copair (ofRep f) (ofRep g) = ofRep ⟨F, (copairOf_caseArrow f.2 g.2 hF).1⟩ :=
  Quotient.sound (copairOf_congr f.2 f.2 g.2 g.2 (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (CaseArrowRep.copair_spec f g) hF)

/-- **β, as an equation of classes: `[f, g] ∘ ι₁ = f`** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU): `copairOf_beta` on the written-out copairing and the chosen
composite. `HMGU` is composition's. -/
theorem copair_inl (hMGU : HMGU) (f : CaseHom B A) (g : CaseHom C A) :
    comp hMGU (inl B C) (copair f g) = f :=
  Quotient.inductionOn₂ f g fun f g => Quotient.sound
    ((copairOf_beta f.2 g.2 (CaseArrowRep.copair_spec f g)).1 _
      (CaseArrowRep.comp_spec hMGU (CaseArrowRep.inl B C) (CaseArrowRep.copair f g)))

/-- **β, as an equation of classes: `[f, g] ∘ ι₂ = g`** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU). -/
theorem copair_inr (hMGU : HMGU) (f : CaseHom B A) (g : CaseHom C A) :
    comp hMGU (inr B C) (copair f g) = g :=
  Quotient.inductionOn₂ f g fun f g => Quotient.sound
    ((copairOf_beta f.2 g.2 (CaseArrowRep.copair_spec f g)).2 _
      (CaseArrowRep.comp_spec hMGU (CaseArrowRep.inr B C) (CaseArrowRep.copair f g)))

/-- **η, as an equation of classes: `[h ∘ ι₁, h ∘ ι₂] = h`** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): `copairOf_eta` on the chosen composites and their written-out
copairing. -/
theorem copair_eta (hMGU : HMGU) (h : CaseHom (.sum B C) A) :
    copair (comp hMGU (inl B C) h) (comp hMGU (inr B C) h) = h :=
  Quotient.inductionOn h fun h => Quotient.sound
    (copairOf_eta h.2 (CaseArrowRep.comp_spec hMGU (CaseArrowRep.inl B C) h)
      (CaseArrowRep.comp_spec hMGU (CaseArrowRep.inr B C) h)
      (CaseArrowRep.copair_spec (CaseArrowRep.comp hMGU (CaseArrowRep.inl B C) h)
        (CaseArrowRep.comp hMGU (CaseArrowRep.inr B C) h)))

/-- **Uniqueness, from η** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU):
a class `h` with `h ∘ ι₁ = f` and `h ∘ ι₂ = g` is `[f, g]`, since `h = [h ∘ ι₁, h ∘ ι₂]`
(`copair_eta`). -/
theorem eq_copair (hMGU : HMGU) {f : CaseHom B A} {g : CaseHom C A} {h : CaseHom (.sum B C) A}
    (h₁ : comp hMGU (inl B C) h = f) (h₂ : comp hMGU (inr B C) h = g) : h = copair f g := by
  rw [← h₁, ← h₂, copair_eta]

end CaseHom

/-- **`B + C`, with the injections' classes, is a coproduct in the bundled category** (generated;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; TFb record 7230026267 §2, l. 57: "The
universal properties: product, coproduct, terminal 1. Existence is by membership, and uniqueness
by separation", and l. 49; the review of #519, item 9): every pair of classes `f : B → A` and
`g : C → A` factors through `ι₁` and `ι₂`, by the copairing (`CaseHom.copair_inl`,
`CaseHom.copair_inr`), and uniquely, by η (`CaseHom.eq_copair`): the category's `IsCoprod`,
relative to every object. So the bundled category has binary coproducts. `HMGU` is the category's
parameter, the existence of its composites; the copairing itself takes none. -/
theorem caseArrowCategory_isCoprod (hMGU : HMGU) (B C : CaseSort genSignature.Base) :
    (caseArrowCategory hMGU).IsCoprod (fun _ => True) (CaseHom.inl B C) (CaseHom.inr B C) :=
  fun _ _ f g => ⟨CaseHom.copair f g,
    ⟨CaseHom.copair_inl hMGU f g, CaseHom.copair_inr hMGU f g⟩,
    fun _ h₁ h₂ => CaseHom.eq_copair hMGU h₁ h₂⟩

/-! ## The independent comparison: FinSet's disjoint union, through #498's comparison -/

/-- **`inl` of a value, a value of the sum** (support; ledger S0.pres): `inl b`. No choice. -/
def valueInl (b : ValueSet B) : ValueSet (.sum B C) :=
  ⟨inlTerm b.1, .inl b.2⟩

/-- **`inr` of a value, a value of the sum** (support; ledger S0.pres): `inr c`. No choice. -/
def valueInr (c : ValueSet C) : ValueSet (.sum B C) :=
  ⟨inrTerm c.1, .inr c.2⟩

/-- **`V_{B + C}` is the disjoint union `V_B ⊔ V_C`** (generated; ledger G1.cmor, given S0.sorts
and S0.pres): `valueInl` and `valueInr` together are a bijection from `V_B ⊕ V_C`, `inl` and `inr`
being injective and apart (`inlTerm_inj`, `inrTerm_inj`, `inlTerm_ne_inrTerm`), and every value of
`B + C` an `inl` or an `inr` of a value, by cases on its derivation. FinSet's coproduct, as
`valuePair_bijective` is its product. No choice. -/
theorem valueSum_bijective :
    Function.Injective (Sum.elim (valueInl (C := C)) (valueInr (B := B))) ∧
      Function.Surjective (Sum.elim (valueInl (C := C)) (valueInr (B := B))) := by
  refine ⟨fun p q h => ?_, fun v => ?_⟩
  · have hv := congrArg Subtype.val h
    cases p with
    | inl b =>
        cases q with
        | inl b' => exact congrArg Sum.inl (Subtype.ext (inlTerm_inj hv))
        | inr c' => exact absurd hv inlTerm_ne_inrTerm
    | inr c =>
        cases q with
        | inl b' => exact absurd hv.symm inlTerm_ne_inrTerm
        | inr c' => exact congrArg Sum.inr (Subtype.ext (inrTerm_inj hv))
  · obtain ⟨t, ht⟩ := v
    cases ht with
    | var hv => exact hv.elim
    | inl hb => exact ⟨.inl ⟨_, hb⟩, rfl⟩
    | inr hc => exact ⟨.inr ⟨_, hc⟩, rfl⟩

namespace CaseHom

/-- **The comparison sends `ι₁` to the first injection of the disjoint union** (generated; ledger
G1.cmor, given S0.* and S1.syntax): `ι₁`'s function sends `b` to `inl b` (`arrowRel_injArrow`). -/
theorem toFun_inl (b : ValueSet B) : toFun (inl B C) b = valueInl b :=
  ((CaseArrowRep.inl B C).toFun_eq_iff b (valueInl b)).mpr
    ((arrowRel_injArrow (C := C) false b.1 _).mpr ⟨b.2, rfl⟩)

/-- **The comparison sends `ι₂` to the second injection of the disjoint union** (generated; ledger
G1.cmor, given S0.* and S1.syntax). -/
theorem toFun_inr (c : ValueSet C) : toFun (inr B C) c = valueInr c :=
  ((CaseArrowRep.inr B C).toFun_eq_iff c (valueInr c)).mpr
    ((arrowRel_injArrow (B := B) true c.1 _).mpr ⟨c.2, rfl⟩)

/-- **The comparison sends the copairing to the copairing of functions, on `inl`** (generated;
ledger G1.cmor, given S0.* and S1.syntax): the function of `[f, g]` sends `inl b` to `f b`, from
the copairing's relation (`copairOf_caseArrow`). The copairing itself stays syntax; this equation
is a theorem about its classes. -/
theorem toFun_copair_inl (f : CaseHom B A) (g : CaseHom C A) (b : ValueSet B) :
    toFun (copair f g) (valueInl b) = toFun f b :=
  Quotient.inductionOn₂ f g fun f g =>
    ((CaseArrowRep.copair f g).toFun_eq_iff (valueInl b) _).mpr
      (((copairOf_caseArrow f.2 g.2 (CaseArrowRep.copair_spec f g)).2 _ _).mpr
        (.inl ⟨b.1, rfl, f.arrowRel_toFun b⟩))

/-- **The comparison sends the copairing to the copairing of functions, on `inr`** (generated;
ledger G1.cmor, given S0.* and S1.syntax): the function of `[f, g]` sends `inr c` to `g c`. -/
theorem toFun_copair_inr (f : CaseHom B A) (g : CaseHom C A) (c : ValueSet C) :
    toFun (copair f g) (valueInr c) = toFun g c :=
  Quotient.inductionOn₂ f g fun f g =>
    ((CaseArrowRep.copair f g).toFun_eq_iff (valueInr c) _).mpr
      (((copairOf_caseArrow f.2 g.2 (CaseArrowRep.copair_spec f g)).2 _ _).mpr
        (.inr ⟨c.1, rfl, g.arrowRel_toFun c⟩))

end CaseHom

/-- **The independent check: `B + C` is a coproduct, through FinSet** (generated; ledger G1.cmor,
given S0.*, S1.syntax, S1.wire and L.hMGU; TFb record 7230026267 §3, l. 103, "with FinSet as an
oracle only"; the review of #519, item 9, "independent comparison"): the same universal property
as `caseArrowCategory_isCoprod`, derived without the copairing, from FinSet's disjoint union
through #498's comparison: it keeps composition (`CaseHom.toFun_comp`), is faithful
(`CaseHom.toFun_injective`) and full (`CaseHom.toFun_surjective`), and sends `B + C` and its
injections to `V_B ⊔ V_C` and the injections of the disjoint union (`valueSum_bijective`,
`CaseHom.toFun_inl`, `CaseHom.toFun_inr`). The factorisation it finds is the class whose function
is `f` on `inl` and `g` on `inr`, which is the copairing's (`CaseHom.toFun_copair_inl`,
`CaseHom.toFun_copair_inr`). The function is read off the bijection by `Classical.choose`. A
second derivation, not the proof. -/
theorem caseArrowCategory_isCoprod_of_toFun (hMGU : HMGU) (B C : CaseSort genSignature.Base) :
    (caseArrowCategory hMGU).IsCoprod (fun _ => True) (CaseHom.inl B C) (CaseHom.inr B C) := by
  intro (Z : CaseSort genSignature.Base) _ (f : CaseHom B Z) (g : CaseHom C Z)
  have hbij := valueSum_bijective (B := B) (C := C)
  obtain ⟨h, hh⟩ := CaseHom.toFun_surjective (A := .sum B C) (B := Z)
    fun v => Sum.elim (CaseHom.toFun f) (CaseHom.toFun g) (Classical.choose (hbij.2 v))
  have hval : ∀ s : ValueSet B ⊕ ValueSet C,
      CaseHom.toFun h (Sum.elim valueInl valueInr s) =
        Sum.elim (CaseHom.toFun f) (CaseHom.toFun g) s := fun s => by
    rw [hh]
    exact congrArg (Sum.elim (CaseHom.toFun f) (CaseHom.toFun g))
      (hbij.1 (Classical.choose_spec (hbij.2 (Sum.elim valueInl valueInr s))))
  have hcomp₁ : ∀ k : CaseHom (.sum B C) Z,
      CaseHom.toFun (CaseHom.comp hMGU (CaseHom.inl B C) k) =
        fun x => CaseHom.toFun k (valueInl x) := fun k =>
    (CaseHom.toFun_comp hMGU (CaseHom.inl B C) k).trans
      (funext fun x => congrArg (CaseHom.toFun k) (CaseHom.toFun_inl x))
  have hcomp₂ : ∀ k : CaseHom (.sum B C) Z,
      CaseHom.toFun (CaseHom.comp hMGU (CaseHom.inr B C) k) =
        fun x => CaseHom.toFun k (valueInr x) := fun k =>
    (CaseHom.toFun_comp hMGU (CaseHom.inr B C) k).trans
      (funext fun x => congrArg (CaseHom.toFun k) (CaseHom.toFun_inr x))
  refine ⟨h, ⟨CaseHom.toFun_injective ?_, CaseHom.toFun_injective ?_⟩, fun h' h₁ h₂ => ?_⟩
  · show CaseHom.toFun (CaseHom.comp hMGU (CaseHom.inl B C) h) = CaseHom.toFun f
    rw [hcomp₁]
    exact funext fun x => hval (.inl x)
  · show CaseHom.toFun (CaseHom.comp hMGU (CaseHom.inr B C) h) = CaseHom.toFun g
    rw [hcomp₂]
    exact funext fun x => hval (.inr x)
  · refine CaseHom.toFun_injective (funext fun v => ?_)
    obtain ⟨s, rfl⟩ := hbij.2 v
    rw [hval s]
    cases s with
    | inl b => exact congrFun ((hcomp₁ h').symm.trans (congrArg CaseHom.toFun h₁)) b
    | inr c => exact congrFun ((hcomp₂ h').symm.trans (congrArg CaseHom.toFun h₂)) c

end Bundled

end TranscendentalSyntax.MLL.CaseTyped
