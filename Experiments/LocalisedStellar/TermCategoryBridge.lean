import Experiments.LocalisedStellar.FamilyFunctor
import Experiments.LocalisedStellar.TermCategoryZero

/-!
# The localised stellar model: from R00's term category to `C`, and K3 as an equivalence

In the localised stellar model ((V0) in #58, C3), in its regime R00: the bridge from R00's term
category `Fam_×(M)` to R00's category `C`. Through K3, it carries F3.4, F3.7 and F3.6 without the
formal `0` from TermCategory to `C`, and it states K3 as one equivalence theorem: `famF`, with
`(i, l) ↦ famObj (i :: l)` on the objects, is a fully faithful and essentially surjective functor
from `Fam_×(M)` onto `C`, given as a conjunction (`famF_isEquivalence`). This completes the
classification of `C`'s morphisms: E7 on the literals (`LocalisedStellar.UnaryComposites`), E8 for
one input (`LocalisedStellar.FamilyProducts`), E9 for every nonempty family
(`LocalisedStellar.FamilyFunctor`), and here the equivalence, with essential surjectivity. Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

`TermCategoryBridge`: the transported statements and the equivalence theorem, against TermCategory
on its objects `ObC`. `C` is read through E6's adapter `comonoidCategory (admStar hMGU)`, under the
bridge's name `TermCategoryBridge.comonoidCat`, and TermCategory through
`TermCategoryBridge.termCat` (`LocalisedStellar.TermCategoryData`'s from #468's S2 on).

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with the probes'
helpers in its sub-namespace `TermCategoryBridge`.
- *K3 as one equivalence theorem* (`famF_isEquivalence`), a conjunction of five statements: for all
  nonempty families, `h ↦ famF (famHomOfHom h)` is a bijection from TermCategory's
  `Hom (ctxOfList (i :: l)) (ctxOfList (j :: l′))` onto `C(famObj (i :: l), famObj (j :: l′))`;
  it sends `Hom.id` to `CHom.id` and `g.comp f` to `(famF g).comp (famF f)`; `ObC Γ` holds exactly
  when `Γ = ctxOfList (i :: l)` for some `i` and `l`; and every object `Z` of `C` has an `i`, an
  `l` and an isomorphism `θ : Z → famObj (i :: l)` of the adapter,
  `(comonoidCategory (admStar hMGU)).IsIso θ`. Its proof reads E9's `famF_fullyFaithful` through
  E7's identification of `FamHom` with `TermCategory.Hom` (`homFamHom_bijection`,
  `homFamHom_functor`), its objects through E7's `ctxOfList_spec`, and takes essential surjectivity
  from `reusableIsoFamObj hMGU Z (cobj_isReusable hMGU Z)` (E6's `cobj_isReusable`: every object of
  `C` is reusable) and `TermCategoryBridge.cIsIso_iff`.
- *Essential surjectivity* (`leafAtoms`, `leafAtoms_spec`, `negParIsoFamObj`, `reusableIsoFamObj`,
  `TermCategoryBridge.reach_all`). `leafAtoms A` lists the atom indices of `A`'s leaves, in the
  order of `Formula.leafRoutes`; it is nonempty, and it inverts `parList` on nonempty lists.
  `negParObj A ≅ famObj (leafAtoms A)` in `C` for every negative `⅋`-product `A`, by induction on
  `IsNegPar`, with the uniqueness of products at `B ⅋ C`; so every reusable object is isomorphic to
  a `famObj (i :: l)`, and, with `cobj_isReusable`, every object of `C`.
- *The transfer* (`cCarrable_famF_iff_carrable`): `famF f` is carrable in `C`, with the reusable
  stages, exactly when `homOfFamHom f` is carrable in TermCategory, with the stages `ObC`. It is not
  one of TermCategory's theorems, but the step that the transported theorems go through: K3 and the
  identification as fully faithful transfers (`TermCategoryBridge.famFTransfer`,
  `TermCategoryBridge.identificationTransfer`), with the stages up to isomorphism
  (`TermCategoryBridge.reach_reusable`, `reach_famObj`, `reach_obC`, `reach_ctxOfList`).
- *F3.4 in `C`*: agent E's Theorem S (`cCarrable_famF_iff`: `famF (φ, t)` is carrable exactly when
  `φ` is injective and every `t_k` is `x`); a comonoid morphism between reusable objects is carrable
  exactly when it is isomorphic over its codomain to Fox's `π₁ : Γ ⅋ B → Γ`, with `B` reusable, or
  is an isomorphism (`cCarrable_iff_projection`); and the same in every slice
  (`cSliceCarrable_iff_projection`).
- *F3.7 in `C`*: a `famF f` with a ground output term is not carrable (`not_cCarrable_of_ground`);
  along the `groundSigma` of `f`, characterised on `FamHom` by `IsFamGroundSigma`, no cone is a
  weak pullback for the stage `Y₀` (`no_weak_cPullback_of_ground`, and
  `no_weak_cPullback_of_ground_reusable` for a reusable apex, which needs no `cobj_isReusable`).
- *F3.6 in `C`*: `famF (famIndexDotX i e) : Y_e → Y_i`, TermCategory's `(indexTerm i)·x`, is not
  carrable (`not_cCarrable_indexDotX`); and along every `σ` from a reusable object, either no
  reusable stage has a cone or a pullback exists (`indexDotX_cPullback_or_noCone`), the `0`-free
  content of TermCategory's `carrableZero_iff` for `indexDotX`, read in `C`.
- *K3's list projections and TermCategory's* (the review of #463, P2). `ctxOfList_append`:
  `ctxOfList (γs ++ βs) = (ctxOfList γs).append (ctxOfList βs)`, a propositional equality, not
  `rfl`. `TermCategoryBridge.appendIso` is the reindexing along it: the identity of
  `ctxOfList (γs ++ βs)` cast along it (`TermCategoryBridge.appendIso_eq_cast`). After it,
  TermCategory's `fst` and `snd` are K3's `FamHom.fst` and `FamHom.snd`
  (`TermCategoryBridge.fst_appendIso`, `snd_appendIso`), and K3's `FamHom.pair` is TermCategory's
  `pair` (`TermCategoryBridge.pair_appendIso`). TermCategory's `snd`, `pair` and their laws
  `fst_pair`, `snd_pair` and `pair_fst_snd` are added at TermCategory's owner,
  `LocalisedStellar.TermCategory`, by this PR.
- *The tools*: `C`'s own notions and their bridges, the three categories (`termCat` with
  TermCategory's bridges in `LocalisedStellar.TermCategoryData`, from #468's S2 on) and the two
  transfers, the stages, the products, the slices and the reindexings of TermCategory's families
  (`reindex`, the isomorphisms `single`, `single'`, `appendIso`, `starIso`), and `groundSigma` on
  `FamHom` (`TermCategoryBridge.groundAtt`, `famGroundSigma`, `famGroundSigma_exists`,
  `famGroundSigma_matches`); listed under the public surface below.

**One category and one product source** (the reviews of #453, #455, #460, #462, #463 and #464).
- *`C` is E6's adapter.* `TermCategoryBridge.comonoidCat hMGU` is an abbreviation of
  `comonoidCategory (admStar hMGU)`: its objects are `CObj (admStar hMGU)`, its arrows E8's `CHom`,
  and its composite, identities and laws are `CHom.comp`, `CHom.id` and their laws, which are the
  adapter's. No other category record of `C` is defined. The named equivalence states its
  essential surjectivity with the adapter's `IsIso`, and its hom-level laws with E8's `CHom.id` and
  `CHom.comp`.
- *`C`'s own notions are research-level views, with proved equivalences*, as the review of #462
  accepts ("research-level views as proved consequences", follow-up 4). `CIsIso`, `CCone`,
  `CCone.IsPullback`, `CHasPullback` and `CCarrable` are TermCategory's notions read in `C`, field
  for field, as the probes state them; they are `CategoryData`'s in the adapter:
  `TermCategoryBridge.cIsIso_iff`, `cHasPullback_iff`, `cCarrable_iff` and `cNoCone_iff`, all by
  `Iff.rfl`, and `cNoWeak`, one way. They are abbreviations of the adapter's `IsIso`, from #468's
  S1 on, and of its `Cone`, `IsPullback`, `HasPullback` and `Carrable`, from #468's S3 on, no
  longer written out; `CCone` keeps its projections `CCone.fst`, `CCone.snd` and `CCone.comm`, as
  wrappers of the adapter's. `TermCategoryBridge.IsProd`, `C`'s binary product in `CHom` terms, is
  the adapter's `IsProd (fun _ => True)` (`TermCategoryBridge.isProd_iff`). The slice versions
  `CSliceCone`, `CSliceCone.IsPullback`, `CHasSlicePullback` and `CSliceCarrable` are TermCategory's
  slice notions read in `C`; from #468's S3 on, they are abbreviations of the adapter's
  `SliceCone`, `SliceCone.IsPullback`, `HasSlicePullback` and `SliceCarrable`, `CSliceCone` keeping
  its projections `CSliceCone.toCCone` and `CSliceCone.over` as wrappers, and
  `cHasSlicePullback_iff` and `cSliceCarrable_iff`, which reduce them to `C`'s, are
  `CategoryData.hasSlicePullback_iff` and `CategoryData.sliceCarrable_iff` in the adapter.
- *TermCategory is one source of structure.* `TermCategoryBridge.termCat` is TermCategory as
  `CategoryData`, on all families. `TermCategoryBridge.familyCat` is K3's list view, on all lists:
  since `FamHom δs γs` is `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)` (E7), with TermCategory's
  identities, composite and laws, it is `termCat` reindexed along `ctxOfList`, and its data are
  TermCategory's. TermCategory's own predicates (`Cone`, `HasPullback`, `Carrable`) are
  `CategoryData`'s in `termCat` (`termHasPullback_iff`, `termCarrable_iff`, `termNoCone_iff`, and
  `termNoWeak`, one way). From #468's S2 on, `termCat` and these four bridges are
  `LocalisedStellar.TermCategoryData`'s, under their names, below TermCategory's F3.4 module, which
  reads TermCategory's generic lemmas from `CategoryData`'s through them.
- *The two transfers* are instances of E0's `FullyFaithfulTransfer`: `famFTransfer` (K3, E9's
  `famF_fullyFaithful`) from `familyCat` to `comonoidCat`, and `identificationTransfer` (E7's
  identification) from `familyCat` to `termCat`, which is the identity on every hom-set.
- *One product source.* `C`'s products are E6's `admCotensor_fox_isProd`, through
  `isProductIn_iff_isProd` and E8's `famObj_isProductIn`, and the bridge's product facts are its
  consequences, not new proofs of a product property:
  - `TermCategoryBridge.fox_isProd` is `admCotensor_fox_isProd` itself, restricted to a class of
    test objects (`CategoryData.IsProd.mono`);
  - `TermCategoryBridge.isProd_of_isProductIn` reads E6's `IsProductIn` through
    `isProductIn_iff_isProd` and `TermCategoryBridge.isProd_iff`;
  - the algebra of products is `CategoryData`'s, from #468's S1 on: `TermCategoryBridge.isIso_id`,
    `cancel_left`, `isProd_postIso`, `isProd_iso` and `isProd_assoc` are wrappers of
    `CategoryData.isIso_id`, `IsIso.cancel_left`, `IsProd.iso_comp` with `IsProd.swap`,
    `IsProd.iso` and `IsProd.assoc` in the adapter, the product ones through
    `TermCategoryBridge.isProd_iff`, every object being a test object;
  - `TermCategoryBridge.famObj_append_isProd` regroups E8's `famObj_isProductIn` (whose source is
    E6's `fox_negPar_canonical`, derived through the adapter from `admCotensor_fox_isProd`) by
    `isProd_assoc`;
  - `TermCategoryBridge.iso_famObj_append`, by the uniqueness of products (`isProd_postIso`,
    `isProd_iso`): a product of two objects isomorphic to `famObj lB` and `famObj lC`, for nonempty
    `lB` and `lC`, is isomorphic to `famObj (lB ++ lC)`; so `famObj (δs ++ δs′)` is isomorphic to
    Fox's `parObj (famObj δs) (famObj δs′)`, not equal to it;
  - `TermCategoryBridge.fam_isProd` is the list view's product, E7's `FamHom.fst_pair`, `snd_pair`
    and `pair_fst_snd`, in `familyCat`, not a product of `C`;
  - `TermCategoryBridge.isProd_famAppend` carries it to `C` along K3
    (`FullyFaithfulTransfer.isProd_map`), so `(famObj (γs ++ βs), famF fst, famF snd)` is a product
    by the transfer, whose bijectivity rests on E9's decomposition and E8's products of literals;
    where `TermCategoryBridge.projection_of_carrable` meets Fox's product, it compares the two by
    `CategoryData.IsProd.iso`.

**What some names mean, exactly.**
- `famF_isEquivalence` is a conjunction, not a structure: neither an equivalence record nor a
  functor record, and no quasi-inverse is constructed. Its parts are those of a fully faithful,
  essentially surjective functor in the standard sense. No `CategoryLaws` or `MapLaws` record is
  used: both categories have hom-types with Lean's equality, and those records state neither
  bijectivity on hom-sets nor essential surjectivity (PP's addendum, §4). The addendum's optional
  corollary, a `FullyFaithfulTransfer` from `termCat` to `comonoidCat` with `Reach`, is not added:
  it needs a new instance, the identification's inverse composed with K3; from K3's list view, the
  same content is `famFTransfer` with `TermCategoryBridge.reach_all`.
- *Its objects are the nonempty families* (the review of #464, P2.1). The object map is
  `(i, l) ↦ famObj hMGU (i :: l)`, the restriction of `famObj` to nonempty lists, with no second
  recursion (it is also `famFTransfer`'s `b`), and TermCategory's objects are exactly the
  `ctxOfList (i :: l)`. So the junk value `famObj []` is not an object of the equivalence and cannot
  be mistaken for a terminal object; E8's `oneInputFamF_nil_fails` and E9's
  `famHom_nil_input_fails` stay as boundary regressions.
- `FullyFaithfulTransfer` is a fully faithful functor between categories reindexed on its indices,
  here the pairs `(i, l)`, not a functor on the image objects (E0's header). `famFTransfer` and
  `identificationTransfer` have the indices `Nat × List Nat`, so their objects are the nonempty
  families only.
- *On each hom-set, and functorial.* The bijections of `famF_isEquivalence` are on each hom-set,
  and `famF` with `famObj` is functorial, by its identity and composition conjuncts. No naturality
  theorem is packaged separately: the naturality squares of the bijections in both objects follow
  from the composition conjunct by functoriality, a remark not proved here as a separate theorem.
- `FamHom δs γs` is TermCategory's ordinary `Hom` from `ctxOfList δs` to `ctxOfList γs` over every
  pair of lists (E7's abbreviation, with K3's accessors `φ`, `t` and `typed`), not `HomZero`.
  Between nonempty lists it is a hom of `Fam_×(M)`, as in every statement of K3 and of `C` here.
  The statements over all lists, `TermCategoryBridge.familyCat`, `fam_isProd`, the `groundSigma`
  lemmas and the `appendIso` lemmas, include the empty lists, where it is a hom of C⁺, not an arrow
  between objects of `Fam_×(M)` or of R00's `C`.
- `cNoWeak`, and `termNoWeak` (`LocalisedStellar.TermCategoryData`'s from #468's S2 on), go one
  way, from `NoWeak` to its reading on cones and from TermCategory's statement to `NoWeak`; they are
  not equivalences.
- `IsFamGroundSigma f k₀ σ` characterises TermCategory's `groundSigma` on `FamHom`, by the values
  of the attachment and the terms; `TermCategoryBridge.famGroundSigma` is a witness.
- `parProj₁` and `TermCategoryBridge.parProj₂` are Fox's projections of `(admCotensor hMGU).parObj`,
  as arrows of `C`.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is taken wherever an object, an arrow, a composite or a class of `admStar hMGU` occurs, and it is
never discharged. It is the first explicit argument of the 33 declarations that take it explicitly;
in `C`'s notions (`CIsIso`, `parProj₁`, `CCone`, `CCone.IsPullback`, `CHasPullback`, `CCarrable`
and the four slice notions), the five projections of `CCone` and `CSliceCone` (declarations of
their own from #468's S3 on) and the product lemmas (`TermCategoryBridge.IsProd`,
`isProd_of_isProductIn`, `isIso_id`, `cancel_left`, `isProd_postIso`, `isProd_iso`,
`isProd_assoc` and `iso_famObj_append`), 23 declarations, it is implicit, read off the arrows'
types, as on the research branch. The 38 others do not take it; nor do the five that #468's S2
moved to `LocalisedStellar.TermCategoryData` (`TermCategoryBridge.termCat` and TermCategory's four
bridges), whose hypotheses that module's header states. Beyond it, and the indices, lists,
families, objects, arrows, terms, homs and classes of stages that each statement names, the
theorems assume exactly:
- `TermCategoryBridge.isProd_of_isProductIn`: `IsProductIn X Y P p₁ p₂`; `cancel_left`:
  `CIsIso u` and `u.comp a = u.comp b`; `isProd_postIso`: `IsProd p₁ p₂`, `CIsIso u` and
  `CIsIso v`; `isProd_iso`: `IsProd p₁ p₂` and `IsProd q₁ q₂`; `isProd_assoc`: `IsProd a q`,
  `IsProd b c` and `IsProd t₁ t₂`; `iso_famObj_append`: `IsProd p₁ p₂`, `lB ≠ []`, `lC ≠ []`,
  `CIsIso θB` and `CIsIso θC`;
- `negParIsoFamObj`: `IsNegPar A`; `reusableIsoFamObj`: `IsReusable hMGU Z`;
- `InM.of_ground`: `InM i i' t` and `Term.Ground t`; `TermCategoryBridge.famGroundSigma`,
  `famGroundSigma_exists` and `famGroundSigma_matches`: `Term.Ground (f.t k₀)`;
  `TermCategoryBridge.getElem_groundAtt_ne`: `k ≠ k₀`;
- `TermCategoryBridge.reindex` and `reindex_isIso`: `hlen : Γ.len = Δ.len` and `hsort`, the sorts
  agreeing along `Fin.cast hlen`;
- `TermCategoryBridge.ctx_cases`: `ObC B`; `cNoWeak`: `NoWeak` in `comonoidCat`, `Ob R` and that
  every cone from `S` factors through `c`;
- `TermCategoryBridge.famProjection`: carrability of `famF f` with the reusable stages;
  `projection_of_carrable`: `IsReusable hMGU E`, `IsReusable hMGU Γ` and carrability of `p`;
  `carrable_parProj`: `IsReusable hMGU B` and `CIsIso θ`;
- `cCarrable_iff_projection` and `cSliceCarrable_iff_projection`: `IsReusable hMGU E` and
  `IsReusable hMGU Γ`; `indexDotX_cPullback_or_noCone`: `IsReusable hMGU Δ`;
- `not_cCarrable_of_ground`: `Term.Ground (f.t k₀)`; `no_weak_cPullback_of_ground`:
  `Term.Ground (f.t k₀)`, `IsFamGroundSigma f k₀ σ` and that every cone from `Y₀` factors through
  `c`; `no_weak_cPullback_of_ground_reusable`: the same and `IsReusable hMGU R`;
- the others, `famF_isEquivalence` and the new lemmas included: nothing more.

No statement proposition is taken as a hypothesis: the probes' `MIffInMStatement`,
`HomFamHomBijectionStatement`, `HomFamHomFunctorStatement`, `CtxOfListStatement`,
`ReusableIsoFamObjStatement`, `EveryObjectReusableStatement` and `FamGroundSigmaMatchesStatement`
are discharged, by E7's `mIffInM`, `homFamHom_bijection`, `homFamHom_functor` and
`ctxOfList_spec`, this module's `reusableIsoFamObj hMGU`, E6's `cobj_isReusable hMGU` and this
module's `famGroundSigma_matches`.

**Source contract** (agent PP's package, §5, for the bridge). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` as above, never discharged. R00's `C` is up to `~ps`: its arrows are classes of admissible
arrows, and its objects and comonoid morphisms are E6's. The stages are the reusable objects
(`IsReusable hMGU`), which are all the objects of `C` (E6's `cobj_isReusable`). Fox's `parObj`
stands in for concatenation: `famObj (δs ++ δs′)` is isomorphic to it, not equal. Not transported,
and stated so: F3.6 in C⁰ (TermCategory's `carrableZero_indexDotX`), F3.8
(`sections_of_carrableZero`) and C⁺'s terminal object (`carrablePlus_iff_projection`). `C` has no
`0` and no terminal object (E6's `noTerminal_C`), and nothing is invented to replace them; the C⁰
results of `LocalisedStellar.TermCategoryZero` are not transported, and of `carrableZero_iff` only
its `0`-free content for `indexDotX` is (`indexDotX_cPullback_or_noCone`). Admissibility is
supplied from outside, as the class of admissible arrows; nothing here shows that interaction tests
alone determine the reusable sector. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification. F3.4, F3.6 and F3.7 are agent F's, and Theorem S agent E's, by hand, and agent L4
proved them in TermCategory (`LocalisedStellar.TermCategoryCarrable`,
`LocalisedStellar.TermCategoryZero`); what is new here is their transport to R00's `C`, and K3 as
one theorem. Fox's theorem is classical (T. Fox, *Coalgebras and cartesian categories*, 1976); its
R00 form is E6's.

**Fixtures**, beside the theorems they bound (PP's §6): the transported obstructions of F3.7 and
F3.6. Each refutes the specific construction, not every conceivable one.
- `not_cCarrable_of_ground`: a `famF f` with a ground output term has no pullback along some arrow
  from a reusable object; it refutes the carrability of these arrows, not of every arrow of `C`.
- `no_weak_cPullback_of_ground`, and `no_weak_cPullback_of_ground_reusable` for reusable apexes:
  along the `σ` that `IsFamGroundSigma f k₀` characterises, no cone is a weak pullback for the one
  stage `Y₀`; they refute weak pullbacks of this cospan for this stage, not of other cospans or for
  other stages.
- `not_cCarrable_indexDotX`: the one arrow `famF (famIndexDotX i e) : Y_e → Y_i` is not carrable,
  for every `i` and `e`.
- `indexDotX_cPullback_or_noCone`: for that arrow, along every `σ` from a reusable object, no
  reusable stage has a cone or a pullback exists; it claims nothing about an adjoined initial
  object, which `C` does not have.

**What is not claimed.**
- Dependent comprehension, a category with families, or any comprehension structure: nothing here
  states or suggests one.
- A terminal object recovered from unrestricted interaction (the review of #464): `C` has none
  (E6's `noTerminal_C`). Terminality through the adapter (the review of #462, follow-up 2) is
  `LocalisedStellar.ComonoidCategoryData`'s from #468's S4 on, abstractly
  (`isTerminalIn_iff_isTerminal`, and Theorem T through it, `Cotensor.no_isTerminal`); no form of
  it for R00 is added here. What the model recovers is nonempty context combination, through Fox's
  binary products; a terminal completion is extra structure.
- Structure beyond what is stated: no natural-isomorphism record, quasi-inverse, equivalence record
  or functor record is built, and no naturality theorem is packaged separately (its squares follow
  from the composition conjunct by functoriality, a remark not proved here as a separate theorem);
  the transfers are functors between reindexed categories.
- The C⁰ results, F3.8, and C⁺'s terminal object, as above.
- An exponential modality, or natural copying for arbitrary arrows.
- The injectivity of `famObj` on objects, or that the explicit ray order is canonical: classes are
  up to `~ps`.
- A product property proved again: the products are E6's and E8's, used as above.
- Pullbacks among all the objects of a larger category: the stages are a class, the reusable
  objects in `C` (all of them) and `ObC` in TermCategory.
- Anything about other regimes.

**The public surface.** All 94 declarations are public: the 87 that the promotion's map ports (67
essential, 19 discharged, and `TermCategoryBridge.reach_all`, kept by the re-audit) but five,
`TermCategoryBridge.termCat` and TermCategory's four bridges, which are
`LocalisedStellar.TermCategoryData`'s from #468's S2 on; the new `famF_isEquivalence`; six new
lemmas that the reviews asked for (`TermCategoryBridge.cIsIso_iff`, `isProd_iff`,
`ctxOfList_append`, `TermCategoryBridge.appendIso_eq_cast`, `snd_appendIso` and
`pair_appendIso`); and the five projections of `CCone` and `CSliceCone`, `CCone.fst`, `CCone.snd`,
`CCone.comm`, `CSliceCone.toCCone` and `CSliceCone.over`, the two structures' fields until #468's
S3 and wrappers of the adapter's projections since:
- `C`'s notions: `CIsIso`, `parProj₁`, `CCone`, `CCone.fst`, `CCone.snd`, `CCone.comm`,
  `CCone.IsPullback`, `CHasPullback`, `CCarrable`, `CSliceCone`, `CSliceCone.toCCone`,
  `CSliceCone.over`, `CSliceCone.IsPullback`, `CHasSlicePullback`, `CSliceCarrable`;
- the categories and the transfers: `TermCategoryBridge.familyCat`, `comonoidCat`, `famFTransfer`,
  `identificationTransfer`;
- essential surjectivity: `leafAtoms`, `TermCategoryBridge.leafAtoms_length`, `leafAtoms_ne_nil`,
  `leafAtoms_parList`, `leafAtoms_spec`, `negParIsoFamObj`, `reusableIsoFamObj`;
- products: `TermCategoryBridge.IsProd`, `isProd_iff`, `isProd_of_isProductIn`, `isIso_id`,
  `cancel_left`, `isProd_postIso`, `isProd_iso`, `isProd_assoc`, `famObj_append_isProd`,
  `iso_famObj_append`, `fam_isProd`, `parProj₂`, `fox_isProd`, `isProd_famAppend`;
- `groundSigma` on `FamHom`: `InM.of_ground`, `TermCategoryBridge.groundAtt`, `groundAtt_val`,
  `getElem_groundAtt_self`, `getElem_groundAtt_ne`, `famGroundSigma`, `IsFamGroundSigma`,
  `famGroundSigma_exists`, `famGroundSigma_matches`, `famIndexDotX`;
- the stages: `TermCategoryBridge.famObj_reusable`, `reach_reusable`, `reach_famObj`, `reach_all`,
  `ctx_cases`, `reach_obC`, `reach_ctxOfList`;
- the bridges of the notions: `TermCategoryBridge.cIsIso_iff`, `cHasPullback_iff`,
  `cCarrable_iff`, `cNoCone_iff`, `cNoWeak`, `cHasSlicePullback_iff`, `cSliceCarrable_iff`;
- the reindexings and the list projections: `TermCategoryBridge.reindex`, `reindex_isIso`,
  `single`, `single'`, `appendIso`, `starIso`, `single_isIso`, `single'_isIso`, `appendIso_isIso`,
  `starIso_isIso`, `fst_appendIso`, `indexDotX_eq`, `indexDotX_comp`, `ctxOfList_append`,
  `TermCategoryBridge.appendIso_eq_cast`, `snd_appendIso`, `pair_appendIso`;
- the transports: `cCarrable_famF_iff_carrable`, `cCarrable_famF_iff`,
  `TermCategoryBridge.famProjection`, `projection_of_carrable`, `carrable_parProj`,
  `cCarrable_iff_projection`, `cSliceCarrable_iff_projection`, `not_cCarrable_of_ground`,
  `no_weak_cPullback_of_ground_reusable`, `no_weak_cPullback_of_ground`,
  `not_cCarrable_indexDotX`, `indexDotX_cPullback_or_noCone`;
- the equivalence: `famF_isEquivalence`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`. The headlines,
`famF_isEquivalence`, the nine transports, `negParIsoFamObj`, `reusableIsoFamObj` and
`TermCategoryBridge.reach_all`, use all three; the research build's record has all three for
`negParIsoFamObj`, `reusableIsoFamObj` and the eight wrappers of `Probe/R00Bridge.lean`, whose
statements the discharged forms carry. `ctxOfList_append` and the three `appendIso` lemmas use
`propext` and `Quot.sound`.

**The records** (#58). Agents D and K stated K3 by hand (issuecomment-7224838632). Agent L2 proved,
in its phase 5, the bridge: every object of `C` reusable and isomorphic to a `famObj`, the transfer,
and F3.4, F3.7 and the part of F3.6 in `C` that transports, with the statements committed before
their proofs (f713ea6); it noted that K3 is then an equivalence, stated as no single theorem
(issuecomment-7231409837) [Lean research, branch `research/c3-r00-products`]. Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E12, its contract in §5), review 33 (issuecomment-7236752909,
amendments 5 and 6: TermCategory canonical, and the named equivalence), PP's addendum
(issuecomment-7237456343: §3 for the identification, §4 for the named equivalence, §5 for the
discharges) and PP's gate tools (issuecomment-7238176614, with `FamHom` as `TermCategory.Hom` from
E7 on) set their names, contracts and checks. The adapter, the one product source, the list
projections' compatibility and the nonempty object domain are the requests of the reviews of #453,
#462 (issuecomment-7256397472), #463 (issuecomment-7257417444) and #464 (issuecomment-7258382249).

**Changes from the research proofs.** The probes `Probe/R00BridgeStatements.lean` (blob 7eafb4d,
last changed in f713ea6), `Probe/R00BridgeBasics.lean` (blob 15bbcc0, edab0e3),
`Probe/R00BridgeTransport.lean` (blob 672c52a, a643322; its §§3–10) and `Probe/R00Bridge.lean`
(blob f4064c3, bbc692f) of branch `research/c3-r00-products` at 408998d, with statements and proofs
unchanged but for these.
- *Names.* The probes' namespace `…LocalisedStellar.ProbeR00` is the model's; their prefixes `bt_`
  and `bb_` are the namespace `TermCategoryBridge`, `bt_l4Cat`, `bt_famCat`, `bt_cCat`, `bt_k3T` and
  `bt_l4T` are `termCat`, `familyCat`, `comonoidCat`, `famFTransfer` and `identificationTransfer`,
  `bt_l4…_iff` are `term…_iff`, and `bb_inM_of_ground` is `InM.of_ground`; each `…_of` theorem has
  its final name (`carrableTransfer_of` is `cCarrable_famF_iff_carrable`, and so on). The probes'
  `ProbeFamM`, `famK3F`, `generalK3`, `bt_Cat` and `bt_Transfer` are E11's `TermCategory`, E9's
  `famF` and `famF_fullyFaithful`, and E0's `CategoryData` and `FullyFaithfulTransfer`.
- *Not ported here, ported earlier*: the identification (`ctxOfList`, `listOfCtx`, `homOfFamHom`,
  `famHomOfHom`, `mIffInM`, `homFamHom_bijection`, `homFamHom_functor`, `inst_eq_substX`), in E7;
  `everyObjectReusable`, E6's `cobj_isReusable`; and the transfer core (`R00BridgeTransport`'s
  §§1–2), E0's `LocalisedStellar.CategoryData`.
- *One category* (above). `comonoidCat` is the adapter, for the probe's structure with `C`'s
  fields; its type is unchanged, and its value and kind (an abbreviation) change, declared. No
  statement changes by it: the 87 ported rows' types and binders equal their research forms.
- *Discharged*: the 19 discharged rows of the map, with `identificationTransfer` and `reach_all`, as
  PP's `discharges.tsv` gives them: the statement hypotheses `hM`, `hBij`, `hFun`, `hCtx`, `hR`,
  `hEvery` and `hMatch` are E7's `mIffInM` (then removed), `homFamHom_bijection`,
  `homFamHom_functor` and `ctxOfList_spec`, `reusableIsoFamObj hMGU`, E6's `cobj_isReusable hMGU`
  and `famGroundSigma_matches`, and the other binders are unchanged, in order.
- *Inlined*: the 13 statement propositions are written out as the types of the theorems that named
  them, binder names included.
- *Merged*: `Probe/R00Bridge.lean`'s eight `_R00` wrappers are not ported; each statement is exactly
  the discharged form of its `_of` theorem (equal type hashes and binder signatures), so the
  discharged forms carry their statements under the final names.
- *Dropped*: `bb_oneVar_iff_isUnary`, which is `rfl` since E7's abbreviations.
- *`FamHom`* is E7's abbreviation of `TermCategory.Hom` over `ctxOfList`, with K3's accessors: the
  statements keep their text and type hashes. `famIndexDotX` and
  `TermCategoryBridge.famGroundSigma` are built as `TermCategory.Hom`s, with the fields `att` and
  `term` for the probe's `φ` and `t`; their values change, declared. In `famGroundSigma`, the
  typing's binder is annotated, `fun (k : Fin γs.length) => …`, and a `show` states its goal in
  K3's form, since TermCategory's index type `Fin (ctxOfList γs).len` hides the bound of `γs[k]`.
- *G2's vocabulary*: the probes' `FreeTermLifts.Ground` is the library's `Term.Ground`, in
  `InM.of_ground`, `famGroundSigma`, `famGroundSigma_exists`, `famGroundSigma_matches`,
  `not_cCarrable_of_ground` and the two `no_weak_cPullback_of_ground` theorems.
- *Proofs.* Unchanged but for these steps: `InM.of_ground` is E11's `TermCategory.M.of_ground`,
  for the probe's proof from `Ground`'s old definition; `TermCategoryBridge.fox_isProd` restricts
  E6's `admCotensor_fox_isProd` (`CategoryData.IsProd.mono`), for the probe's reading of
  `Cotensor.isProductIn` by hand; and `TermCategoryBridge.isProd_of_isProductIn` goes through
  `isProductIn_iff_isProd` and `isProd_iff`, for the probe's unfolding of `IsProductIn`.
- *New*: `famF_isEquivalence` (amendment 6), `TermCategoryBridge.cIsIso_iff` and `isProd_iff`
  (the two equivalences with the adapter that the probes lack), and `ctxOfList_append`,
  `TermCategoryBridge.appendIso_eq_cast`, `snd_appendIso` and `pair_appendIso` (the review of #463,
  P2), with TermCategory's `snd`, `pair`, `fst_pair`, `snd_pair` and `pair_fst_snd`, added in
  `LocalisedStellar.TermCategory`.
- The module header is new. Docstrings are made exact, with no change to any statement: they name
  TermCategory's declarations for agent L4's probes, the adapter for `C`'s notions, and the sources
  of the products; `leafAtoms`'s says that `leafList` is the model's
  (`LocalisedStellar.ColourTests`), not the main library's; the probes' "[hand]" remarks say what
  is or is not stated; and the fixtures' say what they refute. Lines longer than 100 characters are
  broken, with no other change.

**Changes in #468's S1** (the plan of #468's section 2, issuecomment-7278319056, S1, approved with
its constraints in issuecomment-7285254931). Every name and every statement is unchanged.
- *`CIsIso` is an abbreviation of the adapter's `IsIso`*,
  `(comonoidCategory (admStar hMGU)).IsIso f`: a declared change of value and kind, from a
  definition to an abbreviation, with its type unchanged. It was written out,
  `∃ g : CHom hMGU Y X, f.comp g = CHom.id Y ∧ g.comp f = CHom.id X`, which is equal to the new
  value by definition, since `CHom.comp` and `CHom.id` are the adapter's composite and identity
  (E8). `TermCategoryBridge.cIsIso_iff` keeps its statement and its proof, `Iff.rfl`.
- *The five product lemmas are wrappers of `CategoryData`'s*, read in the adapter:
  `TermCategoryBridge.isIso_id` of `CategoryData.isIso_id`; `cancel_left` of
  `CategoryData.IsIso.cancel_left`; `isProd_postIso` of `IsProd.iso_comp`, on the first factor,
  then on the second between two exchanges of the factors (`IsProd.swap`); `isProd_iso` of
  `IsProd.iso`, whose equations over the projections it drops; and `isProd_assoc` of
  `IsProd.assoc`, whose pairing equations it drops. The product ones go through
  `TermCategoryBridge.isProd_iff`: the bridge's `IsProd` is over all objects, the adapter's
  `IsProd (fun _ => True)`, so the generic lemmas' membership hypotheses hold by `trivial`. Their
  own proofs on `CHom` are deleted. `IsIso.cancel_left`, `IsProd.swap` and `IsProd.assoc` are new,
  in `LocalisedStellar.CategoryData`, relative to a class of test objects.
- *Two proofs, changed by the abbreviation* (incidental):
  `TermCategoryBridge.projection_of_carrable` and `indexDotX_cPullback_or_noCone` take an
  isomorphism from `reusableIsoFamObj` apart. Its inverse now has the adapter's hom-type, and its
  equations the adapter's composite and identity, so the two proofs' `obtain`s state the `CHom`
  forms that the rest of each proof uses (`θ' : CHom hMGU _ Δ` and `θ'.comp θ = CHom.id Δ`, and
  the like), checked by definition. The proofs are otherwise unchanged.
- *Docstrings*: `CIsIso`'s and `TermCategoryBridge.cIsIso_iff`'s say that `CIsIso` abbreviates the
  adapter's `IsIso`, the five lemmas' name the lemmas they wrap, and the paragraphs on `C`'s notions
  and on the product source say both.

**Changes in #468's S2** (the plan of #468's section 2, issuecomment-7278319056, S2, approved with
its constraints in issuecomment-7285254931). Five declarations move out; no other declaration, no
statement and no import changes.
- *`TermCategoryBridge.termCat` and TermCategory's four bridges*, `termHasPullback_iff`,
  `termCarrable_iff`, `termNoCone_iff` and `termNoWeak`, move to the new
  `LocalisedStellar.TermCategoryData`, with their full names, statements, values, proofs and
  docstrings unchanged. That module is below TermCategory's F3.4 module,
  `LocalisedStellar.TermCategoryCarrable`, which imports it, so that TermCategory's
  `Hom.IsIso.comp`, `carrable_of_isIso` and `Carrable.comp_isIso` can be `CategoryData`'s lemmas
  read in `termCat` instead of proofs of their own (the plan's choice 2, as approved). This module
  has `LocalisedStellar.TermCategoryData` in its closure, through
  `LocalisedStellar.TermCategoryZero`, and uses the five under the same names; the variable
  declaration of the four bridges goes with them.
- *Headings*: those of sections 2 and 8 say where the five are.
- *The header*: the public surface (89 declarations), the count of those that do not take `hMGU`
  (38), the hypotheses, the paragraphs that name `termCat` and the four bridges, and the imports'
  closure.

**Changes in #468's S3** (the plan of #468's section 2, issuecomment-7278319056, S3, approved with
its constraints in issuecomment-7285254931, with the user's choice 1: `CCone` and `CSliceCone` as
aliases). Every name and every theorem's statement is unchanged, and so is the elaborated type of
every declaration that stays; the imports are unchanged. The changes are of three kinds, recorded
apart.
- *Mathematics: the proofs are `CategoryData`'s.* `TermCategoryBridge.cHasPullback_iff`,
  `cCarrable_iff` and `cNoCone_iff` are `Iff.rfl`. `TermCategoryBridge.cHasSlicePullback_iff` and
  `cSliceCarrable_iff` are `CategoryData.hasSlicePullback_iff` and `CategoryData.sliceCarrable_iff`
  in the adapter (`LocalisedStellar.CategoryData`, new in S3), so the slice reduction is proved
  once, there, and no more here. `TermCategoryBridge.cNoWeak` passes its cone and its hypothesis to
  `NoWeak` as they are. Their own proofs, which repacked cones field for field, are deleted.
- *Representation: aliases and wrappers*, declared changes of kind and value, with every type
  unchanged.
  - `CCone` and `CSliceCone`, structures until S3, abbreviate the adapter's `Cone` and `SliceCone`:
    `(comonoidCategory (admStar hMGU)).Cone p σ D` and
    `(comonoidCategory (admStar hMGU)).SliceCone γ p σ D d`.
  - `CCone.IsPullback`, `CHasPullback`, `CCarrable`, `CSliceCone.IsPullback`, `CHasSlicePullback`
    and `CSliceCarrable`, definitions written out until S3, abbreviate the adapter's `IsPullback`,
    `HasPullback`, `Carrable`, `SliceCone.IsPullback`, `HasSlicePullback` and `SliceCarrable`. The
    old values quantified over the structures `CCone` and `CSliceCone`, types of their own, so they
    were equivalent to the adapter's notions, by the repackings that the old proofs of the bridges
    did, not equal to them; the new values are the adapter's notions themselves.
  - The five projections keep their names and binders, `self` included, as wrappers of the
    adapter's. `CCone.fst`, `CCone.snd` and `CSliceCone.toCCone` abbreviate `Cone.fst`,
    `Cone.snd` and `SliceCone.toCone`, as reducible as the projections were. `CCone.comm` and
    `CSliceCone.over` are theorems, as they were, proved by `Cone.comm` and `SliceCone.over`. None
    of the five is registered as a structure projection any more. So `c.fst.comp m` still
    elaborates to `CHom.comp (CCone.fst c) m`, in the statements of `cNoWeak`,
    `no_weak_cPullback_of_ground_reusable` and `no_weak_cPullback_of_ground`.
- *The generated API, removed*: a declared change of generated API, which the user allowed after
  an audit of its consumers. For each of `CCone` and `CSliceCone`, `mk`, `rec`, `casesOn`, `recOn`,
  `noConfusion`, `noConfusionType`, `ctorIdx`, `mk.inj`, `mk.injEq`, `mk.noConfusion` and
  `mk.sizeOf_spec` go, with the internal `mk._flat_ctor`, `_sizeOf_1` and the `SizeOf` instance
  `_sizeOf_inst`. In the three libraries, their consumers were these declarations themselves and
  four proofs here: `cHasPullback_iff`, `cNoCone_iff` and `cNoWeak` built `CCone`s with anonymous
  constructors (`CCone.mk`), and `cHasSlicePullback_iff` built `CSliceCone`s (`CSliceCone.mk`).
  Their proofs change as above; no statement used the generated API.
- *The import surface, and what is claimed for clients* (worded to the scope of the review of #475,
  issuecomment-7289143391, P2, in #468's S4). This module's imports are unchanged, and so is the
  list of modules that import it (`Experiments` alone). What they see changes as above: `CCone` and
  `CSliceCone` unfold, at reducible transparency, to the adapter's structures; the five projections
  are declarations of their own; and the six other notions unfold to the adapter's. Compatibility is
  claimed only for the in-tree clients, which the audit covered and which are all in this module,
  and for the declared interfaces, the five wrappers with their names, binders and types. It is not
  claimed for nominal identity with the old structures, for their projection metadata, or for every
  external syntax and tactic: the elaborated types are compared declaration by declaration, each in
  its own environment. What a client can write is calibrated by compile-only examples at the end of
  section 1 (from #468's S4 on): an anonymous constructor or `cases` on either alias builds or
  takes apart the adapter's `Cone` or `SliceCone`; `c.fst` and `c.snd` are the wrappers; and, for a
  `CSliceCone` `e`, `e.toCCone` is the wrapper of the parent cone, and the inherited `e.fst` is the
  adapter's `Cone.fst` of that cone, equal by `rfl` to `e.toCCone.fst`.
- *Docstrings*: `C`'s notions' say what they abbreviate, and the five wrappers' and the six bridges'
  what they are; so do the header's paragraphs on `C`'s notions, the hypotheses (23 declarations
  with `hMGU` implicit) and the public surface (94 declarations).

**Changes in #468's S4** (the plan of #468's section 2, issuecomment-7278319056, S4, approved with
its constraints in issuecomment-7285254931; the review of #475, issuecomment-7289143391, P2). No
declaration, no statement and no import changes.
- *Client examples*, at the end of section 1: compile-only `example`s, on both `CCone` and
  `CSliceCone`, of an anonymous constructor, of `cases`, and of the projections a client reads,
  `c.fst` and `c.snd`, `e.toCCone`, and the inherited `e.fst` and `e.snd`. They keep the behaviour
  that S3's import-surface paragraph documents from drifting unnoticed. An `example` adds no
  declaration, so the public surface stays at 94; no structure is resurrected, and no compatibility
  shim is added.
- *The client paragraph*, S3's on the import surface, is worded to the review's scope: the
  compatibility claimed is for the audited in-tree clients and the declared interfaces only, not
  for nominal identity with the old structures, their projection metadata, or every external
  syntax.
- *Terminality*: the paragraph on what is not claimed names the terminality through the adapter
  that `LocalisedStellar.ComonoidCategoryData` gains in S4; the bridge adds no form of it for R00,
  and `C` has no terminal object, as before.

**Imports.** The module imports the two modules that own what it uses and that neither imports,
minimised by the build and CheckImports, as the probe `Probe/R00BridgeStatements.lean` imported
their research forms (`Probe/R00GeneralK3.lean` and `Probe/FamMZero.lean`):
- `LocalisedStellar.FamilyFunctor` (E9), which owns `famF`, `famF_fullyFaithful`,
  `famF_surjective` and `famF_comp`; in its closure are E8's `LocalisedStellar.FamilyProducts`
  (`famObj`, `parList`, `isNegPar_parList`, `CHom` with its composite, identities and laws,
  `famHead`, `famTail`, `famObj_isProductIn`), E7's `LocalisedStellar.TermCategoryLists`
  (`ctxOfList`, `listOfCtx`, `ctxOfList_spec`, `TermCategoryLists.ctx_ext`, `FamHom` and its API,
  `homOfFamHom`, `famHomOfHom`, `homFamHom_bijection`, `homFamHom_functor`) and
  `LocalisedStellar.TypedTerms` (`InM`, `isUnary_X`), E11's `LocalisedStellar.TermCategory`, E6's
  `LocalisedStellar.ReusableComonoids` (`IsReusable`, `IsReusable.par`, `negParObj`, `literalObj`,
  `fox_negPar_canonical`, `cobj_isReusable`), `LocalisedStellar.AdmissibleCotensor` (`admStar`,
  `admCotensor`, `admCotensor_fox_isProd`) and `LocalisedStellar.ComonoidCategoryData`
  (`comonoidCategory`, `IsProductIn`, `isProductIn_iff_isProd`), E0's
  `LocalisedStellar.CategoryData` (`CategoryData`, `FullyFaithfulTransfer` and their lemmas,
  the slice notions and their reductions among them from #468's S3 on), E1's
  `LocalisedStellar.NegParArrows` (`IsNegPar`), and the main library's `Formula.leafRoutes`;
- `LocalisedStellar.TermCategoryZero` (E11), which owns `indexDotX`, `fin_one_eq`, `star`,
  `groundSigma`, `carrableZero_iff`, `carrableZero_indexDotX`, `not_carrable_indexDotX`,
  `no_weak_pullback_of_ground` and `not_carrable_of_ground`; in its closure are
  `LocalisedStellar.TermCategoryCarrable` (`carrable_iff_injective_X`, `carrable_iff_projection`,
  `obC_append`) and, from #468's S2 on, `LocalisedStellar.TermCategoryData`
  (`TermCategoryBridge.termCat`, `termHasPullback_iff`, `termCarrable_iff`, `termNoCone_iff`,
  `termNoWeak`). It adds only itself, `TermCategoryCarrable` and `TermCategoryData` to the first
  one's closure.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## 1. `C`'s own notions: research-level views of E6's adapter -/

section CNotions

variable {hMGU}

/-- **An isomorphism of `C`**, TermCategory's `Hom.IsIso` read in `C`: a comonoid morphism with a
two-sided inverse. It abbreviates the adapter's `IsIso`, from #468's S1 on
(`TermCategoryBridge.cIsIso_iff`). -/
abbrev CIsIso {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : Prop :=
  (comonoidCategory (admStar hMGU)).IsIso f

/-- **Fox's first projection `π₁ : Γ ⅋ B → Γ`, as an arrow of `C`**: the R00 analogue of
TermCategory's `fst Γ B`, Fox's `(admCotensor hMGU).parObj Γ B` standing for TermCategory's
`Γ.append B`. Both are products: in `C` by Fox's theorem (E6's `admCotensor_fox_isProd`, read here
as `TermCategoryBridge.fox_isProd`); in TermCategory by `fst_pair`, `snd_pair` and
`pair_fst_snd`. -/
noncomputable def parProj₁ (Γ B : CObj (admStar hMGU)) :
    CHom hMGU ((admCotensor hMGU).parObj Γ B) Γ :=
  ⟨(admCotensor hMGU).proj₁ Γ B, (admCotensor hMGU).proj₁_isCMor Γ B⟩

variable {E Γ Δ : CObj (admStar hMGU)}

/-- **A cone of `C`** over the cospan `E →p Γ ←σ Δ`, from the stage `D` (TermCategory's `Cone`
read in `C`): a commuting square. It abbreviates the adapter's `Cone`, from #468's S3 on, and keeps
its projections, `CCone.fst`, `CCone.snd` and `CCone.comm`, as wrappers of the adapter's. -/
abbrev CCone (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) (D : CObj (admStar hMGU)) : Type :=
  (comonoidCategory (admStar hMGU)).Cone p σ D

/-- **The leg into `E`** of a cone of `C`: the adapter's `Cone.fst`. -/
abbrev CCone.fst {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {D : CObj (admStar hMGU)}
    (self : CCone p σ D) : CHom hMGU D E :=
  CategoryData.Cone.fst self

/-- **The leg into `Δ`** of a cone of `C`: the adapter's `Cone.snd`. -/
abbrev CCone.snd {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {D : CObj (admStar hMGU)}
    (self : CCone p σ D) : CHom hMGU D Δ :=
  CategoryData.Cone.snd self

/-- **The square of a cone of `C` commutes**: the adapter's `Cone.comm`. -/
theorem CCone.comm {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {D : CObj (admStar hMGU)}
    (self : CCone p σ D) : p.comp self.fst = σ.comp self.snd :=
  CategoryData.Cone.comm self

/-- **A pullback cone of `C`**, relative to the class `Ob` of stages (TermCategory's
`Cone.IsPullback` read in `C`): every cone from a stage in `Ob` factors through it, uniquely. It
abbreviates the adapter's `IsPullback`, from #468's S3 on. -/
abbrev CCone.IsPullback (Ob : CObj (admStar hMGU) → Prop) {p : CHom hMGU E Γ}
    {σ : CHom hMGU Δ Γ} {P : CObj (admStar hMGU)} (c : CCone p σ P) : Prop :=
  (comonoidCategory (admStar hMGU)).IsPullback Ob c

/-- **`p` has a pullback along `σ` in `C`**, relative to `Ob` (TermCategory's `HasPullback` read in
`C`): a pullback cone whose apex is in `Ob`. It abbreviates the adapter's `HasPullback`, from
#468's S3 on. -/
abbrev CHasPullback (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) :
    Prop :=
  (comonoidCategory (admStar hMGU)).HasPullback Ob p σ

/-- **`p` is carrable in `C`**, relative to `Ob` (TermCategory's `Carrable` read in `C`): it has a
pullback along every arrow into its codomain from an object of `Ob`. It abbreviates the adapter's
`Carrable`, from #468's S3 on. -/
abbrev CCarrable (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) : Prop :=
  (comonoidCategory (admStar hMGU)).Carrable Ob p

variable {B₀ : CObj (admStar hMGU)}

/-- **A cone in the slice of `C` over `B₀`** (TermCategory's `SliceCone` read in `C`). It starts
from the stage `(D, d)` and lies over `p : (E, γ ∘ p) → (Γ, γ)` and `σ : (Δ, γ ∘ σ) → (Γ, γ)`. It
is a cone whose first leg is a map over `B₀`. It abbreviates the adapter's `SliceCone`, from
#468's S3 on, and keeps its projections, `CSliceCone.toCCone` and `CSliceCone.over`, as wrappers of
the adapter's. -/
abbrev CSliceCone (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ)
    (D : CObj (admStar hMGU)) (d : CHom hMGU D B₀) : Type :=
  (comonoidCategory (admStar hMGU)).SliceCone γ p σ D d

/-- **The cone of `C` under a cone in the slice**: the adapter's `SliceCone.toCone`. -/
abbrev CSliceCone.toCCone {γ : CHom hMGU Γ B₀} {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ}
    {D : CObj (admStar hMGU)} {d : CHom hMGU D B₀} (self : CSliceCone γ p σ D d) : CCone p σ D :=
  CategoryData.SliceCone.toCone self

/-- **The first leg of a cone in the slice is a map over `B₀`**: the adapter's
`SliceCone.over`. -/
theorem CSliceCone.over {γ : CHom hMGU Γ B₀} {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ}
    {D : CObj (admStar hMGU)} {d : CHom hMGU D B₀} (self : CSliceCone γ p σ D d) :
    (γ.comp p).comp self.toCCone.fst = d :=
  CategoryData.SliceCone.over self

/-- **A pullback cone in the slice of `C`** (TermCategory's `SliceCone.IsPullback` read in `C`):
every slice cone from an object of `Ob` over `B₀` factors through it by a unique map over `B₀`. It
abbreviates the adapter's `SliceCone.IsPullback`, from #468's S3 on. -/
abbrev CSliceCone.IsPullback (Ob : CObj (admStar hMGU) → Prop) {γ : CHom hMGU Γ B₀}
    {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {P : CObj (admStar hMGU)} {π : CHom hMGU P B₀}
    (c : CSliceCone γ p σ P π) : Prop :=
  CategoryData.SliceCone.IsPullback (𝒞 := comonoidCategory (admStar hMGU)) Ob c

/-- **`p` has a pullback along `σ` in the slice of `C` over `B₀`** (TermCategory's
`HasSlicePullback` read in `C`). It abbreviates the adapter's `HasSlicePullback`, from #468's S3
on. -/
abbrev CHasSlicePullback (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀)
    (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) : Prop :=
  (comonoidCategory (admStar hMGU)).HasSlicePullback Ob γ p σ

/-- **`p : (E, γ ∘ p) → (Γ, γ)` is carrable in the slice of `C` over `B₀`** (TermCategory's
`SliceCarrable` read in `C`): it has a pullback along every map `σ : (Δ, γ ∘ σ) → (Γ, γ)` from an
object of `Ob`. It abbreviates the adapter's `SliceCarrable`, from #468's S3 on. -/
abbrev CSliceCarrable (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀)
    (p : CHom hMGU E Γ) : Prop :=
  (comonoidCategory (admStar hMGU)).SliceCarrable Ob γ p

/-! ### What a client writes with `CCone` and `CSliceCone`

Compile-only examples, from #468's S4 on (the review of #475, P2). They keep durable the client
behaviour that the header documents for the two aliases since #468's S3, on both, and they add no
declaration. An anonymous constructor builds the adapter's `Cone` or `SliceCone`, and `cases` takes
it apart into the adapter's fields; `c.fst` and `c.snd` are the wrappers `CCone.fst` and
`CCone.snd`; and on a `CSliceCone` `e`, `e.toCCone` is the wrapper of the adapter's parent cone,
whose legs `e.fst` and `e.snd` are, inherited. They calibrate the audited behaviour only: no
structure is resurrected for them, and no compatibility shim is added. -/

section ClientExamples

variable {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {D : CObj (admStar hMGU)}

/-- An anonymous constructor builds a `CCone`, here from the wrappers' values. -/
example (c : CCone p σ D) : CCone p σ D :=
  ⟨c.fst, c.snd, c.comm⟩

/-- An anonymous constructor on the wrappers' values gives the cone back, by `rfl`. -/
example (c : CCone p σ D) : (⟨c.fst, c.snd, c.comm⟩ : CCone p σ D) = c :=
  rfl

/-- `cases` takes a `CCone` apart into the adapter's fields. -/
example (c : CCone p σ D) : p.comp c.fst = σ.comp c.snd := by
  cases c with
  | mk _ _ h => exact h

/-- `c.fst` and `c.snd` are the wrappers, equal by `rfl` to the adapter's projections. -/
example (c : CCone p σ D) : c.fst = CategoryData.Cone.fst c ∧ c.snd = CategoryData.Cone.snd c :=
  ⟨rfl, rfl⟩

/-- An anonymous constructor builds a `CSliceCone` from a cone and its equation over `B₀`. -/
example (γ : CHom hMGU Γ B₀) (c : CCone p σ D) : CSliceCone γ p σ D ((γ.comp p).comp c.fst) :=
  ⟨c, rfl⟩

/-- `cases` takes a `CSliceCone` apart into its parent cone and its equation over `B₀`. -/
example (γ : CHom hMGU Γ B₀) {d : CHom hMGU D B₀} (e : CSliceCone γ p σ D d) :
    (γ.comp p).comp e.toCCone.fst = d := by
  cases e with
  | mk _ h => exact h

/-- `e.toCCone` is the wrapper of the adapter's parent cone. -/
example (γ : CHom hMGU Γ B₀) {d : CHom hMGU D B₀} (e : CSliceCone γ p σ D d) :
    e.toCCone = CategoryData.SliceCone.toCone e :=
  rfl

/-- `e.fst` and `e.snd`, inherited from the parent cone, are its legs: equal by `rfl` to
`e.toCCone.fst` and `e.toCCone.snd`. -/
example (γ : CHom hMGU Γ B₀) {d : CHom hMGU D B₀} (e : CSliceCone γ p σ D d) :
    e.fst = e.toCCone.fst ∧ e.snd = e.toCCone.snd :=
  ⟨rfl, rfl⟩

end ClientExamples

end CNotions

/-! ## 2. The three categories, as `CategoryData`

The third, `TermCategoryBridge.termCat`, TermCategory as `CategoryData`, is
`LocalisedStellar.TermCategoryData`'s from #468's S2 on, under its name. -/

/-- **K3's list view of C⁺, as `CategoryData`**, on all lists, the empty one included: `FamHom`,
`FamHom.comp`, `FamHom.id` and their laws. `FamHom δs γs` abbreviates
`TermCategory.Hom (ctxOfList δs) (ctxOfList γs)` (E7), and `FamHom.comp`, `FamHom.id` and the laws
are TermCategory's, so this is `termCat` reindexed along `ctxOfList`: its data are TermCategory's.
R00's term category `Fam_×(M)` is its full subcategory on the nonempty lists, the objects of
`famFTransfer` and `identificationTransfer`. -/
def TermCategoryBridge.familyCat : CategoryData where
  Obj := List Nat
  Hom := FamHom
  comp g f := FamHom.comp g f
  id := FamHom.id
  id_comp := FamHom.id_comp
  comp_id := FamHom.comp_id
  assoc h g f := (FamHom.comp_assoc h g f).symm

/-- **`C`, as `CategoryData`**: E6's adapter `comonoidCategory (admStar hMGU)` itself, under the
bridge's name. Its objects are `CObj (admStar hMGU)`, its arrows E8's `CHom`, with `CHom.comp`,
`CHom.id` and their laws, which are the adapter's. -/
noncomputable abbrev TermCategoryBridge.comonoidCat : CategoryData :=
  comonoidCategory (admStar hMGU)

/-! ## 3. Essential surjectivity: the leaves of a formula -/

/-- **The atom indices of a formula's leaves**, left to right, in the order of
`Formula.leafRoutes`: at a `⊗` or a `⅋`, the leaves of the left factor come first. (Named
`leafAtoms`, not `leafList`, which the model uses for the sites of a placement, in
`LocalisedStellar.ColourTests`.) -/
def leafAtoms : Formula → List Nat
  | .atom i => [i]
  | .negAtom i => [i]
  | .tensor a b => leafAtoms a ++ leafAtoms b
  | .par a b => leafAtoms a ++ leafAtoms b

/-- **`leafAtoms` has one entry per leaf route.** -/
theorem TermCategoryBridge.leafAtoms_length :
    ∀ A : Formula, (leafAtoms A).length = A.leafRoutes.length
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [leafAtoms, Formula.leafRoutes, List.length_append, List.length_map,
        leafAtoms_length a, leafAtoms_length b]
  | .par a b => by
      simp only [leafAtoms, Formula.leafRoutes, List.length_append, List.length_map,
        leafAtoms_length a, leafAtoms_length b]

/-- **`leafAtoms` is nonempty on every formula**, not only on a negative `⅋`-product. -/
theorem TermCategoryBridge.leafAtoms_ne_nil : ∀ A : Formula, leafAtoms A ≠ []
  | .atom _ => List.cons_ne_nil _ _
  | .negAtom _ => List.cons_ne_nil _ _
  | .tensor a _ => fun h => leafAtoms_ne_nil a (List.append_eq_nil_iff.mp h).1
  | .par a _ => fun h => leafAtoms_ne_nil a (List.append_eq_nil_iff.mp h).1

/-- **`leafAtoms` inverts `parList` on nonempty lists.** -/
theorem TermCategoryBridge.leafAtoms_parList :
    ∀ (i : Nat) (l : List Nat), leafAtoms (parList (i :: l)) = i :: l
  | _, [] => rfl
  | i, j :: l => by
      show [i] ++ leafAtoms (parList (j :: l)) = i :: j :: l
      rw [leafAtoms_parList j l]
      rfl

/-- **`leafAtoms` has one entry per leaf route** (`TermCategoryBridge.leafAtoms_length`), **is
nonempty** on a negative `⅋`-product (in fact on every formula,
`TermCategoryBridge.leafAtoms_ne_nil`), **and inverts `parList` on nonempty lists**
(`TermCategoryBridge.leafAtoms_parList`). So `famObj (leafAtoms A)` is a genuine family, never the
junk `famObj []`. -/
theorem leafAtoms_spec :
    (∀ A : Formula, (leafAtoms A).length = A.leafRoutes.length) ∧
      (∀ A : Formula, IsNegPar A → leafAtoms A ≠ []) ∧
        ∀ (i : Nat) (l : List Nat), leafAtoms (parList (i :: l)) = i :: l :=
  ⟨TermCategoryBridge.leafAtoms_length, fun A _ => TermCategoryBridge.leafAtoms_ne_nil A,
    TermCategoryBridge.leafAtoms_parList⟩

/-! ## 4. Binary products of `C`, in `CHom` terms: a view of the adapter's -/

section Products

variable {hMGU}

/-- **`P`, with `p₁ : P → X` and `p₂ : P → Y`, is a product of `X` and `Y` in `C`**: every pair of
comonoid morphisms into `X` and `Y` factors through `p₁` and `p₂`, and the factorisation is
unique. It is the adapter's `IsProd (fun _ => True)` (`TermCategoryBridge.isProd_iff`). -/
def TermCategoryBridge.IsProd {P X Y : CObj (admStar hMGU)} (p₁ : CHom hMGU P X)
    (p₂ : CHom hMGU P Y) : Prop :=
  (∀ (Z : CObj (admStar hMGU)) (f : CHom hMGU Z X) (g : CHom hMGU Z Y),
      ∃ h : CHom hMGU Z P, p₁.comp h = f ∧ p₂.comp h = g) ∧
    ∀ (Z : CObj (admStar hMGU)) (h h' : CHom hMGU Z P),
      p₁.comp h = p₁.comp h' → p₂.comp h = p₂.comp h' → h = h'

end Products

/-- **`TermCategoryBridge.IsProd` is the adapter's `IsProd`**, every object being a test object:
for arrows `p₁ : P → X` and `p₂ : P → Y` of `C`, the factorisation through `(p₁, p₂)` exists and
is unique exactly when `(p₁, p₂)` is `IsProd (fun _ => True)` in `comonoidCategory (admStar hMGU)`.
-/
theorem TermCategoryBridge.isProd_iff {P X Y : CObj (admStar hMGU)} (p₁ : CHom hMGU P X)
    (p₂ : CHom hMGU P Y) :
    IsProd p₁ p₂ ↔ (comonoidCategory (admStar hMGU)).IsProd (fun _ => True) p₁ p₂ := by
  constructor
  · rintro ⟨hex, hu⟩ Z - f g
    obtain ⟨h, e₁, e₂⟩ := hex Z f g
    exact ⟨h, ⟨e₁, e₂⟩, fun h' e₁' e₂' => hu Z h' h (e₁'.trans e₁.symm) (e₂'.trans e₂.symm)⟩
  · intro h
    refine ⟨fun Z f g => ?_, fun Z k k' e₁ e₂ => ?_⟩
    · obtain ⟨k, ⟨e₁, e₂⟩, -⟩ := h Z trivial f g
      exact ⟨k, e₁, e₂⟩
    · obtain ⟨m, -, hu⟩ := h Z trivial (p₁.comp k) (p₂.comp k)
      exact (hu k rfl rfl).trans (hu k' e₁.symm e₂.symm).symm

section Products

variable {hMGU}

/-- **E6's `IsProductIn`, in `CHom` terms**: through the adapter, `isProductIn_iff_isProd`, then
`TermCategoryBridge.isProd_iff`. -/
theorem TermCategoryBridge.isProd_of_isProductIn {X Y P : CObj (admStar hMGU)}
    {p₁ : (admStar hMGU).Hom [(admStar hMGU).dual P.carrier, X.carrier]}
    {p₂ : (admStar hMGU).Hom [(admStar hMGU).dual P.carrier, Y.carrier]}
    (h : IsProductIn X Y P p₁ p₂) :
    IsProd (⟨p₁, h.1⟩ : CHom hMGU P X) (⟨p₂, h.2.1⟩ : CHom hMGU P Y) :=
  (isProd_iff hMGU _ _).mpr ((isProductIn_iff_isProd ⟨p₁, h.1⟩ ⟨p₂, h.2.1⟩).mp h)

/-- **The identity is an isomorphism**: `CategoryData.isIso_id` in the adapter. -/
theorem TermCategoryBridge.isIso_id (X : CObj (admStar hMGU)) : CIsIso (CHom.id X) :=
  (comonoidCategory (admStar hMGU)).isIso_id X

/-- **An isomorphism cancels on the left**: `CategoryData.IsIso.cancel_left` in the adapter. -/
theorem TermCategoryBridge.cancel_left {X Y Z : CObj (admStar hMGU)} {u : CHom hMGU Y Z}
    (hu : CIsIso u) {a b : CHom hMGU X Y} (e : u.comp a = u.comp b) : a = b :=
  CategoryData.IsIso.cancel_left hu e

/-- **A product stays one after isomorphisms on its factors**: if `P` is a product of `X` and `Y`,
with `p₁` and `p₂`, and `u : X → X′` and `v : Y → Y′` are isomorphisms, then `P` is a product of
`X′` and `Y′`, with `u ∘ p₁` and `v ∘ p₂`. In the adapter, every object a test object
(`TermCategoryBridge.isProd_iff`): `CategoryData.IsProd.iso_comp` on the first factor, then on the
second between two exchanges of the factors (`CategoryData.IsProd.swap`). -/
theorem TermCategoryBridge.isProd_postIso {X Y X' Y' P : CObj (admStar hMGU)}
    {p₁ : CHom hMGU P X} {p₂ : CHom hMGU P Y} (hP : IsProd p₁ p₂) {u : CHom hMGU X X'}
    {v : CHom hMGU Y Y'} (hu : CIsIso u) (hv : CIsIso v) : IsProd (u.comp p₁) (v.comp p₂) :=
  (isProd_iff hMGU _ _).mpr ((((isProd_iff hMGU _ _).mp hP).iso_comp hu).swap.iso_comp hv).swap

/-- **Two products of the same factors are isomorphic**: the uniqueness of products up to
isomorphism, `CategoryData.IsProd.iso` in the adapter, every object a test object
(`TermCategoryBridge.isProd_iff`), without its equations over the projections. -/
theorem TermCategoryBridge.isProd_iso {X Y P Q : CObj (admStar hMGU)} {p₁ : CHom hMGU P X}
    {p₂ : CHom hMGU P Y} {q₁ : CHom hMGU Q X} {q₂ : CHom hMGU Q Y} (hP : IsProd p₁ p₂)
    (hQ : IsProd q₁ q₂) : ∃ θ : CHom hMGU P Q, CIsIso θ := by
  obtain ⟨θ, hθ, -⟩ :=
    ((isProd_iff hMGU _ _).mp hP).iso ((isProd_iff hMGU _ _).mp hQ) trivial trivial
  exact ⟨θ, hθ⟩

/-- **A product of a product is a product of the regrouped factors**: if `P` is a product of `A`
and `Q` (with `a`, `q`), `Q` one of `B` and `C` (with `b`, `c`), and `T` one of `A` and `B`, then
`P` is a product of `T` and `C`, with the pairing `⟨a, b ∘ q⟩ : P → T` and `c ∘ q`.
`CategoryData.IsProd.assoc` in the adapter, every object a test object
(`TermCategoryBridge.isProd_iff`), without the pairing's equations. -/
theorem TermCategoryBridge.isProd_assoc {A B C P Q T : CObj (admStar hMGU)} {a : CHom hMGU P A}
    {q : CHom hMGU P Q} (hP : IsProd a q) {b : CHom hMGU Q B} {c : CHom hMGU Q C}
    (hQ : IsProd b c) {t₁ : CHom hMGU T A} {t₂ : CHom hMGU T B} (hT : IsProd t₁ t₂) :
    ∃ r : CHom hMGU P T, IsProd r (c.comp q) := by
  obtain ⟨r, -, hr⟩ := ((isProd_iff hMGU _ _).mp hP).assoc ((isProd_iff hMGU _ _).mp hQ)
    ((isProd_iff hMGU _ _).mp hT) trivial
  exact ⟨r, (isProd_iff hMGU _ _).mpr hr⟩

end Products

/-- **`famObj ((i :: l) ++ (j :: l'))` is a product of `famObj (i :: l)` and `famObj (j :: l')`**
in `C`, by induction on `l`, from E8's `famObj_isProductIn` (whose source is E6's
`fox_negPar_canonical`, derived through the adapter from `admCotensor_fox_isProd`):
- For `l = []`, `famObj (i :: j :: l')` is `Yᵢ × famObj (j :: l')` (`famObj_isProductIn`).
- For `k :: l`, `famObj (i :: k :: (l ++ j :: l'))` is `Yᵢ × famObj (k :: (l ++ j :: l'))`
  (`famObj_isProductIn`), that is `Yᵢ × (famObj (k :: l) × famObj (j :: l'))` by induction.
  `TermCategoryBridge.isProd_assoc` regroups it as a product of
  `famObj (i :: k :: l) = Yᵢ × famObj (k :: l)` (`famObj_isProductIn`) and `famObj (j :: l')`. -/
theorem TermCategoryBridge.famObj_append_isProd (j : Nat) (l' : List Nat) :
    ∀ (i : Nat) (l : List Nat),
    ∃ (p₁ : CHom hMGU (famObj hMGU ((i :: l) ++ j :: l')) (famObj hMGU (i :: l)))
      (p₂ : CHom hMGU (famObj hMGU ((i :: l) ++ j :: l')) (famObj hMGU (j :: l'))),
      IsProd p₁ p₂
  | i, [] => ⟨famHead hMGU i j l', famTail hMGU i j l',
      isProd_of_isProductIn (famObj_isProductIn hMGU i j l')⟩
  | i, k :: l => by
      obtain ⟨_, _, hQ⟩ := famObj_append_isProd j l' k l
      obtain ⟨r, hr⟩ := isProd_assoc
        (isProd_of_isProductIn (famObj_isProductIn hMGU i k (l ++ j :: l'))) hQ
        (isProd_of_isProductIn (famObj_isProductIn hMGU i k l))
      exact ⟨r, _, hr⟩

section EssentialSurjectivity

variable {hMGU}

/-- **The step at `B ⅋ C`**: a product of two objects isomorphic to `famObj lB` and `famObj lC`,
for nonempty `lB` and `lC`, is isomorphic to `famObj (lB ++ lC)`
(`TermCategoryBridge.famObj_append_isProd`, `TermCategoryBridge.isProd_postIso`,
`TermCategoryBridge.isProd_iso`): isomorphic, not equal. -/
theorem TermCategoryBridge.iso_famObj_append {X Y P : CObj (admStar hMGU)} {p₁ : CHom hMGU P X}
    {p₂ : CHom hMGU P Y} (hP : IsProd p₁ p₂) {lB lC : List Nat} (hB : lB ≠ []) (hC : lC ≠ [])
    {θB : CHom hMGU X (famObj hMGU lB)} (hθB : CIsIso θB)
    {θC : CHom hMGU Y (famObj hMGU lC)} (hθC : CIsIso θC) :
    ∃ θ : CHom hMGU P (famObj hMGU (lB ++ lC)), CIsIso θ := by
  cases lB with
  | nil => exact absurd rfl hB
  | cons i l =>
    cases lC with
    | nil => exact absurd rfl hC
    | cons j l' =>
      obtain ⟨_, _, hF⟩ := famObj_append_isProd hMGU j l' i l
      exact isProd_iso (isProd_postIso hP hθB hθC) hF

end EssentialSurjectivity

/-- **The reusable object on `A` is isomorphic to the family of `A`'s leaves**:
`negParObj A ≅ famObj (leafAtoms A)` in `C`, by induction on `IsNegPar`. Both carriers are `⅋`s of
the same negative literals, in the same order but bracketed differently; `famObj` nests to the
right.
- At a literal, the identity: `negParObj (.negAtom i)` is `famObj [i]` by definition.
- At `B ⅋ C`, `negParObj (B ⅋ C)` is a product of `negParObj B` and `negParObj C` (E6's
  `fox_negPar_canonical`), and `famObj (leafAtoms B ++ leafAtoms C)` is one of
  `famObj (leafAtoms B)` and `famObj (leafAtoms C)` (`TermCategoryBridge.famObj_append_isProd`).
  The induction hypotheses' isomorphisms and the uniqueness of products conclude
  (`TermCategoryBridge.iso_famObj_append`). -/
theorem negParIsoFamObj :
    ∀ (A : Formula) (hA : IsNegPar A),
      ∃ θ : CHom hMGU (negParObj hMGU A hA) (famObj hMGU (leafAtoms A)), CIsIso θ := by
  intro A hA
  induction hA with
  | negAtom i => exact ⟨CHom.id _, TermCategoryBridge.isIso_id _⟩
  | par hB hC ihB ihC =>
    obtain ⟨θB, hθB⟩ := ihB
    obtain ⟨θC, hθC⟩ := ihC
    exact TermCategoryBridge.iso_famObj_append
      (TermCategoryBridge.isProd_of_isProductIn (fox_negPar_canonical hMGU hB hC))
      (TermCategoryBridge.leafAtoms_ne_nil _) (TermCategoryBridge.leafAtoms_ne_nil _) hθB hθC

/-- **Every reusable object is isomorphic to the family of a nonempty list**: `negParObj A` is
isomorphic to `famObj (leafAtoms A)` (`negParIsoFamObj`), and `leafAtoms A` has the form `i :: l`
(`TermCategoryBridge.leafAtoms_ne_nil`), so that `famF` applies. With E6's `cobj_isReusable`, it is
the essential surjectivity of K3's object map. -/
theorem reusableIsoFamObj :
    ∀ Z : CObj (admStar hMGU), IsReusable hMGU Z →
      ∃ (i : Nat) (l : List Nat) (θ : CHom hMGU Z (famObj hMGU (i :: l))), CIsIso θ := by
  rintro _ ⟨A, hA, rfl⟩
  have h := negParIsoFamObj hMGU A hA
  generalize hl : leafAtoms A = L at h
  cases L with
  | nil => exact absurd hl (TermCategoryBridge.leafAtoms_ne_nil A)
  | cons i l =>
    obtain ⟨θ, hθ⟩ := h
    exact ⟨i, l, θ, hθ⟩

/-! ## 5. `groundSigma` on `FamHom` -/

section GroundSigma

/-- **A ground element of `M(i, i′)` lies in every `M(j, i′)`**: E11's `TermCategory.M.of_ground`,
read on K3's `InM` (E7's abbreviation of `TermCategory.M`). -/
theorem InM.of_ground {i i' : Nat} {t : Term signature} (h : InM i i' t)
    (hg : Term.Ground t) (j : Nat) : InM j i' t :=
  TermCategory.M.of_ground h hg j

/-- **The attachment of `TermCategoryBridge.famGroundSigma`**: the output `k₀` from the new last
input `★`, at position `δs.length`, and every other output `k` from `f.φ k`. -/
def TermCategoryBridge.groundAtt {δs γs : List Nat} (f : FamHom δs γs) (k₀ k : Fin γs.length) :
    Fin (δs ++ [0]).length :=
  if k = k₀ then ⟨δs.length, by simp⟩ else ⟨(f.φ k).val, by simp; omega⟩

/-- **The values of `TermCategoryBridge.groundAtt`**, those that `IsFamGroundSigma` asks for. -/
theorem TermCategoryBridge.groundAtt_val {δs γs : List Nat} (f : FamHom δs γs)
    (k₀ k : Fin γs.length) :
    (groundAtt f k₀ k).val = if k = k₀ then δs.length else (f.φ k).val := by
  by_cases h : k = k₀
  · rw [groundAtt, ite_eq_left h, ite_eq_left h]
  · rw [groundAtt, ite_eq_right h, ite_eq_right h]

/-- **The sort of the new last input `★`** is `0`. -/
theorem TermCategoryBridge.getElem_groundAtt_self {δs γs : List Nat} (f : FamHom δs γs)
    (k₀ : Fin γs.length) : (δs ++ [0])[groundAtt f k₀ k₀] = 0 := by
  simp [groundAtt]

/-- **Away from `k₀`, the sort of the input** is that of `f.φ k` in `δs`. -/
theorem TermCategoryBridge.getElem_groundAtt_ne {δs γs : List Nat} (f : FamHom δs γs)
    {k₀ k : Fin γs.length} (h : k ≠ k₀) : (δs ++ [0])[groundAtt f k₀ k] = δs[f.φ k] := by
  simp [groundAtt, h, List.getElem_append_left]

/-- **TermCategory's `groundSigma`, built on `FamHom`**: `σ : δs ++ [0] → γs` with the attachment
`TermCategoryBridge.groundAtt` and `f`'s terms. Its typing at `k₀` is `InM.of_ground`, elsewhere
`f`'s. -/
def TermCategoryBridge.famGroundSigma {δs γs : List Nat} (f : FamHom δs γs) (k₀ : Fin γs.length)
    (hg : Term.Ground (f.t k₀)) : FamHom (δs ++ [0]) γs where
  att := groundAtt f k₀
  term := f.t
  typed := fun (k : Fin γs.length) => by
    show InM (δs ++ [0])[groundAtt f k₀ k] γs[k] (f.t k)
    by_cases h : k = k₀
    · rw [h, getElem_groundAtt_self]
      exact InM.of_ground (f.typed k₀) hg 0
    · rw [getElem_groundAtt_ne f h]
      exact f.typed k

end GroundSigma

/-- **TermCategory's `groundSigma`, read on `FamHom`**. The hom `σ : δs ++ [0] → γs` takes the
output `k₀` from the new last input `★`, at position `δs.length`, and every other output `k` from
`f.φ k`; its terms are `f`'s. TermCategory's `groundSigma p k₀ hg` has
`att k = if k = k₀ then star E else Fin.castAdd 1 (p.att k)` and `term k = p.term k`, where
`star E` has the value `E.len`.

This is a characterisation, not a construction: `famGroundSigma_exists` gives a witness. When `σ`
exists it is unique, by `FamHom.ext` and `Fin.ext`; that is not stated as a theorem here. -/
def IsFamGroundSigma {δs γs : List Nat} (f : FamHom δs γs) (k₀ : Fin γs.length)
    (σ : FamHom (δs ++ [0]) γs) : Prop :=
  (∀ k, (σ.φ k).val = if k = k₀ then δs.length else (f.φ k).val) ∧ ∀ k, σ.t k = f.t k

/-- **`groundSigma` exists on `FamHom`**: at a ground output `k₀`,
`TermCategoryBridge.famGroundSigma f k₀` is `IsFamGroundSigma f k₀`, by
`TermCategoryBridge.groundAtt_val` and by definition. Its typing at `k₀` is TermCategory's
`M.of_ground` read on `InM` (`InM.of_ground`). -/
theorem famGroundSigma_exists :
    ∀ (δs γs : List Nat) (f : FamHom δs γs) (k₀ : Fin γs.length), Term.Ground (f.t k₀) →
      ∃ σ : FamHom (δs ++ [0]) γs, IsFamGroundSigma f k₀ σ :=
  fun _ _ f k₀ hg => ⟨TermCategoryBridge.famGroundSigma f k₀ hg,
    fun k => TermCategoryBridge.groundAtt_val f k₀ k, fun _ => rfl⟩

/-- **`IsFamGroundSigma` is TermCategory's `groundSigma`**, through `homOfFamHom`: their
attachments agree in value, and their terms agree. The two sources differ in form: TermCategory's
is `(ctxOfList δs).append (single 0)`, K3's is `δs ++ [0]`, that is `ctxOfList (δs ++ [0])`, equal
as families only up to a cast of `Fin`, so the attachments are compared by value. The value of
TermCategory's attachment at `k₀` is `(star E).val = E.len + 0`, that is `δs.length`; elsewhere it
is `(Fin.castAdd 1 (f.φ k)).val = (f.φ k).val`. The terms agree by definition. -/
theorem famGroundSigma_matches :
    ∀ (δs γs : List Nat) (f : FamHom δs γs) (k₀ : Fin γs.length)
      (hg : Term.Ground (f.t k₀)) (σ : FamHom (δs ++ [0]) γs),
        IsFamGroundSigma f k₀ σ ↔
          (∀ k, (σ.φ k).val = ((TermCategory.groundSigma (homOfFamHom f) k₀ hg).att k).val) ∧
            ∀ k, σ.t k = (TermCategory.groundSigma (homOfFamHom f) k₀ hg).term k := by
  intro δs γs f k₀ hg σ
  have hatt : ∀ k : Fin γs.length,
      ((TermCategory.groundSigma (homOfFamHom f) k₀ hg).att k).val =
        if k = k₀ then δs.length else (f.φ k).val := by
    intro k
    show (if k = k₀ then TermCategory.star (ctxOfList δs) else
      Fin.castAdd 1 ((homOfFamHom f).att k)).val = _
    by_cases h : k = k₀
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => (h₁ k).trans (hatt k).symm, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun k => (h₁ k).trans (hatt k), h₂⟩⟩

/-- **TermCategory's `indexDotX i e`, the map `(indexTerm i)·x : Y_e → Y_i`, as a hom of K3's list
view**, with the same attachment and term. TermCategory's is a `Hom (single e) (single i)`. Now
`single e = ⟨1, fun _ => e⟩` and `ctxOfList [e] = ⟨1, fun j => [e][j]⟩` are equal, but not by
definition, so the hom is written directly, as a `TermCategory.Hom`. Its typing is a `match` on
`Fin 1`, where `[i][⟨0, _⟩]` reduces to `i`. -/
def famIndexDotX (i e : Nat) : FamHom [e] [i] where
  att _ := ⟨0, Nat.zero_lt_one⟩
  term _ := dot (indexTerm i) X
  typed k := match k with
    | ⟨0, _⟩ => .inr ⟨X, isUnary_X, rfl⟩

/-! ## 6. The two transfers -/

/-- **K3, as a fully faithful transfer** from K3's list view to `C`: `famF` on the lists `i :: l`,
with `famObj (i :: l)` as the objects, a bijection on every hom-set that preserves identities and
composition (E9's `famF_fullyFaithful`). Its indices are the pairs `(i, l)`, so its objects are the
nonempty families only: the junk value `famObj []` is not among them. -/
noncomputable def TermCategoryBridge.famFTransfer :
    FullyFaithfulTransfer familyCat (comonoidCat hMGU) where
  I := Nat × List Nat
  a x := x.1 :: x.2
  b x := famObj hMGU (x.1 :: x.2)
  F x y f := famF hMGU x.1 x.2 y.1 y.2 f
  inj x y := ((famF_fullyFaithful hMGU).1 x.1 x.2 y.1 y.2).1
  surj x y := ((famF_fullyFaithful hMGU).1 x.1 x.2 y.1 y.2).2
  map_comp x y z g f := (famF_fullyFaithful hMGU).2.2 x.1 x.2 y.1 y.2 z.1 z.2 f g
  map_id x := (famF_fullyFaithful hMGU).2.1 x.1 x.2

/-- **The identification, as a fully faithful transfer** from K3's list view to TermCategory:
`homOfFamHom` on the lists `i :: l`, with `ctxOfList (i :: l)` as the objects, by E7's
`homFamHom_bijection` and `homFamHom_functor`. With E7's identity maps it is the identity on every
hom-set. -/
def TermCategoryBridge.identificationTransfer : FullyFaithfulTransfer familyCat termCat where
  I := Nat × List Nat
  a x := x.1 :: x.2
  b x := ctxOfList (x.1 :: x.2)
  F _ _ f := homOfFamHom f
  inj _ _ f g h := ((homFamHom_bijection _ _).1 f).symm.trans
    ((congrArg famHomOfHom h).trans ((homFamHom_bijection _ _).1 g))
  surj _ _ g := ⟨famHomOfHom g, (homFamHom_bijection _ _).2 g⟩
  map_comp _ _ _ g f := homFamHom_functor.2 _ _ _ f g
  map_id _ := homFamHom_functor.1 _

/-! ## 7. The stages, up to isomorphism -/

section Stages

/-- **`famObj l` is reusable**, by definition. -/
theorem TermCategoryBridge.famObj_reusable (l : List Nat) : IsReusable hMGU (famObj hMGU l) :=
  ⟨parList l, isNegPar_parList l, rfl⟩

/-- **Every reusable object is isomorphic to a `famObj (i :: l)`** (`reusableIsoFamObj`). -/
theorem TermCategoryBridge.reach_reusable :
    (comonoidCat hMGU).Reach (IsReusable hMGU) (famFTransfer hMGU).InB := by
  intro Z hZ
  obtain ⟨i, l, θ, θ', h₁, h₂⟩ := reusableIsoFamObj hMGU Z hZ
  exact ⟨famObj hMGU (i :: l), ⟨(i, l), rfl⟩, θ', θ, h₂, h₁⟩

/-- **Every `famObj (i :: l)` is reusable.** -/
theorem TermCategoryBridge.reach_famObj :
    (comonoidCat hMGU).Reach (famFTransfer hMGU).InB (IsReusable hMGU) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, famObj_reusable hMGU _, (comonoidCat hMGU).id _, CategoryData.isIso_id _⟩

/-- **Every object of `C` is isomorphic to a `famObj (i :: l)`**: the essential surjectivity of
K3's object map in the transfer core's form, from E6's `cobj_isReusable` (every object of `C` is
reusable) and `reusableIsoFamObj`. -/
theorem TermCategoryBridge.reach_all :
    (comonoidCat hMGU).Reach (fun _ => True) (famFTransfer hMGU).InB :=
  fun Z _ => reach_reusable hMGU Z (cobj_isReusable hMGU Z)

/-- **Every object of TermCategory is a `ctxOfList (b₀ :: bs)`** (E7's `ctxOfList_spec`). -/
theorem TermCategoryBridge.ctx_cases (B : TermCategory.Ctx) (hB : TermCategory.ObC B) :
    ∃ b₀ bs, B = ctxOfList (b₀ :: bs) := by
  have hB' := ctxOfList_spec.2.1 B
  generalize listOfCtx B = L at hB'
  cases L with
  | nil =>
      subst hB'
      exact absurd hB (Nat.lt_irrefl 0)
  | cons b₀ bs => exact ⟨b₀, bs, hB'.symm⟩

/-- **Every object of TermCategory is an indexed one**, `ctxOfList (i :: l)`. -/
theorem TermCategoryBridge.reach_obC :
    termCat.Reach TermCategory.ObC identificationTransfer.InB := by
  intro B hB
  obtain ⟨b₀, bs, rfl⟩ := ctx_cases B hB
  exact ⟨_, ⟨(b₀, bs), rfl⟩, termCat.id _, CategoryData.isIso_id _⟩

/-- **Every `ctxOfList (i :: l)` is an object of TermCategory.** -/
theorem TermCategoryBridge.reach_ctxOfList :
    termCat.Reach identificationTransfer.InB TermCategory.ObC := by
  rintro _ ⟨x, rfl⟩
  exact ⟨ctxOfList (x.1 :: x.2), Nat.zero_lt_succ x.2.length, termCat.id _,
    CategoryData.isIso_id _⟩

end Stages

/-! ## 8. The notions of `C` and of TermCategory are those of `CategoryData`

TermCategory's, `TermCategoryBridge.termHasPullback_iff`, `termCarrable_iff`, `termNoCone_iff` and
`termNoWeak`, are `LocalisedStellar.TermCategoryData`'s from #468's S2 on, under their names. `C`'s
are abbreviations of the adapter's from #468's S3 on, so that three of its bridges below are
`Iff.rfl`. -/

section Bridges

variable {E Γ Δ : CObj (admStar hMGU)}

/-- **`CIsIso` is the adapter's `IsIso`**, by definition: `CIsIso` abbreviates it, from #468's S1
on. Before, `CIsIso` was written out with `CHom.comp` and `CHom.id`, which are the adapter's
composite and identity (E8), and this held by `Iff.rfl` too. -/
theorem TermCategoryBridge.cIsIso_iff {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) :
    CIsIso f ↔ (comonoidCategory (admStar hMGU)).IsIso f :=
  Iff.rfl

/-- **`CHasPullback` is `HasPullback` in `TermCategoryBridge.comonoidCat`**, by definition:
`CHasPullback` abbreviates it, from #468's S3 on. -/
theorem TermCategoryBridge.cHasPullback_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ)
    (σ : CHom hMGU Δ Γ) : CHasPullback Ob p σ ↔ (comonoidCat hMGU).HasPullback Ob p σ :=
  Iff.rfl

/-- **`CCarrable` is `Carrable` in `TermCategoryBridge.comonoidCat`**, by definition: `CCarrable`
abbreviates it, from #468's S3 on. -/
theorem TermCategoryBridge.cCarrable_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) :
    CCarrable Ob p ↔ (comonoidCat hMGU).Carrable Ob p :=
  Iff.rfl

/-- **Having no `CCone` is `NoCone` in `TermCategoryBridge.comonoidCat`**, by definition: `CCone`
abbreviates the adapter's `Cone`, from #468's S3 on. -/
theorem TermCategoryBridge.cNoCone_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ)
    (σ : CHom hMGU Δ Γ) :
    (∀ D, Ob D → CCone p σ D → False) ↔ (comonoidCat hMGU).NoCone Ob p σ :=
  Iff.rfl

/-- **`NoWeak` in `TermCategoryBridge.comonoidCat`, read on `CCone`**: one way, from `NoWeak` to its
reading on `CCone`. From #468's S3 on, the cone `c` and the weak-pullback hypothesis are passed to
`NoWeak` as they are, `CCone` and its projections being the adapter's. -/
theorem TermCategoryBridge.cNoWeak {Ob : CObj (admStar hMGU) → Prop} {S : CObj (admStar hMGU)}
    {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} (h : (comonoidCat hMGU).NoWeak Ob p σ S)
    (R : CObj (admStar hMGU)) (hR : Ob R) (c : CCone p σ R)
    (hc : ∀ d : CCone p σ S, ∃ m : CHom hMGU S R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) :
    False :=
  h R hR c hc

end Bridges

/-! ## 9. Products, slices and reindexings -/

section Products

/-- **Concatenation is a product in K3's list view**, for all test lists (E7's `FamHom.fst_pair`,
`FamHom.snd_pair`, `FamHom.pair_fst_snd`). -/
theorem TermCategoryBridge.fam_isProd (Ob : List Nat → Prop) (γs γs' : List Nat) :
    familyCat.IsProd Ob (FamHom.fst γs γs') (FamHom.snd γs γs') := by
  intro Z _ f g
  refine ⟨FamHom.pair f g, ⟨FamHom.fst_pair f g, FamHom.snd_pair f g⟩, fun h' h₁ h₂ => ?_⟩
  have h₁' : FamHom.comp (FamHom.fst γs γs') h' = f := h₁
  have h₂' : FamHom.comp (FamHom.snd γs γs') h' = g := h₂
  rw [← FamHom.pair_fst_snd h', h₁', h₂']

/-- **Fox's second projection `π₂ : Γ ⅋ B → B`, as an arrow of `C`.** -/
noncomputable def TermCategoryBridge.parProj₂ (Γ B : CObj (admStar hMGU)) :
    CHom hMGU ((admCotensor hMGU).parObj Γ B) B :=
  ⟨(admCotensor hMGU).proj₂ Γ B, (admCotensor hMGU).proj₂_isCMor Γ B⟩

/-- **Fox's theorem, as a product of `C`**, for every class of test objects: E6's
`admCotensor_fox_isProd`, the one product source of `C`, whose test objects are all the objects,
restricted to the class `Ob` (`CategoryData.IsProd.mono`). -/
theorem TermCategoryBridge.fox_isProd (Ob : CObj (admStar hMGU) → Prop)
    (Γ B : CObj (admStar hMGU)) :
    (comonoidCat hMGU).IsProd Ob (parProj₁ Γ B) (parProj₂ hMGU Γ B) :=
  (admCotensor_fox_isProd hMGU Γ B).mono fun Z _ =>
    ⟨Z, trivial, (comonoidCat hMGU).id Z, CategoryData.isIso_id Z⟩

end Products

section Slices

variable {B₀ E Γ Δ : CObj (admStar hMGU)}

/-- **Pullbacks in a slice of `C` are the pullbacks of `C`** (TermCategory's
`hasSlicePullback_iff`, read in `C`): `CategoryData.hasSlicePullback_iff` in the adapter, of whose
`HasSlicePullback` and `HasPullback` `CHasSlicePullback` and `CHasPullback` are abbreviations, from
#468's S3 on. -/
theorem TermCategoryBridge.cHasSlicePullback_iff (Ob : CObj (admStar hMGU) → Prop)
    (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) :
    CHasSlicePullback Ob γ p σ ↔ CHasPullback Ob p σ :=
  CategoryData.hasSlicePullback_iff (𝒞 := comonoidCat hMGU) Ob γ p σ

/-- **Carrability in a slice of `C` is carrability in `C`** (TermCategory's `sliceCarrable_iff`,
read in `C`): `CategoryData.sliceCarrable_iff` in the adapter, of whose `SliceCarrable` and
`Carrable` `CSliceCarrable` and `CCarrable` are abbreviations, from #468's S3 on. -/
theorem TermCategoryBridge.cSliceCarrable_iff (Ob : CObj (admStar hMGU) → Prop)
    (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ) : CSliceCarrable Ob γ p ↔ CCarrable Ob p :=
  CategoryData.sliceCarrable_iff (𝒞 := comonoidCat hMGU) Ob γ p

end Slices

section Reindex

/-- **A reindexing of TermCategory's families**: each component from the one at the same
position, with the term `x`. -/
def TermCategoryBridge.reindex (Δ Γ : TermCategory.Ctx) (hlen : Γ.len = Δ.len)
    (hsort : ∀ k : Fin Γ.len, Δ.sort (Fin.cast hlen k) = Γ.sort k) : TermCategory.Hom Δ Γ where
  att := Fin.cast hlen
  term _ := X
  typed k := TermCategory.M_X_iff.mpr (hsort k)

/-- **A reindexing is an isomorphism** (TermCategory's `Hom.isIso_of_bijective`). -/
theorem TermCategoryBridge.reindex_isIso (Δ Γ : TermCategory.Ctx) (hlen : Γ.len = Δ.len)
    (hsort : ∀ k : Fin Γ.len, Δ.sort (Fin.cast hlen k) = Γ.sort k) :
    termCat.IsIso (reindex Δ Γ hlen hsort) :=
  TermCategory.Hom.isIso_of_bijective _ (fun _ => rfl)
    (fun _ _ h => Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j => ⟨Fin.cast hlen.symm j, Fin.ext rfl⟩)

/-- **`ctxOfList [e]` is `Y_e`**, up to reindexing. -/
def TermCategoryBridge.single (e : Nat) :
    TermCategory.Hom (ctxOfList [e]) (TermCategory.single e) :=
  reindex _ _ rfl fun k => match k with
    | ⟨0, _⟩ => rfl

/-- **`Y_e` is `ctxOfList [e]`**, up to reindexing. -/
def TermCategoryBridge.single' (e : Nat) :
    TermCategory.Hom (TermCategory.single e) (ctxOfList [e]) :=
  reindex _ _ rfl fun k => match k with
    | ⟨0, _⟩ => rfl

/-- **`ctxOfList (γs ++ βs)` is `ctxOfList γs ⅋ ctxOfList βs`**, up to reindexing: the reindexing
along the propositional equality `ctxOfList_append` (`TermCategoryBridge.appendIso_eq_cast`),
whose length equation is `List.length_append`. -/
def TermCategoryBridge.appendIso (γs βs : List Nat) :
    TermCategory.Hom (ctxOfList (γs ++ βs)) ((ctxOfList γs).append (ctxOfList βs)) :=
  reindex _ _ List.length_append.symm fun k => by
    induction k using Fin.addCases with
    | left j =>
        rw [TermCategory.Ctx.append_sort_castAdd]
        exact List.getElem_append_left j.isLt
    | right j =>
        rw [TermCategory.Ctx.append_sort_natAdd]
        have hj : j.val < βs.length := j.isLt
        show (γs ++ βs)[γs.length + j.val]'(by
            rw [List.length_append]; exact Nat.add_lt_add_left hj _) = βs[j.val]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp

/-- **`ctxOfList (δs ++ [0])` is `ctxOfList δs ⅋ Y₀`**, up to reindexing. -/
def TermCategoryBridge.starIso (δs : List Nat) :
    TermCategory.Hom (ctxOfList (δs ++ [0])) ((ctxOfList δs).append (TermCategory.single 0)) :=
  reindex _ _ (List.length_append (as := δs) (bs := [0])).symm fun k => by
    induction k using Fin.addCases with
    | left j =>
        rw [TermCategory.Ctx.append_sort_castAdd]
        exact List.getElem_append_left j.isLt
    | right j =>
        rw [TermCategory.Ctx.append_sort_natAdd]
        have hj : j.val < 1 := j.isLt
        show (δs ++ [0])[δs.length + j.val]'(by
            rw [List.length_append]; exact Nat.add_lt_add_left hj _) = 0
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp

/-- **`TermCategoryBridge.single e` is an isomorphism.** -/
theorem TermCategoryBridge.single_isIso (e : Nat) : termCat.IsIso (single e) :=
  reindex_isIso _ _ _ _

/-- **`TermCategoryBridge.single' e` is an isomorphism.** -/
theorem TermCategoryBridge.single'_isIso (e : Nat) : termCat.IsIso (single' e) :=
  reindex_isIso _ _ _ _

/-- **`TermCategoryBridge.appendIso γs βs` is an isomorphism.** -/
theorem TermCategoryBridge.appendIso_isIso (γs βs : List Nat) : termCat.IsIso (appendIso γs βs) :=
  reindex_isIso _ _ _ _

/-- **`TermCategoryBridge.starIso δs` is an isomorphism.** -/
theorem TermCategoryBridge.starIso_isIso (δs : List Nat) : termCat.IsIso (starIso δs) :=
  reindex_isIso _ _ _ _

/-- **TermCategory's `fst`, after `TermCategoryBridge.appendIso`, is K3's `FamHom.fst`.** -/
theorem TermCategoryBridge.fst_appendIso (γs βs : List Nat) :
    (TermCategory.fst (ctxOfList γs) (ctxOfList βs)).comp (appendIso γs βs) =
      homOfFamHom (FamHom.fst γs βs) :=
  TermCategory.Hom.ext rfl rfl

/-- **TermCategory's `indexDotX i e` is `famIndexDotX i e`**, between the reindexings
`TermCategoryBridge.single`. -/
theorem TermCategoryBridge.indexDotX_eq (i e : Nat) :
    TermCategory.indexDotX i e =
      (single i).comp ((homOfFamHom (famIndexDotX i e)).comp (single' e)) := by
  refine TermCategory.Hom.ext (funext fun k => TermCategory.fin_one_eq _ _) (funext fun k => ?_)
  simp [TermCategory.indexDotX, single, single', reindex, homOfFamHom, famIndexDotX]

/-- **The same, as a commuting square.** -/
theorem TermCategoryBridge.indexDotX_comp (i e : Nat) :
    (TermCategory.indexDotX i e).comp (single e) =
      (single i).comp (homOfFamHom (famIndexDotX i e)) := by
  refine TermCategory.Hom.ext (funext fun k => TermCategory.fin_one_eq _ _) (funext fun k => ?_)
  simp [TermCategory.indexDotX, single, reindex, homOfFamHom, famIndexDotX]

end Reindex

/-! ## 10. K3's list projections and TermCategory's, along `ctxOfList_append` -/

section ListProducts

/-- **The family of a concatenation is the concatenation of the families**, propositionally: the
two sides have their sorts over `Fin (γs ++ βs).length` and `Fin (γs.length + βs.length)`, so
`rfl` does not prove it; their lengths agree by `List.length_append`, a theorem, and their sorts
along that cast (`TermCategoryLists.ctx_ext`). -/
theorem ctxOfList_append (γs βs : List Nat) :
    ctxOfList (γs ++ βs) = (ctxOfList γs).append (ctxOfList βs) := by
  refine TermCategoryLists.ctx_ext (by simp [ctxOfList]) fun j => ?_
  show (γs ++ βs)[j.val]'j.isLt = Fin.addCases (fun i => γs[i]) (fun i => βs[i]) (Fin.cast _ j)
  by_cases h : j.val < γs.length
  · have : Fin.cast (by simp [ctxOfList]) j = Fin.castAdd βs.length ⟨j.val, h⟩ := Fin.ext rfl
    rw [this, Fin.addCases_left]
    exact List.getElem_append_left h
  · have hj : j.val - γs.length < βs.length := by
      have := j.isLt; simp [ctxOfList] at this; omega
    have : Fin.cast (by simp [ctxOfList]) j = Fin.natAdd γs.length ⟨j.val - γs.length, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Fin.addCases_right]
    exact List.getElem_append_right (by omega)

/-- **`TermCategoryBridge.appendIso` is the reindexing along `ctxOfList_append`**: the identity of
`ctxOfList (γs ++ βs)`, transported along that propositional equality of families. -/
theorem TermCategoryBridge.appendIso_eq_cast (γs βs : List Nat) :
    appendIso γs βs =
      cast (congrArg (TermCategory.Hom (ctxOfList (γs ++ βs))) (ctxOfList_append γs βs))
        (TermCategory.Hom.id (ctxOfList (γs ++ βs))) := by
  have key : ∀ (Δ Γ : TermCategory.Ctx) (h : Δ = Γ) (hlen : Γ.len = Δ.len)
      (hsort : ∀ k : Fin Γ.len, Δ.sort (Fin.cast hlen k) = Γ.sort k),
      reindex Δ Γ hlen hsort = cast (congrArg (TermCategory.Hom Δ) h) (TermCategory.Hom.id Δ) := by
    intro Δ Γ h
    subst h
    intro hlen hsort
    exact TermCategory.Hom.ext (funext fun k => Fin.ext rfl) rfl
  exact key _ _ (ctxOfList_append γs βs) _ _

/-- **TermCategory's `snd`, after `TermCategoryBridge.appendIso`, is K3's `FamHom.snd`**, as
`TermCategoryBridge.fst_appendIso` is for `fst`. -/
theorem TermCategoryBridge.snd_appendIso (γs βs : List Nat) :
    (TermCategory.snd (ctxOfList γs) (ctxOfList βs)).comp (appendIso γs βs) =
      homOfFamHom (FamHom.snd γs βs) :=
  TermCategory.Hom.ext rfl rfl

/-- **K3's pairing, followed by `TermCategoryBridge.appendIso`, is TermCategory's pairing**: for
`f : δs → γs` and `g : δs → βs`, `appendIso ∘ FamHom.pair f g = pair f g` over `Ctx.append`. The
index `Fin.cast _ (Fin.castAdd _ i)` is recognised as `i`, and `Fin.cast _ (Fin.natAdd _ j)` as
`γs.length + j`. -/
theorem TermCategoryBridge.pair_appendIso {δs γs βs : List Nat} (f : FamHom δs γs)
    (g : FamHom δs βs) :
    (appendIso γs βs).comp (homOfFamHom (FamHom.pair f g)) =
      TermCategory.pair (homOfFamHom f) (homOfFamHom g) := by
  refine TermCategory.Hom.ext (funext fun k => ?_) (funext fun k => ?_)
  · induction k using Fin.addCases with
    | left i =>
        have hi : i.val < γs.length := i.isLt
        show (if h : i.val < γs.length then f.φ ⟨i.val, h⟩ else _) = _
        rw [dite_eq_left hi]
        exact (Fin.addCases_left (motive := fun _ => Fin δs.length) i).symm
    | right j =>
        have hj : ¬ (γs.length + j.val < γs.length) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        show (if h : γs.length + j.val < γs.length then _ else
          g.φ ⟨γs.length + j.val - γs.length, _⟩) = _
        rw [dite_eq_right hj]
        refine Eq.trans ?_ (Fin.addCases_right (motive := fun _ => Fin δs.length) j).symm
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left ..)
  · induction k using Fin.addCases with
    | left i =>
        have hi : i.val < γs.length := i.isLt
        show TermCategory.inst (if h : i.val < γs.length then f.t ⟨i.val, h⟩ else _) X = _
        rw [dite_eq_left hi, TermCategory.inst_X]
        exact (Fin.addCases_left (motive := fun _ => Term signature) i).symm
    | right j =>
        have hj : ¬ (γs.length + j.val < γs.length) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        show TermCategory.inst (if h : γs.length + j.val < γs.length then _ else
          g.t ⟨γs.length + j.val - γs.length, _⟩) X = _
        rw [dite_eq_right hj, TermCategory.inst_X]
        refine Eq.trans ?_ (Fin.addCases_right (motive := fun _ => Term signature) j).symm
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left ..)

end ListProducts

/-! ## 11. The transfer -/

section Transfer

open TermCategoryBridge

/-- **Carrability transfers through K3** (not one of TermCategory's theorems, but the step that the
transported theorems below go through): `famF f` is carrable in `C`, with the reusable stages,
exactly when `homOfFamHom f` is carrable in TermCategory, with the stages `ObC`.

Proof. In `C`, the reusable stages may be replaced by the `famObj (i :: l)`, by
`reusableIsoFamObj` (`CategoryData.Carrable.mono`). K3 carries carrability with the stages
`famObj (i :: l)` to carrability in K3's list view with the stages `i :: l`
(`FullyFaithfulTransfer.carrable_iff` on `famFTransfer`), and the identification carries that to
TermCategory with the stages `ctxOfList (i :: l)` (on `identificationTransfer`). These are all of
`ObC`, by E7's `ctxOfList_spec`. -/
theorem cCarrable_famF_iff_carrable :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
      CCarrable (IsReusable hMGU) (famF hMGU i l j l' f) ↔
        TermCategory.Carrable TermCategory.ObC (homOfFamHom f) := by
  intro i l j l' f
  rw [cCarrable_iff hMGU, termCarrable_iff]
  constructor
  · intro h
    have h₁ : (comonoidCat hMGU).Carrable (famFTransfer hMGU).InB (famF hMGU i l j l' f) :=
      h.mono (reach_reusable hMGU) (reach_famObj hMGU)
    have h₂ : familyCat.Carrable (famFTransfer hMGU).InA f :=
      (FullyFaithfulTransfer.carrable_iff (T := famFTransfer hMGU) (x := (i, l)) (y := (j, l'))
        f).mpr h₁
    have h₃ : termCat.Carrable identificationTransfer.InB (homOfFamHom f) :=
      (FullyFaithfulTransfer.carrable_iff (T := identificationTransfer) (x := (i, l))
        (y := (j, l')) f).mp h₂
    exact h₃.mono reach_ctxOfList reach_obC
  · intro h
    have h₃ : termCat.Carrable identificationTransfer.InB (homOfFamHom f) :=
      h.mono reach_obC reach_ctxOfList
    have h₂ : familyCat.Carrable (famFTransfer hMGU).InA f :=
      (FullyFaithfulTransfer.carrable_iff (T := identificationTransfer) (x := (i, l))
        (y := (j, l')) f).mpr h₃
    have h₁ : (comonoidCat hMGU).Carrable (famFTransfer hMGU).InB (famF hMGU i l j l' f) :=
      (FullyFaithfulTransfer.carrable_iff (T := famFTransfer hMGU) (x := (i, l)) (y := (j, l'))
        f).mp h₂
    exact h₁.mono (reach_famObj hMGU) (reach_reusable hMGU)

end Transfer

/-! ## 12. F3.4 -/

section F34

open TermCategoryBridge

/-- **Agent E's Theorem S in `C`, concretely**, transported from TermCategory's
`carrable_iff_injective_X`: `famF (φ, t)` is carrable in `C` exactly when `φ` is injective and
every `t_k` is `x`. By `cCarrable_famF_iff_carrable`, then TermCategory's theorem with the stages
`ObC`, which contain `Y₀` (`Nat.one_pos`) and are closed under `Ctx.append`
(`TermCategory.obC_append`).

Differences from TermCategory's theorem.
- TermCategory's is for every class of stages `Ob` with `Ob (single 0)` and closed under
  `Ctx.append`. Here the stages are `IsReusable hMGU`, which contains `Y₀ = literalObj 0` and is
  closed under Fox's `⅋` (`IsReusable.par`).
- TermCategory's `p : Hom E Γ` runs between any families. Here it is `famF f`, for
  `f : FamHom (i :: l) (j :: l')`, between nonempty families, as K3 requires. -/
theorem cCarrable_famF_iff :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
      CCarrable (IsReusable hMGU) (famF hMGU i l j l' f) ↔
        Function.Injective f.φ ∧ ∀ k, f.t k = X := by
  intro i l j l' f
  rw [cCarrable_famF_iff_carrable hMGU i l j l' f]
  exact TermCategory.carrable_iff_injective_X (Ob := TermCategory.ObC) Nat.one_pos
    (fun _ B h => TermCategory.obC_append B h) (homOfFamHom f)

/-- **The family of a concatenation is a product in `C`**: K3 carries the list view's product
`(γs ++ βs, FamHom.fst, FamHom.snd)` (`TermCategoryBridge.fam_isProd`) to a product of `famObj γs`
and `famObj βs`, first for the test objects `famObj (i :: l)`
(`FullyFaithfulTransfer.isProd_map` on `famFTransfer`), then for all reusable ones
(`reusableIsoFamObj`, through `TermCategoryBridge.reach_reusable`). -/
theorem TermCategoryBridge.isProd_famAppend (g₀ : Nat) (gs : List Nat) (b₀ : Nat)
    (bs : List Nat) :
    (comonoidCat hMGU).IsProd (IsReusable hMGU)
      (famF hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs)))
      (famF hMGU g₀ (gs ++ b₀ :: bs) b₀ bs (FamHom.snd (g₀ :: gs) (b₀ :: bs))) :=
  (FullyFaithfulTransfer.isProd_map (T := famFTransfer hMGU) (w := (g₀, gs ++ b₀ :: bs))
    (y := (g₀, gs)) (v := (b₀, bs)) (fam_isProd _ (g₀ :: gs) (b₀ :: bs))).mono
    (reach_reusable hMGU)

/-- **F3.4 on the families, the forward direction**: if `famF f` is carrable in `C`, it is the
first projection of a product of `famObj (g₀ :: gs)` and a reusable object, or an isomorphism.
TermCategory's `carrable_iff_projection` gives `θ : E ≅ Γ ⅋ B` with `fst ∘ θ = homOfFamHom f`, or
an isomorphism. After `TermCategoryBridge.appendIso`, `θ` is the image of an isomorphism `θF` of
the list view with `FamHom.fst ∘ θF = f`, and K3 carries it to `C`
(`TermCategoryBridge.isProd_famAppend`, `CategoryData.IsProd.comp_iso`). -/
theorem TermCategoryBridge.famProjection {e₀ g₀ : Nat} {es gs : List Nat}
    (f : FamHom (e₀ :: es) (g₀ :: gs))
    (hf : (comonoidCat hMGU).Carrable (IsReusable hMGU) (famF hMGU e₀ es g₀ gs f)) :
    (∃ B, IsReusable hMGU B ∧ ∃ q : CHom hMGU (famObj hMGU (e₀ :: es)) B,
      (comonoidCat hMGU).IsProd (IsReusable hMGU) (famF hMGU e₀ es g₀ gs f) q) ∨
      (comonoidCat hMGU).IsIso (famF hMGU e₀ es g₀ gs f) := by
  have hL : TermCategory.Carrable TermCategory.ObC (homOfFamHom f) :=
    (cCarrable_famF_iff_carrable hMGU e₀ es g₀ gs f).mp ((cCarrable_iff hMGU _ _).mpr hf)
  rcases (TermCategory.carrable_iff_projection _).mp hL with ⟨B, hB, θ, hθ, hfst⟩ | hiso
  · left
    obtain ⟨b₀, bs, rfl⟩ := ctx_cases B hB
    obtain ⟨ι', hι₁, hι₂⟩ : ∃ ι' : TermCategory.Hom ((ctxOfList (g₀ :: gs)).append
          (ctxOfList (b₀ :: bs))) (ctxOfList ((g₀ :: gs) ++ (b₀ :: bs))),
        (appendIso (g₀ :: gs) (b₀ :: bs)).comp ι' = TermCategory.Hom.id _ ∧
          ι'.comp (appendIso (g₀ :: gs) (b₀ :: bs)) = TermCategory.Hom.id _ :=
      appendIso_isIso (g₀ :: gs) (b₀ :: bs)
    have hθ₁ : termCat.IsIso (ι'.comp θ) :=
      CategoryData.IsIso.comp ⟨appendIso (g₀ :: gs) (b₀ :: bs), hι₂, hι₁⟩ hθ
    obtain ⟨θF, hθF⟩ : ∃ θF : FamHom (e₀ :: es) (g₀ :: (gs ++ b₀ :: bs)),
        homOfFamHom θF = ι'.comp θ :=
      ⟨famHomOfHom (ι'.comp θ), (homFamHom_bijection _ _).2 _⟩
    have hθFiso : familyCat.IsIso θF :=
      (FullyFaithfulTransfer.isIso_iff (T := identificationTransfer) (x := (e₀, es))
        (y := (g₀, gs ++ b₀ :: bs)) θF).mpr (by
          show termCat.IsIso (homOfFamHom θF)
          rw [hθF]
          exact hθ₁)
    have hcomp : FamHom.comp (FamHom.fst (g₀ :: gs) (b₀ :: bs)) θF = f := by
      apply identificationTransfer.inj (e₀, es) (g₀, gs)
      show homOfFamHom (FamHom.comp (FamHom.fst (g₀ :: gs) (b₀ :: bs)) θF) = homOfFamHom f
      rw [homFamHom_functor.2, hθF, ← fst_appendIso, ← hfst, TermCategory.Hom.comp_assoc,
        ← TermCategory.Hom.comp_assoc (appendIso _ _), hι₁, TermCategory.Hom.id_comp]
    have hiso : (comonoidCat hMGU).IsIso (famF hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF) :=
      (FullyFaithfulTransfer.isIso_iff (T := famFTransfer hMGU) (x := (e₀, es))
        (y := (g₀, gs ++ b₀ :: bs)) θF).mp hθFiso
    have hprod : (comonoidCat hMGU).IsProd (IsReusable hMGU)
        ((famF hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs))).comp
          (famF hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF))
        ((famF hMGU g₀ (gs ++ b₀ :: bs) b₀ bs (FamHom.snd (g₀ :: gs) (b₀ :: bs))).comp
          (famF hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF)) :=
      (isProd_famAppend hMGU g₀ gs b₀ bs).comp_iso hiso
    have key : famF hMGU e₀ es g₀ gs f =
        (famF hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs))).comp
          (famF hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF) := by
      rw [← famF_comp]
      exact congrArg _ hcomp.symm
    rw [← key] at hprod
    exact ⟨famObj hMGU (b₀ :: bs), famObj_reusable hMGU _, _, hprod⟩
  · right
    exact (FullyFaithfulTransfer.isIso_iff (T := famFTransfer hMGU) (x := (e₀, es))
      (y := (g₀, gs)) f).mp
      ((FullyFaithfulTransfer.isIso_iff (T := identificationTransfer) (x := (e₀, es))
        (y := (g₀, gs)) f).mpr hiso)

/-- **F3.4 in `C`, the forward direction**: a carrable `p : E → Γ` between reusable objects is
isomorphic over `Γ` to Fox's `π₁ : Γ ⅋ B → Γ`, or is an isomorphism. Move `p` to the families
`famObj e → famObj g` (`reusableIsoFamObj`, `CategoryData.Carrable.comp_iso`,
`CategoryData.Carrable.iso_comp`), apply `TermCategoryBridge.famProjection`, move the product back
(`CategoryData.IsProd.comp_iso`, `CategoryData.IsProd.iso_comp`), and compare it with Fox's
(`CategoryData.IsProd.iso`, with `TermCategoryBridge.fox_isProd`). -/
theorem TermCategoryBridge.projection_of_carrable {E Γ : CObj (admStar hMGU)}
    (hE : IsReusable hMGU E) (hΓ : IsReusable hMGU Γ) {p : CHom hMGU E Γ}
    (hp : (comonoidCat hMGU).Carrable (IsReusable hMGU) p) :
    (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
      CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p := by
  obtain ⟨e₀, es, θE, (θE' : CHom hMGU _ E), hE₁, (hE₂ : θE'.comp θE = CHom.id E)⟩ :=
    reusableIsoFamObj hMGU E hE
  obtain ⟨g₀, gs, θΓ, (θΓ' : CHom hMGU _ Γ), hΓ₁, (hΓ₂ : θΓ'.comp θΓ = CHom.id Γ)⟩ :=
    reusableIsoFamObj hMGU Γ hΓ
  have hp' : (comonoidCat hMGU).Carrable (IsReusable hMGU) (θΓ.comp (p.comp θE')) :=
    (hp.comp_iso ⟨θE, hE₂, hE₁⟩).iso_comp ⟨θΓ', hΓ₁, hΓ₂⟩
  obtain ⟨f, hf⟩ := famF_surjective hMGU e₀ es g₀ gs (θΓ.comp (p.comp θE'))
  have hpeq : p = θΓ'.comp ((famF hMGU e₀ es g₀ gs f).comp θE) := by
    rw [hf, ← CHom.comp_assoc, ← CHom.comp_assoc, hE₂, CHom.comp_id, CHom.comp_assoc, hΓ₂,
      CHom.id_comp]
  rw [← hf] at hp'
  rcases famProjection hMGU f hp' with ⟨B, hB, q, hq⟩ | hiso
  · left
    have hq' : (comonoidCat hMGU).IsProd (IsReusable hMGU)
        (θΓ'.comp ((famF hMGU e₀ es g₀ gs f).comp θE)) (q.comp θE) :=
      (hq.comp_iso ⟨θE', hE₁, hE₂⟩).iso_comp ⟨θΓ, hΓ₂, hΓ₁⟩
    rw [← hpeq] at hq'
    obtain ⟨θ, hθ, h₁, -⟩ := hq'.iso (fox_isProd hMGU _ Γ B) hE (hΓ.par hMGU hB)
    exact ⟨B, hB, θ, hθ, h₁⟩
  · right
    rw [hpeq]
    exact CategoryData.IsIso.comp ⟨θΓ, hΓ₂, hΓ₁⟩ (CategoryData.IsIso.comp hiso ⟨θE', hE₁, hE₂⟩)

/-- **A projection, up to isomorphism, is carrable in `C`** (TermCategory's `carrable_fst` and
`Carrable.comp_isIso`): the pullback of `π₁ : Γ ⅋ B → Γ` along `σ : Δ → Γ` is `Δ ⅋ B`, which is
reusable (`IsReusable.par`), by `CategoryData.carrable_of_isProd` with Fox's products
(`TermCategoryBridge.fox_isProd`). -/
theorem TermCategoryBridge.carrable_parProj {E Γ B : CObj (admStar hMGU)}
    (hB : IsReusable hMGU B) {θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B)} (hθ : CIsIso θ) :
    (comonoidCat hMGU).Carrable (IsReusable hMGU) ((parProj₁ Γ B).comp θ) :=
  CategoryData.carrable_of_isProd ((fox_isProd hMGU _ Γ B).comp_iso hθ) fun Δ hΔ =>
    ⟨_, hΔ.par hMGU hB, parProj₁ Δ B, parProj₂ hMGU Δ B, fox_isProd hMGU _ Δ B⟩

/-- **F3.4 in `C`**, transported from TermCategory's `carrable_iff_projection`. Take reusable `E`
and `Γ`. A comonoid morphism `p : E → Γ` has a pullback along every `σ` from a reusable object
exactly in two cases: `p` is isomorphic over `Γ` to Fox's projection `π₁ : Γ ⅋ B → Γ`, with `B`
reusable, or `p` is an isomorphism. Forward: `TermCategoryBridge.projection_of_carrable`, through
TermCategory's theorem. Back: `TermCategoryBridge.carrable_parProj` and
`CategoryData.carrable_of_isIso`.

Differences from TermCategory's theorem.
- `IsReusable hMGU` replaces `ObC`.
- Fox's `parObj Γ B` and `parProj₁ Γ B` replace `Γ.append B` and `fst Γ B`.
- `E` and `Γ` are reusable; TermCategory's are any families, the empty one included.
- For `Γ = famObj γs` and `B = famObj βs`, K3 carries `Γ.append B` to `famObj (γs ++ βs)`, not to
  Fox's `parObj`. The two are isomorphic over `Γ` (`CategoryData.IsProd.iso`, in the proof), so
  the statement does not depend on the choice. -/
theorem cCarrable_iff_projection :
    ∀ E Γ : CObj (admStar hMGU), IsReusable hMGU E → IsReusable hMGU Γ →
      ∀ p : CHom hMGU E Γ,
        CCarrable (IsReusable hMGU) p ↔
          (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
            CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p := by
  intro E Γ hE hΓ p
  rw [cCarrable_iff]
  constructor
  · exact projection_of_carrable hMGU hE hΓ
  · rintro (⟨B, hB, θ, hθ, rfl⟩ | hiso)
    · exact carrable_parProj hMGU hB hθ
    · exact CategoryData.carrable_of_isIso _ hiso

/-- **F3.4 in every slice of `C`**, transported from TermCategory's `sliceCarrable_iff_projection`:
over any object `B₀`, the carrable maps over `(Γ, γ)` are those of `cCarrable_iff_projection`.
TermCategory's reduction `sliceCarrable_iff`, read in `C` (`TermCategoryBridge.cSliceCarrable_iff`),
then `cCarrable_iff_projection`. `B₀` is any object of `C`, as TermCategory's is any family; neither
is required to be a stage. -/
theorem cSliceCarrable_iff_projection :
    ∀ B₀ E Γ : CObj (admStar hMGU), IsReusable hMGU E → IsReusable hMGU Γ →
      ∀ (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ),
        CSliceCarrable (IsReusable hMGU) γ p ↔
          (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
            CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p := by
  intro B₀ E Γ hE hΓ γ p
  exact (cSliceCarrable_iff hMGU _ γ p).trans (cCarrable_iff_projection hMGU E Γ hE hΓ p)

end F34

/-! ## 13. F3.7 -/

section F37

open TermCategoryBridge

/-- **F3.7 in `C`**, transported from TermCategory's `not_carrable_of_ground`: if some output term
`f.t k₀` is ground, `famF f` is not carrable in `C`. By `cCarrable_famF_iff_carrable`, then
TermCategory's theorem with the stages `ObC`, which contain `Y₀` and `E ⅋ Y₀`.

Differences from TermCategory's theorem: it takes a class `Ob` with `Ob (single 0)` and
`Ob (E.append (single 0))`; for `IsReusable hMGU` their analogues `literalObj 0` and
`famObj ((i :: l) ++ [0])` are reusable by definition, so the two hypotheses are dropped.

A fixture beside the theorems it bounds: it refutes the carrability of these arrows, the `famF f`
with a ground output term, not of every arrow of `C`. -/
theorem not_cCarrable_of_ground :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
      (k₀ : Fin (j :: l').length), Term.Ground (f.t k₀) →
        ¬ CCarrable (IsReusable hMGU) (famF hMGU i l j l' f) := by
  intro i l j l' f k₀ hg hc
  exact TermCategory.not_carrable_of_ground (Ob := TermCategory.ObC) Nat.one_pos (homOfFamHom f)
    (k₀ := k₀) hg (TermCategory.obC_append _ (Nat.zero_lt_succ l.length))
    ((cCarrable_famF_iff_carrable hMGU i l j l' f).mp hc)

/-- **The core of F3.7 in `C`, for a reusable apex**, transported from TermCategory's
`no_weak_pullback_of_ground`. Take `σ`, the `groundSigma` of `f` at a ground output `k₀`. Then no
cone of `C` over `famF f` and `famF σ` with a reusable apex is a weak pullback for the stage `Y₀`:
some cone from `literalObj 0` does not factor through it. It needs no "every object is reusable".
In TermCategory, `groundSigma` after the reindexing `TermCategoryBridge.starIso` is
`homOfFamHom σ` (`famGroundSigma_matches`), and the stage `single 0` is `ctxOfList [0]`
(`TermCategoryBridge.single`); then the identification and K3 carry TermCategory's theorem to `C`,
with the apexes `famObj (i :: l)`, and `reusableIsoFamObj` extends it to the reusable ones.

A fixture beside the theorems it bounds: it refutes weak pullbacks of this cospan, with a reusable
apex, for the one stage `Y₀`, not weak pullbacks of other cospans or for other stages. -/
theorem no_weak_cPullback_of_ground_reusable :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
      (k₀ : Fin (j :: l').length), Term.Ground (f.t k₀) →
      ∀ σ : FamHom (i :: (l ++ [(0 : Nat)])) (j :: l'), IsFamGroundSigma f k₀ σ →
      ∀ (R : CObj (admStar hMGU)), IsReusable hMGU R →
      ∀ (c : CCone (famF hMGU i l j l' f) (famF hMGU i (l ++ [0]) j l' σ) R),
        (∀ d : CCone (famF hMGU i l j l' f) (famF hMGU i (l ++ [0]) j l' σ)
            (literalObj hMGU 0),
          ∃ m : CHom hMGU (literalObj hMGU 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) →
        False := by
  intro i l j l' f k₀ hg σ hσ R hRr c hc
  have hσL : (TermCategory.groundSigma (homOfFamHom f) k₀ hg).comp (starIso (i :: l)) =
      homOfFamHom σ := by
    obtain ⟨h₁, h₂⟩ := (famGroundSigma_matches (i :: l) (j :: l') f k₀ hg σ).mp hσ
    refine TermCategory.Hom.ext (funext fun k => Fin.ext (h₁ k).symm) (funext fun k => ?_)
    show TermCategory.inst X ((TermCategory.groundSigma (homOfFamHom f) k₀ hg).term k) = σ.t k
    rw [((TermCategory.groundSigma (homOfFamHom f) k₀ hg).typed k).oneVar.inst_X]
    exact (h₂ k).symm
  have h₀ : termCat.NoWeak (fun _ => True) (homOfFamHom f)
      (TermCategory.groundSigma (homOfFamHom f) k₀ hg) (TermCategory.single 0) :=
    termNoWeak fun _ c hc => TermCategory.no_weak_pullback_of_ground (homOfFamHom f) hg c hc
  have h₁ : termCat.NoWeak (fun _ => True) (homOfFamHom f) (homOfFamHom σ)
      (TermCategory.single 0) :=
    h₀.transport (CategoryData.CospanEquiv.ofIsos (CategoryData.isIso_id _)
      (starIso_isIso (i :: l)) (termCat.comp_id _) hσL)
  have h₂ : termCat.NoWeak identificationTransfer.InB (homOfFamHom f) (homOfFamHom σ)
      (ctxOfList [0]) :=
    fun R' _ c' hw => h₁.of_iso (single_isIso 0) R' trivial c' hw
  have h₃ : familyCat.NoWeak (famFTransfer hMGU).InA f σ [0] :=
    (FullyFaithfulTransfer.noWeak_iff (T := identificationTransfer) (x := (i, l)) (y := (j, l'))
      (z := (i, l ++ [0])) (s := (0, [])) f σ).mpr h₂
  have h₄ : (comonoidCat hMGU).NoWeak (famFTransfer hMGU).InB (famF hMGU i l j l' f)
      (famF hMGU i (l ++ [0]) j l' σ) (literalObj hMGU 0) :=
    (FullyFaithfulTransfer.noWeak_iff (T := famFTransfer hMGU) (x := (i, l)) (y := (j, l'))
      (z := (i, l ++ [0])) (s := (0, [])) f σ).mp h₃
  exact cNoWeak hMGU (h₄.mono (reach_reusable hMGU)) R hRr c hc

/-- **The core of F3.7 in `C`**, transported from TermCategory's `no_weak_pullback_of_ground`:
`no_weak_cPullback_of_ground_reusable`, with E6's `cobj_isReusable` for an arbitrary apex `R`.

The mismatches with TermCategory's theorem, all deliberate.
- TermCategory's `σ : E ⅋ Y₀ → Γ` has the source `E.append (single 0)`, a concatenation. `famF`
  carries it to `famObj ((i :: l) ++ [0])`, the right-nested `⅋` of the literals of `i :: l` and
  `X₀^⊥`. This is not Fox's `parObj (famObj (i :: l)) (literalObj 0)`: both are products of
  `famObj (i :: l)` and `Y₀` (`TermCategoryBridge.famObj_append_isProd`, Fox's theorem), so
  isomorphic, not equal; that isomorphism is not stated as a theorem here.
- `groundSigma` is characterised by `IsFamGroundSigma`, not constructed
  (`famGroundSigma_exists`, `famGroundSigma_matches`).
- The stage `single 0` is `literalObj 0`, which is `famObj [0]` (`famObj_singleton`).
- TermCategory's apex `R` is any family, the empty one included. Here `R` is any object of `C`.
  By `reusableIsoFamObj` and `cobj_isReusable`, these are, up to isomorphism, the nonempty
  families only. So the statement is the image of TermCategory's for nonempty `R`.
- The weak-pullback hypothesis has TermCategory's shape: a mediator for every cone from `Y₀`, with
  no uniqueness asked.

A fixture beside the theorems it bounds: it refutes weak pullbacks of this cospan for the one stage
`Y₀`, not weak pullbacks of other cospans or for other stages. -/
theorem no_weak_cPullback_of_ground :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
      (k₀ : Fin (j :: l').length), Term.Ground (f.t k₀) →
      ∀ σ : FamHom (i :: (l ++ [(0 : Nat)])) (j :: l'), IsFamGroundSigma f k₀ σ →
      ∀ (R : CObj (admStar hMGU))
        (c : CCone (famF hMGU i l j l' f) (famF hMGU i (l ++ [0]) j l' σ) R),
        (∀ d : CCone (famF hMGU i l j l' f) (famF hMGU i (l ++ [0]) j l' σ)
            (literalObj hMGU 0),
          ∃ m : CHom hMGU (literalObj hMGU 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) →
        False :=
  fun i l j l' f k₀ hg σ hσ R c hc =>
    no_weak_cPullback_of_ground_reusable hMGU i l j l' f k₀ hg σ hσ R (cobj_isReusable hMGU R) c
      hc

end F37

/-! ## 14. F3.6 -/

section F36

open TermCategoryBridge

/-- **F3.6's negative half in `C`**, transported from TermCategory's `not_carrable_indexDotX`: the
arrow `famF (famIndexDotX i e) : Y_e → Y_i` of `C` is not carrable. By
`cCarrable_famF_iff_carrable`, `homOfFamHom (famIndexDotX i e)` would be carrable in TermCategory,
and so would TermCategory's `indexDotX i e`, its image under the reindexings
`TermCategoryBridge.single` (`TermCategoryBridge.indexDotX_eq`, `CategoryData.Carrable.comp_iso`,
`CategoryData.Carrable.iso_comp`). It refutes carrability of this one arrow, for every `i` and
`e`. -/
theorem not_cCarrable_indexDotX :
    ∀ i e : Nat, ¬ CCarrable (IsReusable hMGU) (famF hMGU e [] i [] (famIndexDotX i e)) := by
  intro i e hc
  have h₁ : termCat.Carrable TermCategory.ObC (homOfFamHom (famIndexDotX i e)) :=
    (termCarrable_iff _ _).mp
      ((cCarrable_famF_iff_carrable hMGU e [] i [] (famIndexDotX i e)).mp hc)
  have h₂ : termCat.Carrable TermCategory.ObC
      ((single i).comp ((homOfFamHom (famIndexDotX i e)).comp (single' e))) :=
    (h₁.comp_iso (single'_isIso e)).iso_comp (single_isIso i)
  rw [← indexDotX_eq i e] at h₂
  exact TermCategory.not_carrable_indexDotX i e ((termCarrable_iff _ _).mpr h₂)

/-- **F3.6's positive half, read in `C` without `0`**, from TermCategory's `carrableZero_iff` and
`carrableZero_indexDotX`: along every `σ` from a reusable object, either no reusable stage has a
cone over `famF (famIndexDotX i e)` and `σ`, or a pullback exists in `C`. This is not a transport
of `carrableZero_indexDotX`, which lives in `Fam_×(M)⁰`: `carrableZero_iff` reduces carrability in
`Fam_×(M)⁰` to this property of `Fam_×(M)` alone, and here it is read in `C`, claiming nothing
about an adjoined initial object. Write `σ = famF s ∘ θ`, with `θ : Δ ≅ famObj (d₀ :: ds)`. In
TermCategory, the cospan of `indexDotX i e` and `single i ∘ homOfFamHom s` is equivalent to that of
`homOfFamHom (famIndexDotX i e)` and `homOfFamHom s` (`TermCategoryBridge.indexDotX_comp`); the
identification and K3 carry each disjunct to `C`, and `θ` moves it back to `σ`. -/
theorem indexDotX_cPullback_or_noCone :
    ∀ (i e : Nat) (Δ : CObj (admStar hMGU)), IsReusable hMGU Δ →
      ∀ σ : CHom hMGU Δ (famObj hMGU [i]),
        (∀ D, IsReusable hMGU D → CCone (famF hMGU e [] i [] (famIndexDotX i e)) σ D → False) ∨
          CHasPullback (IsReusable hMGU) (famF hMGU e [] i [] (famIndexDotX i e)) σ := by
  intro i e Δ hΔ σ
  obtain ⟨d₀, ds, θ, (θ' : CHom hMGU _ Δ), hθ₁, (hθ₂ : θ'.comp θ = CHom.id Δ)⟩ :=
    reusableIsoFamObj hMGU Δ hΔ
  obtain ⟨s, hs⟩ := famF_surjective hMGU d₀ ds i [] (σ.comp θ')
  have hσ : (famF hMGU d₀ ds i [] s).comp θ = σ := by
    rw [hs, ← CHom.comp_assoc, hθ₂, CHom.comp_id]
  have e₁ : termCat.CospanEquiv (TermCategory.indexDotX i e) ((single i).comp (homOfFamHom s))
      ((single i).comp (homOfFamHom (famIndexDotX i e)))
      ((single i).comp (homOfFamHom s)) :=
    CategoryData.CospanEquiv.ofIsos (single_isIso e) (CategoryData.isIso_id _)
      (indexDotX_comp i e) (termCat.comp_id _)
  have e₂ : termCat.CospanEquiv ((single i).comp (homOfFamHom (famIndexDotX i e)))
      ((single i).comp (homOfFamHom s)) (homOfFamHom (famIndexDotX i e))
      (homOfFamHom s) :=
    (CategoryData.CospanEquiv.ofTarget (single_isIso i) rfl rfl).symm
  have e₃ : (comonoidCat hMGU).CospanEquiv (famF hMGU e [] i [] (famIndexDotX i e))
      (famF hMGU d₀ ds i [] s) (famF hMGU e [] i [] (famIndexDotX i e)) σ :=
    CategoryData.CospanEquiv.ofIsos (CategoryData.isIso_id _) ⟨θ', hθ₁, hθ₂⟩
      ((comonoidCat hMGU).comp_id _) hσ
  rcases (TermCategory.carrableZero_iff _).mp (TermCategory.carrableZero_indexDotX i e)
      (ctxOfList (d₀ :: ds)) (Nat.zero_lt_succ ds.length)
      ((single i).comp (homOfFamHom s)) with hno | hpb
  · left
    have h₁ : termCat.NoCone TermCategory.ObC (homOfFamHom (famIndexDotX i e))
        (homOfFamHom s) :=
      (((termNoCone_iff _ _ _).mp hno).transport e₁).transport e₂
    have h₂ : familyCat.NoCone (famFTransfer hMGU).InA (famIndexDotX i e) s :=
      (FullyFaithfulTransfer.noCone_iff (T := identificationTransfer) (x := (e, []))
        (y := (i, [])) (z := (d₀, ds)) _ _).mpr (h₁.mono reach_ctxOfList)
    have h₃ : (comonoidCat hMGU).NoCone (famFTransfer hMGU).InB
        (famF hMGU e [] i [] (famIndexDotX i e)) (famF hMGU d₀ ds i [] s) :=
      (FullyFaithfulTransfer.noCone_iff (T := famFTransfer hMGU) (x := (e, [])) (y := (i, []))
        (z := (d₀, ds)) _ _).mp h₂
    exact (cNoCone_iff hMGU _ _ _).mpr ((h₃.mono (reach_reusable hMGU)).transport e₃)
  · right
    have h₁ : termCat.HasPullback TermCategory.ObC (homOfFamHom (famIndexDotX i e))
        (homOfFamHom s) :=
      (((termHasPullback_iff _ _ _).mp hpb).transport e₁).transport e₂
    have h₂ : familyCat.HasPullback (famFTransfer hMGU).InA (famIndexDotX i e) s :=
      (FullyFaithfulTransfer.hasPullback_iff (T := identificationTransfer) (x := (e, []))
        (y := (i, [])) (z := (d₀, ds)) _ _).mpr (h₁.mono reach_obC reach_ctxOfList)
    have h₃ : (comonoidCat hMGU).HasPullback (famFTransfer hMGU).InB
        (famF hMGU e [] i [] (famIndexDotX i e)) (famF hMGU d₀ ds i [] s) :=
      (FullyFaithfulTransfer.hasPullback_iff (T := famFTransfer hMGU) (x := (e, []))
        (y := (i, [])) (z := (d₀, ds)) _ _).mp h₂
    exact (cHasPullback_iff hMGU _ _ _).mpr
      ((h₃.mono (reach_famObj hMGU) (reach_reusable hMGU)).transport e₃)

end F36

/-! ## 15. K3 as one equivalence theorem -/

/-- **K3 as an equivalence** (R00), against TermCategory: `famF`, read through `famHomOfHom`, is a
bijection on every hom-set of TermCategory between nonempty families and preserves identities and
composition, with E8's `CHom.id` and `CHom.comp`, the adapter's; the objects of TermCategory are
exactly the families `ctxOfList (i :: l)`; and every object of `C` is isomorphic, in the adapter
`comonoidCategory (admStar hMGU)`, to some `famObj (i :: l)`. So `(i, l) ↦ famObj (i :: l)` with
`famF` is a fully faithful, essentially surjective functor from `Fam_×(M)` (TermCategory on its
objects `ObC`) to `C`, in the standard sense, given as this conjunction. No quasi-inverse is
constructed, and no functor or equivalence record is built. The object map is on the nonempty
families `i :: l` only, so the junk value `famObj []` is not an object of the equivalence. -/
theorem famF_isEquivalence :
    (∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat),
        Function.Injective (fun h : TermCategory.Hom (ctxOfList (i :: l)) (ctxOfList (j :: l')) =>
          famF hMGU i l j l' (famHomOfHom h)) ∧
        Function.Surjective (fun h : TermCategory.Hom (ctxOfList (i :: l)) (ctxOfList (j :: l')) =>
          famF hMGU i l j l' (famHomOfHom h))) ∧
      (∀ (i : Nat) (l : List Nat),
        famF hMGU i l i l (famHomOfHom (TermCategory.Hom.id (ctxOfList (i :: l)))) =
          CHom.id (famObj hMGU (i :: l))) ∧
      (∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat) (l'' : List Nat)
          (f : TermCategory.Hom (ctxOfList (i :: l)) (ctxOfList (j :: l')))
          (g : TermCategory.Hom (ctxOfList (j :: l')) (ctxOfList (m :: l''))),
        famF hMGU i l m l'' (famHomOfHom (g.comp f)) =
          (famF hMGU j l' m l'' (famHomOfHom g)).comp (famF hMGU i l j l' (famHomOfHom f))) ∧
      (∀ Γ : TermCategory.Ctx,
        TermCategory.ObC Γ ↔ ∃ (i : Nat) (l : List Nat), Γ = ctxOfList (i :: l)) ∧
      ∀ Z : CObj (admStar hMGU),
        ∃ (i : Nat) (l : List Nat) (θ : CHom hMGU Z (famObj hMGU (i :: l))),
          (comonoidCategory (admStar hMGU)).IsIso θ := by
  refine ⟨fun i l j l' => ⟨fun a b e => ?_, fun c => ?_⟩, fun i l => ?_,
    fun i l j l' m l'' f g => ?_, fun Γ => ?_, fun Z => ?_⟩
  · have e' := ((famF_fullyFaithful hMGU).1 i l j l').1 e
    exact ((homFamHom_bijection _ _).2 a).symm.trans
      ((congrArg homOfFamHom e').trans ((homFamHom_bijection _ _).2 b))
  · obtain ⟨f, hf⟩ := ((famF_fullyFaithful hMGU).1 i l j l').2 c
    refine ⟨homOfFamHom f, ?_⟩
    show famF hMGU i l j l' (famHomOfHom (homOfFamHom f)) = c
    rw [(homFamHom_bijection _ _).1 f]
    exact hf
  · have e : famHomOfHom (TermCategory.Hom.id (ctxOfList (i :: l))) = FamHom.id (i :: l) := by
      rw [← homFamHom_functor.1 (i :: l), (homFamHom_bijection _ _).1]
    rw [e]
    exact (famF_fullyFaithful hMGU).2.1 i l
  · have e : famHomOfHom (g.comp f) = FamHom.comp (famHomOfHom g) (famHomOfHom f) := by
      rw [← (homFamHom_bijection _ _).2 g, ← (homFamHom_bijection _ _).2 f,
        ← homFamHom_functor.2, (homFamHom_bijection _ _).1, (homFamHom_bijection _ _).1,
        (homFamHom_bijection _ _).1]
    rw [e]
    exact (famF_fullyFaithful hMGU).2.2 i l j l' m l'' (famHomOfHom f) (famHomOfHom g)
  · refine ⟨fun hΓ => TermCategoryBridge.ctx_cases Γ hΓ, ?_⟩
    rintro ⟨i, l, rfl⟩
    exact (ctxOfList_spec.2.2 (i :: l)).2 (List.cons_ne_nil i l)
  · obtain ⟨i, l, θ, hθ⟩ := reusableIsoFamObj hMGU Z (cobj_isReusable hMGU Z)
    exact ⟨i, l, θ, (TermCategoryBridge.cIsIso_iff hMGU θ).mp hθ⟩

end TranscendentalSyntax.MLL.LocalisedStellar
