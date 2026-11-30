import Experiments.LocalisedStellar.TypedArrows
import Experiments.LocalisedStellar.OneStarCut

/-!
# The localised stellar model: K3 on the literals

In the localised stellar model ((V0) in #58, C3), in its regime R00: K3 on the literals. The
comonoid morphisms `Yᵢ → Yᵢ′` of R00's category `C` are exactly the classes `F(t) = [h_t]` of K3's
unary arrows, for `t ∈ M(i, i′)`, and `F` is a bijection on each hom-set that preserves identities
and composition, composition being substitution. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- **K3 on the literals** (`unaryF_fullyFaithful hMGU`), a conjunction over all indices:
  1. every `F(t)` (`typedClass hMGU h`, for `h : InM i i' t`) is a comonoid morphism `Yᵢ → Yᵢ′`
     (`IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h)`);
  2. every comonoid morphism `f : Yᵢ → Yᵢ′`, an arrow of `admStar hMGU` with `IsCMor`, is some
     `F(t)`, `t ∈ M(i, i′)`;
  3. `F` is injective on the terms: `F(t) = F(t′)` gives `t = t′`;
  4. `F(x) = 1_{Yᵢ}`, the identity `(admStar hMGU).idt (.negAtom i)`;
  5. `F(t′) ∘ F(t) = F(t′[t/x])`, with `(admStar hMGU).ucomp` and `t′ ∈ M(i′, i″)`.
- **`F` on each hom-set** (`unaryF hMGU i i'`): `{t // InM i i' t} → {f // IsCMor … f}`, injective
  (`unaryF_injective`) and surjective (`unaryF_surjective`), sending `x` to the identity and
  substitution to composition (`unaryF_functor`).
- **The steps.** (M2) and (M1) for `F(t)` (`typedClass_presEps`, `typedClass_presDelta`, so
  `typedClass_isCMor`); composition (`typedClass_comp`); and fullness (`eq_typedClass_of_isCMor`).
  Faithfulness and `F(x) = 1` are `LocalisedStellar.TypedArrows`' (`typedClass_inj`,
  `typedClass_X`).

**Read through E6's adapter.** `unaryF`'s codomain is, by definition, the hom-set
`(comonoidCategory (admStar hMGU)).Hom (literalObj hMGU i) (literalObj hMGU i')` of E6's one
category of comonoid morphisms (`LocalisedStellar.ComonoidCategoryData`), whose composite is
`(admStar hMGU).ucomp` and whose identities are `(admStar hMGU).idt`, on the underlying arrows.
So `unaryF_functor` says that `unaryF` sends `x` to the adapter's identity at `Yᵢ` and
substitution to the adapter's composite, and `unaryF_injective` and `unaryF_surjective` that it is
a bijection onto the adapter's hom-set; equalities in the adapter follow by `Subtype.ext`. No
category record is added here.

**Fullness, as the Lean statements give it** (agent PP's package, §5). Take a comonoid morphism
`f : Yᵢ → Yᵢ′` and a representative `φ`.
1. By Lemma S at the literals (`literal_arrow_one_star`, `LocalisedStellar.TypedArrows`), every
   admissible arrow `Yᵢ → Yᵢ′` has one star, holding both leaves; so `φ` is one star `[rs]` up to
   presentation (`exists_listStar_of_admissible`), with one ray `+0(p)`, one ray `−1(q)`, plain
   payloads, and every other ray plain (`literal_listStar_shape`, Lemma S's other parts).
2. (M2) makes it exactly `[+0(X), −1(q′)]` up to presentation, with `q′` plain
   (`exists_typedArrow_of_presEps`): `ε ∘ [rs]` is `rs` without `−1(q)`, and it is `[+0(X)]` up to
   `~ps`, so `rs` has no plain ray and `p` is a variable, renamed to `x`.
3. (M1) makes `q′` unary (`isUnary_of_presDelta`): `~ps` of one-star constellations matches the
   site rays at equal sites, so `q′[σ₁] = q′[σ₂]`, and `σ₁`, `σ₂` differ on every variable but `x`.
4. Lemma M at the roots (`typedArrow_isAdmissibleArrow_iff`, `LocalisedStellar.TypedArrows`) puts
   `q′` in `M(i, i′)`.

**The method.** Write `[…]` for the one star `listStar […]`, and `±k(p)` for the site ray
`siteRay _ (.address (k, [])) p`. Shulman's composite of two classes is the class of `repComp` of
representatives (the model's `homComp_cls`, by definition), and `repComp` is the wired cut of the
operands named at the composite's roots (`repComp_eq`). Naming a one-star arrow is a table
relocation of its rays (`UnaryComposites.named_listStar`, `named_two`, `named_three`), so the named
operands are one-star members of the two sides of the cut, and `LocalisedStellar.OneStarCut`'s
`wiredCut_oneStar` computes their wired cut (`repComp_oneStar`): the free rays of the first star,
then those of the second under `cutSubst u N`. Equal classes are `~ps` (`cls_eq`, `cls_eq_iff`).
The congruence under composition is its own lemma, `repComp_plainSite_congr`: `~ps` is a congruence
of `repComp`, from the model's `PlainSiteEquivalent.wiredCut` and `PlainSiteEquivalent.relocate`;
D2 is not used for it.
- (M2): `ε_{Yᵢ′}` named is `[+2(X)]`, and `ε ∘ h_t = [+0(X)] = ε_{Yᵢ}` (`repComp_discard`,
  `repComp_discard_typed`).
- (M1): `δ ∘ h_q = [+0(X), −1(q), −2(q)]` (`repComp_copy_typed`); `h_q ∘₁ δ = [+0(X), −1(X),
  −2(q[σ₁])]` (`repComp_typed_copy`), and `h_q` composed into its middle entry gives
  `[+0(X), −1(q[σ₁]), −2(q[σ₂])]` (`repComp_typed_inner`), with `σ₁ = cutSubst X 1` and
  `σ₂ = cutSubst X N`. So `h_q` preserves `δ` exactly when these two are `~ps`
  (`presDelta_cls_iff`), which they are for a unary `q`, both being `[+0(X), −1(q), −2(q)]`.
- Composition: `h_{t′} ∘ h_t = [+0(X), −1(t′[t/x])] = h_{t′[t/x]}`, since `t′` is unary
  (`repComp_typed_typed`).

The hand computations of the composites in agent L2's brief are the ones Lean checks here: the
namings, the cut indices (`1`, `3`, `3`, `3`, `2`) and the results.

**What some names mean, exactly.**
- `unaryF_fullyFaithful` is "fully faithful" pointwise: a bijection from `M(i, i′)` onto the
  comonoid morphisms `Yᵢ → Yᵢ′` for each pair `i, i′`, with identities and composition preserved.
  It is a conjunction, not a bundled functor (no `FullyFaithfulTransfer` is built), and it says
  nothing about objects: neither that `i ↦ Yᵢ` is injective, nor that `C` is equivalent to
  anything.
- `unaryF_functor` is functoriality on the hom-sets: identities and composites preserved. No
  naturality theorem is packaged separately: the naturality squares of `F`'s bijections on the
  hom-sets follow from it by functoriality, a remark not proved here as a separate theorem.
- `UnaryComposites.…` are the module's helpers, for one-star constellations, their namings, rays
  and variable bounds; they stay in the module's namespace, as the promotion's map puts them. One
  more name in that namespace, `UnaryComposites.isCMor_of_eq`, is
  `LocalisedStellar.ComonoidCategoryData`'s from #468's S4 on.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of all 21 declarations here where a composite or a class of
`admStar hMGU` occurs: the composites on representatives (`repComp_oneStar` and the seven after
it), the steps, the three fullness theorems that take classes, `unaryF_fullyFaithful` and `unaryF`
with its three theorems. It is never discharged.
Beyond it, and the indices, terms, lists and constellations that each statement names, the theorems
assume exactly:
- `repComp_oneStar`: `f` and `g` admissible over `Δ₁ ++ Xⱼ^⊥ :: Δ₂` and `Ψ₁ ++ Xⱼ :: Ψ₂` at the
  roots, the named operands one-star (`ef`, `eg`), the two cut rays at the cut's addresses
  (`hc₁`, `hc₂`, `hu₁`, `hu₂`), that no other ray of either has a colour of the cut (`hfree₁`,
  `hfree₂`), and `∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N`;
- `repComp_discard`: `[rs]` admissible over `Xᵢ, Xᵢ′^⊥` at the roots, its ray at `c₁` the cut ray
  `−1(u)`, no other ray with a colour of the cut, and the variables of `rs` below `N`;
- `repComp_discard_typed`, `typedClass_presEps`, `typedClass_presDelta`, `typedClass_isCMor`:
  `InM i i' t`; `repComp_typed_typed` and `typedClass_comp`: `InM i i' t` and `InM i' i'' t'`;
- `repComp_plainSite_congr`: `PlainSiteEquivalent g g'` and `PlainSiteEquivalent f f'`;
- `repComp_copy_typed`: `h_q` admissible over `Xᵢ, Xᵢ′^⊥` at the roots; `repComp_typed_copy`: the
  same and `PlainTerm q`; `repComp_typed_inner`: the same, `PlainTerm s`, `[+0(X), −1(X), −2(s)]`
  admissible over `Xᵢ, Xᵢ^⊥, Xᵢ′^⊥`, `0 < N` and the variables of `s` below `N`;
  `presDelta_cls_iff`: `h_q` admissible, `PlainTerm q`, `0 < N` and the variables of `q[σ₁]` below
  `N`;
- `exists_listStar_of_admissible`: `φ` admissible over `Xᵢ, Xᵢ′^⊥`; `literal_listStar_shape`:
  `[rs]` admissible there; `exists_typedArrow_of_presEps`: `[rs]` admissible there and its class
  preserving `ε`; `isUnary_of_presDelta`: `h_q` admissible, `PlainTerm q`, and its class preserving
  `δ`; `eq_typedClass_of_isCMor`: `IsCMor (literalObj hMGU i) (literalObj hMGU i') f`;
- `named_typedArrow`: `[a, b].Nodup`, `h_t` admissible over `Xᵢ, Xᵢ′^⊥`, and `Q` the naming
  `[(Xᵢ, a), (Xᵢ′^⊥, b)]`; `unaryF_injective`: equal images;
- the helpers: `UnaryComposites.named_listStar`: the naming's formulas (`hQ`), the table relocation
  moving the placement (`hm`) and `[rs]` located at the roots (`hloc`); `named_two` and
  `named_three`: distinct addresses, the star located, and the naming; `not_selected_address`:
  `PlainTerm p` and the address off both cut addresses; `free_of_eraseIdx`: the property fails on
  the list without the cut ray; `varBound_one`, `subst_cutSubst_of_unary` and
  `subst_cutSubst_X_of_unary`: no variable but `0`; `sameRay_siteRay`: `SameRayUpToSite`;
  `plainSiteEquivalent_oneStar`: `~ps` of two one-star constellations; `subst_eq_on_hasVar`: equal
  substitutions of `t`; `payload_of_mem_one` and `payload_of_mem_two`: membership in the three-ray
  list; `placedSites_literals`: a site of the placement;
- the others: nothing.

**Source contract** (agent PP's package, §5, for K3). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` wherever a composite occurs, never discharged. R00's `C` is up to `~ps`: its arrows are
classes of admissible arrows, and its objects and comonoid morphisms are E6's
(`LocalisedStellar.ReusableComonoids`, `LocalisedStellar.ComonoidCategoryData`). E6 classifies the
objects: every object of `C` is reusable, the canonical one on a negative `⅋`-product
(`cobj_isReusable`, `negParObjBijection`). K3 on the literals is the first part of the
classification of the morphisms: on each hom-set between literals, not an equivalence of
categories. The results are
about the literal objects `Yᵢ`: for each pair `i, i′`, `F : M(i, i′) → C(Yᵢ, Yᵢ′)` is a bijection
onto the comonoid morphisms, and it preserves identities and composition. Admissibility is
supplied from outside, as the class of admissible arrows; nothing here shows that interaction tests
alone determine the reusable sector. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification.

**What is not claimed.**
- An equivalence of categories stated as one theorem: that is `famF_isEquivalence`, in
  `LocalisedStellar.TermCategoryBridge` (E12), from `famF_fullyFaithful`, in
  `LocalisedStellar.FamilyFunctor` (E9), and `reusableIsoFamObj` (E12).
- K3 for nonempty families: for one input in `LocalisedStellar.FamilyProducts` (E8), and for
  several inputs in `LocalisedStellar.FamilyFunctor`, through K3's decomposition in
  `LocalisedStellar.Decomposition` (E9). The empty family is not an object of `C`: a
  terminal completion would be extra structure, which `C` does not have (E6's `noTerminal_C`).
- The injectivity of `i ↦ Yᵢ`, or of `famObj`, on objects.
- That the explicit ray order is canonical: classes are up to `~ps`.
- A naturality theorem packaged separately: `F` is a bijection on each hom-set with identities and
  composition preserved, and its naturality squares follow from `unaryF_functor` by functoriality
  (above), a remark not proved here as a separate theorem. No comprehension, no exponential
  modality, and no natural copying for arbitrary arrows: copying commutes with the comonoid
  morphisms only, by (M1), which is what makes them arrows of `C`.
- That Lemma S classifies payloads, copying or discarding, composition, the equality of arrows, or
  fullness: it gives the one star (step 1); (M2), (M1) and Lemma M give the rest.
- That D2 is used beyond admissible-shaped constellations, or for the congruence of composition.
- That `CommParComonoid`, the representative-level predicate, is used here: the objects are E6's,
  on classes; and uniqueness up to `~E` is not used.

**The public surface.** All 56 declarations are public: 30 in the model's namespace and the module's
26 helpers in `UnaryComposites`, as the promotion's map keeps them; the map's 27th helper,
`UnaryComposites.isCMor_of_eq`, is `LocalisedStellar.ComonoidCategoryData`'s from #468's S4 on,
under its name:
- the headline and `F` on the hom-sets: `unaryF_fullyFaithful`, `unaryF`, `unaryF_injective`,
  `unaryF_surjective` and `unaryF_functor`;
- the steps: `typedClass_presEps`, `typedClass_presDelta`, `typedClass_isCMor`, `typedClass_comp`,
  `eq_typedClass_of_isCMor`, `exists_listStar_of_admissible`, `literal_listStar_shape`,
  `exists_typedArrow_of_presEps` and `isUnary_of_presDelta`;
- the composites on representatives: `repComp_oneStar`, `repComp_discard`, `repComp_discard_typed`,
  `repComp_typed_typed`, `repComp_plainSite_congr`, `repComp_copy_typed`, `repComp_typed_copy`,
  `repComp_typed_inner` and `presDelta_cls_iff`;
- the arrows at a literal: `discardArrow_negAtom`, `copyArrow_negAtom`, `typedArrow_eq`,
  `discardArrow_negAtom_isAdmissibleArrow`, `copyArrow_negAtom_isAdmissibleArrow`,
  `named_discard_M2` and `named_typedArrow`;
- the helpers: `UnaryComposites.named_listStar`, `not_selected_address`, `free_of_eraseIdx`,
  `exists_lt_of_list`, `exists_varBound`, `varBound_one`, `subst_cutSubst_of_unary`,
  `subst_cutSubst_X`, `subst_cutSubst_X_of_unary`, `named_two`, `named_three`,
  `rayRef_listStar_succ`, `rayRef_listStar`, `listStar_snd_mem`, `listStar_singleton_snd`,
  `swapFn`, `swapFn_swapFn`, `swapZero`, `eq_one_of_indexBijection`, `sameRay_siteRay`,
  `plainSiteEquivalent_oneStar`, `subst_eq_on_hasVar`, `payload_of_mem_one`, `payload_of_mem_two`,
  `listStar_two_variant` and `placedSites_literals`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`. The headlines
`unaryF_fullyFaithful`, `unaryF_injective`, `unaryF_surjective`, `unaryF_functor`,
`typedClass_presEps`, `typedClass_presDelta`, `typedClass_isCMor`, `typedClass_comp` and
`eq_typedClass_of_isCMor` use all three, as their research forms (`unaryK3` for the first) do.

**The records** (#58). Agent K stated K3 by hand: between negative `⅋`-products, the comonoid
morphisms are the typed unary term maps, `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 proved K3 on the literals in Lean, in its phase 3, through the
one-star composite (issuecomment-7229628964) [Lean research, branch `research/c3-r00-products`].
Review 32 (issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E7, its contract in §5), review 33 (issuecomment-7236752909) and PP's
addendum (issuecomment-7237456343, its §5 for the discharges) set their names and contracts.

**Changes from the research proofs.** The probes `Probe/R00Composites.lean` (blob f9316f7, last
changed in f912017) and `Probe/R00UnaryK3.lean` (blob 4434dd1, last changed in 05c43c1) of branch
`research/c3-r00-products` at 408998d, with statements and proofs unchanged but for these.
- *The one-star composite is discharged.* The probe's 16 theorems with the hypothesis
  `T : OneStarCutStatement hMGU` (`…_of`) are ported with it discharged by
  `wiredCut_oneStar hMGU`, which `LocalisedStellar.OneStarCut` proves, under the names of the
  probe's unconditional forms (`unaryK3_of` as `unaryF_fullyFaithful`); their other binders are
  unchanged (PP's `discharges.tsv`). The probe's unconditional wrappers (`typedClass_presEps`,
  `typedClass_presDelta`, `typedClass_isCMor`, `typedClass_comp`, `eq_typedClass_of_isCMor` and
  `unaryK3`, in `Probe/R00UnaryK3.lean`) are not ported: the discharged forms carry their names and
  statements. In the proofs, `T` is `wiredCut_oneStar hMGU`, and each `…_of hMGU T` is the
  discharged form, `… hMGU`.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's, and its prefix `k3_`
  the module namespace `UnaryComposites`. Its references to agent L1's namespace `MLL.ProbeR00` are
  to E3's `copyArrow`, `discardArrow`, `copyArrow_isAdmissibleArrow`,
  `discardArrow_isAdmissibleArrow` and `ReusableObjects.ofList_equivalent` (for
  `d4_ofList_equivalent`); `lemmaS` is E1's `negParArrow_shape`.
- *Two copies are dropped.* `k3_plainTerm_cutSubst` is `LocalisedStellar.OneStarCut`'s
  `oneStar_plainTerm_cutSubst` (the map's replacement). `k3_rayRef_listStar_zero` is the main
  library's `rayRef_ofList_listStar_zero` (`LocatedSwitchingBridge`), the same statement (type
  hash), found by this PR's duplicate check; it is in the closure already.
- *Two proof steps* that unfolded `substX` (`UnaryComposites.subst_cutSubst_of_unary` and
  `subst_cutSubst_X_of_unary`) unfold `TermCategory.inst` after it, now that `substX` abbreviates
  `inst` (`LocalisedStellar.TypedTerms`).
- The module header is new. Docstrings are made exact, with no change to any statement: the
  discharged forms no longer mention `T`; `unaryF_fullyFaithful`'s is the probe's `unaryK3`'s,
  with the reading above, and no longer calls `F` "a functor on the `Yᵢ`"; "main's `homComp`" is
  the model's; and the docstrings of `varBound_one`, `subst_cutSubst_of_unary`,
  `subst_cutSubst_X_of_unary`, `not_selected_address`, `repComp_discard`, `repComp_discard_typed`,
  `repComp_copy_typed`, `repComp_typed_copy`, `repComp_typed_inner` and `presDelta_cls_iff` name
  their hypotheses ("no variable but `0`" where they said "unary", "admissible" where they said
  only "plain"). Lines longer than 100 characters are broken, with no other change.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.TypedArrows`, which owns `typedArrow`, `typedClass`, `typedClass_inj`,
  `typedClass_X`, `literal_arrow_one_star`, `typedArrow_isAdmissibleArrow`,
  `typedArrow_isAdmissibleArrow_iff` and `hasVar_of_siteRay`; in its closure are
  `LocalisedStellar.TypedTerms` (`InM`, `IsUnary`, `substX`, `inM_X`, `inM_substX`,
  `hasVar_subst`), E6's `LocalisedStellar.ReusableComonoids` (`literalObj`) and its closure: E3's
  `LocalisedStellar.ReusableObjects` (`copyArrow`, `discardArrow`, their admissibility,
  `ReusableObjects.ofList_equivalent`), E1's `LocalisedStellar.NegParArrows`
  (`negParArrow_shape`), `LocalisedStellar.ComonoidCategory` (`IsCMor`, `PresDelta`, `PresEps`),
  `LocalisedStellar.ComonoidCategoryData` (`UnaryComposites.isCMor_of_eq`, from #468's S4 on),
  `LocalisedStellar.ArrowStarPolycategory` (`repComp`, `repComp_eq`, `repComp_mem`, `named`,
  `leftNames`, `rightNames`), `LocalisedStellar.CutNamings` (`cutIdx`),
  `LocalisedStellar.PlainSiteEquivalence` (`PlainSiteEquivalent` and its congruences),
  `LocalisedStellar.CyclicOperadLaws` (`cls_eq`, `cls_eq_iff`) and, in the main library,
  `LocatedSwitchingBridge` (`rayRef_ofList_listStar_zero`);
- `LocalisedStellar.OneStarCut`, which owns `cutSubst`, `oneStar_plainTerm_cutSubst` and
  `wiredCut_oneStar`.

Two generic facts come through the closure from subject modules: `presentationEquiv_ofList`
(`LocalisedStellar.GNetCells`, in `exists_listStar_of_admissible`) and the main library's
`rayRef_ofList_listStar_zero` (`LocatedSwitchingBridge`); no import is added for either. The
probes imported `Probe/R00TypedArrows.lean` and `Probe/R00OneStarStatement.lean`
(`Probe/R00Composites.lean`) and `Probe/R00OneStarCut.lean` (`Probe/R00UnaryK3.lean`).

**Changes in #468's S4** (the plan of #468's section 2, issuecomment-7278319056, S4, approved with
its constraints in issuecomment-7285254931). One lemma moves out; no other declaration, no
statement and no import changes.
- *`UnaryComposites.isCMor_of_eq`* moves to `LocalisedStellar.ComonoidCategoryData`, next to
  `CObj.eq_of_structure`, with its full name, statement, proof and docstring unchanged: being a
  comonoid morphism is a property of the arrow, a model-free fact about the comonoid morphisms of
  any `S`, so it belongs with E6's adapter, the comonoid owner, beside
  `ExplicitRepresentative.isCMor_of_structure`, which moves there too.
- *Its users* keep it under the same name, each through the imports it has: here
  `eq_typedClass_of_isCMor`, since this module has `LocalisedStellar.ComonoidCategoryData` in its
  closure, through `LocalisedStellar.TypedArrows`, `LocalisedStellar.ReusableComonoids`,
  `LocalisedStellar.NoTerminal` and `LocalisedStellar.AdmissibleCotensor`; and, above, E9's
  `famCMor_eq_cls` (`LocalisedStellar.Decomposition`) and E10's `explicitRays_isCMor`
  (`LocalisedStellar.ExplicitRepresentative`). No import is added anywhere.
- *The header*: the helpers' namespace, the hypotheses, the public surface (56 declarations, 26
  helpers) and the imports' closure. The account of the research port keeps the names of that
  time.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Namings, free rays and variable bounds of one-star constellations -/

section Tools

/-- **A one-star arrow, named by a table relocation**: its rays relocated one by one. -/
theorem UnaryComposites.named_listStar {Γ : List Formula} {Q : List (Formula × Nat)}
    (hQ : Q.map Prod.fst = Γ) {l : List Nat} {hl : l.Nodup}
    (hm : MovesPlacement (tableReloc l hl) (rootsAt Γ.zipIdx) (rootsAt Q))
    {rs : List (Term signature)}
    (hloc : Located (placedSites (rootPlacement Γ 0)) (RawConstellation.ofList [listStar rs])) :
    named Q (RawConstellation.ofList [listStar rs]) =
      RawConstellation.ofList [listStar (rs.map (tableReloc l hl).ray)] := by
  subst hQ
  rw [rootPlacement_eq_rootsAt] at hloc
  unfold named
  rw [MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm⟩) hm hloc]
  show RawConstellation.mapRays _ _ = _
  rw [RawConstellation.mapRays_ofList, List.map_cons, List.map_nil, mapRays_listStar]

/-- **A site ray with a plain payload, off the two cut addresses, has no colour of the cut.** -/
theorem UnaryComposites.not_selected_address {j : Nat} {w w' v : SequentVertex} {b : Bool}
    {p : Term signature} (hp : PlainTerm p) (h₁ : v ≠ w) (h₂ : v ≠ w') :
    ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) (siteRay b (.address v) p) := by
  rw [hasSelectedColour_siteRay_iff hp]
  rintro (h | h)
  · exact h₁ (StableSite.address.inj h)
  · exact h₂ (StableSite.address.inj h)

/-- **The free rays of a list**, from those of the list without the cut ray. -/
theorem UnaryComposites.free_of_eraseIdx {P : Term signature → Prop} {rs : List (Term signature)}
    {c : Nat} (h : ∀ r ∈ rs.eraseIdx c, ¬ P r) :
    ∀ (p : Nat) (hp : p < rs.length), p ≠ c → ¬ P rs[p] :=
  fun p hp hne => h _ (List.mem_eraseIdx_iff_getElem.mpr ⟨p, hp, hne, rfl⟩)

/-- **Every list of naturals is bounded.** -/
theorem UnaryComposites.exists_lt_of_list : ∀ l : List Nat, ∃ N, ∀ y ∈ l, y < N
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l => by
      obtain ⟨N, hN⟩ := UnaryComposites.exists_lt_of_list l
      refine ⟨max (a + 1) N, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hN y hy
        omega

/-- **The variables of a list of rays are bounded.** -/
theorem UnaryComposites.exists_varBound (rs : List (Term signature)) :
    ∃ N, ∀ r ∈ rs, ∀ y, r.HasVar y → y < N := by
  obtain ⟨N, hN⟩ := UnaryComposites.exists_lt_of_list (rs.flatMap Term.varList)
  exact ⟨N, fun r hr y hy => hN y (List.mem_flatMap.mpr ⟨r, hr, Term.mem_varList hy⟩)⟩

/-- **A term with no variable but `0`**: the site rays with it as payload have their variables
below `1`. -/
theorem UnaryComposites.varBound_one {b : Bool} {ℓ : StableSite} {w : Term signature}
    (h : ∀ x, w.HasVar x → x = 0) : ∀ y, (siteRay b ℓ w).HasVar y → y < 1 := fun y hy => by
  have := h y (hasVar_of_siteRay hy)
  omega

/-- **The substitution of the second star on a term with no variable but `x`** is the substitution
of the payload for `x`. -/
theorem UnaryComposites.subst_cutSubst_of_unary {t u : Term signature}
    (ht : ∀ x, t.HasVar x → x = 0) (N : Nat) : Term.subst (cutSubst u N) t = substX t u := by
  unfold substX TermCategory.inst
  refine Term.subst_congr_hasVar _ _ fun x hx => ?_
  rw [ht x hx]
  rfl

/-- **On `x` the substitution of the second star is the payload.** -/
theorem UnaryComposites.subst_cutSubst_X (u : Term signature) (N : Nat) :
    Term.subst (cutSubst u N) X = u := rfl

/-- **A term with no variable but `x`, and `x` sent to `x`**: the substitution of the second star
changes nothing. -/
theorem UnaryComposites.subst_cutSubst_X_of_unary {t : Term signature}
    (ht : ∀ x, t.HasVar x → x = 0) (N : Nat) : Term.subst (cutSubst X N) t = t := by
  rw [UnaryComposites.subst_cutSubst_of_unary ht N]
  unfold substX TermCategory.inst
  refine (Term.subst_congr_hasVar _ (fun x => .var x) fun x hx => ?_).trans (Term.subst_var t)
  rw [ht x hx]
  rfl

end Tools

/-! ## Composites of one-star arrows at a negative literal -/

section OneStar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite of two one-star arrows at a negative literal**, through the one-star
composite: `repComp` names the operands, and the named operands are the two one-star members whose
wired cut `wiredCut_oneStar` computes. -/
theorem repComp_oneStar {j : Nat}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Δ₁ ++ Formula.negAtom j :: Δ₂) 0) f)
    (hg : IsAdmissibleArrow (rootPlacement (Ψ₁ ++ (Formula.negAtom j).dual :: Ψ₂) 0) g)
    {rs₁ rs₂ : List (Term signature)}
    (ef : named (leftNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) f = RawConstellation.ofList [listStar rs₁])
    (eg : named (rightNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) g = RawConstellation.ofList [listStar rs₂])
    {c₁ c₂ : Nat} (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length) {u : Term signature}
    (hu₁ : rs₁[c₁] = siteRay false (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])) u)
    (hu₂ : rs₂[c₂] = siteRay true (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))) rs₂[q])
    {N : Nat} (hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N) :
    (repComp hMGU (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂ g f).PresentationEquivalent
      (RawConstellation.ofList
        [listStar (rs₁.eraseIdx c₁ ++ (rs₂.eraseIdx c₂).map (Term.subst (cutSubst u N)))]) := by
  have K := isAdmissibleArrow_closed hMGU
  have hF := K.perm (rootsAt_leftNames_perm (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := K.perm (rootsAt_rightNames_perm (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂))
  rw [ef] at hF
  rw [eg] at hG
  rw [repComp_eq, ef, eg]
  exact wiredCut_oneStar hMGU (repComp_apart (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) hc₁ hc₂ hF.arrow.mem
    hG.arrow.mem hu₁ hu₂ hfree₁ hfree₂ hN

end OneStar

/-! ## The arrows at a literal, as lists of rays -/

section Literal

/-- **`ε_{Yᵢ}` is `[+0(X)]`.** -/
theorem discardArrow_negAtom (i : Nat) :
    discardArrow (.negAtom i) =
      RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X]] := by
  rw [listStar_singleton]
  rfl

/-- **`δ_{Yᵢ}` is `[+0(X), −1(X), −2(X)]`.** -/
theorem copyArrow_negAtom (i : Nat) :
    copyArrow (.negAtom i) =
      RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X, siteRay false (.address (2, [])) X]] := rfl

/-- **`h_t` is `[+0(X), −1(t)]`.** -/
theorem typedArrow_eq (t : Term signature) :
    typedArrow t = RawConstellation.ofList
      [listStar [siteRay true (.address (0, [])) X, siteRay false (.address (1, [])) t]] := by
  rw [listStar_pair]

theorem discardArrow_negAtom_isAdmissibleArrow (i : Nat) :
    IsAdmissibleArrow (rootPlacement [Formula.atom i] 0)
      (discardArrow (.negAtom i)) :=
  discardArrow_isAdmissibleArrow (.negAtom i)

theorem copyArrow_negAtom_isAdmissibleArrow (i : Nat) :
    IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i, .negAtom i] 0)
      (copyArrow (.negAtom i)) :=
  copyArrow_isAdmissibleArrow (.negAtom i)

/-- **`ε_{Yᵢ′}`, named as the second operand of `ε ∘ f`**: `[+2(X)]`. -/
theorem named_discard_M2 (i i' : Nat) :
    named (rightNames (.negAtom i') [] [] [.atom i] [])
        (discardArrow (.negAtom i')) =
      RawConstellation.ofList [listStar [siteRay true (.address (2, [])) X]] := by
  have hm : MovesPlacement (tableReloc [2] (by decide)) (rootsAt [Formula.atom i'].zipIdx)
      (rootsAt (rightNames (.negAtom i') [] [] [.atom i] [])) :=
    .cons _ (tableReloc_movesBelow rfl) .nil
  have hloc := (discardArrow_negAtom_isAdmissibleArrow i').arrow.mem.1.2
  rw [discardArrow_negAtom] at hloc ⊢
  rw [UnaryComposites.named_listStar (Γ := [Formula.atom i']) rfl hm hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **A two-ray star at the roots `0, 1`, named at `a, b`.** -/
theorem UnaryComposites.named_two {C₀ C₁ : Formula} {a b : Nat} (hab : [a, b].Nodup) {b₀ b₁ : Bool}
    {p₀ p₁ : Term signature}
    (hloc : Located (placedSites (rootPlacement [C₀, C₁] 0)) (RawConstellation.ofList
      [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁]]))
    {Q : List (Formula × Nat)} (hQ : Q = [(C₀, a), (C₁, b)]) :
    named Q (RawConstellation.ofList
        [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁]]) =
      RawConstellation.ofList
        [listStar [siteRay b₀ (.address (a, [])) p₀, siteRay b₁ (.address (b, [])) p₁]] := by
  subst hQ
  rw [UnaryComposites.named_listStar (Γ := [C₀, C₁]) rfl (l := [a, b]) (hl := hab)
    (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil)) hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **A three-ray star at the roots `0, 1, 2`, named at `a, b, c`.** -/
theorem UnaryComposites.named_three {C₀ C₁ C₂ : Formula} {a b c : Nat} (habc : [a, b, c].Nodup)
    {b₀ b₁ b₂ : Bool} {p₀ p₁ p₂ : Term signature}
    (hloc : Located (placedSites (rootPlacement [C₀, C₁, C₂] 0)) (RawConstellation.ofList
      [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁,
        siteRay b₂ (.address (2, [])) p₂]]))
    {Q : List (Formula × Nat)} (hQ : Q = [(C₀, a), (C₁, b), (C₂, c)]) :
    named Q (RawConstellation.ofList
        [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁,
          siteRay b₂ (.address (2, [])) p₂]]) =
      RawConstellation.ofList
        [listStar [siteRay b₀ (.address (a, [])) p₀, siteRay b₁ (.address (b, [])) p₁,
          siteRay b₂ (.address (c, [])) p₂]] := by
  subst hQ
  rw [UnaryComposites.named_listStar (Γ := [C₀, C₁, C₂]) rfl (l := [a, b, c]) (hl := habc)
    (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) .nil))) hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **`h_t`, named at `a, b`**: `[+a(X), −b(t)]`. -/
theorem named_typedArrow {i i' a b : Nat} (hab : [a, b].Nodup) {t : Term signature}
    (hT : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow t))
    {Q : List (Formula × Nat)} (hQ : Q = [(Formula.atom i, a), (Formula.negAtom i', b)]) :
    named Q (typedArrow t) = RawConstellation.ofList
      [listStar [siteRay true (.address (a, [])) X, siteRay false (.address (b, [])) t]] := by
  have hloc := hT.arrow.mem.1.2
  rw [typedArrow_eq] at hloc ⊢
  exact UnaryComposites.named_two hab hloc hQ

end Literal

/-! ## (M2): `ε ∘ f` -/

section Counit

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`ε_{Yᵢ′} ∘ [rs]`** for a one-star admissible arrow `[rs]` of `Yᵢ^⊥, Yᵢ′` whose ray at `c₁` is
the cut ray `−1(u)`, no other ray having a colour of the cut, with the variables of `rs` below
`N`: the other rays of `rs`. -/
theorem repComp_discard {i i' : Nat} {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs]))
    {c₁ : Nat} (hc₁ : c₁ < rs.length) {u : Term signature}
    (hu : rs[c₁] = siteRay false (.address (1, [])) u)
    (hfree : ∀ (p : Nat) (hp : p < rs.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom i') (1, []) (2, []))) rs[p])
    {N : Nat} (hN : ∀ r ∈ rs, ∀ y, r.HasVar y → y < N) :
    (repComp hMGU (.negAtom i') [] [] [.atom i] []
      (discardArrow (.negAtom i'))
      (RawConstellation.ofList [listStar rs])).PresentationEquivalent
      (RawConstellation.ofList [listStar (rs.eraseIdx c₁)]) := by
  have e := repComp_oneStar hMGU (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [.atom i]) (Δ₂ := []) hrs
    (discardArrow_negAtom_isAdmissibleArrow i')
    (named_zipIdx (Γ := [Formula.atom i, .negAtom i']) (Γ' := [Formula.atom i, .negAtom i'])
      hrs.arrow rfl) (named_discard_M2 i i')
    hc₁ (show 0 < 1 by decide) hu rfl hfree
    (fun q hq hne => absurd hq (by simp only [List.length_singleton]; omega)) hN
  simp only [List.eraseIdx_cons_zero, List.map_nil, List.append_nil] at e
  exact e

/-- **`h_t` preserves `ε`, on representatives**: `ε_{Yᵢ′} ∘ h_t = ε_{Yᵢ}`, up to presentation, for
`t ∈ M(i, i′)`. -/
theorem repComp_discard_typed {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    (repComp hMGU (.negAtom i') [] [] [.atom i] []
      (discardArrow (.negAtom i'))
      (typedArrow t)).PresentationEquivalent
      (discardArrow (.negAtom i)) := by
  have ht := h.isUnary
  have hT := typedArrow_isAdmissibleArrow h
  rw [typedArrow_eq] at hT ⊢
  rw [discardArrow_negAtom i]
  refine repComp_discard hMGU hT (c₁ := 1) (by simp) rfl ?_ (N := 1) ?_
  · refine UnaryComposites.free_of_eraseIdx fun r hr => ?_
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
    subst hr
    exact UnaryComposites.not_selected_address plainTerm_X (by decide) (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact UnaryComposites.varBound_one fun x hx => hx.symm
    · exact UnaryComposites.varBound_one ht.2

/-- **(M2) for `F(t)`**: `h_t` preserves `ε`. -/
theorem typedClass_presEps {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    PresEps (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (discardArrow_negAtom_isAdmissibleArrow i')
      (typedArrow_isAdmissibleArrow h))
    (discardArrow_negAtom_isAdmissibleArrow i)
    (PlainSiteEquivalent.of_equivalent (repComp_discard_typed hMGU h))

end Counit

/-! ## `F` preserves composition -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`h_{t′} ∘ h_t = h_{t′[t/x]}`**, on representatives, up to presentation. -/
theorem repComp_typed_typed {i i' i'' : Nat}
    {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t') :
    (repComp hMGU (.negAtom i') [] [.negAtom i''] [.atom i] [] (typedArrow t')
      (typedArrow t)).PresentationEquivalent (typedArrow (substX t' t)) := by
  have hT := typedArrow_isAdmissibleArrow h
  have hT' := typedArrow_isAdmissibleArrow h'
  have ht := h.isUnary
  have ht' := h'.isUnary
  have e := repComp_oneStar hMGU (Ψ₁ := []) (Ψ₂ := [.negAtom i'']) (Δ₁ := [.atom i])
    (Δ₂ := []) hT hT' (named_typedArrow (a := 0) (b := 2) (by decide) hT rfl)
    (named_typedArrow (a := 3) (b := 1) (by decide) hT' rfl) (c₁ := 1) (c₂ := 0) (by simp)
    (by simp) (u := t) rfl rfl
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact UnaryComposites.not_selected_address ht'.1 (by simp [cutIdx]) (by simp [cutIdx]))
    (N := 1) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact UnaryComposites.varBound_one fun x hx => hx.symm
      · exact UnaryComposites.varBound_one ht.2)
  have e₁ : Term.subst (cutSubst t 1) (siteRay false (.address (1, [])) t') =
      siteRay false (.address (1, [])) (substX t' t) := by
    rw [← UnaryComposites.subst_cutSubst_of_unary ht'.2 1]
    rfl
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, e₁] at e
  rw [typedArrow_eq (substX t' t)]
  exact e

/-- **`F` preserves composition**: `F(t′) ∘ F(t) = F(t′[t/x])`. -/
theorem typedClass_comp {i i' i'' : Nat}
    {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t') :
    (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
      typedClass hMGU (inM_substX h h') :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [.negAtom i'']) (typedArrow_isAdmissibleArrow h')
      (typedArrow_isAdmissibleArrow h))
    (typedArrow_isAdmissibleArrow (inM_substX h h'))
    (PlainSiteEquivalent.of_equivalent (repComp_typed_typed hMGU h h'))

end Composition

/-! ## (M1): `δ ∘ f` and `f ∘₂ (f ∘₁ δ)` -/

section Comultiplication

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite respects `~ps` in both operands** (as in the model's `homComp`): `~ps` is a
congruence of `repComp`. -/
theorem repComp_plainSite_congr {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {g g' f f' : RawConstellation signature} (hg : PlainSiteEquivalent g g')
    (hf : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.relocate _ hf)
    (PlainSiteEquivalent.relocate _ hg)

/-- **`δ_{Yᵢ′} ∘ h_q = [+0(X), −1(q), −2(q)]`**, up to presentation, for an admissible `h_q`. -/
theorem repComp_copy_typed {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q)) :
    (repComp hMGU (.negAtom i') [] [.negAtom i', .negAtom i'] [.atom i] []
      (copyArrow (.negAtom i'))
      (typedArrow q)).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) q, siteRay false (.address (2, [])) q]]) := by
  have hδ := copyArrow_negAtom_isAdmissibleArrow i'
  have hloc := hδ.arrow.mem.1.2
  rw [copyArrow_negAtom] at hloc
  obtain ⟨N, hN⟩ := UnaryComposites.exists_varBound
    [siteRay true (.address (0, [])) X, siteRay false (.address (3, [])) q]
  have e := repComp_oneStar hMGU (Ψ₁ := []) (Ψ₂ := [.negAtom i', .negAtom i'])
    (Δ₁ := [.atom i]) (Δ₂ := []) hq hδ (named_typedArrow (a := 0) (b := 3) (by decide) hq rfl)
    (by
      rw [copyArrow_negAtom]
      exact UnaryComposites.named_three (a := 4) (b := 1) (c := 2) (by decide) hloc rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := q) rfl rfl
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx])
          (by simp [cutIdx])
      · exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx])
          (by simp [cutIdx]))
    hN
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **`h_q ∘₁ δ_{Yᵢ} = [+0(X), −1(X), −2(q[σ₁])]`**, up to presentation, for an admissible `h_q`
with a plain `q`, with `σ₁ = cutSubst X 1`. -/
theorem repComp_typed_copy {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) :
    (repComp hMGU (.negAtom i) [] [.negAtom i'] [.atom i] [.negAtom i] (typedArrow q)
      (copyArrow (.negAtom i))).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X,
        siteRay false (.address (2, [])) (Term.subst (cutSubst X 1) q)]]) := by
  have hδ := copyArrow_negAtom_isAdmissibleArrow i
  have hloc := hδ.arrow.mem.1.2
  rw [copyArrow_negAtom] at hloc
  have e := repComp_oneStar hMGU (Ψ₁ := []) (Ψ₂ := [.negAtom i']) (Δ₁ := [.atom i])
    (Δ₂ := [.negAtom i]) hδ hq
    (by
      rw [copyArrow_negAtom]
      exact UnaryComposites.named_three (a := 0) (b := 3) (c := 1) (by decide) hloc rfl)
    (named_typedArrow (a := 4) (b := 2) (by decide) hq rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := X) rfl rfl
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx])
          (by simp [cutIdx])
      · exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx])
          (by simp [cutIdx]))
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact UnaryComposites.not_selected_address hqp (by simp [cutIdx]) (by simp [cutIdx]))
    (N := 1) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact UnaryComposites.varBound_one fun x hx => hx.symm)
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **`h_q ∘₂ [+0(X), −1(X), −2(s)] = [+0(X), −1(s), −2(q[σ₂])]`**, up to presentation, for plain
`q` and `s`, `h_q` and `[+0(X), −1(X), −2(s)]` admissible, with `σ₂ = cutSubst X N` for `N` above
the variables of `s` and `x`. -/
theorem repComp_typed_inner {i i' : Nat} {q s : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) (hsp : PlainTerm s)
    (hs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X, siteRay false (.address (2, [])) s]]))
    {N : Nat} (hN0 : 0 < N) (hN : ∀ y, s.HasVar y → y < N) :
    (repComp hMGU (.negAtom i) [] [.negAtom i'] [.atom i] [.negAtom i'] (typedArrow q)
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X,
        siteRay false (.address (2, [])) s]])).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) s,
        siteRay false (.address (2, [])) (Term.subst (cutSubst X N) q)]]) := by
  have e := repComp_oneStar hMGU (Ψ₁ := []) (Ψ₂ := [.negAtom i']) (Δ₁ := [.atom i])
    (Δ₂ := [.negAtom i']) hs hq
    (UnaryComposites.named_three (a := 0) (b := 3) (c := 1) (by decide) hs.arrow.mem.1.2 rfl)
    (named_typedArrow (a := 4) (b := 2) (by decide) hq rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := X) rfl rfl
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact UnaryComposites.not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx])
      · exact UnaryComposites.not_selected_address hsp (by simp [cutIdx]) (by simp [cutIdx]))
    (UnaryComposites.free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact UnaryComposites.not_selected_address hqp (by simp [cutIdx]) (by simp [cutIdx]))
    (N := N) (fun r hr y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · have : 0 = y := hasVar_of_siteRay hy
        omega
      · have : 0 = y := hasVar_of_siteRay hy
        omega
      · exact hN y (hasVar_of_siteRay hy))
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **(M1) for an admissible two-ray arrow `h_q`, `q` plain, on representatives**: `h_q` preserves
`δ` exactly when
`[+0(X), −1(q), −2(q)]` and `[+0(X), −1(q[σ₁]), −2(q[σ₂])]` are equal up to `~ps`, with
`σ₁ = cutSubst X 1` and `σ₂ = cutSubst X N` for `N > 0` above the variables of `q[σ₁]`. -/
theorem presDelta_cls_iff {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) {N : Nat} (hN0 : 0 < N)
    (hN : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < N) :
    PresDelta (literalObj hMGU i) (literalObj hMGU i')
        ((isAdmissibleArrow_closed hMGU).laws.cls hq) ↔
      PlainSiteEquivalent
        (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
          siteRay false (.address (1, [])) q, siteRay false (.address (2, [])) q]])
        (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
          siteRay false (.address (1, [])) (Term.subst (cutSubst X 1) q),
          siteRay false (.address (2, [])) (Term.subst (cutSubst X N) q)]]) := by
  have K := isAdmissibleArrow_closed hMGU
  have hδ := copyArrow_negAtom_isAdmissibleArrow i
  have hδ' := copyArrow_negAtom_isAdmissibleArrow i'
  have hI := repComp_mem hMGU K (A := .negAtom i) (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i])
    (Ψ₁ := []) (Ψ₂ := [.negAtom i']) hq hδ
  have hL : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i', .negAtom i'] 0) _ :=
    repComp_mem hMGU K (A := .negAtom i') (Δ₁ := [.atom i]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := [.negAtom i', .negAtom i']) hδ' hq
  have hR : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i', .negAtom i'] 0) _ :=
    repComp_mem hMGU K (A := .negAtom i) (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i'])
      (Ψ₁ := []) (Ψ₂ := [.negAtom i']) hq hI
  have eI := repComp_typed_copy hMGU hq hqp
  have hsp : PlainTerm (Term.subst (cutSubst X 1) q) :=
    hqp.subst_closed _ (oneStar_plainTerm_cutSubst plainTerm_X 1)
  have hs := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent eI)).mp hI
  have eO := repComp_typed_inner hMGU hq hqp hsp hs hN0 hN
  have eL := PlainSiteEquivalent.of_equivalent (repComp_copy_typed hMGU hq)
  have eR := (repComp_plainSite_congr hMGU (A := .negAtom i) (Ψ₁ := []) (Ψ₂ := [.negAtom i'])
    (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i']) (PlainSiteEquivalent.refl (typedArrow q))
    (PlainSiteEquivalent.of_equivalent eI)).trans (PlainSiteEquivalent.of_equivalent eO)
  show K.laws.cls hL = K.laws.cls hR ↔ _
  exact (K.laws.cls_eq_iff hL hR).trans
    ⟨fun e => (eL.symm.trans e).trans eR, fun e => (eL.trans e).trans eR.symm⟩

/-- **(M1) for `F(t)`**: `h_t` preserves `δ`. -/
theorem typedClass_presDelta {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    PresDelta (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) := by
  have ht := h.isUnary
  refine (presDelta_cls_iff hMGU (typedArrow_isAdmissibleArrow h) ht.1 (N := 1)
    (by decide) fun y hy => ?_).mpr ?_
  · rw [UnaryComposites.subst_cutSubst_X_of_unary ht.2] at hy
    have := ht.2 y hy
    omega
  · rw [UnaryComposites.subst_cutSubst_X_of_unary ht.2]
    exact PlainSiteEquivalent.refl _

/-- **`F(t)` is a comonoid morphism `Yᵢ → Yᵢ′`**: (M1) and (M2). -/
theorem typedClass_isCMor {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  ⟨typedClass_presDelta hMGU h, typedClass_presEps hMGU h⟩

end Comultiplication

/-! ## One-star constellations: their rays, and `~ps` between them -/

section Rays

theorem UnaryComposites.rayRef_listStar_succ (rs : List (Term signature)) (k p : Nat) :
    (RawConstellation.ofList [listStar rs]).rayRef (k + 1) p = none := rfl

/-- **The rays of a one-star constellation** are those of its list, in its star `0`. -/
theorem UnaryComposites.rayRef_listStar {rs : List (Term signature)} {k p : Nat}
    {x : Term signature} :
    (RawConstellation.ofList [listStar rs]).rayRef k p = some x ↔ k = 0 ∧ rs[p]? = some x := by
  cases k with
  | zero => rw [rayRef_ofList_listStar_zero]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | succ k => rw [UnaryComposites.rayRef_listStar_succ]; simp

/-- **A ray of a star given by a list is in the list.** -/
theorem UnaryComposites.listStar_snd_mem (L : List (Term signature)) (j : Fin L.length) :
    (listStar L).2 j ∈ L :=
  List.getElem_mem _

theorem UnaryComposites.listStar_singleton_snd (a : Term signature) (j : Fin [a].length) :
    (listStar [a]).2 j = a :=
  List.getElem_singleton _

/-- **The transposition of `a` and `0`.** -/
def UnaryComposites.swapFn (a x : Nat) : Nat := if x = a then 0 else if x = 0 then a else x

theorem UnaryComposites.swapFn_swapFn (a x : Nat) :
    UnaryComposites.swapFn a (UnaryComposites.swapFn a x) = x := by
  unfold UnaryComposites.swapFn
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : x = 0
    · subst h2; simp
    · simp
  · by_cases h2 : x = 0
    · subst h2; simp
    · simp [h1, h2]

/-- **The transposition of `a` and `0`**, as a permutation of the variables. -/
def UnaryComposites.swapZero (a : Nat) : VariablePermutation where
  forward := UnaryComposites.swapFn a
  backward := UnaryComposites.swapFn a
  leftInv := UnaryComposites.swapFn_swapFn a
  rightInv := UnaryComposites.swapFn_swapFn a

/-- **A bijection onto `Fin 1` is from `Fin 1`.** -/
theorem UnaryComposites.eq_one_of_indexBijection {n : Nat} (π : IndexBijection (Fin n) (Fin 1)) :
    n = 1 := by
  have h1 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (π.backward 0).isLt
  refine Nat.le_antisymm (Nat.le_of_not_lt fun h2 => ?_) h1
  have e : π.forward ⟨0, h1⟩ = π.forward ⟨1, h2⟩ := Fin.ext (by
    have := (π.forward ⟨0, h1⟩).isLt
    have := (π.forward ⟨1, h2⟩).isLt
    omega)
  have := congrArg π.backward e
  rw [π.leftInv, π.leftInv] at this
  exact absurd (congrArg Fin.val this) (by simp)

/-- **A site ray is one ray only with itself**, up to the sites of plain rays. -/
theorem UnaryComposites.sameRay_siteRay {b : Bool} {ℓ : StableSite} {t r : Term signature}
    (h : SameRayUpToSite (siteRay b ℓ t) r) : r = siteRay b ℓ t := by
  rcases h with h | ⟨ℓ₁, ℓ₂, u, hu, h₁, -⟩
  · exact h.symm
  · exact absurd (h₁ ▸ plainTerm_unaryApp hu) siteRay_not_plain

/-- **`~ps` between one-star constellations**: one bijection of the rays and one permutation of the
variables, under which corresponding rays are one ray, up to the site of a plain ray. -/
theorem UnaryComposites.plainSiteEquivalent_oneStar {L L' : List (Term signature)}
    (h : PlainSiteEquivalent (RawConstellation.ofList [listStar L])
      (RawConstellation.ofList [listStar L'])) :
    ∃ (π : IndexBijection (Fin L.length) (Fin L'.length)) (ν : VariablePermutation),
      ∀ i : Fin L.length, SameRayUpToSite (Term.rename ν.forward ((listStar L).2 i))
        ((listStar L').2 (π.forward i)) := by
  obtain ⟨b, hb⟩ := plainSiteEquivalent_iff.mp h
  have hb' := hb ⟨0, rfl⟩
  revert hb'
  generalize b.forward ⟨0, rfl⟩ = o'
  obtain ⟨k, hk⟩ := o'
  have hk0 : k = 0 := by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp only [List.length_singleton] at this
    omega
  subst hk0
  rintro ⟨π, ν, hπ⟩
  exact ⟨π, ν, hπ⟩

/-- **Substitutions that agree on a term agree on its variables.** -/
theorem UnaryComposites.subst_eq_on_hasVar {θ η : Nat → Term signature} {t : Term signature}
    (h : Term.subst θ t = Term.subst η t) : ∀ y, t.HasVar y → θ y = η y := by
  induction t with
  | var x =>
      intro y hy
      change x = y at hy
      subst hy
      exact h
  | app head args ih =>
      intro y hy
      obtain ⟨k, hk⟩ := hy
      change Term.app head (fun i => Term.subst θ (args i)) =
        Term.app head (fun i => Term.subst η (args i)) at h
      exact ih k (congrFun (eq_of_heq (Term.app.inj h).2) k) y hk

/-- **The ray at the root `1` of `[+0(p₀), −1(p₁), −2(p₂)]`.** -/
theorem UnaryComposites.payload_of_mem_one {u p₀ p₁ p₂ : Term signature}
    (h : siteRay false (.address (1, [])) u ∈ [siteRay true (.address (0, [])) p₀,
      siteRay false (.address (1, [])) p₁, siteRay false (.address (2, [])) p₂]) : u = p₁ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact absurd (siteRay_inj h).1 (by decide)
  · exact (siteRay_inj h).2.2
  · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)

/-- **The ray at the root `2` of `[+0(p₀), −1(p₁), −2(p₂)]`.** -/
theorem UnaryComposites.payload_of_mem_two {u p₀ p₁ p₂ : Term signature}
    (h : siteRay false (.address (2, [])) u ∈ [siteRay true (.address (0, [])) p₀,
      siteRay false (.address (1, [])) p₁, siteRay false (.address (2, [])) p₂]) : u = p₂ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact absurd (siteRay_inj h).1 (by decide)
  · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)
  · exact (siteRay_inj h).2.2

/-- **`[+0(a), −1(q)]` is a variant of `h_{q′}`**, `q′` the renaming of `q` by the transposition of
`a` and `0`. -/
theorem UnaryComposites.listStar_two_variant (a : Nat) (q : Term signature) :
    (listStar [siteRay true (.address (0, [])) (.var a),
      siteRay false (.address (1, [])) q]).Variant
      (listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, []))
          (Term.rename (UnaryComposites.swapZero a).forward q)]) := by
  refine ⟨IndexBijection.identity _, UnaryComposites.swapZero a, fun k => ?_⟩
  match k with
  | ⟨0, _⟩ =>
      show Term.rename (UnaryComposites.swapFn a) (siteRay true (.address (0, [])) (.var a)) =
        siteRay true (.address (0, [])) X
      rw [rename_siteRay]
      show siteRay true _ (.var (UnaryComposites.swapFn a a)) = _
      unfold UnaryComposites.swapFn
      rw [ite_eq_left rfl]
      rfl
  | ⟨1, _⟩ => exact rename_siteRay _ _ _ _

end Rays

/-! ## Every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)` -/

section Fullness

/-- **An admissible arrow of `Yᵢ^⊥, Yᵢ′` is one star**, up to presentation. -/
theorem exists_listStar_of_admissible {i i' : Nat} {φ : RawConstellation signature}
    (hφ : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) φ) :
    ∃ rs : List (Term signature),
      φ.PresentationEquivalent (RawConstellation.ofList [listStar rs]) := by
  obtain ⟨k₀, hk₀, hall, -, -⟩ := literal_arrow_one_star hφ
  refine ⟨List.ofFn (φ.starAt ⟨k₀, hk₀⟩).2, ?_⟩
  rw [listStar_ofFn]
  exact ⟨presentationEquiv_ofList φ [⟨k₀, hk₀⟩] (by simp)
    fun o => List.mem_singleton.mpr (Subtype.ext (hall o.val o.property))⟩

/-- **The leaves of `Yᵢ^⊥, Yᵢ′`** are the two roots. -/
theorem UnaryComposites.placedSites_literals {i i' : Nat} {ℓ : StableSite}
    (h : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) ℓ) :
    ℓ = .address (0, []) ∨ ℓ = .address (1, []) := by
  obtain ⟨c, hc, hℓ⟩ := h
  change c ∈ [(Formula.atom i, ((0 : Nat), ([] : List Branch))), (.negAtom i', (1, []))] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl hℓ
  · exact .inr hℓ

/-- **The rays of a one-star admissible arrow of `Yᵢ^⊥, Yᵢ′`** (Lemma S): one `+0(p)` and one
`−1(q)`, with plain payloads, and every other ray plain. -/
theorem literal_listStar_shape {i i' : Nat} {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs])) :
    ∃ (c₀ c₁ : Nat) (h₀ : c₀ < rs.length) (h₁ : c₁ < rs.length) (p q : Term signature),
      rs[c₀] = siteRay true (.address (0, [])) p ∧ rs[c₁] = siteRay false (.address (1, [])) q ∧
      PlainTerm p ∧ PlainTerm q ∧
      ∀ (k : Nat) (hk : k < rs.length), k ≠ c₀ → k ≠ c₁ → PlainTerm rs[k] := by
  obtain ⟨-, h2, h3, h4, -⟩ := negParArrow_shape (N := .negAtom i) (a := (0, []))
    (Θ := [(.negAtom i', (1, []))]) (.negAtom i)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact .negAtom i') hrs
  have hloc := hrs.arrow.mem.1.2
  have site₀ : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) (.address (0, [])) :=
    ⟨_, List.mem_cons_self, rfl⟩
  have site₁ : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) (.address (1, [])) :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  obtain ⟨k₀, ⟨c₀, p, hc₀⟩, -⟩ := h2 _ site₀
  obtain ⟨k₁, ⟨c₁, q, hc₁⟩, -⟩ := h2 _ site₁
  obtain ⟨rfl, hc₀'⟩ := UnaryComposites.rayRef_listStar.mp hc₀
  obtain ⟨rfl, hc₁'⟩ := UnaryComposites.rayRef_listStar.mp hc₁
  obtain ⟨h₀, e₀⟩ := List.getElem?_eq_some_iff.mp hc₀'
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hc₁'
  have plain_of : ∀ {k : Nat} (hk : k < rs.length) {b : Bool} {ℓ : StableSite}
      {t : Term signature}, rs[k] = siteRay b ℓ t → PlainTerm t := by
    intro k hk b ℓ t e
    rcases hloc 0 k rs[k]
        (UnaryComposites.rayRef_listStar.mpr ⟨rfl, List.getElem?_eq_getElem hk⟩) with
      ⟨b', ℓ', t', -, ht', e'⟩ | hp
    · rw [e] at e'
      obtain ⟨-, -, rfl⟩ := siteRay_inj e'
      exact ht'
    · rw [e] at hp
      exact absurd hp siteRay_not_plain
  refine ⟨c₀, c₁, h₀, h₁, p, q, e₀, e₁, plain_of h₀ e₀, plain_of h₁ e₁, fun k hk hk₀ hk₁ => ?_⟩
  rcases hloc 0 k rs[k]
      (UnaryComposites.rayRef_listStar.mpr ⟨rfl, List.getElem?_eq_getElem hk⟩) with
    ⟨b, ℓ, t, hℓ, -, e⟩ | hp
  · exfalso
    have hr : (RawConstellation.ofList [listStar rs]).rayRef 0 k = some (siteRay b ℓ t) :=
      UnaryComposites.rayRef_listStar.mpr ⟨rfl, by rw [List.getElem?_eq_getElem hk, e]⟩
    rcases UnaryComposites.placedSites_literals hℓ with rfl | rfl
    · cases b
      · exact h4 _ site₀ ⟨0, k, t, hr⟩
      · exact hk₀ (Prod.mk.inj (h3 _ site₀ hr hc₀)).2
    · cases b
      · exact hk₁ (Prod.mk.inj (h3 _ site₁ hr hc₁)).2
      · exact h4 _ site₁ ⟨0, k, t, hr⟩
  · exact hp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **(M2) makes a one-star arrow two rays**: if `[rs]` preserves `ε`, then `[rs]` is
`h_{q′} = [+0(X), −1(q′)]` up to presentation, for a plain `q′`. `ε ∘ [rs]` is `rs` without its
ray `−1(q)`, and it is `[+0(X)]` up to `~ps`: so `rs` has two rays, and the payload of `+0(p)` is a
variable, renamed to `x`. -/
theorem exists_typedArrow_of_presEps {i i' : Nat}
    {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs]))
    (hε : PresEps (literalObj hMGU i) (literalObj hMGU i')
      ((isAdmissibleArrow_closed hMGU).laws.cls hrs)) :
    ∃ q', PlainTerm q' ∧
      (RawConstellation.ofList [listStar rs]).PresentationEquivalent (typedArrow q') := by
  obtain ⟨c₀, c₁, h₀, h₁, p, q, e₀, e₁, hp, hq, hplain⟩ := literal_listStar_shape hrs
  obtain ⟨N, hN⟩ := UnaryComposites.exists_varBound rs
  have hne : c₀ ≠ c₁ := by
    rintro rfl
    rw [e₀] at e₁
    exact absurd (siteRay_inj e₁).1 (by decide)
  have hfree : ∀ (k : Nat) (hk : k < rs.length), k ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom i') (1, []) (2, []))) rs[k] := by
    intro k hk hk₁
    by_cases hk₀ : k = c₀
    · subst hk₀
      rw [e₀]
      exact UnaryComposites.not_selected_address hp (by decide) (by decide)
    · exact PlainTerm.not_hasSelectedColour (hplain k hk hk₀ hk₁)
  have e := repComp_discard hMGU hrs h₁ e₁ hfree hN
  have hε' := ((isAdmissibleArrow_closed hMGU).laws.cls_eq_iff
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (discardArrow_negAtom_isAdmissibleArrow i') hrs)
    (discardArrow_negAtom_isAdmissibleArrow i)).mp hε
  have e₂ : PlainSiteEquivalent (RawConstellation.ofList [listStar (rs.eraseIdx c₁)])
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X]]) := by
    rw [← discardArrow_negAtom i]
    exact (PlainSiteEquivalent.of_equivalent e).symm.trans hε'
  obtain ⟨π, ν, hπ⟩ := UnaryComposites.plainSiteEquivalent_oneStar e₂
  have hl1 := UnaryComposites.eq_one_of_indexBijection π
  have hl2 : rs.length = 2 := by
    rw [List.length_eraseIdx, ite_eq_left h₁] at hl1
    omega
  obtain ⟨r₀, r₁, rfl⟩ : ∃ r₀ r₁, rs = [r₀, r₁] := by
    rcases rs with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩⟩
    · simp only [List.length_nil] at hl2; omega
    · simp only [List.length_cons, List.length_nil] at hl2; omega
    · exact ⟨r₀, r₁, rfl⟩
    · simp only [List.length_cons] at hl2; omega
  -- the payload of `+0(p)` is a variable
  have hvar : ∀ (j : Fin 1),
      SameRayUpToSite (Term.rename ν.forward (siteRay true (.address (0, [])) p))
        ((listStar [siteRay true (.address (0, [])) X]).2 j) → ∃ a, p = .var a := by
    intro j h
    rw [rename_siteRay, UnaryComposites.listStar_singleton_snd] at h
    have e₃ := (siteRay_inj (UnaryComposites.sameRay_siteRay h)).2.2
    cases p with
    | var a => exact ⟨a, rfl⟩
    | app f args => cases e₃
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (c₀ = 0 ∧ c₁ = 1) ∨ (c₀ = 1 ∧ c₁ = 0) := by
    simp only [List.length_cons, List.length_nil] at h₀ h₁
    omega
  · obtain rfl : r₀ = siteRay true (.address (0, [])) p := e₀
    obtain rfl : r₁ = siteRay false (.address (1, [])) q := e₁
    obtain ⟨a, rfl⟩ := hvar _ (hπ ⟨0, Nat.zero_lt_one⟩)
    refine ⟨_, hq.rename (UnaryComposites.swapZero a).forward, ?_⟩
    rw [typedArrow_eq]
    exact ReusableObjects.ofList_equivalent rfl fun k hk => by
      obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
      exact UnaryComposites.listStar_two_variant a q
  · obtain rfl : r₁ = siteRay true (.address (0, [])) p := e₀
    obtain rfl : r₀ = siteRay false (.address (1, [])) q := e₁
    obtain ⟨a, rfl⟩ := hvar _ (hπ ⟨0, Nat.zero_lt_one⟩)
    refine ⟨_, hq.rename (UnaryComposites.swapZero a).forward, ?_⟩
    rw [typedArrow_eq]
    exact ReusableObjects.ofList_equivalent rfl fun k hk => by
      obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
      exact (RawStar.variant_of_perm (List.Perm.swap _ _ [])).trans
        (UnaryComposites.listStar_two_variant a q)

/-- **(M1) makes a two-ray arrow unary**: if `h_q` preserves `δ`, then `q` has no variable but
`x`. Its two sides are `[+0(X), −1(q), −2(q)]` and `[+0(X), −1(q[σ₁]), −2(q[σ₂])]`; `~ps` matches
the rays at equal sites, so `q[σ₁] = q[σ₂]`, and `σ₁`, `σ₂` differ on every variable but `x`. -/
theorem isUnary_of_presDelta {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q)
    (hδ : PresDelta (literalObj hMGU i) (literalObj hMGU i')
      ((isAdmissibleArrow_closed hMGU).laws.cls hq)) :
    IsUnary q := by
  obtain ⟨B, hB⟩ := UnaryComposites.exists_varBound [q]
  have hB' : ∀ y, q.HasVar y → y < B := hB q List.mem_cons_self
  have hN : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < B + 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hasVar_subst hy
    have := hB' x hx
    unfold cutSubst at hxy
    by_cases h0 : x = 0
    · rw [ite_eq_left h0] at hxy
      have : 0 = y := hxy
      omega
    · rw [ite_eq_right h0] at hxy
      have : x + 1 = y := hxy
      omega
  have e := (presDelta_cls_iff hMGU hq hqp (N := B + 1) (by omega) hN).mp hδ
  obtain ⟨π, ν, hπ⟩ := UnaryComposites.plainSiteEquivalent_oneStar e
  have m₁ := hπ ⟨1, by simp⟩
  have m₂ := hπ ⟨2, by simp⟩
  change SameRayUpToSite (Term.rename ν.forward (siteRay false (.address (1, [])) q)) _ at m₁
  change SameRayUpToSite (Term.rename ν.forward (siteRay false (.address (2, [])) q)) _ at m₂
  rw [rename_siteRay] at m₁ m₂
  have l₁ := UnaryComposites.listStar_snd_mem _ (π.forward ⟨1, by simp⟩)
  have l₂ := UnaryComposites.listStar_snd_mem _ (π.forward ⟨2, by simp⟩)
  rw [UnaryComposites.sameRay_siteRay m₁] at l₁
  rw [UnaryComposites.sameRay_siteRay m₂] at l₂
  have e₁ := UnaryComposites.payload_of_mem_one l₁
  have e₂ := UnaryComposites.payload_of_mem_two l₂
  have e₁₂ := UnaryComposites.subst_eq_on_hasVar (e₁.symm.trans e₂)
  refine ⟨hqp, fun y hy => Classical.byContradiction fun hy0 => ?_⟩
  have e₃ := e₁₂ y hy
  unfold cutSubst at e₃
  rw [ite_eq_right hy0, ite_eq_right hy0] at e₃
  have e₄ : y + 1 = y + (B + 1) := Term.var.inj e₃
  have := hB' y hy
  omega

/-- **Every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`** (fullness). A representative is one star
(Lemma S); (M2) makes it `h_{q′}`; (M1) makes `q′` unary; Lemma M at the roots puts `q′` in
`M(i, i′)`. -/
theorem eq_typedClass_of_isCMor {i i' : Nat}
    {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier]}
    (hf : IsCMor (literalObj hMGU i) (literalObj hMGU i') f) :
    ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Quotient.exists_rep f
  have hφ' : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) φ := hφ
  obtain ⟨rs, ers⟩ := exists_listStar_of_admissible hφ'
  have hrs := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent ers)).mp hφ'
  have e₁ : K.laws.cls hφ' = K.laws.cls hrs :=
    K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent ers)
  have hf₁ := UnaryComposites.isCMor_of_eq (X := literalObj hMGU i) (Y := literalObj hMGU i') e₁ hf
  obtain ⟨q, hqp, eq⟩ := exists_typedArrow_of_presEps hMGU hrs hf₁.2
  have hq := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent eq)).mp hrs
  have e₂ : K.laws.cls hrs = K.laws.cls hq :=
    K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent eq)
  have hf₂ := UnaryComposites.isCMor_of_eq (X := literalObj hMGU i) (Y := literalObj hMGU i') e₂ hf₁
  have hu := isUnary_of_presDelta hMGU hq hqp hf₂.1
  exact ⟨q, (typedArrow_isAdmissibleArrow_iff hu).mp hq, e₁.trans e₂⟩

end Fullness

/-! ## The unary case of K3 -/

section K3

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **K3 on the literals**: `F(t) = [h_t]` takes values in the comonoid morphisms `Yᵢ → Yᵢ′`,
reaches all of them, is faithful, and preserves identities and composition:
- every `F(t)` is a comonoid morphism;
- every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`;
- `F` is injective (`typedClass_inj`);
- `F(x) = 1_{Yᵢ}` (`typedClass_X`);
- `F(t′) ∘ F(t) = F(t′[t/x])`.

So `F` is a bijection from `M(i, i′)` onto the comonoid morphisms `Yᵢ → Yᵢ′`, for each pair `i, i′`,
preserving identities and composition: fully faithful in that sense, on each hom-set, with no
claim about objects or an equivalence of categories, and no naturality theorem packaged
separately (its squares follow from the composites by functoriality). -/
theorem unaryF_fullyFaithful :
    (∀ {i i' : Nat} {t : Term signature} (h : InM i i' t),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h)) ∧
      (∀ {i i' : Nat}
        (f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
          (literalObj hMGU i').carrier]),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') f →
          ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h) ∧
      (∀ {i i' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i i' t'),
        typedClass hMGU h = typedClass hMGU h' → t = t') ∧
      (∀ i : Nat, typedClass hMGU (inM_X i) = (admStar hMGU).idt (.negAtom i)) ∧
      (∀ {i i' i'' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t'),
        (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
          typedClass hMGU (inM_substX h h')) :=
  ⟨fun h => typedClass_isCMor hMGU h, fun _ hf => eq_typedClass_of_isCMor hMGU hf,
    fun h h' e => typedClass_inj hMGU h h' e, typedClass_X hMGU,
    fun h h' => typedClass_comp hMGU h h'⟩

end K3

/-! ## `F` on the hom-sets -/

section HomSets

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`F` on a hom-set**: `M(i, i′) → C(Yᵢ, Yᵢ′)`, a typed term to its comonoid morphism. -/
noncomputable def unaryF (i i' : Nat) :
    {t : Term signature // InM i i' t} →
      {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
        (literalObj hMGU i').carrier] // IsCMor (literalObj hMGU i) (literalObj hMGU i') f} :=
  fun t => ⟨typedClass hMGU t.2, typedClass_isCMor hMGU t.2⟩

/-- **`F` is injective on each hom-set.** -/
theorem unaryF_injective (i i' : Nat) {a b : {t : Term signature // InM i i' t}}
    (e : unaryF hMGU i i' a = unaryF hMGU i i' b) : a = b :=
  Subtype.ext (typedClass_inj hMGU a.2 b.2 (congrArg Subtype.val e))

/-- **`F` is surjective on each hom-set.** -/
theorem unaryF_surjective (i i' : Nat)
    (f : {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier] // IsCMor (literalObj hMGU i) (literalObj hMGU i') f}) :
    ∃ t, unaryF hMGU i i' t = f := by
  obtain ⟨t, h, e⟩ := eq_typedClass_of_isCMor hMGU f.2
  exact ⟨⟨t, h⟩, Subtype.ext e.symm⟩

/-- **`F` preserves identities and composition on the hom-sets.** -/
theorem unaryF_functor :
    (∀ i : Nat, (unaryF hMGU i i ⟨X, inM_X i⟩).val = (admStar hMGU).idt (.negAtom i)) ∧
      ∀ {i i' i'' : Nat} (a : {t : Term signature // InM i i' t})
        (b : {t : Term signature // InM i' i'' t}),
        (admStar hMGU).ucomp (unaryF hMGU i' i'' b).val (unaryF hMGU i i' a).val =
          (unaryF hMGU i i'' ⟨substX b.1 a.1, inM_substX a.2 b.2⟩).val :=
  ⟨fun i => typedClass_X hMGU i, fun a b => typedClass_comp hMGU a.2 b.2⟩

end HomSets

end TranscendentalSyntax.MLL.LocalisedStellar
