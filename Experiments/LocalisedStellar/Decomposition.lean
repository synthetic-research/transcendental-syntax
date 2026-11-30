import Experiments.LocalisedStellar.MultiCut
import Experiments.LocalisedStellar.FamilyProducts

/-!
# The localised stellar model: K3's decomposition of the comonoid morphisms out of a family

In the localised stellar model ((V0) in #58, C3), in its regime R00: for a nonempty family of
indices `i :: l` and an index `γ`, every comonoid morphism `famObj (i :: l) → Y_γ` of R00's category
`C` is `F(t) ∘ π_j` for exactly one input `j` and one typed unary term `t ∈ M((i :: l)ⱼ, γ)`: the
map `decompF`, from `Σ j, M((i :: l)ⱼ, γ)` to `C(famObj (i :: l), Y_γ)`, is a bijection
(`decompF_bijective`). The products of literals (`LocalisedStellar.FamilyProducts`) classify the
comonoid morphisms *into* a family; they do not decompose the comonoid morphisms *out of* one. This
decomposition is the new operational step of K3 for several inputs (the review of #464): it is
proved here on representatives, through the multi-link composite (`LocalisedStellar.MultiCut`), and
`LocalisedStellar.FamilyFunctor` builds K3 for every nonempty family on it. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

`Decomposition`: stated with `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)`
(E8), and with E7's typed terms (`InM`, which abbreviates TermCategory's `M`); `FamHom` does not
occur here. The equivalence theorem is `famF_isEquivalence`, in
`LocalisedStellar.TermCategoryBridge` (E12).

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with its tools in
the module namespace `Decomposition`.

**The decomposition** (`decompF`, `decompF_bijective`), as the Lean statements give it:
- `decompF hMGU i l γ : (Σ j : Fin (i :: l).length, {t : Term signature // InM (i :: l)[j] γ t}) →
  CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU γ)` sends `⟨j, t⟩` to
  `CHom.comp (unaryF hMGU (i :: l)[j] γ t) (famProj hMGU i l j)`: E7's `F(t)` after E8's
  projection `π_j`;
- `decompF_bijective hMGU : ∀ (i : Nat) (l : List Nat) (γ : Nat),
  Function.Injective (decompF hMGU i l γ) ∧ Function.Surjective (decompF hMGU i l γ)`.

Its domain is the pairs of an input position `j` of `i :: l` and a typed term `t ∈ M((i :: l)ⱼ, γ)`
(a subtype, so the typing is part of the data); its codomain is the hom-set
`C(famObj (i :: l), Y_γ)` of the comonoid morphisms `famObj (i :: l) → Y_γ`. It is a bijection for
each `i`, `l` and `γ`, on each hom-set. No naturality theorem is packaged separately:
`decompF (j, t)` is the composite `F(t) ∘ π_j` by definition (`decompF_eq_cls` for the classes),
and its squares, in `γ` and in the family, follow from it by functoriality, with unary composition
(E7's `typedClass_comp`, whose `CHom` form is E9's `unaryF_comp_unaryF`) and E9's `famProj_famF`
and `famF_comp` (`LocalisedStellar.FamilyFunctor`), a remark not proved here as a separate
theorem. Its type is the probe's statement proposition `DecompositionStatement hMGU` written out,
binder names included, so later PRs of the package discharge `D : DecompositionStatement hMGU` by
`fun i l γ => decompF_bijective hMGU i l γ`.

**The representatives.** Write `N = parList (i :: l)`, `π_s` for its leaf route `s`, `[…]` for the
star `listStar […]`, `±k(π)(p)` for the site ray `siteRay _ (.address (k, π)) p` and `±k(p)` for
`±k([])(p)`. A constellation with one star per leaf is `starsOf zs` (E8's). Then
`Q_{k,t} = starsOf (Decomposition.rays N 0 1 k t)` is `[+0(π_k)(x), −1(t)]` at the leaf `k` and the
discard `[+0(π_s)(x)]` at every other leaf `s`; `P_k = Q_{k,x}`.

**The proof**, in five steps, every composite computed by the multi-link composite.
- *Step 1* (`famProj_eq_cls`): `famProj k` is the class of `P_k`, which is admissible. On `[i]` it
  is `h_x = 1_{Yᵢ}` (`typedClass_X`). On `i :: j :: l`, at `0`, `π₁ = ε ∘ ∂`: the cotensor's arrow
  is one wire per leaf (`Decomposition.cotensor_equiv`), `[+0([l])(x), −1(x)]` for the first
  factor, a bystander of the cut, and `[+0(r :: π)(x), −2(π)(x)]` for the leaf `π` of the second,
  fused with `[+3(π)(x)]` of `ε` (`Decomposition.repComp_head`). At `k + 1`, `π₂ = ε ∘ ∂` at the
  literal first factor (`Decomposition.repComp_tail`), then `famProj (j :: l) k` composed through
  the multi-link composite at `parList (j :: l)` (`Decomposition.repComp_succ`). Admissibility:
  `IsAdmissibleArrow.congr` and `repComp_mem`.
- *Step 2* (`decompF_eq_cls`): `decompF (j, t)` is the class of `Q_{j,t}`, the composite
  `h_t ∘ P_j` at the literal `X_{(i :: l)ⱼ}^⊥` (`Decomposition.repComp_typed`).
- *Step 3* (`decompF_injective`): `Q_{j,t} ~ps Q_{j′,t′}` matches the star of the output leaf,
  which holds the input leaf `j`, with that of `j′`, and its payloads by one permutation of the
  variables (`plainSiteEquivalent_iff`, through `Decomposition.plainSite_starsOf`); that
  permutation fixes `x`, so `t = t′` for a unary `t`, as every `t ∈ M` is, and the routes give
  `j = j′` (`Decomposition.rays_inj`).
- *Step 4* (`famCMor_eq_cls`): a comonoid morphism `f : famObj (i :: l) → Y_γ` is the class of
  `Q_{j₀,q}` for some leaf `j₀` and a unary `q`. By Lemma S (E1's `negParArrow_shape`, with `N^⊥`
  and `[(X_γ^⊥, 1)]`) a representative is one star per input leaf (`Decomposition.exists_starsOf`).
  (M2), the preservation of the discard, with the composite at the literal output
  (`Decomposition.repComp_discard_starsOf`): `ε_γ ∘ f` is `f` without its output ray, and `~ps` to
  `ε_N = ⊎ₛ [+0(π_s)(x)]`; so every star is its input ray `+0(π_s)(y)`, `y` a variable, but the
  holder `j₀` of the output leaf, which is `[+0(π_{j₀})(y), −1(q)]`, and a renaming per star makes
  it `Q_{j₀,q}` (`Decomposition.normal_of_presEps`). (M1), the preservation of the copy: `δ_γ ∘ Q`
  is a composite at the literal output (`Decomposition.repComp_copy`), and `Q ∘₁ δ_N` and
  `Q ∘₂ (Q ∘₁ δ_N)` are composites at the compound input `N`, where each star of `δ_N` holds one
  cut leaf (`Decomposition.repComp_inner`, `Decomposition.repComp_outer`); the outputs of the star
  `j₀` are `−1(q), −2(q)` on one side and `−1(q[σ₁]), −2(q[σ₂])` on the other
  (`Decomposition.presDelta`), so `q[σ₁] = q[σ₂]` and `q` is unary
  (`Decomposition.isUnary_of_presDelta_starsOf`), as in E7's `isUnary_of_presDelta`.
- *Step 5* (`inM_of_rays_admissible`): Lemma M for many inputs. If `Q_{k,q}` is an admissible
  arrow, with `q` unary, then `q ∈ M((i :: l)ₖ, γ)`. The model's patterned test of the placement
  (`exists_patternedTest`) has the ground `(i :: l)ₖ·b` at the input leaf `k` and `γ·y` at the
  output leaf; with `Q` it makes a one-class tree (`placed_test_oneClassTree`), solved by one
  substitution per star (`OneClassTree.solvable`), and both leaves of the star `k` are linked
  (`placed_test_siteMatched`). So the substitution of the star `k` sends `x` to `(i :: l)ₖ·b` and
  `q[(i :: l)ₖ·b/x]` to `γ·κ(y)`, which unifies with `γ·Y`, for each branch `b`; Lemma M from the
  ground instances (E7's `inM_of_ground`) concludes. No new test is built.
- *Surjectivity* (`decompF_surjective`) is Steps 4 and 5 with Step 2.
- *A remark on unarity* (L2's phase-4 record): without it Step 3 would fail, `Q_{j,y}` and
  `Q_{j,y′}` being variants for two variables `y, y′ ≠ x`; every `t ∈ M` is unary (`InM.isUnary`).

**The input occurrence** (the reviews of #463, issuecomment-7257417444, and of #464).
`decompF_injective` distinguishes the pairs `(j, t)` by both components: two input positions
`j ≠ j′` of one sort with one term `t` have distinct images, even when `t` is ground, and nothing is
quotiented by the values of the terms. The step that separates the positions is in
`Decomposition.rays_inj`: under `~ps` the star of `Q_{j,t}` that holds the output ray goes to the
star `j′` of `Q_{j′,t′}`, the one holding it (`Decomposition.rays_mem_out`), site rays being matched
exactly (only plain rays up to their site); its input ray `+0(π_j)(x)` goes to an input ray of the
star `j′`, at the route `π_{j′}` (`Decomposition.rays_mem_in`), so `π_j = π_{j′}`, and distinct
leaves have distinct routes (`Decomposition.route_inj`, from E3's `ReusableObjects.route_index_inj`
and the main library's `Formula.leafRoutes_nodup`). That step uses no property of `t`: `IsUnary t`
enters only for `t = t′`, and it includes the ground terms (TermCategory's `OneVar`), as `M` does:
for example `dot (indexTerm γ) (branchTerm .left) ∈ M(δ, γ)` for every `δ` (TermCategory's `M_dot`
with `oneVar_branchTerm`).

**The composites, as the multi-link composite computes them** (namings at the composite's roots,
the cut index first): `π₁ = ε ∘ ∂`, index `2`, `∂` at `0, 1, 2` and `ε` at `3`; `π₂ = ε ∘ ∂`, index
`2`, `∂` at `0, 2, 1` and `ε` at `3`; `P′_k ∘ π₂`, index `2`, `π₂` at `0, 2` and `P′_k` at `3, 1`;
`h_t ∘ P_j`, index `2`, `P_j` at `0, 2` and `h_t` at `3, 1`; `ε_γ ∘ f`, index `1`, `f` at `0, 1`
and `ε_γ` at `2`; `δ_γ ∘ Q`, index `3`, `Q` at `0, 3` and `δ_γ` at `4, 1, 2`; `Q ∘₁ δ_N`, index
`3`, `δ_N` at `0, 3, 1` and `Q` at `4, 2`; `Q ∘₂ I`, index `3`, `I` at `0, 3, 1` and `Q` at
`4, 2`. A naming is a table relocation of the rays (`Decomposition.named_starsOf`,
`Decomposition.tableReloc_ray`). The multi-link composite's conditions on the free rays are not
checked composite by composite: they follow from the admissibility of the named operands
(`Decomposition.free_X`, `Decomposition.free_Y`), so the wrapper `Decomposition.repComp_starsOf`
asks only for the cut rays.

**The tools**, in the module namespace `Decomposition`, stated for any lists, formulas and indices:
constellations of stars given by lists (`starsOf_isSome`, `rayRef_starsOf_of`,
`rayRef_starsOf_eq_some`, `relocate_starsOf`, `starAt_starsOf`, `plainSite_starsOf`, `starsOf_eq`,
`starsOf_equiv`, `plainSite_of_eq`, `map_eq_ofFn`), with E8's `MultiCut.starsOf_apply` and
`MultiCut.rayRef_starsOf`; the rays of the representatives and operands (`rays`, `discardRays`,
`copyRays`, `cotRays`, `tailRays`, `typedRays`, `outRays`, `innerRays`, their relocations
`…_reloc`, `discardArrow_eq`, `copyArrow_eq`, `typedArrow_eq_starsOf`, `rays_singleton`,
`rays_varBound`, `rays_mem_out`, `rays_mem_in`, `outRays_mem_one`, `outRays_mem_two`,
`variant_one`, `variant_two`, `varBound_X`); the leaves of `parList` (`leafRoutes_cons`,
`length_cons`, `leafRoutes_length`, `literalAt_parList`, `pred_lt`, `route_inj`, `exists_route`);
the links of the cuts (`succIdx`, `predIdx`, `predIdx_iff`, `predIdx_zero`, `predIdx_succ`,
`litIdx`, `litPred`, `litPred_iff`); the cotensor's wires (`oneLinkStar`, `cotensor_equiv`, with
E3's `IsNegPar.wires_eq`); the sites and signs at the roots (`sites`, `sign_in`, `sign_out`); and
the composite (`free_X`, `free_Y`, `repComp_starsOf`, `named_starsOf`, `tableReloc_ray`).

**What some names mean, exactly.**
- `decompF_bijective` is the conjunction of the injectivity and the surjectivity of
  `decompF hMGU i l γ`, for each `i`, `l` and `γ`: a bijection on each hom-set, with no naturality
  theorem packaged separately (above).
- `Decomposition.rays N r₀ r₁ k t` is defined for every formula, roots, index and term. It is
  `Q_{k,t}` at the roots `0, 1`, and it represents `decompF (k, t)` for `N = parList (i :: l)` and
  `t ∈ M((i :: l)ₖ, γ)` (`decompF_eq_cls`).
- `Decomposition.presDelta` is a theorem about representatives in (M1), not the predicate
  `PresDelta` of E5's `LocalisedStellar.ComonoidCategory`.
- The suffix `_starsOf` of `Decomposition.repComp_starsOf`, `repComp_discard_starsOf`,
  `isUnary_of_presDelta_starsOf` and `typedArrow_eq_starsOf` keeps them from shadowing the model's
  `repComp` and E7's `repComp_discard`, `isUnary_of_presDelta` and `typedArrow_eq` (the package's
  clash fixes).
- `parList []`, and so `famObj []`, is a junk value: every statement here is about a family
  `i :: l`.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is taken wherever a composite, a class or an arrow of `admStar hMGU` occurs, and it is never
discharged. It is the first explicit argument of the 19 declarations that take it: `decompF`,
`famProj_eq_cls`, `decompF_eq_cls`, `decompF_injective`, `famCMor_eq_cls`, `decompF_surjective`,
`decompF_bijective`, and `Decomposition.repComp_starsOf`, `repComp_head`, `repComp_tail`,
`repComp_succ`, `repComp_typed`, `repComp_discard_starsOf`, `normal_of_presEps`, `repComp_copy`,
`repComp_inner`, `repComp_outer`, `presDelta` and `isUnary_of_presDelta_starsOf`; the other 64 do
not take it. Beyond it, and the indices, lists, formulas, terms, constellations and arrows that
each statement names, the theorems assume exactly:
- `decompF_bijective`, `decompF_injective`, `decompF_surjective`, `decompF_eq_cls`,
  `famProj_eq_cls` and `famCMor_eq_cls`: nothing more;
- `inM_of_rays_admissible`: `q` unary (`hq`) and `Q_{k,q}` admissible (`hQ`);
- `Decomposition.repComp_starsOf`: `IsNegPar A` (`hA`), the operands admissible (`hf`, `hg`) and,
  named, `~ps` to constellations given by lists (`ef`, `eg`), the cut data (`hab`, `hc`, `hd`,
  `hu`, `hv`) and the bound `hN` on the variables of the first;
- the composites: `repComp_head` and `repComp_tail`: nothing more; `repComp_succ`: `P′_k` and the
  representative of `π₂` admissible (`hP`, `hR`); `repComp_typed`: `j` a leaf (`hj`), `t ∈ M(δ, γ)`
  (`ht`) and `P_j` admissible (`hP`); `repComp_discard_starsOf`: `[zs]` admissible (`hZ`) and its
  output ray at the position `c₀` of the star `s₀` (`hc₀`, `hq`); `normal_of_presEps`:
  `IsNegPar N` (`hN`), `hZ`, an input ray in each star (`hin`) and (M2) on representatives (`hε`);
  `repComp_copy`: `j₀` a leaf (`hj₀`) and `Q` admissible (`hQ`); `repComp_inner`: `hN` and `hQ`;
  `repComp_outer`: `hN`, `hQ`, the inner composite admissible (`hI`) and a bound `M` (`hM0`,
  `hM`); `presDelta`: `hN`, `hj₀`, `hQ`, a bound `M` (`hM0`, `hM`) and (M1) for the class of `Q`
  (`hδ`); `isUnary_of_presDelta_starsOf`: `hN`, `hj₀`, `q` plain (`hqp`), `hQ` and `hδ`;
- the tools: `free_X`: the apartness `hap`, `starsOf xs` admissible (`hX`) and its cut rays
  (`hc`, `hu`); `free_Y`: `hap`, `hY`, `hd` and `hv`; `exists_starsOf`: `IsNegPar N` and an
  admissible arrow (`h`); `sign_in`: `IsNegPar N` and a leaf route (`hπ`); `rays_inj`: `j` a leaf
  (`hj`), `t` unary (`ht`) and `~ps` (`h`); `named_starsOf`: `hQ`, a placement move (`hm`), `f`
  admissible (`hf`) and `~ps` (`e`); `plainSite_starsOf`: `~ps` (`h`); `starsOf_equiv`: variants
  star by star (`h`); `exists_route`: a leaf (`h`); `route_inj`: equal routes (`h`);
  `rays_mem_out`, `rays_mem_in`, `outRays_mem_one` and `outRays_mem_two`: a membership (`h`);
  `rays_varBound`: a bound (`hB`, `hB0`); `pred_lt`: `hn` and `h0`; `predIdx_zero`: `h`;
  `rayRef_starsOf_of`: `hp`; `literalAt_parList`: `hk` and `hk'`; `plainSite_of_eq`: an equality
  (`e`); the relocations, `named_starsOf` and `tableReloc_ray`: the table's `hl : l.Nodup`
  (implicit); the others nothing more.

**Source contract** (agent PP's package, §5, for K3). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` as above, never discharged. R00's `C` is up to `~ps`: its arrows are classes of admissible
arrows, and its objects and comonoid morphisms are E6's (`LocalisedStellar.ReusableComonoids`,
`LocalisedStellar.ComonoidCategoryData`); E6 classifies the objects (`cobj_isReusable`,
`negParObjBijection`), E7 the morphisms between literals (`unaryF_fullyFaithful`) and E8 those from
a literal into a nonempty family (`oneInputFamF_bijective`). Nonempty families: a family is
`i :: l`, and `famObj []` is a junk value. The decomposition, as the Lean statement gives it: a
bijection on each hom-set `C(famObj (i :: l), Y_γ)`, pointwise. This module uses E8's products and
projections as E8 states them, and proves none of their properties again. Admissibility is
supplied from outside, as the class of admissible arrows; nothing here shows that interaction tests
alone determine the reusable sector. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
without qualification.

**What is not claimed.**
- K3 for every nonempty family, `famF` with its bijections on the hom-sets between families and
  its identities and composites: `LocalisedStellar.FamilyFunctor`, which uses this module.
- The explicit representative of `F(φ, t)` for several outputs, and composites where a star holds
  several cut rays: `LocalisedStellar.ExplicitRepresentative` and
  `LocalisedStellar.GeneralMultiCut` (E10).
- The equivalence of categories stated as one theorem, and essential surjectivity onto all the
  objects of `C`: `famF_isEquivalence` and `reusableIsoFamObj`, in
  `LocalisedStellar.TermCategoryBridge` (E12).
- The injectivity of `famObj` on objects, or that the explicit ray order is canonical: classes are
  up to `~ps`.
- That `famObj []` is terminal, a unit, or an object for the empty family.
- A naturality theorem packaged separately, or a natural-isomorphism record: `decompF` is a
  bijection on each hom-set, and its squares in `i :: l` and in `γ` follow from its definition as
  the composite `F(t) ∘ π_j` and E9's `famF_comp` by functoriality (above), a remark not proved
  here as a separate theorem.
- Dependent comprehension, an exponential modality, natural copying for arbitrary arrows, or the
  recovery of a terminal object from unrestricted interaction.
- Anything of Lemma S or D2 beyond their use here. Lemma S is E1's `negParArrow_shape`, as E1
  states it: it gives one star per input leaf (`Decomposition.exists_starsOf`), and the two-ray
  normal form `Q_{j₀,q}` comes from (M2) here (`Decomposition.normal_of_presEps`), not from Lemma S.
  D2 is not used, and `IsNegPar` is E1's one inductive.
- Anything about other regimes.

**The public surface.** All 83 declarations are public, as the promotion's map keeps them, less
the two rows that this PR's duplicate check reclassifies as replaceable (below): 8 in the model's
namespace and 75 in `Decomposition`.
- the decomposition: `decompF`, `famProj_eq_cls`, `decompF_eq_cls`, `decompF_injective`,
  `famCMor_eq_cls`, `inM_of_rays_admissible`, `decompF_surjective` and `decompF_bijective`;
- in `Decomposition`, the stars given by lists: `starsOf_isSome`, `rayRef_starsOf_of`,
  `rayRef_starsOf_eq_some`, `relocate_starsOf`, `starAt_starsOf`, `plainSite_starsOf`; the
  composite: `exists_route`, `free_X`, `free_Y`, `repComp_starsOf`, `named_starsOf`,
  `tableReloc_ray`; the rays: `rays`, `discardRays`, `copyRays`, `rays_reloc`,
  `discardRays_reloc`, `copyRays_reloc`, `map_eq_ofFn`, `starsOf_eq`, `discardArrow_eq`,
  `copyArrow_eq`; the cotensor: `cotRays`, `tailRays`, `cotRays_reloc`, `tailRays_reloc`,
  `leafRoutes_cons`, `length_cons`, `oneLinkStar`, `cotensor_equiv`; the links: `plainSite_of_eq`,
  `pred_lt`, `succIdx`, `predIdx`, `predIdx_iff`, `predIdx_zero`, `predIdx_succ`, `litIdx`,
  `litPred`, `litPred_iff`; Step 1: `varBound_X`, `repComp_head`, `repComp_tail`, `repComp_succ`,
  `rays_singleton`; Step 2: `leafRoutes_length`, `typedRays`, `typedArrow_eq_starsOf`,
  `typedRays_reloc`, `repComp_typed`; Step 3: `rays_mem_out`, `rays_mem_in`, `route_inj`,
  `rays_inj`; Step 4: `sites`, `sign_in`, `sign_out`, `exists_starsOf`, `starsOf_equiv`,
  `variant_one`, `variant_two`, `repComp_discard_starsOf`, `normal_of_presEps`, `outRays`,
  `innerRays`, `innerRays_reloc`, `rays_varBound`, `repComp_copy`, `repComp_inner`,
  `repComp_outer`, `presDelta`, `outRays_mem_one`, `outRays_mem_two`,
  `isUnary_of_presDelta_starsOf`; Step 5: `literalAt_parList`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`, and equal, for
each of the 83, to its research form's. All three for the eight declarations of the decomposition
(`decompF_bijective` as the research build's record has `decomposition`) and for 29 of the tools;
`propext` and `Quot.sound`, or fewer, for the other 46.

**The records** (#58). Agent K stated K3 by hand: between negative `⅋`-products, the comonoid
morphisms are the typed unary term maps, constants included, `C_neg ≃ Fam_×(M)` on nonempty
families (issuecomment-7224838632). Agent L2 stated the decomposition before its proof, as the
proposition `DecompositionStatement` (`Probe/R00DecompositionStatement.lean`, committed in 972d38c
with the multi-link composite's statement, before both proofs), and proved it from the multi-link
composite (1a3b02f), and so unconditionally (5afc57a), in its phase 4 (issuecomment-7230482761)
[Lean research, branch `research/c3-r00-products`]. Review 32 (issuecomment-7235747978) decided to
promote the R00 results; agent PP's package (issuecomment-7236523004, PR E9, its contract in §5),
review 33 (issuecomment-7236752909), PP's addendum (issuecomment-7237456343, its §5 for the
discharges) and PP's gate tools (issuecomment-7238176614) set their names, contracts and checks.
The reviews of #463 (issuecomment-7257417444) and #464 (issuecomment-7258382249) asked that the
input occurrence stay part of the morphism, ground terms included, and that this decomposition,
the new step, be stated as such.

**Changes from the research proofs.** The probes `Probe/R00DecompositionStatement.lean` (blob
9b513a5, last changed in 972d38c) and `Probe/R00Decomposition.lean` (blob 5a207e6, last changed in
1a3b02f) of branch `research/c3-r00-products` at 408998d, with statements and proofs unchanged but
for these.
- *The statement is written out.* The probe's statement proposition `DecompositionStatement hMGU`
  is not ported: its content, with its binder names, is the type of `decompF_bijective`, which is
  the probe's `decomposition_of` with `T₂` discharged (and the merged wrappers `decomposition` and
  `decompF_bijective` of `Probe/R00GeneralK3.lean`, the same statement).
- *The multi-link composite is discharged.* The probe's 18 theorems that took
  `T₂ : MultiCutStatement hMGU` take it no more: `T₂` is E8's `wiredCut_multi hMGU`, used directly
  in `Decomposition.repComp_starsOf` and passed on by the others; their other binders are
  unchanged, in order (PP's addendum, §5).
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's, its prefix `dc_` the
  module namespace `Decomposition`, and its `…_of` theorems drop the suffix, with
  `decomposition_of` as `decompF_bijective` and `dc_presDelta_of` as `Decomposition.presDelta`;
  the four `_starsOf` names above are the package's clash fixes.
- *Five copies are dropped*, for declarations with the same statements (type hashes; only bound
  variables are named differently):
  - three, as the map replaces them: `dc_starsOf_apply` and `dc_rayRef_starsOf`, for E8's
    `MultiCut.starsOf_apply` and `MultiCut.rayRef_starsOf`; and `dc_subst_siteRay`, for the
    model's `subst_siteRay`, now in `LocalisedStellar.Core`, where #460 (E3) moved it from
    `LocalisedStellar.GNetFusion`, the owner the map names;
  - two that the map ported, found by this PR's duplicate check: `dc_ground_branchTerm`, for E11's
    `TermCategory.ground_branchTerm` (in `inM_of_rays_admissible`), and `dc_wires_negPar`, for
    E3's `IsNegPar.wires_eq` (in `Decomposition.cotensor_equiv`).
- *`IsNegPar` is E1's one inductive*, so the probe's conversion `isNegPar_iff_L1.mp`, which is
  `Iff.rfl` since E1, is dropped in six places: `commParComonoid_copyArrow hMGU _ h` (E3's, for the
  probe's `d4_forward`, with `h` the hypothesis `IsNegPar` itself) in
  `Decomposition.repComp_head`, `famProj_eq_cls`, `Decomposition.repComp_inner`,
  `Decomposition.presDelta` and `famCMor_eq_cls`, and `hN.dual_route_positive` (in
  `LocalisedStellar.NegParArrows` since E8) in `Decomposition.sign_in`.
- The probe's references to other probes are their promoted forms: E3's `discardArrow`,
  `copyArrow`, `commParComonoid_copyArrow`, `ReusableObjects.route_index_inj`,
  `ReusableObjects.formulaSites_root` and `ReusableObjects.ofList_equivalent`; E1's
  `negParArrow_shape` (Lemma S) and `holds_isSome`; and E7's `UnaryComposites` tools for its
  `k3_` helpers. `inM_of_rays_admissible`'s `unfold substX` needs no change: E7's `substX`
  abbreviates TermCategory's `inst`, whose value is the probe's `substX`'s.
- The module header is new. Docstrings are made exact, with no change to any statement: they name
  the final forms of the research names they cite (`wiredCut_multi` for `T₂`, E7's
  `repComp_oneStar`, `isUnary_of_presDelta` and `presDelta_cls_iff`, the `UnaryComposites` tools),
  "main's test" is the model's, `decompF`'s names its family and its factors, the free rays'
  state their conclusions, `rays_inj`'s and `decompF_injective`'s say that the input position is
  read off the routes, ground terms included, and the twelve lemmas the probe left without one have
  one. Lines longer than 100 characters after the renames are broken, with no other change.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports, as the probe imported their research forms:
- `LocalisedStellar.MultiCut` (E8), which owns `wiredCut_multi`; in its closure are E10's
  `LocalisedStellar.GeneralMultiCut`, which owns `starsOf`, `fusedRays`, `MultiCut.starsOf_apply`
  and `MultiCut.rayRef_starsOf` from #468's C2 on, E7's `LocalisedStellar.OneStarCut` (`cutSubst`,
  `oneStarRays`) and E1's `LocalisedStellar.NegParArrows` (`IsNegPar`, `negParArrow_shape`,
  `IsNegPar.dual_route_positive`);
- `LocalisedStellar.FamilyProducts` (E8), which owns `parList`, `isNegPar_parList`, `famObj`,
  `CHom`, `CHom.comp`, `famProj` and `famTail`, and is not in the closure of the first; in its
  closure are E7's `LocalisedStellar.UnaryComposites` (`unaryF`, `typedArrow_eq`,
  `repComp_plainSite_congr`, `discardArrow_negAtom_isAdmissibleArrow`,
  `copyArrow_negAtom_isAdmissibleArrow` and the `UnaryComposites` tools),
  `LocalisedStellar.TypedArrows` (`typedArrow`, `typedClass`, `typedClass_X`,
  `typedArrow_isAdmissibleArrow`, `rename_of_isUnary`, `hasVar_of_siteRay`) and
  `LocalisedStellar.TypedTerms` (`InM`, `IsUnary`, `substX`, `inM_of_ground`), E11's
  `LocalisedStellar.TermCategory` (`TermCategory.ground_branchTerm`), E6's
  `LocalisedStellar.ReusableComonoids` (`negParObj`, `literalObj`) and
  `LocalisedStellar.AdmissibleCotensor` (`admStar`), E5's `LocalisedStellar.ComonoidCategory`
  (`PresDelta`, `IsCMor`), E3's `LocalisedStellar.ReusableObjects` (`discardArrow`, `copyArrow`,
  `commParComonoid_copyArrow`, `IsNegPar.wires_eq` and the three `ReusableObjects` tools), the
  model's modules of arrows, composites, namings, tests and partitions (among them
  `LocalisedStellar.ArrowStarPolycategory`: `repComp`, `repComp_mem`, `homComp_cls`, `named`;
  `LocalisedStellar.VariableMembers`: `exists_patternedTest`; `LocalisedStellar.StarPartitions`:
  `holds_isSome`), and the main library's modules of constellations, placements and execution.

The probe imported `Probe/R00MultiCutStatement.lean` (now `LocalisedStellar.MultiCut`, with
`starsOf` and `fusedRays` in `LocalisedStellar.GeneralMultiCut` from #468's C2 on),
`Probe/R00DecompositionStatement.lean`, through which `Probe/R00K3Fam.lean` (now
`LocalisedStellar.FamilyProducts`), and `Probe/R00Composites.lean` (now part of
`LocalisedStellar.UnaryComposites`, in the closure of `LocalisedStellar.FamilyProducts`).

**#468's C2.** `fusedRays`' `some` branch is E7's `oneStarRays` from then on, a declared change of
its value (C4, the review of #464), so seven proofs here that unfold `fusedRays`
(`Decomposition.repComp_head`, `repComp_tail`, `repComp_succ`, `repComp_typed`, `repComp_copy`,
`repComp_inner` and `repComp_outer`) unfold `oneStarRays` too. No statement changes, and
`wiredCut_multi` keeps its statement, proved from E10's composite.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The map `decompF` -/

section Map

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **K3's decomposition map** `(j, t) ↦ F(t) ∘ π_j`, for the nonempty family `i :: l`: from
`Σ j, M((i :: l)ⱼ, γ)` to `C(famObj (i :: l), Y_γ)`, E7's `unaryF` of `t` after E8's projection
`famProj i l j`. -/
noncomputable def decompF (i : Nat) (l : List Nat) (γ : Nat) :
    (Σ j : Fin (i :: l).length, {t : Term signature // InM (i :: l)[j] γ t}) →
      CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU γ) :=
  fun p => CHom.comp (unaryF hMGU (i :: l)[p.1] γ p.2) (famProj hMGU i l p.1)

end Map

/-! ## Constellations of stars given by lists -/

section StarsOf

/-- **The stars of `starsOf f` are at the indices below `n`**: there is a star at `k` exactly when
`k < n`. -/
theorem Decomposition.starsOf_isSome {n : Nat} (f : Fin n → List (Term signature)) {k : Nat} :
    (starsOf f k).isSome ↔ k < n := by
  rw [MultiCut.starsOf_apply]
  by_cases h : k < n
  · simp [h]
  · simp [h]

/-- **The ray at a position of the star `s`**, below its length: the entry of `f s`. -/
theorem Decomposition.rayRef_starsOf_of {n : Nat} {f : Fin n → List (Term signature)} (s : Fin n)
    {p : Nat} (hp : p < (f s).length) : (starsOf f).rayRef s.val p = some (f s)[p] := by
  rw [MultiCut.rayRef_starsOf, dite_eq_left s.isLt, List.getElem?_eq_getElem hp]

/-- **A ray of `starsOf f`** is a ray of a star `k < n`, at its position in `f k`. -/
theorem Decomposition.rayRef_starsOf_eq_some {n : Nat} {f : Fin n → List (Term signature)}
    {k p : Nat} {x : Term signature} :
    (starsOf f).rayRef k p = some x ↔ ∃ h : k < n, (f ⟨k, h⟩)[p]? = some x := by
  rw [MultiCut.rayRef_starsOf]
  by_cases h : k < n
  · rw [dite_eq_left h]
    exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  · rw [dite_eq_right h]
    exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

/-- **A relocation acts ray by ray.** -/
theorem Decomposition.relocate_starsOf (ρ : SiteRelocation) {n : Nat}
    (f : Fin n → List (Term signature)) :
    ρ.relocate (starsOf f) = starsOf fun s => (f s).map ρ.ray := by
  show RawConstellation.mapRays _ _ = _
  unfold starsOf
  rw [RawConstellation.mapRays_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  exact mapRays_listStar _ _

/-- **The star at an occurrence** is the star of its list. -/
theorem Decomposition.starAt_starsOf {n : Nat} (f : Fin n → List (Term signature))
    (o : (starsOf f).Occurrence) :
    ∃ h : o.val < n, (starsOf f).starAt o = listStar (f ⟨o.val, h⟩) := by
  have hlt : o.val < n := (Decomposition.starsOf_isSome f).mp o.property
  refine ⟨hlt, ?_⟩
  unfold RawConstellation.starAt
  exact Option.get_of_eq_some _ (by rw [MultiCut.starsOf_apply, dite_eq_left hlt])

/-- **`~ps` between constellations given by lists, star by star** (`plainSiteEquivalent_iff`): a
map `β` of the stars, and for each star one permutation of the variables under which every ray of
the list is one ray of the image's list, up to the site of a plain ray; the lists have one
length. -/
theorem Decomposition.plainSite_starsOf {m n : Nat} {f : Fin m → List (Term signature)}
    {g : Fin n → List (Term signature)} (h : PlainSiteEquivalent (starsOf f) (starsOf g)) :
    ∃ β : Fin m → Fin n, ∀ s, ∃ ν : VariablePermutation, (f s).length = (g (β s)).length ∧
      ∀ r ∈ f s, ∃ r' ∈ g (β s), SameRayUpToSite (Term.rename ν.forward r) r' := by
  obtain ⟨b, hb⟩ := plainSiteEquivalent_iff.mp h
  have occ : ∀ s : Fin m, ((starsOf f) s.val).isSome := fun s =>
    (Decomposition.starsOf_isSome f).mpr s.isLt
  refine ⟨fun s => ⟨(b.forward ⟨s.val, occ s⟩).val,
    (Decomposition.starsOf_isSome g).mp (b.forward ⟨s.val, occ s⟩).property⟩, fun s => ?_⟩
  obtain ⟨π, ν, hπ⟩ := hb ⟨s.val, occ s⟩
  obtain ⟨h₁, e₁⟩ := Decomposition.starAt_starsOf f ⟨s.val, occ s⟩
  obtain ⟨h₂, e₂⟩ := Decomposition.starAt_starsOf g (b.forward ⟨s.val, occ s⟩)
  refine ⟨ν, ?_⟩
  revert π hπ
  generalize (starsOf f).starAt ⟨s.val, occ s⟩ = S₁ at e₁
  generalize (starsOf g).starAt (b.forward ⟨s.val, occ s⟩) = S₂ at e₂
  subst e₁ e₂
  intro π hπ
  refine ⟨IndexBijection.eq_of_fin π, fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨_, List.getElem_mem _, hπ ⟨i, hi⟩⟩

end StarsOf

/-! ## The multi-link composite at the roots -/

section Wrapper

/-- **A leaf of `A` at `w`** is at the route of an index. -/
theorem Decomposition.exists_route {A : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : formulaSites A w ℓ) :
    ∃ q : Fin A.leafRoutes.length, ℓ = .address (w.1, w.2 ++ A.leafRoutes[q]) := by
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A w).mp h
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hπ
  exact ⟨⟨q, hq⟩, rfl⟩

/-- **The free rays of the first member**: no ray of `starsOf xs` but its cut rays (`hu`) has a
colour of the interface `cutSites A w w'`. From its admissibility (`hX`) and the apartness `hap`:
every ray but the cut rays is plain, or a site ray at a leaf of the member's placement, of the
member's sign, and a cut ray is the only ray of that sign at its leaf. -/
theorem Decomposition.free_X {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) {m : Nat}
    {xs : Fin m → List (Term signature)} (hX : IsAdmissibleArrow ((A, w) :: Γ) (starsOf xs))
    (a : Fin A.leafRoutes.length → Fin m) (c : Fin A.leafRoutes.length → Nat)
    (hc : ∀ q, c q < (xs (a q)).length) (u : Fin A.leafRoutes.length → Term signature)
    (hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)) :
    ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p] := by
  intro s p hp hne hsel
  have hap' : PlacedApart ((A, w) :: Γ) := hX.arrow.apart
  have hr := Decomposition.rayRef_starsOf_of s hp
  rcases hX.arrow.mem.1.2 _ _ _ hr with ⟨b, ℓ, t, -, ht, e⟩ | hpl
  · rw [e, hasSelectedColour_siteRay_iff ht] at hsel
    rw [e] at hr
    obtain ⟨hb, hℓ⟩ := sign_of_admissible hap' hX hr
    rcases hsel with h₁ | h₂
    · obtain ⟨q, rfl⟩ := Decomposition.exists_route h₁
      have hr' := Decomposition.rayRef_starsOf_of (a q) (hc q)
      rw [hu q] at hr'
      obtain ⟨hb', -⟩ := sign_of_admissible hap' hX hr'
      rw [hb] at hr
      rw [hb'] at hr'
      have := (placed_atMostOneRayPerSite hap' hX.arrow.mem).eq hr hr'
      simp only [Prod.mk.injEq] at this
      exact hne q (Fin.ext this.1.symm) this.2
    · refine formulaSites_apart_placed (C := A) (w := w') (Θ := (A, w) :: Γ)
        (fun d hd => ?_) ℓ h₂ hℓ
      rcases List.mem_cons.mp hd with rfl | hd
      · exact fun x h₁ h₂ => hap.head (A, w') List.mem_cons_self x h₂ h₁
      · exact hap.tail.head d (List.mem_append_left Δ hd)
  · exact PlainTerm.not_hasSelectedColour hpl hsel

/-- **The free rays of the second member**: no ray of `starsOf ys` but its cut rays (`hv`) has a
colour of the interface `cutSites A w w'`, from its admissibility (`hY`) and the apartness `hap`. -/
theorem Decomposition.free_Y {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    {ys : Fin A.leafRoutes.length → List (Term signature)}
    (hY : IsAdmissibleArrow ((A.dual, w') :: Δ) (starsOf ys))
    (d : Fin A.leafRoutes.length → Nat) (hd : ∀ q, d q < (ys q).length)
    (hv : ∀ q, (ys q)[d q]'(hd q) =
      siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :
    ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p] := by
  intro q₀ p hp hne hsel
  have hap' : PlacedApart ((A.dual, w') :: Δ) := hY.arrow.apart
  have hr := Decomposition.rayRef_starsOf_of q₀ hp
  rcases hY.arrow.mem.1.2 _ _ _ hr with ⟨b, ℓ, t, -, ht, e⟩ | hpl
  · rw [e, hasSelectedColour_siteRay_iff ht] at hsel
    rw [e] at hr
    obtain ⟨hb, hℓ⟩ := sign_of_admissible hap' hY hr
    rcases hsel with h₁ | h₂
    · refine formulaSites_apart_placed (C := A) (w := w) (Θ := (A.dual, w') :: Δ)
        (fun d hd => ?_) ℓ h₁ hℓ
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hap.head (A, w') List.mem_cons_self
      · exact hap.head d (List.mem_cons_of_mem _ (List.mem_append_right Γ hd))
    · obtain ⟨q, rfl⟩ := Decomposition.exists_route h₂
      have hr' := Decomposition.rayRef_starsOf_of q (hd q)
      rw [hv q] at hr'
      obtain ⟨hb', -⟩ := sign_of_admissible hap' hY hr'
      rw [hb] at hr
      rw [hb'] at hr'
      have := (placed_atMostOneRayPerSite hap' hY.arrow.mem).eq hr hr'
      simp only [Prod.mk.injEq] at this
      have hq : q₀ = q := Fin.ext this.1
      subst hq
      exact hne this.2
  · exact PlainTerm.not_hasSelectedColour hpl hsel

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A composite through the multi-link composite**: `repComp` names the operands; named, they are
`~ps` to constellations of stars given by lists (`ef`, `eg`), members of the two sides of the cut,
and the multi-link composite (`wiredCut_multi`) computes their wired cut. Only the cut rays are
asked for (`hab`, `hc`, `hd`, `hu`, `hv`) with the bound `hN`: the conditions on the free rays come
from the operands' admissibility (`Decomposition.free_X`, `Decomposition.free_Y`). The analogue of
E7's `repComp_oneStar`. -/
theorem Decomposition.repComp_starsOf {A : Formula} (hA : IsNegPar A)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f)
    (hg : IsAdmissibleArrow (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    {m : Nat} {xs : Fin m → List (Term signature)}
    {ys : Fin A.leafRoutes.length → List (Term signature)}
    (ef : PlainSiteEquivalent (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) (starsOf xs))
    (eg : PlainSiteEquivalent (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m) (b : Fin m → Option (Fin A.leafRoutes.length))
    (hab : ∀ s q, b s = some q ↔ a q = s)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, A.leafRoutes[q])) (u q))
    (hv : ∀ q, (ys q)[d q]'(hd q) =
      siteRay true (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, A.leafRoutes[q])) X)
    {N : Nat} (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (starsOf (fusedRays xs ys b c d u N)) := by
  have K := isAdmissibleArrow_closed hMGU
  have hF := K.perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := K.perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hX := (IsAdmissibleArrow.congr ef).mp hF
  have hY := (IsAdmissibleArrow.congr eg).mp hG
  have hap := repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂
  have e := wiredCut_multi hMGU hA hap xs ys hX.arrow.mem hY.arrow.mem a b hab c d hc hd u hu hv
    (Decomposition.free_X hap hX a c hc u hu) (Decomposition.free_Y hap hY d hd hv) hN
  rw [repComp_eq]
  exact (PlainSiteEquivalent.wiredCut hMGU ef eg).trans (PlainSiteEquivalent.of_equivalent e)

/-- **A named arrow `~ps` to a constellation of stars given by lists** is `~ps` to its relocation
by the table of the naming. The analogue of `UnaryComposites.named_listStar`. -/
theorem Decomposition.named_starsOf {Γ : List Formula} {Q : List (Formula × Nat)}
    (hQ : Q.map Prod.fst = Γ) {l : List Nat} {hl : l.Nodup}
    (hm : MovesPlacement (tableReloc l hl) (rootsAt Γ.zipIdx) (rootsAt Q))
    {f : RawConstellation signature} (hf : IsAdmissibleArrow (rootPlacement Γ 0) f)
    {n : Nat} {xs : Fin n → List (Term signature)} (e : PlainSiteEquivalent f (starsOf xs)) :
    PlainSiteEquivalent (named Q f) (starsOf fun s => (xs s).map (tableReloc l hl).ray) := by
  subst hQ
  have hx := (IsAdmissibleArrow.congr e).mp hf
  have hloc := hx.arrow.mem.1.2
  rw [rootPlacement_eq_rootsAt] at hloc
  unfold named
  rw [← Decomposition.relocate_starsOf,
    ← MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm⟩) hm hloc]
  exact PlainSiteEquivalent.relocate _ e

/-- **A table relocation of a site ray** moves its root index by the table. -/
theorem Decomposition.tableReloc_ray {l : List Nat} {hl : l.Nodup} (b : Bool) (n : Nat)
    (π : List Branch) (t : Term signature) :
    (tableReloc l hl).ray (siteRay b (.address (n, π)) t) =
      siteRay b (.address (tableIndex l n, π)) t :=
  relocate_siteRay _ _ _ _

end Wrapper

/-! ## The representatives, as lists of rays -/

section Rays

/-- **`Q_{k,t}`, star by star**: at the leaf `k`, `[+r₀(π_k)(x), −r₁(t)]`; at every other leaf `s`,
`[+r₀(π_s)(x)]`. At the roots `r₀ = 0`, `r₁ = 1`; `P_k` is `t = x`. -/
def Decomposition.rays (N : Formula) (r₀ r₁ k : Nat) (t : Term signature)
    (s : Fin N.leafRoutes.length) : List (Term signature) :=
  if s.val = k then
    [siteRay true (.address (r₀, N.leafRoutes[s])) X, siteRay false (.address (r₁, [])) t]
  else [siteRay true (.address (r₀, N.leafRoutes[s])) X]

/-- **`ε_N`, star by star**: `[+r₀(π_s)(x)]`. -/
def Decomposition.discardRays (N : Formula) (r₀ : Nat) (s : Fin N.leafRoutes.length) :
    List (Term signature) :=
  [siteRay true (.address (r₀, N.leafRoutes[s])) X]

/-- **`δ_N`, star by star**: `[+r₀(π_s)(x), −r₁(π_s)(x), −r₂(π_s)(x)]`. -/
def Decomposition.copyRays (N : Formula) (r₀ r₁ r₂ : Nat) (s : Fin N.leafRoutes.length) :
    List (Term signature) :=
  [siteRay true (.address (r₀, N.leafRoutes[s])) X,
    siteRay false (.address (r₁, N.leafRoutes[s])) X,
    siteRay false (.address (r₂, N.leafRoutes[s])) X]

/-- **Naming `Q_{k,t}`** moves its roots by the table. -/
theorem Decomposition.rays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula) (r₀ r₁ k : Nat)
    (t : Term signature) (s : Fin N.leafRoutes.length) :
    (Decomposition.rays N r₀ r₁ k t s).map (tableReloc l hl).ray =
      Decomposition.rays N (tableIndex l r₀) (tableIndex l r₁) k t s := by
  unfold Decomposition.rays
  split <;> simp only [List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **Naming `ε_N`** moves its root by the table. -/
theorem Decomposition.discardRays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula) (r₀ : Nat)
    (s : Fin N.leafRoutes.length) :
    (Decomposition.discardRays N r₀ s).map (tableReloc l hl).ray =
      Decomposition.discardRays N (tableIndex l r₀) s := by
  simp only [Decomposition.discardRays, List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **Naming `δ_N`** moves its roots by the table. -/
theorem Decomposition.copyRays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula) (r₀ r₁ r₂ : Nat)
    (s : Fin N.leafRoutes.length) :
    (Decomposition.copyRays N r₀ r₁ r₂ s).map (tableReloc l hl).ray =
      Decomposition.copyRays N (tableIndex l r₀) (tableIndex l r₁) (tableIndex l r₂) s := by
  simp only [Decomposition.copyRays, List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **A list, read over its indices.** -/
theorem Decomposition.map_eq_ofFn {α β : Type} (L : List α) (F : α → β) :
    L.map F = List.ofFn fun s : Fin L.length => F L[s] := by
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp

/-- **A constellation given by lists is the constellation of their stars.** -/
theorem Decomposition.starsOf_eq {n : Nat} (f : Fin n → List (Term signature)) :
    starsOf f = RawConstellation.ofList (List.ofFn fun s => listStar (f s)) := by
  unfold starsOf List.finRange
  rw [List.map_ofFn]
  rfl

/-- **`ε_N` is given by lists**, one star per leaf. -/
theorem Decomposition.discardArrow_eq (N : Formula) :
    discardArrow N = starsOf (Decomposition.discardRays N 0) := by
  rw [Decomposition.starsOf_eq]
  unfold discardArrow
  rw [Decomposition.map_eq_ofFn]
  congr 2
  funext s
  rw [Decomposition.discardRays, listStar_singleton]

/-- **`δ_N` is given by lists**, one star per leaf. -/
theorem Decomposition.copyArrow_eq (N : Formula) :
    copyArrow N = starsOf (Decomposition.copyRays N 0 1 2) := by
  rw [Decomposition.starsOf_eq]
  unfold copyArrow
  rw [Decomposition.map_eq_ofFn]
  rfl

end Rays

/-! ## The cotensor of a family -/

section Cotensor

/-- **The cotensor's arrow of `Xᵢ^⊥ ⅋ parList (j :: l)`, star by star**: one wire per leaf of
`N = parList (i :: j :: l)`, `[+r₀([l])(x), −a(x)]` for the first factor and
`[+r₀(r :: π)(x), −b(π)(x)]` for the leaf `π` of the second. -/
def Decomposition.cotRays (N : Formula) (r₀ a b : Nat) (s : Fin N.leafRoutes.length) :
    List (Term signature) :=
  if s.val = 0 then
    [siteRay true (.address (r₀, N.leafRoutes[s])) X, siteRay false (.address (a, [])) X]
  else [siteRay true (.address (r₀, N.leafRoutes[s])) X,
    siteRay false (.address (b, N.leafRoutes[s].tail)) X]

/-- **`π₂`, star by star**: the first factor discarded, `[+r₀([l])(x)]`, and the wires
`[+r₀(r :: π)(x), −b(π)(x)]` of the second. -/
def Decomposition.tailRays (N : Formula) (r₀ b : Nat) (s : Fin N.leafRoutes.length) :
    List (Term signature) :=
  if s.val = 0 then [siteRay true (.address (r₀, N.leafRoutes[s])) X]
  else [siteRay true (.address (r₀, N.leafRoutes[s])) X,
    siteRay false (.address (b, N.leafRoutes[s].tail)) X]

/-- **Naming the cotensor's arrow** moves its roots by the table. -/
theorem Decomposition.cotRays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula) (r₀ a b : Nat)
    (s : Fin N.leafRoutes.length) :
    (Decomposition.cotRays N r₀ a b s).map (tableReloc l hl).ray =
      Decomposition.cotRays N (tableIndex l r₀) (tableIndex l a) (tableIndex l b) s := by
  unfold Decomposition.cotRays
  split <;> simp only [List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **Naming `π₂`** moves its roots by the table. -/
theorem Decomposition.tailRays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula) (r₀ b : Nat)
    (s : Fin N.leafRoutes.length) :
    (Decomposition.tailRays N r₀ b s).map (tableReloc l hl).ray =
      Decomposition.tailRays N (tableIndex l r₀) (tableIndex l b) s := by
  unfold Decomposition.tailRays
  split <;> simp only [List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **The leaf routes of `parList (i :: j :: l)`**: `[l]`, then those of `parList (j :: l)` under
`r`. -/
theorem Decomposition.leafRoutes_cons (i j : Nat) (l : List Nat) :
    (parList (i :: j :: l)).leafRoutes = [Branch.left] :: (parList (j :: l)).leafRoutes.map
      (List.cons .right) := rfl

/-- **`parList (i :: j :: l)` has one more leaf than `parList (j :: l)`.** -/
theorem Decomposition.length_cons (i j : Nat) (l : List Nat) :
    (parList (i :: j :: l)).leafRoutes.length = (parList (j :: l)).leafRoutes.length + 1 := by
  rw [Decomposition.leafRoutes_cons, List.length_cons, List.length_map]

/-- **A wire's star, as a list.** -/
theorem Decomposition.oneLinkStar (u v : SequentVertex) :
    oneLinkStar u v = listStar [siteRay true (.address u) X, siteRay false (.address v) X] := by
  rw [listStar_pair]
  rfl

/-- **The cotensor's arrow of `Xᵢ^⊥` and `parList (j :: l)`, at `a` and `b`,** is its wires, one
star per leaf, up to presentation. -/
theorem Decomposition.cotensor_equiv (i j : Nat) (l : List Nat) (a b : Nat) :
    (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (a, []) (b, [])
      (0, [])).PresentationEquivalent
        (starsOf (Decomposition.cotRays (parList (i :: j :: l)) 0 a b)) := by
  unfold tensorArrow
  rw [Formula.dual_dual, Formula.dual_dual]
  unfold etaWires
  rw [IsNegPar.wires_eq (.negAtom i), IsNegPar.wires_eq (isNegPar_parList (j :: l))]
  have key : ∀ (L : List (SequentVertex × SequentVertex)) (Φ : RawConstellation signature),
      oneLinkingVehicle L = Φ → (oneLinkingVehicle L).PresentationEquiv Φ :=
    fun L Φ e => e ▸ RawConstellation.PresentationEquiv.refl _
  refine ⟨(oneLinkingVehicle_append _ _).symm.trans (key _ _ ?_)⟩
  rw [Decomposition.starsOf_eq]
  unfold oneLinkingVehicle
  congr 1
  refine List.ext_getElem (by simp [Decomposition.length_cons, Formula.leafRoutes, Nat.add_comm])
    fun k h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  cases k with
  | zero =>
    simp [Decomposition.cotRays, Decomposition.oneLinkStar, child, Formula.leafRoutes,
      Decomposition.leafRoutes_cons]
  | succ k =>
    simp [Decomposition.cotRays, Decomposition.oneLinkStar, child, Formula.leafRoutes,
      Decomposition.leafRoutes_cons]

end Cotensor

/-! ## The links of the cuts, as maps of leaves to stars -/

section Indices

/-- **Equal constellations are `~ps`.** -/
theorem Decomposition.plainSite_of_eq {Φ Φ' : RawConstellation signature} (e : Φ = Φ') :
    PlainSiteEquivalent Φ Φ' := e ▸ PlainSiteEquivalent.refl _

/-- **A nonzero leaf of `parList (i :: j :: l)`, less one, is a leaf of `parList (j :: l)`.** -/
theorem Decomposition.pred_lt {i j : Nat} {l : List Nat} {n : Nat}
    (hn : n < (parList (i :: j :: l)).leafRoutes.length) (h0 : n ≠ 0) :
    n - 1 < (parList (j :: l)).leafRoutes.length := by
  rw [Decomposition.length_cons] at hn
  omega

/-- **`q ↦ q + 1`**, from the leaves of `parList (j :: l)` to those of `parList (i :: j :: l)`. -/
def Decomposition.succIdx (i j : Nat) (l : List Nat)
    (q : Fin (parList (j :: l)).leafRoutes.length) :
    Fin (parList (i :: j :: l)).leafRoutes.length :=
  ⟨q.val + 1, by rw [Decomposition.length_cons]; omega⟩

/-- **Its partial inverse.** -/
def Decomposition.predIdx (i j : Nat) (l : List Nat)
    (s : Fin (parList (i :: j :: l)).leafRoutes.length) :
    Option (Fin (parList (j :: l)).leafRoutes.length) :=
  if h : s.val = 0 then none else some ⟨s.val - 1, Decomposition.pred_lt s.isLt h⟩

/-- **The multi-link composite's condition `b s = some q ↔ a q = s`** (`wiredCut_multi`'s `_hab`),
for the cut at the second factor. -/
theorem Decomposition.predIdx_iff (i j : Nat) (l : List Nat)
    (s : Fin (parList (i :: j :: l)).leafRoutes.length)
    (q : Fin (parList (j :: l)).leafRoutes.length) :
    Decomposition.predIdx i j l s = some q ↔ Decomposition.succIdx i j l q = s := by
  unfold Decomposition.predIdx Decomposition.succIdx
  by_cases h : s.val = 0
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro e
    have := congrArg Fin.val e
    simp only at this
    omega
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      exact Fin.ext (by simp only; omega)
    · rintro rfl
      exact Fin.ext (by simp only; omega)

/-- **The first leaf has no predecessor.** -/
theorem Decomposition.predIdx_zero (i j : Nat) (l : List Nat)
    (s : Fin (parList (i :: j :: l)).leafRoutes.length) (h : s.val = 0) :
    Decomposition.predIdx i j l s = none := by
  unfold Decomposition.predIdx
  rw [dite_eq_left h]

/-- **`predIdx` undoes `succIdx`.** -/
theorem Decomposition.predIdx_succ (i j : Nat) (l : List Nat)
    (q : Fin (parList (j :: l)).leafRoutes.length) :
    Decomposition.predIdx i j l (Decomposition.succIdx i j l q) = some q :=
  (Decomposition.predIdx_iff i j l _ q).mpr rfl

/-- **A cut at a literal**: its one leaf goes to the star `k`. -/
def Decomposition.litIdx {m : Nat} (α : Nat) (k : Fin m)
    (_q : Fin (Formula.negAtom α).leafRoutes.length) : Fin m := k

/-- **Its partial inverse.** -/
def Decomposition.litPred {m : Nat} (α : Nat) (k : Fin m) (s : Fin m) :
    Option (Fin (Formula.negAtom α).leafRoutes.length) :=
  if s = k then some ⟨0, Nat.zero_lt_one⟩ else none

/-- **The multi-link composite's condition `b s = some q ↔ a q = s`** (`wiredCut_multi`'s `_hab`),
for a cut at a literal. -/
theorem Decomposition.litPred_iff {m : Nat} (α : Nat) (k s : Fin m)
    (q : Fin (Formula.negAtom α).leafRoutes.length) :
    Decomposition.litPred α k s = some q ↔ Decomposition.litIdx α k q = s := by
  unfold Decomposition.litPred Decomposition.litIdx
  have hq : q = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (by have := q.isLt; simp [Formula.leafRoutes] at this; omega)
  subst hq
  by_cases h : s = k
  · subst h; simp
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun e => h e.symm

end Indices

/-! ## Step 1: the representatives of the projections -/

section Projections

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A site ray with payload `x` has no variable but `x`.** -/
theorem Decomposition.varBound_X {b : Bool} {ℓ : StableSite} :
    ∀ y, (siteRay b ℓ X : Term signature).HasVar y → y < 1 :=
  UnaryComposites.varBound_one fun _ hx => hx.symm

/-- **`π₁ = ε ∘ ∂` for the family `i :: j :: l`, on representatives**: the cut at the second
factor, index `2`, `∂` at its roots and `ε` at `3`. The wire of the first factor is a bystander;
each wire `[+0(r :: π)(x), −2(π)(x)]` of the second is fused with `[+3(π)(x)]`, leaving
`[+0(r :: π)(x)]`. The result is `P_0`. -/
theorem Decomposition.repComp_head (i j : Nat) (l : List Nat) :
    PlainSiteEquivalent
      (repComp hMGU (parList (j :: l)) [] []
        [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i] []
        (discardArrow (parList (j :: l)))
        (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, []) (0, [])))
      (starsOf (Decomposition.rays (parList (i :: j :: l)) 0 1 0 X)) := by
  have K := isAdmissibleArrow_closed hMGU
  have hD := isNegPar_parList (j :: l)
  have hf : IsAdmissibleArrow
      (rootPlacement ([(Formula.par (.negAtom i) (parList (j :: l))).dual,
        .negAtom i] ++ parList (j :: l) :: []) 0)
      (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU _ _).over
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (parList (j :: l)).dual :: []) 0)
      (discardArrow (parList (j :: l))) :=
    (commParComonoid_copyArrow hMGU _ hD).2.1
  have ef : PlainSiteEquivalent (named (leftNames (parList (j :: l)) [] []
      [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i] [])
      (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, []) (0, [])))
      (starsOf (Decomposition.cotRays (parList (i :: j :: l)) 0 1 2)) := by
    rw [show leftNames (parList (j :: l)) [] []
        [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i] [] =
      [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i,
        parList (j :: l)].zipIdx from rfl,
      named_zipIdx (Γ' := [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i,
        parList (j :: l)]) (ClosedClass.isArrow hMGU K hf) rfl]
    exact PlainSiteEquivalent.of_equivalent (Decomposition.cotensor_equiv i j l 1 2)
  have eg : PlainSiteEquivalent (named (rightNames (parList (j :: l)) [] []
      [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i] [])
      (discardArrow (parList (j :: l))))
      (starsOf (Decomposition.discardRays (parList (j :: l)) 3)) := by
    have e := Decomposition.named_starsOf (Q := rightNames (parList (j :: l)) [] []
      [(Formula.par (.negAtom i) (parList (j :: l))).dual, .negAtom i] []) rfl (l := [3])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) .nil) hg
      (xs := Decomposition.discardRays (parList (j :: l)) 0)
      (by rw [Decomposition.discardArrow_eq]; exact PlainSiteEquivalent.refl _)
    simp only [Decomposition.discardRays_reloc] at e
    exact e
  have h := Decomposition.repComp_starsOf hMGU hD hf hg ef eg (Decomposition.succIdx i j l)
    (Decomposition.predIdx i j l)
    (Decomposition.predIdx_iff i j l) (fun _ => 1) (fun _ => 0)
    (fun q => by simp [Decomposition.cotRays, Decomposition.succIdx])
      (fun q => by simp [Decomposition.discardRays])
    (fun _ => X) (fun q => by
      simp [Decomposition.cotRays, Decomposition.succIdx, Decomposition.leafRoutes_cons, cutIdx])
    (fun q => by simp [Decomposition.discardRays, cutIdx]) (N := 1)
    (fun s r hr => by
      unfold Decomposition.cotRays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> exact Decomposition.varBound_X)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays
  by_cases h0 : s.val = 0
  · rw [Decomposition.predIdx_zero i j l s h0]
    simp [Decomposition.cotRays, Decomposition.rays, h0]
  · obtain ⟨q, rfl⟩ : ∃ q, Decomposition.succIdx i j l q = s :=
      ⟨⟨s.val - 1, Decomposition.pred_lt s.isLt h0⟩,
        Fin.ext (by simp [Decomposition.succIdx]; omega)⟩
    rw [Decomposition.predIdx_succ]
    simp [Decomposition.cotRays, Decomposition.rays, Decomposition.succIdx,
      Decomposition.discardRays]

/-- **`π₂ = ε ∘ ∂` for the family `i :: j :: l`, on representatives**: the cut at the literal
first factor, index `2`, `∂` at `0, 2, 1` and `ε` at `3`. The wire `[+0([l])(x), −2(x)]` of the
first factor is fused with `[+3(x)]`, leaving `[+0([l])(x)]`; the wires of the second factor are
bystanders, at `1`. -/
theorem Decomposition.repComp_tail (i j : Nat) (l : List Nat) :
    PlainSiteEquivalent
      (repComp hMGU (.negAtom i) [] [] [(Formula.par (.negAtom i) (parList (j :: l))).dual]
        [parList (j :: l)]
        (discardArrow (.negAtom i))
        (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, []) (0, [])))
      (starsOf (Decomposition.tailRays (parList (i :: j :: l)) 0 1)) := by
  have hf : IsAdmissibleArrow
      (rootPlacement ([(Formula.par (.negAtom i) (parList (j :: l))).dual]
        ++ .negAtom i :: [parList (j :: l)]) 0)
      (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU _ _).over
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.negAtom i).dual :: []) 0)
      (discardArrow (.negAtom i)) :=
    discardArrow_negAtom_isAdmissibleArrow i
  have ef := Decomposition.named_starsOf (Q := leftNames (.negAtom i) [] []
      [(Formula.par (.negAtom i) (parList (j :: l))).dual] [parList (j :: l)]) rfl
      (l := [0, 2, 1]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil))) hf
      (PlainSiteEquivalent.of_equivalent (Decomposition.cotensor_equiv i j l 1 2))
  simp only [Decomposition.cotRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.cotRays (parList (i :: j :: l)) 0 2 1)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames (.negAtom i) [] []
      [(Formula.par (.negAtom i) (parList (j :: l))).dual] [parList (j :: l)]) rfl (l := [3])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) .nil) hg
      (xs := Decomposition.discardRays (.negAtom i) 0)
      (by rw [Decomposition.discardArrow_eq]; exact PlainSiteEquivalent.refl _)
  simp only [Decomposition.discardRays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.discardRays (.negAtom i) 3)) at eg
  have h0 : 0 < (parList (i :: j :: l)).leafRoutes.length := by
    rw [Decomposition.length_cons]; omega
  have h := Decomposition.repComp_starsOf hMGU (.negAtom i) hf hg ef eg
    (Decomposition.litIdx i ⟨0, h0⟩)
    (Decomposition.litPred i ⟨0, h0⟩) (Decomposition.litPred_iff i ⟨0, h0⟩) (fun _ => 1)
      (fun _ => 0)
    (fun q => by simp [Decomposition.cotRays, Decomposition.litIdx])
      (fun q => by simp [Decomposition.discardRays])
    (fun _ => X)
    (fun q => by
      obtain ⟨q, hq⟩ := q
      obtain rfl : q = 0 := by simp [Formula.leafRoutes] at hq; omega
      rfl)
    (fun q => by simp [Decomposition.discardRays, cutIdx]) (N := 1)
    (fun s r hr => by
      unfold Decomposition.cotRays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> exact Decomposition.varBound_X)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays Decomposition.litPred
  by_cases h0' : s = ⟨0, h0⟩
  · subst h0'
    simp [Decomposition.cotRays, Decomposition.tailRays, Decomposition.discardRays]
  · have hs : s.val ≠ 0 := fun e => h0' (Fin.ext e)
    simp [h0', hs, Decomposition.cotRays, Decomposition.tailRays]

/-- **`famProj (j :: l) k ∘ π₂`, on representatives**: the cut at `parList (j :: l)`, index `2`,
`π₂` at `0, 2` and `P′_k` at `3, 1`, both admissible (`hR`, `hP`). Each wire
`[+0(r :: π)(x), −2(π)(x)]` of `π₂` is fused with the star of `π` in `P′_k`; the result is
`P_{k+1}`. -/
theorem Decomposition.repComp_succ (i j : Nat) (l : List Nat) (k δ : Nat)
    (hP : IsAdmissibleArrow (rootPlacement ([] ++ (parList (j :: l)).dual :: [.negAtom δ]) 0)
      (starsOf (Decomposition.rays (parList (j :: l)) 0 1 k X)))
    (hR : IsAdmissibleArrow
      (rootPlacement ([(Formula.par (.negAtom i) (parList (j :: l))).dual] ++
        parList (j :: l) :: []) 0) (starsOf (Decomposition.tailRays (parList (i :: j :: l)) 0 1))) :
    PlainSiteEquivalent
      (repComp hMGU (parList (j :: l)) [] [.negAtom δ]
        [(Formula.par (.negAtom i) (parList (j :: l))).dual] []
        (starsOf (Decomposition.rays (parList (j :: l)) 0 1 k X))
        (starsOf (Decomposition.tailRays (parList (i :: j :: l)) 0 1)))
      (starsOf (Decomposition.rays (parList (i :: j :: l)) 0 1 (k + 1) X)) := by
  have hD := isNegPar_parList (j :: l)
  have ef := Decomposition.named_starsOf (Q := leftNames (parList (j :: l)) [] [.negAtom δ]
      [(Formula.par (.negAtom i) (parList (j :: l))).dual] []) rfl (l := [0, 2])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        .nil)) hR (PlainSiteEquivalent.refl _)
  simp only [Decomposition.tailRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.tailRays (parList (i :: j :: l)) 0 2)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames (parList (j :: l)) [] [.negAtom δ]
      [(Formula.par (.negAtom i) (parList (j :: l))).dual] []) rfl (l := [3, 1])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        .nil)) hP (PlainSiteEquivalent.refl _)
  simp only [Decomposition.rays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.rays (parList (j :: l)) 3 1 k X)) at eg
  have h := Decomposition.repComp_starsOf hMGU hD hR hP ef eg (Decomposition.succIdx i j l)
    (Decomposition.predIdx i j l)
    (Decomposition.predIdx_iff i j l) (fun _ => 1) (fun _ => 0)
    (fun q => by simp [Decomposition.tailRays, Decomposition.succIdx])
      (fun q => by unfold Decomposition.rays; split <;> simp)
    (fun _ => X)
    (fun q => by simp [Decomposition.tailRays, Decomposition.succIdx, Decomposition.leafRoutes_cons,
      cutIdx])
    (fun q => by unfold Decomposition.rays; split <;> simp [cutIdx]) (N := 1)
    (fun s r hr => by
      unfold Decomposition.tailRays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · subst hr; exact Decomposition.varBound_X
      · rcases hr with rfl | rfl <;> exact Decomposition.varBound_X)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays
  by_cases h0 : s.val = 0
  · rw [Decomposition.predIdx_zero i j l s h0]
    simp [Decomposition.tailRays, Decomposition.rays, h0]
  · obtain ⟨q, rfl⟩ : ∃ q, Decomposition.succIdx i j l q = s :=
      ⟨⟨s.val - 1, Decomposition.pred_lt s.isLt h0⟩,
        Fin.ext (by simp [Decomposition.succIdx]; omega)⟩
    rw [Decomposition.predIdx_succ]
    unfold Decomposition.rays
    by_cases hq : q.val = k
    · simp [hq, Decomposition.tailRays, Decomposition.succIdx, subst_siteRay,
        UnaryComposites.subst_cutSubst_X]
    · simp [hq, Decomposition.tailRays, Decomposition.succIdx]

/-- **`P_k` at the singleton family is `h_x`.** -/
theorem Decomposition.rays_singleton (i : Nat) :
    starsOf (Decomposition.rays (parList [i]) 0 1 0 X) = typedArrow X := by
  rw [typedArrow_eq, Decomposition.starsOf_eq]
  rfl

/-- **Step 1: the representatives of the projections.** For the family `i :: l` and its leaf
`k`, `P_k`, the star `[+0(π_k)(x), −1(x)]` at the leaf `k` and the discards `[+0(π_s)(x)]` at the
others, over `(parList (i :: l))^⊥, X_{(i :: l)ₖ}^⊥` at the roots, is an admissible arrow, and
`famProj k` is its class. By induction on the family: the identity `h_x` on `[i]`, `π₁` at `0`, and
`famProj (j :: l) k ∘ π₂` at `k + 1`. -/
theorem famProj_eq_cls (i : Nat) (l : List Nat)
    (k : Fin (i :: l).length) :
    ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, .negAtom (i :: l)[k]] 0)
        (starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val X)),
      (famProj hMGU i l k).1 = (isAdmissibleArrow_closed hMGU).laws.cls h := by
  have K := isAdmissibleArrow_closed hMGU
  induction l generalizing i with
  | nil =>
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = 0 := by simp at hk; omega
    have h := typedArrow_isAdmissibleArrow (inM_X i)
    rw [← Decomposition.rays_singleton] at h
    refine ⟨h, ?_⟩
    show (admStar hMGU).idt (Formula.negAtom i) = _
    rw [← typedClass_X]
    exact K.laws.cls_eq _ _ (Decomposition.plainSite_of_eq (Decomposition.rays_singleton i).symm)
  | cons j l ih =>
    have hD := isNegPar_parList (j :: l)
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
      have hf : IsAdmissibleArrow
          (rootPlacement ([(Formula.par (.negAtom i) (parList (j :: l))).dual,
            .negAtom i] ++ parList (j :: l) :: []) 0)
          (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, [])
            (0, [])) :=
        (rootCotensor_isCotensor hMGU _ _).over
      have hg : IsAdmissibleArrow (rootPlacement ([] ++ (parList (j :: l)).dual :: []) 0)
          (discardArrow (parList (j :: l))) :=
        (commParComonoid_copyArrow hMGU _ hD).2.1
      have hc := repComp_mem hMGU K hg hf
      have e := Decomposition.repComp_head hMGU i j l
      exact ⟨(IsAdmissibleArrow.congr e).mp hc,
        (homComp_cls hMGU (K := K) (parList (j :: l)) hg hf).trans (K.laws.cls_eq _ _ e)⟩
    | succ k =>
      obtain ⟨hP, eP⟩ := ih j ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hf : IsAdmissibleArrow
          (rootPlacement ([(Formula.par (.negAtom i) (parList (j :: l))).dual]
            ++ .negAtom i :: [parList (j :: l)]) 0)
          (tensorArrow (Formula.negAtom i).dual (parList (j :: l)).dual (1, []) (2, [])
            (0, [])) :=
        (rootCotensor_isCotensor hMGU _ _).over
      have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.negAtom i).dual :: []) 0)
          (discardArrow (.negAtom i)) :=
        discardArrow_negAtom_isAdmissibleArrow i
      have eT := Decomposition.repComp_tail hMGU i j l
      have hR := (IsAdmissibleArrow.congr eT).mp (repComp_mem hMGU K hg hf)
      have eS := Decomposition.repComp_succ hMGU i j l k
        (j :: l)[(⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin (j :: l).length)] hP hR
      have hc := repComp_mem hMGU K (A := parList (j :: l)) (Ψ₁ := [])
        (Ψ₂ := [.negAtom (j :: l)[(⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin (j :: l).length)]])
        (Δ₁ := [(Formula.par (.negAtom i) (parList (j :: l))).dual]) (Δ₂ := []) hP hR
      refine ⟨(IsAdmissibleArrow.congr eS).mp hc, ?_⟩
      have eTail : (famTail hMGU i j l).1 = K.laws.cls hR :=
        (homComp_cls hMGU (K := K) (.negAtom i) hg hf).trans (K.laws.cls_eq _ _ eT)
      show (admStar hMGU).ucomp (famProj hMGU j l ⟨k, _⟩).1 (famTail hMGU i j l).1 = _
      rw [eP, eTail]
      exact (homComp_cls hMGU (K := K) (parList (j :: l)) hP hR).trans (K.laws.cls_eq _ _ eS)

end Projections

/-! ## Step 2: the representatives of `F(t) ∘ π_j` -/

section Typed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A family has as many leaves as indices.** -/
theorem Decomposition.leafRoutes_length : ∀ (i : Nat) (l : List Nat),
    (parList (i :: l)).leafRoutes.length = (i :: l).length
  | _, [] => rfl
  | i, j :: l => by rw [Decomposition.length_cons, Decomposition.leafRoutes_length j l]; rfl

/-- **`h_t`'s rays, as a star of a constellation over the one leaf of `X_δ^⊥`.** -/
def Decomposition.typedRays (δ r₀ r₁ : Nat) (t : Term signature)
    (_q : Fin (Formula.negAtom δ).leafRoutes.length) : List (Term signature) :=
  [siteRay true (.address (r₀, [])) X, siteRay false (.address (r₁, [])) t]

/-- **`h_t` is given by lists.** -/
theorem Decomposition.typedArrow_eq_starsOf (δ : Nat) (t : Term signature) :
    typedArrow t = starsOf (Decomposition.typedRays δ 0 1 t) := by
  rw [typedArrow_eq, Decomposition.starsOf_eq]
  rfl

/-- **Naming `h_t`** moves its roots by the table. -/
theorem Decomposition.typedRays_reloc {l : List Nat} {hl : l.Nodup} (δ r₀ r₁ : Nat)
    (t : Term signature) (q : Fin (Formula.negAtom δ).leafRoutes.length) :
    (Decomposition.typedRays δ r₀ r₁ t q).map (tableReloc l hl).ray =
      Decomposition.typedRays δ (tableIndex l r₀) (tableIndex l r₁) t q := by
  simp only [Decomposition.typedRays, List.map_cons, List.map_nil, Decomposition.tableReloc_ray]

/-- **`h_t ∘ P_j = Q_{j,t}`, on representatives**, for `t ∈ M(δ, γ)`: the cut at the literal
`X_δ^⊥`, index `2`, `P_j` at `0, 2` and `h_t` at `3, 1`. The star `j` is fused with
`[+3(x), −1(t)]`; `t` is unary, so `t[σ] = t`. -/
theorem Decomposition.repComp_typed (N : Formula) {j : Nat}
    (hj : j < N.leafRoutes.length) (δ γ : Nat) {t : Term signature} (ht : InM δ γ t)
    (hP : IsAdmissibleArrow (rootPlacement ([N.dual] ++ Formula.negAtom δ :: []) 0)
      (starsOf (Decomposition.rays N 0 1 j X))) :
    PlainSiteEquivalent
      (repComp hMGU (.negAtom δ) [] [.negAtom γ] [N.dual] [] (typedArrow t)
        (starsOf (Decomposition.rays N 0 1 j X)))
      (starsOf (Decomposition.rays N 0 1 j t)) := by
  have hT : IsAdmissibleArrow
      (rootPlacement ([] ++ (Formula.negAtom δ).dual :: [.negAtom γ]) 0) (typedArrow t) :=
    typedArrow_isAdmissibleArrow ht
  have ef := Decomposition.named_starsOf (Q := leftNames (.negAtom δ) [] [.negAtom γ] [N.dual] [])
    rfl
      (l := [0, 2]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil)) hP (PlainSiteEquivalent.refl _)
  simp only [Decomposition.rays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.rays N 0 2 j X)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames (.negAtom δ) [] [.negAtom γ] [N.dual] [])
    rfl
      (l := [3, 1]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil)) hT
      (xs := Decomposition.typedRays δ 0 1 t)
      (by rw [← Decomposition.typedArrow_eq_starsOf]; exact PlainSiteEquivalent.refl _)
  simp only [Decomposition.typedRays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.typedRays δ 3 1 t)) at eg
  have h := Decomposition.repComp_starsOf hMGU (.negAtom δ) hP hT ef eg
    (Decomposition.litIdx δ ⟨j, hj⟩)
    (Decomposition.litPred δ ⟨j, hj⟩) (Decomposition.litPred_iff δ ⟨j, hj⟩) (fun _ => 1)
      (fun _ => 0)
    (fun q => by simp [Decomposition.rays, Decomposition.litIdx])
      (fun q => by simp [Decomposition.typedRays])
    (fun _ => X)
    (fun q => by
      obtain ⟨q, hq⟩ := q
      obtain rfl : q = 0 := by simp [Formula.leafRoutes] at hq; omega
      simp [Decomposition.rays, Decomposition.litIdx, cutIdx]; rfl)
    (fun q => by
      obtain ⟨q, hq⟩ := q
      obtain rfl : q = 0 := by simp [Formula.leafRoutes] at hq; omega
      rfl) (N := 1)
    (fun s r hr => by
      unfold Decomposition.rays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl <;> exact Decomposition.varBound_X
      · subst hr; exact Decomposition.varBound_X)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays Decomposition.litPred
  by_cases hs : s = ⟨j, hj⟩
  · subst hs
    simp [Decomposition.rays, Decomposition.typedRays, subst_siteRay,
      UnaryComposites.subst_cutSubst_X_of_unary ht.isUnary.2]
  · have hs' : s.val ≠ j := fun e => hs (Fin.ext e)
    simp [hs, hs', Decomposition.rays]

/-- **Step 2: the representatives of `F(t) ∘ π_j`.** `decompF (j, t)` is the class of `Q_{j,t}`,
`P_j` with the output payload `t`, which is admissible. -/
theorem decompF_eq_cls (i : Nat) (l : List Nat) (γ : Nat)
    (p : Σ j : Fin (i :: l).length, {t : Term signature // InM (i :: l)[j] γ t}) :
    ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
        (starsOf (Decomposition.rays (parList (i :: l)) 0 1 p.1.val p.2.1)),
      (decompF hMGU i l γ p).1 = (isAdmissibleArrow_closed hMGU).laws.cls h := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := p
  obtain ⟨hP, eP⟩ := famProj_eq_cls hMGU i l ⟨j, hj⟩
  have hj' : j < (parList (i :: l)).leafRoutes.length := by
    rw [Decomposition.leafRoutes_length]; exact hj
  have hT : IsAdmissibleArrow
      (rootPlacement ([] ++ (Formula.negAtom (i :: l)[(⟨j, hj⟩ : Fin _)]).dual
        :: [.negAtom γ]) 0) (typedArrow t) := typedArrow_isAdmissibleArrow ht
  have e := Decomposition.repComp_typed hMGU (parList (i :: l)) hj' (i :: l)[(⟨j, hj⟩ : Fin _)] γ
    ht hP
  have hc := repComp_mem hMGU K (A := .negAtom (i :: l)[(⟨j, hj⟩ : Fin _)]) (Ψ₁ := [])
    (Ψ₂ := [.negAtom γ]) (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := []) hT hP
  refine ⟨(IsAdmissibleArrow.congr e).mp hc, ?_⟩
  show (admStar hMGU).ucomp (typedClass hMGU ht) (famProj hMGU i l ⟨j, hj⟩).1 = _
  rw [eP]
  exact (homComp_cls hMGU (K := K) _ hT hP).trans (K.laws.cls_eq _ _ e)

end Typed

/-! ## Step 3: `decompF` is injective -/

section Injective

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The output ray of `Q_{k,t}`** is in the star `k` only, with the payload `t`. -/
theorem Decomposition.rays_mem_out {N : Formula} {r₀ r₁ k : Nat} {t u : Term signature}
    {s : Fin N.leafRoutes.length} {π : List Branch}
    (h : siteRay false (.address (r₁, π)) u ∈ Decomposition.rays N r₀ r₁ k t s) :
    s.val = k ∧ u = t := by
  unfold Decomposition.rays at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with h | h
    · exact absurd (siteRay_inj h).1 (by decide)
    · rename_i hk
      exact ⟨hk, (siteRay_inj h).2.2⟩
  · exact absurd (siteRay_inj h).1 (by decide)

/-- **An input ray of `Q_{k,t}`** is at the route of its star, with the payload `x`. -/
theorem Decomposition.rays_mem_in {N : Formula} {r₀ r₁ k : Nat} {t u : Term signature}
    {s : Fin N.leafRoutes.length} {π : List Branch}
    (h : siteRay true (.address (r₀, π)) u ∈ Decomposition.rays N r₀ r₁ k t s) :
    π = N.leafRoutes[s] ∧ u = X := by
  unfold Decomposition.rays at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with h | h
    · obtain ⟨-, h₁, h₂⟩ := siteRay_inj h
      exact ⟨(Prod.mk.inj (StableSite.address.inj h₁)).2, h₂⟩
    · exact absurd (siteRay_inj h).1 (by decide)
  · obtain ⟨-, h₁, h₂⟩ := siteRay_inj h
    exact ⟨(Prod.mk.inj (StableSite.address.inj h₁)).2, h₂⟩

/-- **Distinct leaves have distinct routes.** -/
theorem Decomposition.route_inj {N : Formula} {s s' : Fin N.leafRoutes.length}
    (h : N.leafRoutes[s] = N.leafRoutes[s']) : s = s' :=
  Fin.ext (ReusableObjects.route_index_inj
    (List.getElem?_eq_getElem s.isLt) (h ▸ List.getElem?_eq_getElem s'.isLt))

/-- **`Q_{j,t} ~ps Q_{j′,t′}` gives `j = j′` and `t = t′`**, for a unary `t`: the star `j` holds the
output leaf and the input leaf `j`; its image holds the output leaf, so it is the star `j′`, and
holds the input leaf `j`, so `j = j′`; one permutation of the variables carries `x` to `x` and `t`
to `t′`, so `t = t′`. Site rays are matched exactly under `~ps` (only plain rays up to their site),
so the routes separate the input positions; `j = j′` does not use `IsUnary t`, and holds for every
`t`, ground terms included. -/
theorem Decomposition.rays_inj {N : Formula} {j j' : Nat} (hj : j < N.leafRoutes.length)
    {t t' : Term signature} (ht : IsUnary t)
    (h : PlainSiteEquivalent (starsOf (Decomposition.rays N 0 1 j t))
      (starsOf (Decomposition.rays N 0 1 j' t'))) :
    j = j' ∧ t = t' := by
  obtain ⟨β, hβ⟩ := Decomposition.plainSite_starsOf h
  obtain ⟨ν, -, hν⟩ := hβ ⟨j, hj⟩
  have m₁ : siteRay false (.address (1, [])) t ∈ Decomposition.rays N 0 1 j t ⟨j, hj⟩ := by
    simp [Decomposition.rays]
  obtain ⟨r₁, hr₁, hs₁⟩ := hν _ m₁
  rw [rename_siteRay] at hs₁
  rw [UnaryComposites.sameRay_siteRay hs₁] at hr₁
  obtain ⟨hβj, et⟩ := Decomposition.rays_mem_out hr₁
  have m₀ : siteRay true (.address (0, N.leafRoutes[(⟨j, hj⟩ : Fin _)])) X ∈
      Decomposition.rays N 0 1 j t ⟨j, hj⟩ := by simp [Decomposition.rays]
  obtain ⟨r₀, hr₀, hs₀⟩ := hν _ m₀
  rw [rename_siteRay] at hs₀
  rw [UnaryComposites.sameRay_siteRay hs₀] at hr₀
  obtain ⟨hπ, hX⟩ := Decomposition.rays_mem_in hr₀
  have hjj := congrArg Fin.val (Decomposition.route_inj hπ)
  simp only at hjj
  have hν0 : ν.forward 0 = 0 := by
    have : (Term.var (ν.forward 0) : Term signature) = Term.var 0 := hX
    injection this
  refine ⟨hjj.trans hβj, ?_⟩
  rw [← et, rename_of_isUnary hν0 ht]

/-- **Step 3: `decompF` is injective.** Equal classes are `~ps` (`cls_eq_iff`), and
`Decomposition.rays_inj` reads `j` and `t` off `Q_{j,t}`: the input position `j` from the route of
the input ray of the star that holds the output ray, whatever `t` is, ground terms included; and
`t` from the output payload, up to a renaming that fixes `x`. -/
theorem decompF_injective (i : Nat) (l : List Nat) (γ : Nat) :
    Function.Injective (decompF hMGU i l γ) := by
  have K := isAdmissibleArrow_closed hMGU
  intro p p' e
  obtain ⟨h, eh⟩ := decompF_eq_cls hMGU i l γ p
  obtain ⟨h', eh'⟩ := decompF_eq_cls hMGU i l γ p'
  have e' := (K.laws.cls_eq_iff h h').mp (eh.symm.trans ((congrArg Subtype.val e).trans eh'))
  obtain ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := p
  obtain ⟨⟨j', hj'⟩, ⟨t', ht'⟩⟩ := p'
  have hjl : j < (parList (i :: l)).leafRoutes.length := by
    rw [Decomposition.leafRoutes_length]; exact hj
  obtain ⟨rfl, rfl⟩ := Decomposition.rays_inj hjl ht.isUnary e'
  rfl

end Injective

/-! ## Step 4: the shape of a comonoid morphism `famObj (i :: l) → Y_γ` -/

section Shape

/-- **The leaves of `N^⊥ ⊢ X_γ^⊥` at the roots.** -/
theorem Decomposition.sites {N : Formula} {γ : Nat} {ℓ : StableSite} :
    placedSites (rootPlacement [N.dual, .negAtom γ] 0) ℓ ↔
      (∃ π ∈ N.leafRoutes, ℓ = .address (0, π)) ∨ ℓ = .address (1, []) := by
  show placedSites [(N.dual, (0, [])), (.negAtom γ, (1, []))] ℓ ↔ _
  rw [placedSites_cons, placedSites_cons]
  simp only [sitesUnion, ReusableObjects.formulaSites_root,
    Formula.leafRoutes_dual]
  constructor
  · rintro (h | ⟨π, hπ, rfl⟩ | ⟨c, hc, -⟩)
    · exact .inl h
    · obtain rfl : π = [] := List.mem_singleton.mp hπ
      exact .inr rfl
    · cases hc
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inl ⟨[], List.mem_singleton.mpr rfl, h⟩)

/-- **The members' sign at an input leaf**: positive, the leaves of `N^⊥` being atoms. -/
theorem Decomposition.sign_in {N : Formula} (hN : IsNegPar N) (γ : Nat) {π : List Branch}
    (hπ : π ∈ N.leafRoutes) :
    placedSign (rootPlacement [N.dual, .negAtom γ] 0) (.address (0, π)) = true := by
  have hΘ := rootPlacement_apart [N.dual, .negAtom γ] 0
  have hπ' : π ∈ N.dual.leafRoutes := by rw [Formula.leafRoutes_dual]; exact hπ
  have h0 := placedSign_eq_leafSign hΘ (c := (N.dual, (0, []))) List.mem_cons_self
    (formulaSites_of_route N.dual (0, []) hπ')
  have l0 := leafSign_route N.dual (0, []) hπ'
  simp only [List.nil_append] at h0 l0
  rw [h0, l0, hN.dual_route_positive hπ]
  rfl

/-- **The members' sign at the output leaf**: negative. -/
theorem Decomposition.sign_out (N : Formula) (γ : Nat) :
    placedSign (rootPlacement [N.dual, .negAtom γ] 0) (.address (1, [])) = false := by
  have hΘ := rootPlacement_apart [N.dual, .negAtom γ] 0
  have hπ : ([] : List Branch) ∈ (Formula.negAtom γ).leafRoutes :=
    List.mem_singleton.mpr rfl
  have h1 := placedSign_eq_leafSign hΘ (c := (.negAtom γ, (1, [])))
    (List.mem_cons_of_mem _ List.mem_cons_self) (formulaSites_of_route _ (1, []) hπ)
  have l1 := leafSign_route (Formula.negAtom γ) (1, []) hπ
  simp only [List.nil_append] at h1 l1
  rw [h1, l1]
  rfl

/-- **Every admissible arrow of `N^⊥ ⊢ X_γ^⊥` is given by lists, one per input leaf** (Lemma S,
E1's `negParArrow_shape`, for a negative `⅋`-product `N`): up to presentation, the star of the
input leaf `s` is the list `zs s`, which holds a ray `+0(π_s)(y)`. Each star holds exactly one input
leaf and each input leaf is held by exactly one star, so the stars, listed by their input leaves,
are all the stars once each (`presentationEquiv_ofList`). -/
theorem Decomposition.exists_starsOf {N : Formula} (hN : IsNegPar N) {γ : Nat}
    {φ : RawConstellation signature}
    (h : IsAdmissibleArrow (rootPlacement [N.dual, .negAtom γ] 0) φ) :
    ∃ zs : Fin N.leafRoutes.length → List (Term signature),
      φ.PresentationEquivalent (starsOf zs) ∧
      ∀ s, ∃ (p : Nat) (y : Term signature),
        (zs s)[p]? = some (siteRay true (.address (0, N.leafRoutes[s])) y) := by
  obtain ⟨h1, h2, -, -, -⟩ := negParArrow_shape (N := N) (a := (0, []))
    (Θ := [(.negAtom γ, (1, []))])
    hN (fun c hc => by rw [List.mem_singleton.mp hc]; exact .negAtom γ) h
  have hroute : ∀ s : Fin N.leafRoutes.length, N.leafRoutes[s] ∈ N.dual.leafRoutes :=
    fun s => by rw [Formula.leafRoutes_dual]; exact List.getElem_mem _
  have hfs : ∀ s : Fin N.leafRoutes.length,
      formulaSites N.dual (0, []) (.address (0, N.leafRoutes[s])) := fun s =>
    formulaSites_of_route N.dual (0, []) (hroute s)
  have hsite : ∀ s : Fin N.leafRoutes.length,
      placedSites (rootPlacement [N.dual, .negAtom γ] 0) (.address (0, N.leafRoutes[s])) :=
    fun s => ⟨_, List.mem_cons_self, hfs s⟩
  have hex := fun s => h2 _ (hsite s)
  let k : Fin N.leafRoutes.length → Nat := fun s => Classical.choose (hex s)
  have hk : ∀ s, HoldsSite φ (placedSign (rootPlacement [N.dual, .negAtom γ] 0)) (k s)
      (.address (0, N.leafRoutes[s])) := fun s => (Classical.choose_spec (hex s)).1
  have huniq : ∀ s k', HoldsSite φ (placedSign (rootPlacement [N.dual, .negAtom γ] 0)) k'
      (.address (0, N.leafRoutes[s])) → k' = k s :=
    fun s => (Classical.choose_spec (hex s)).2
  let occ : Fin N.leafRoutes.length → φ.Occurrence := fun s =>
    ⟨k s, holds_isSome (hk s)⟩
  have hinj : ∀ s s', occ s = occ s' → s = s' := by
    intro s s' e
    have e' : k s = k s' := congrArg Subtype.val e
    obtain ⟨x, -, -, hx⟩ := h1 (k s) (holds_isSome (hk s))
    have a₁ := hx _ (hfs s) (hk s)
    have a₂ := hx _ (hfs s') (e' ▸ hk s')
    have := (Prod.mk.inj (StableSite.address.inj (a₁.trans a₂.symm))).2
    exact Decomposition.route_inj this
  have hsurj : ∀ o : φ.Occurrence, ∃ s, occ s = o := by
    intro o
    obtain ⟨x, hx, hox, -⟩ := h1 o.val o.property
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route N.dual (0, [])).mp hx
    rw [Formula.leafRoutes_dual] at hπ
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hπ
    exact ⟨⟨q, hq⟩, Subtype.ext (huniq ⟨q, hq⟩ o.val hox).symm⟩
  let os := (List.finRange N.leafRoutes.length).map occ
  have hnodup : os.Nodup :=
    (List.nodup_finRange _).map occ (fun a b hab e => hab (hinj a b e))
  have hall : ∀ o, o ∈ os := fun o => by
    obtain ⟨s, hs⟩ := hsurj o
    exact List.mem_map.mpr ⟨s, List.mem_finRange s, hs⟩
  refine ⟨fun s => List.ofFn (φ.starAt (occ s)).2, ?_, fun s => ?_⟩
  · have e := presentationEquiv_ofList φ os hnodup hall
    have eq : RawConstellation.ofList (os.map φ.starAt) =
        starsOf fun s => List.ofFn (φ.starAt (occ s)).2 := by
      unfold starsOf
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun s _ => (listStar_ofFn _).symm
    exact ⟨eq ▸ e⟩
  · obtain ⟨p, y, hp⟩ := hk s
    have hsg : placedSign (rootPlacement [N.dual, .negAtom γ] 0)
        (.address (0, N.leafRoutes[s])) = true := Decomposition.sign_in hN γ (List.getElem_mem _)
    rw [hsg] at hp
    refine ⟨p, y, ?_⟩
    have eo : φ (k s) = some (φ.starAt (occ s)) := Option.eq_some_of_isSome _
    unfold RawConstellation.rayRef at hp
    rw [eo] at hp
    rw [List.getElem?_ofFn]
    exact hp

end Shape

/-! ### (M2): the normal form `Q_{j₀,q}` -/

section Counit

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Constellations of stars given by lists, star by star variants**, are equivalent
presentations. -/
theorem Decomposition.starsOf_equiv {n : Nat} {f g : Fin n → List (Term signature)}
    (h : ∀ s, (listStar (f s)).Variant (listStar (g s))) :
    (starsOf f).PresentationEquivalent (starsOf g) := by
  rw [Decomposition.starsOf_eq, Decomposition.starsOf_eq]
  exact ReusableObjects.ofList_equivalent (by simp) fun i hi => by
    simp only [List.getElem_ofFn]
    exact h _

/-- **`[+0(π)(y)]` is a variant of `[+0(π)(x)]`** for a variable `y`. -/
theorem Decomposition.variant_one (a : Nat) (π : List Branch) :
    (listStar [siteRay true (.address (0, π)) (.var a)]).Variant
      (listStar [siteRay true (.address (0, π)) X]) := by
  refine ⟨IndexBijection.identity _, UnaryComposites.swapZero a, fun k => ?_⟩
  match k with
  | ⟨0, _⟩ =>
      show Term.rename (UnaryComposites.swapFn a) (siteRay true (.address (0, π)) (.var a)) =
        siteRay true (.address (0, π)) X
      rw [rename_siteRay]
      show siteRay true _ (.var (UnaryComposites.swapFn a a)) = _
      unfold UnaryComposites.swapFn
      rw [ite_eq_left rfl]
      rfl

/-- **`[+0(π)(y), −1(q)]` is a variant of `[+0(π)(x), −1(q′)]`**, `q′` the renaming of `q` by
the transposition of `y` and `x` (`UnaryComposites.listStar_two_variant`, at the leaf `π`). -/
theorem Decomposition.variant_two (a : Nat) (π : List Branch) (q : Term signature) :
    (listStar [siteRay true (.address (0, π)) (.var a),
      siteRay false (.address (1, [])) q]).Variant
      (listStar [siteRay true (.address (0, π)) X,
        siteRay false (.address (1, []))
          (Term.rename (UnaryComposites.swapZero a).forward q)]) := by
  refine ⟨IndexBijection.identity _, UnaryComposites.swapZero a, fun k => ?_⟩
  match k with
  | ⟨0, _⟩ =>
      show Term.rename (UnaryComposites.swapFn a) (siteRay true (.address (0, π)) (.var a)) =
        siteRay true (.address (0, π)) X
      rw [rename_siteRay]
      show siteRay true _ (.var (UnaryComposites.swapFn a a)) = _
      unfold UnaryComposites.swapFn
      rw [ite_eq_left rfl]
      rfl
  | ⟨1, _⟩ => exact rename_siteRay _ _ _ _

/-- **`ε_γ ∘ [zs]`, on representatives**: the cut at the literal output, index `1`, `[zs]` at its
roots and `ε_γ` at `2`. The star `s₀` of the output leaf loses its output ray. -/
theorem Decomposition.repComp_discard_starsOf {N : Formula}
    {γ : Nat} {zs : Fin N.leafRoutes.length → List (Term signature)}
    (hZ : IsAdmissibleArrow (rootPlacement ([N.dual] ++ Formula.negAtom γ :: []) 0)
      (starsOf zs))
    {s₀ : Fin N.leafRoutes.length} {c₀ : Nat} (hc₀ : c₀ < (zs s₀).length)
    {q : Term signature} (hq : (zs s₀)[c₀] = siteRay false (.address (1, [])) q) :
    PlainSiteEquivalent
      (repComp hMGU (.negAtom γ) [] [] [N.dual] []
        (discardArrow (.negAtom γ)) (starsOf zs))
      (starsOf fun s => if s = s₀ then (zs s₀).eraseIdx c₀ else zs s) := by
  have K := isAdmissibleArrow_closed hMGU
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.negAtom γ).dual :: []) 0)
      (discardArrow (.negAtom γ)) :=
    discardArrow_negAtom_isAdmissibleArrow γ
  have ef : PlainSiteEquivalent
      (named (leftNames (.negAtom γ) [] [] [N.dual] []) (starsOf zs)) (starsOf zs) := by
    rw [show leftNames (.negAtom γ) [] [] [N.dual] [] = [N.dual, .negAtom γ].zipIdx from rfl,
      named_zipIdx (Γ' := [N.dual, .negAtom γ]) (ClosedClass.isArrow hMGU K hZ) rfl]
    exact PlainSiteEquivalent.refl _
  have eg := Decomposition.named_starsOf (Q := rightNames (.negAtom γ) [] [] [N.dual] []) rfl
    (l := [2]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) .nil) hg
    (xs := Decomposition.discardRays (.negAtom γ) 0)
    (by rw [Decomposition.discardArrow_eq]; exact PlainSiteEquivalent.refl _)
  simp only [Decomposition.discardRays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.discardRays (.negAtom γ) 2)) at eg
  obtain ⟨M, hM⟩ := UnaryComposites.exists_varBound (List.ofFn zs).flatten
  have h := Decomposition.repComp_starsOf hMGU (.negAtom γ) hZ hg ef eg (Decomposition.litIdx γ s₀)
    (Decomposition.litPred γ s₀) (Decomposition.litPred_iff γ s₀) (fun _ => c₀) (fun _ => 0)
      (fun _ => hc₀)
    (fun _ => by simp [Decomposition.discardRays]) (fun _ => q)
    (fun q' => by
      obtain ⟨q', hq'⟩ := q'
      obtain rfl : q' = 0 := by simp [Formula.leafRoutes] at hq'; omega
      exact hq)
    (fun q' => by
      obtain ⟨q', hq'⟩ := q'
      obtain rfl : q' = 0 := by simp [Formula.leafRoutes] at hq'; omega
      rfl) (N := M)
    (fun s r hr => hM r (List.mem_flatten.mpr ⟨zs s, List.mem_ofFn.mpr ⟨s, rfl⟩, hr⟩))
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays Decomposition.litPred
  by_cases hs : s = s₀
  · subst hs
    simp [Decomposition.discardRays]
  · simp [hs]

/-- **(M2) normalises an arrow given by lists**: if `ε_γ ∘ [zs] ~ps ε_N`, then `[zs]` is `Q_{j₀,q′}`
up to presentation, for a plain `q′`. Star by star, `ε_γ ∘ [zs]` and `ε_N` have one length, one ray:
every star but the holder `j₀` of the output leaf is its input ray alone, so it has no plain ray,
and the holder is its input ray and its output ray. Each input payload is matched with `x` by a
renaming, so it is a variable, renamed to `x` star by star. -/
theorem Decomposition.normal_of_presEps {N : Formula} (hN : IsNegPar N)
    {γ : Nat} {zs : Fin N.leafRoutes.length → List (Term signature)}
    (hZ : IsAdmissibleArrow (rootPlacement [N.dual, .negAtom γ] 0) (starsOf zs))
    (hin : ∀ s, ∃ (p : Nat) (y : Term signature),
      (zs s)[p]? = some (siteRay true (.address (0, N.leafRoutes[s])) y))
    (hε : PlainSiteEquivalent
      (repComp hMGU (.negAtom γ) [] [] [N.dual] []
        (discardArrow (.negAtom γ)) (starsOf zs))
      (discardArrow N)) :
    ∃ (j₀ : Fin N.leafRoutes.length) (q' : Term signature), PlainTerm q' ∧
      (starsOf zs).PresentationEquivalent (starsOf (Decomposition.rays N 0 1 j₀.val q')) := by
  -- the holder of the output leaf
  obtain ⟨-, h2, -, -, -⟩ := negParArrow_shape (N := N) (a := (0, []))
    (Θ := [(.negAtom γ, (1, []))])
    hN (fun c hc => by rw [List.mem_singleton.mp hc]; exact .negAtom γ) hZ
  obtain ⟨k, ⟨c₀, q, hkq⟩, -⟩ := h2 (.address (1, []))
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hsg : placedSign ((N.dual, ((0 : Nat), ([] : List Branch))) ::
      [(.negAtom γ, (1, []))]) (.address (1, [])) = false := Decomposition.sign_out N γ
  rw [hsg] at hkq
  have hqp : PlainTerm q := (hZ.arrow.mem.1.2.rayRef_siteRay hkq).1
  obtain ⟨hk, hq₀⟩ := Decomposition.rayRef_starsOf_eq_some.mp hkq
  obtain ⟨hc₀, hq⟩ := List.getElem?_eq_some_iff.mp hq₀
  -- `ε_γ ∘ [zs]` against `ε_N`
  have e := (Decomposition.repComp_discard_starsOf hMGU hZ hc₀ hq).symm.trans
    (hε.trans (Decomposition.plainSite_of_eq (Decomposition.discardArrow_eq N)))
  obtain ⟨β, hβ⟩ := Decomposition.plainSite_starsOf e
  -- the input ray is not the output ray
  have hne : ∀ {p : Nat} {y : Term signature},
      (zs ⟨k, hk⟩)[p]? =
          some (siteRay true (.address (0, N.leafRoutes[(⟨k, hk⟩ : Fin _)])) y) →
        p ≠ c₀ := by
    intro p y hp hpc
    subst hpc
    rw [hq₀] at hp
    exact absurd (siteRay_inj (Option.some.inj hp)).1 (by decide)
  -- the input payloads are variables
  have hvar : ∀ (s : Fin N.leafRoutes.length) (p : Nat) (y : Term signature),
      (zs s)[p]? = some (siteRay true (.address (0, N.leafRoutes[s])) y) →
        ∃ a, y = .var a := by
    intro s p y hp
    obtain ⟨ν, -, hν⟩ := hβ s
    have hmem : siteRay true (.address (0, N.leafRoutes[s])) y ∈
        (if s = ⟨k, hk⟩ then (zs ⟨k, hk⟩).eraseIdx c₀ else zs s) := by
      by_cases hs : s = ⟨k, hk⟩
      · subst hs
        rw [ite_eq_left rfl]
        obtain ⟨hp', e'⟩ := List.getElem?_eq_some_iff.mp hp
        exact List.mem_eraseIdx_iff_getElem.mpr ⟨p, hp', hne hp, e'⟩
      · rw [ite_eq_right hs]
        exact List.mem_of_getElem? hp
    obtain ⟨r', hr', hs'⟩ := hν _ hmem
    rw [rename_siteRay] at hs'
    rw [UnaryComposites.sameRay_siteRay hs'] at hr'
    simp only [Decomposition.discardRays, List.mem_singleton] at hr'
    have e₃ := (siteRay_inj hr').2.2
    cases y with
    | var a => exact ⟨a, rfl⟩
    | app f args => cases e₃
  -- the lengths
  have hlen : ∀ s,
      (if s = (⟨k, hk⟩ : Fin _) then (zs ⟨k, hk⟩).eraseIdx c₀ else zs s).length = 1 :=
    fun s => by
      obtain ⟨ν, hl, -⟩ := hβ s
      rw [hl]
      rfl
  obtain ⟨p₀, y₀, hp₀⟩ := hin ⟨k, hk⟩
  obtain ⟨a₀, rfl⟩ := hvar _ _ _ hp₀
  refine ⟨⟨k, hk⟩, Term.rename (UnaryComposites.swapZero a₀).forward q, hqp.rename _,
    Decomposition.starsOf_equiv fun s => ?_⟩
  by_cases hs : s = ⟨k, hk⟩
  · -- the holder: two rays
    subst hs
    have h₂ := hlen ⟨k, hk⟩
    rw [ite_eq_left rfl, List.length_eraseIdx, ite_eq_left hc₀] at h₂
    have hp₀c := hne hp₀
    obtain ⟨hp₀', e₀⟩ := List.getElem?_eq_some_iff.mp hp₀
    have hd : Decomposition.rays N 0 1 k (Term.rename (UnaryComposites.swapZero a₀).forward q)
        ⟨k, hk⟩ =
        [siteRay true (.address (0, N.leafRoutes[(⟨k, hk⟩ : Fin _)])) X,
          siteRay false (.address (1, []))
            (Term.rename (UnaryComposites.swapZero a₀).forward q)] := by
      simp [Decomposition.rays]
    rw [hd]
    generalize hL : zs ⟨k, hk⟩ = L at hc₀ hq hp₀' e₀ h₂
    rcases L with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, L⟩⟩⟩
    · simp at h₂
    · simp at h₂
    · simp only [List.length_cons, List.length_nil] at hc₀ hp₀'
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p₀ = 0 ∧ c₀ = 1) ∨ (p₀ = 1 ∧ c₀ = 0) := by omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e₀ hq
        subst e₀ hq
        exact Decomposition.variant_two a₀ _ q
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e₀ hq
        subst e₀ hq
        exact (RawStar.variant_of_perm (List.Perm.swap _ _ [])).trans
          (Decomposition.variant_two a₀ _ q)
    · simp at h₂
  · -- the others: one ray, the input ray
    have h₁ := hlen s
    rw [ite_eq_right hs] at h₁
    obtain ⟨p, y, hp⟩ := hin s
    obtain ⟨a, rfl⟩ := hvar _ _ _ hp
    have hs' : s.val ≠ k := fun e => hs (Fin.ext e)
    have hd : Decomposition.rays N 0 1 k (Term.rename (UnaryComposites.swapZero a₀).forward q) s =
        [siteRay true (.address (0, N.leafRoutes[s])) X] := by
      simp [Decomposition.rays, hs']
    rw [hd]
    obtain ⟨hp', e'⟩ := List.getElem?_eq_some_iff.mp hp
    generalize hL : zs s = L at hp' e' h₁
    rcases L with _ | ⟨r₀, _ | ⟨r₁, L⟩⟩
    · simp at h₁
    · obtain rfl : p = 0 := by simp at hp'; omega
      simp only [List.getElem_cons_zero] at e'
      subst e'
      exact Decomposition.variant_one a _
    · simp at h₁

end Counit

/-! ### (M1): the normal form is unary -/

section Comultiplication

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The two sides of (M1) for `Q_{j₀,q}`**: the input ray `+0(π_s)(x)` everywhere, and at `j₀`
the two outputs `−1(t₁), −2(t₂)`. -/
def Decomposition.outRays (N : Formula) (j₀ : Nat) (t₁ t₂ : Term signature)
    (s : Fin N.leafRoutes.length) : List (Term signature) :=
  [siteRay true (.address (0, N.leafRoutes[s])) X] ++
    (if s.val = j₀ then
      [siteRay false (.address (1, [])) t₁, siteRay false (.address (2, [])) t₂]
    else [])

/-- **`Q_{j₀,q} ∘₁ δ_N`**: the copy rays `+r₀(π_s)(x), −r₁(π_s)(x)` everywhere, and at `j₀` the
output `−r₂(t)`. -/
def Decomposition.innerRays (N : Formula) (r₀ r₁ r₂ j₀ : Nat) (t : Term signature)
    (s : Fin N.leafRoutes.length) : List (Term signature) :=
  [siteRay true (.address (r₀, N.leafRoutes[s])) X,
    siteRay false (.address (r₁, N.leafRoutes[s])) X]
    ++ (if s.val = j₀ then [siteRay false (.address (r₂, [])) t] else [])

/-- **Naming `Q_{j₀,q} ∘₁ δ_N`** moves its roots by the table. -/
theorem Decomposition.innerRays_reloc {l : List Nat} {hl : l.Nodup} (N : Formula)
    (r₀ r₁ r₂ j₀ : Nat) (t : Term signature) (s : Fin N.leafRoutes.length) :
    (Decomposition.innerRays N r₀ r₁ r₂ j₀ t s).map (tableReloc l hl).ray =
      Decomposition.innerRays N (tableIndex l r₀) (tableIndex l r₁) (tableIndex l r₂) j₀ t s := by
  unfold Decomposition.innerRays
  split <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons,
    List.map_nil, Decomposition.tableReloc_ray]

/-- **The variables of a ray of `Q_{j₀,q}`.** -/
theorem Decomposition.rays_varBound {N : Formula} {r₀ r₁ j₀ : Nat} {q : Term signature} {B : Nat}
    (hB : ∀ y, q.HasVar y → y < B) (hB0 : 0 < B) :
    ∀ s, ∀ r ∈ Decomposition.rays N r₀ r₁ j₀ q s, ∀ y, r.HasVar y → y < B := by
  intro s r hr y hy
  unfold Decomposition.rays at hr
  split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl
    · have : 0 = y := hasVar_of_siteRay hy
      omega
    · exact hB y (hasVar_of_siteRay hy)
  · subst hr
    have : 0 = y := hasVar_of_siteRay hy
    omega

/-- **`δ_γ ∘ Q_{j₀,q}`, on representatives**: the cut at the literal output, index `3`, `Q` at
`0, 3` and `δ_γ` at `4, 1, 2`. The star `j₀` is fused with `[+4(x), −1(x), −2(x)]`, so its outputs
are `−1(q), −2(q)`. -/
theorem Decomposition.repComp_copy {N : Formula} {γ j₀ : Nat}
    (hj₀ : j₀ < N.leafRoutes.length) {q : Term signature}
    (hQ : IsAdmissibleArrow (rootPlacement ([N.dual] ++ Formula.negAtom γ :: []) 0)
      (starsOf (Decomposition.rays N 0 1 j₀ q))) :
    PlainSiteEquivalent
      (repComp hMGU (.negAtom γ) [] [.negAtom γ, .negAtom γ] [N.dual] []
        (copyArrow (.negAtom γ))
        (starsOf (Decomposition.rays N 0 1 j₀ q)))
      (starsOf (Decomposition.outRays N j₀ q q)) := by
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.negAtom γ).dual ::
      [.negAtom γ, .negAtom γ]) 0)
      (copyArrow (.negAtom γ)) :=
    copyArrow_negAtom_isAdmissibleArrow γ
  have ef := Decomposition.named_starsOf
    (Q := leftNames (.negAtom γ) [] [.negAtom γ, .negAtom γ] [N.dual] [])
    rfl (l := [0, 3]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) .nil)) hQ (PlainSiteEquivalent.refl _)
  simp only [Decomposition.rays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.rays N 0 3 j₀ q)) at ef
  have eg := Decomposition.named_starsOf
    (Q := rightNames (.negAtom γ) [] [.negAtom γ, .negAtom γ] [N.dual] [])
    rfl (l := [4, 1, 2]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil))) hg
    (xs := Decomposition.copyRays (.negAtom γ) 0 1 2)
    (by rw [Decomposition.copyArrow_eq]; exact PlainSiteEquivalent.refl _)
  simp only [Decomposition.copyRays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.copyRays (.negAtom γ) 4 1 2)) at eg
  obtain ⟨B, hB⟩ := UnaryComposites.exists_varBound [q]
  have h := Decomposition.repComp_starsOf hMGU (.negAtom γ) hQ hg ef eg
    (Decomposition.litIdx γ ⟨j₀, hj₀⟩)
    (Decomposition.litPred γ ⟨j₀, hj₀⟩) (Decomposition.litPred_iff γ ⟨j₀, hj₀⟩) (fun _ => 1)
      (fun _ => 0)
    (fun _ => by simp [Decomposition.rays, Decomposition.litIdx])
      (fun _ => by simp [Decomposition.copyRays])
    (fun _ => q)
    (fun q' => by
      obtain ⟨q', hq'⟩ := q'
      obtain rfl : q' = 0 := by simp [Formula.leafRoutes] at hq'; omega
      simp [Decomposition.rays, Decomposition.litIdx, cutIdx]; rfl)
    (fun q' => by
      obtain ⟨q', hq'⟩ := q'
      obtain rfl : q' = 0 := by simp [Formula.leafRoutes] at hq'; omega
      rfl) (N := B + 1)
    (Decomposition.rays_varBound (fun y hy => Nat.lt_succ_of_lt (hB q List.mem_cons_self y hy))
      (by omega))
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays Decomposition.litPred
  by_cases hs : s = ⟨j₀, hj₀⟩
  · subst hs
    simp [Decomposition.rays, Decomposition.outRays, Decomposition.copyRays, subst_siteRay,
      UnaryComposites.subst_cutSubst_X, Formula.leafRoutes]
  · have hs' : s.val ≠ j₀ := fun e => hs (Fin.ext e)
    simp [hs, hs', Decomposition.rays, Decomposition.outRays]

/-- **`Q_{j₀,q} ∘₁ δ_N`, on representatives**: the cut at the compound input `N`, index `3`, `δ_N`
at `0, 3, 1` and `Q` at `4, 2`. Each copy star holds one cut leaf, `−3(π_s)(x)`, fused with the star
`s` of `Q`, `[+4(π_s)(x)]`, with `−2(q)` at `j₀` under `σ₁ = cutSubst x 1`. -/
theorem Decomposition.repComp_inner {N : Formula} (hN : IsNegPar N)
    {γ j₀ : Nat} {q : Term signature}
    (hQ : IsAdmissibleArrow (rootPlacement ([] ++ N.dual :: [Formula.negAtom γ]) 0)
      (starsOf (Decomposition.rays N 0 1 j₀ q))) :
    PlainSiteEquivalent
      (repComp hMGU N [] [.negAtom γ] [N.dual] [N] (starsOf (Decomposition.rays N 0 1 j₀ q))
        (copyArrow N))
      (starsOf (Decomposition.innerRays N 0 1 2 j₀ (Term.subst (cutSubst X 1) q))) := by
  have hf : IsAdmissibleArrow (rootPlacement ([N.dual] ++ N :: [N]) 0)
      (copyArrow N) :=
    (commParComonoid_copyArrow hMGU _ hN).1
  have ef := Decomposition.named_starsOf (Q := leftNames N [] [.negAtom γ] [N.dual] [N])
    rfl (l := [0, 3, 1]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil))) hf
    (xs := Decomposition.copyRays N 0 1 2)
    (by rw [Decomposition.copyArrow_eq]; exact PlainSiteEquivalent.refl _)
  simp only [Decomposition.copyRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.copyRays N 0 3 1)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames N [] [.negAtom γ] [N.dual] [N])
    rfl (l := [4, 2]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) .nil)) hQ (PlainSiteEquivalent.refl _)
  simp only [Decomposition.rays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.rays N 4 2 j₀ q)) at eg
  have h := Decomposition.repComp_starsOf hMGU hN hf hQ ef eg id some
    (fun s q' => by simp [eq_comm])
    (fun _ => 1) (fun _ => 0) (fun _ => by simp [Decomposition.copyRays])
    (fun _ => by unfold Decomposition.rays; split <;> simp) (fun _ => X)
    (fun q' => by simp [Decomposition.copyRays, cutIdx])
    (fun q' => by unfold Decomposition.rays; split <;> simp [cutIdx]) (N := 1)
    (fun s r hr => by
      simp only [Decomposition.copyRays, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Decomposition.varBound_X)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays
  unfold Decomposition.rays Decomposition.innerRays
  by_cases hs : s.val = j₀
  · simp [hs, Decomposition.copyRays, subst_siteRay]
  · simp [hs, Decomposition.copyRays]

/-- **`Q_{j₀,q} ∘₂ I`, on representatives**, `I` the inner composite with the output payload `t`:
the cut at `N`, index `3`, `I` at `0, 3, 1` and `Q` at `4, 2`; at `j₀`, `−2(q)` under
`σ₂ = cutSubst x M`, `M` above the variables of `I`. -/
theorem Decomposition.repComp_outer {N : Formula} (hN : IsNegPar N)
    {γ j₀ : Nat} {q t : Term signature}
    (hQ : IsAdmissibleArrow (rootPlacement ([] ++ N.dual :: [Formula.negAtom γ]) 0)
      (starsOf (Decomposition.rays N 0 1 j₀ q)))
    (hI : IsAdmissibleArrow (rootPlacement ([N.dual] ++ N :: [Formula.negAtom γ]) 0)
      (starsOf (Decomposition.innerRays N 0 1 2 j₀ t)))
    {M : Nat} (hM0 : 0 < M) (hM : ∀ y, t.HasVar y → y < M) :
    PlainSiteEquivalent
      (repComp hMGU N [] [.negAtom γ] [N.dual] [.negAtom γ]
        (starsOf (Decomposition.rays N 0 1 j₀ q))
        (starsOf (Decomposition.innerRays N 0 1 2 j₀ t)))
      (starsOf (Decomposition.outRays N j₀ t (Term.subst (cutSubst X M) q))) := by
  have ef := Decomposition.named_starsOf (Q := leftNames N [] [.negAtom γ] [N.dual] [.negAtom γ])
    rfl (l := [0, 3, 1]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil))) hI
    (PlainSiteEquivalent.refl _)
  simp only [Decomposition.innerRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.innerRays N 0 3 1 j₀ t)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames N [] [.negAtom γ] [N.dual] [.negAtom γ])
    rfl (l := [4, 2]) (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) .nil)) hQ (PlainSiteEquivalent.refl _)
  simp only [Decomposition.rays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (Decomposition.rays N 4 2 j₀ q)) at eg
  have h := Decomposition.repComp_starsOf hMGU hN hI hQ ef eg id some
    (fun s q' => by simp [eq_comm])
    (fun _ => 1) (fun _ => 0) (fun _ => by unfold Decomposition.innerRays; split <;> simp)
    (fun _ => by unfold Decomposition.rays; split <;> simp) (fun _ => X)
    (fun q' => by unfold Decomposition.innerRays; split <;> simp [cutIdx])
    (fun q' => by unfold Decomposition.rays; split <;> simp [cutIdx]) (N := M)
    (fun s r hr y hy => by
      unfold Decomposition.innerRays at hr
      split at hr <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl | rfl
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · exact hM y (hasVar_of_siteRay hy)
      · rcases hr with rfl | rfl
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have : 0 = y := hasVar_of_siteRay hy
          omega)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  unfold fusedRays oneStarRays
  unfold Decomposition.rays Decomposition.innerRays Decomposition.outRays
  by_cases hs : s.val = j₀
  · simp [hs, subst_siteRay]
  · simp [hs]

/-- **(M1) for `Q_{j₀,q}`, on representatives**: if its class preserves `δ`, then
`[δ_γ ∘ Q] ~ps [Q ∘₂ (Q ∘₁ δ_N)]`, both computed by the multi-link composite (as in
E7's `presDelta_cls_iff`). -/
theorem Decomposition.presDelta {N : Formula} (hN : IsNegPar N)
    {γ j₀ : Nat} (hj₀ : j₀ < N.leafRoutes.length) {q : Term signature}
    (hQ : IsAdmissibleArrow (rootPlacement [N.dual, .negAtom γ] 0)
      (starsOf (Decomposition.rays N 0 1 j₀ q)))
    {M : Nat} (hM0 : 0 < M) (hM : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < M)
    (hδ : PresDelta (negParObj hMGU N hN) (literalObj hMGU γ)
      ((isAdmissibleArrow_closed hMGU).laws.cls hQ)) :
    PlainSiteEquivalent (starsOf (Decomposition.outRays N j₀ q q))
      (starsOf (Decomposition.outRays N j₀ (Term.subst (cutSubst X 1) q)
        (Term.subst (cutSubst X M) q))) := by
  have K := isAdmissibleArrow_closed hMGU
  have hδN : IsAdmissibleArrow (rootPlacement ([N.dual] ++ N :: [N]) 0)
      (copyArrow N) :=
    (commParComonoid_copyArrow hMGU _ hN).1
  have hδγ : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.negAtom γ).dual ::
      [.negAtom γ, .negAtom γ]) 0)
      (copyArrow (.negAtom γ)) :=
    copyArrow_negAtom_isAdmissibleArrow γ
  have hI := repComp_mem hMGU K (A := N) (Δ₁ := [N.dual]) (Δ₂ := [N]) (Ψ₁ := [])
    (Ψ₂ := [.negAtom γ]) hQ hδN
  have hL := repComp_mem hMGU K (A := .negAtom γ) (Δ₁ := [N.dual]) (Δ₂ := []) (Ψ₁ := [])
    (Ψ₂ := [.negAtom γ, .negAtom γ]) hδγ hQ
  have hR := repComp_mem hMGU K (A := N) (Δ₁ := [N.dual]) (Δ₂ := [.negAtom γ]) (Ψ₁ := [])
    (Ψ₂ := [.negAtom γ]) hQ hI
  have eI := Decomposition.repComp_inner hMGU hN hQ
  have hsI := (IsAdmissibleArrow.congr eI).mp hI
  have eO := Decomposition.repComp_outer hMGU hN hQ hsI hM0 hM
  have eL := Decomposition.repComp_copy hMGU hj₀ hQ
  have eR := (repComp_plainSite_congr hMGU (A := N) (Ψ₁ := []) (Ψ₂ := [.negAtom γ])
    (Δ₁ := [N.dual]) (Δ₂ := [.negAtom γ]) (PlainSiteEquivalent.refl _) eI).trans eO
  have e : K.laws.cls hL = K.laws.cls hR := hδ
  exact (eL.symm.trans ((K.laws.cls_eq_iff hL hR).mp e)).trans eR

/-- **The output ray at `1` of a side of (M1)** has the payload `t₁`. -/
theorem Decomposition.outRays_mem_one {N : Formula} {j₀ : Nat} {t₁ t₂ u : Term signature}
    {s : Fin N.leafRoutes.length}
    (h : siteRay false (.address (1, [])) u ∈ Decomposition.outRays N j₀ t₁ t₂ s) : u = t₁ := by
  unfold Decomposition.outRays at h
  split at h <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at h
  · rcases h with h | h | h
    · exact absurd (siteRay_inj h).1 (by decide)
    · exact (siteRay_inj h).2.2
    · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)
  · exact absurd (siteRay_inj h).1 (by decide)

/-- **The output ray at `2`** has the payload `t₂`. -/
theorem Decomposition.outRays_mem_two {N : Formula} {j₀ : Nat} {t₁ t₂ u : Term signature}
    {s : Fin N.leafRoutes.length}
    (h : siteRay false (.address (2, [])) u ∈ Decomposition.outRays N j₀ t₁ t₂ s) : u = t₂ := by
  unfold Decomposition.outRays at h
  split at h <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at h
  · rcases h with h | h | h
    · exact absurd (siteRay_inj h).1 (by decide)
    · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)
    · exact (siteRay_inj h).2.2
  · exact absurd (siteRay_inj h).1 (by decide)

/-- **(M1) makes `Q_{j₀,q}` unary**: if its class preserves `δ`, then `q` has no variable but `x`.
The two sides are `~ps`, which matches the outputs `−1(q), −2(q)` of the star `j₀` with
`−1(q[σ₁]), −2(q[σ₂])` by one permutation, so `q[σ₁] = q[σ₂]`; `σ₁` and `σ₂` differ on every
variable but `x`. As in E7's `isUnary_of_presDelta`. -/
theorem Decomposition.isUnary_of_presDelta_starsOf {N : Formula}
    (hN : IsNegPar N) {γ j₀ : Nat} (hj₀ : j₀ < N.leafRoutes.length) {q : Term signature}
    (hqp : PlainTerm q)
    (hQ : IsAdmissibleArrow (rootPlacement [N.dual, .negAtom γ] 0)
      (starsOf (Decomposition.rays N 0 1 j₀ q)))
    (hδ : PresDelta (negParObj hMGU N hN) (literalObj hMGU γ)
      ((isAdmissibleArrow_closed hMGU).laws.cls hQ)) :
    IsUnary q := by
  obtain ⟨B, hB⟩ := UnaryComposites.exists_varBound [q]
  have hB' : ∀ y, q.HasVar y → y < B := hB q List.mem_cons_self
  have hN' : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < B + 1 := by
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
  have e := Decomposition.presDelta hMGU hN hj₀ hQ (M := B + 1) (by omega) hN' hδ
  obtain ⟨β, hβ⟩ := Decomposition.plainSite_starsOf e
  obtain ⟨ν, -, hν⟩ := hβ ⟨j₀, hj₀⟩
  have m₁ : siteRay false (.address (1, [])) q ∈ Decomposition.outRays N j₀ q q ⟨j₀, hj₀⟩ := by
    simp [Decomposition.outRays]
  have m₂ : siteRay false (.address (2, [])) q ∈ Decomposition.outRays N j₀ q q ⟨j₀, hj₀⟩ := by
    simp [Decomposition.outRays]
  obtain ⟨r₁, hr₁, hs₁⟩ := hν _ m₁
  obtain ⟨r₂, hr₂, hs₂⟩ := hν _ m₂
  rw [rename_siteRay] at hs₁ hs₂
  rw [UnaryComposites.sameRay_siteRay hs₁] at hr₁
  rw [UnaryComposites.sameRay_siteRay hs₂] at hr₂
  have e₁₂ := UnaryComposites.subst_eq_on_hasVar
    ((Decomposition.outRays_mem_one hr₁).symm.trans (Decomposition.outRays_mem_two hr₂))
  refine ⟨hqp, fun y hy => Classical.byContradiction fun hy0 => ?_⟩
  have e₃ := e₁₂ y hy
  unfold cutSubst at e₃
  rw [ite_eq_right hy0, ite_eq_right hy0] at e₃
  have e₄ : y + 1 = y + (B + 1) := Term.var.inj e₃
  have := hB' y hy
  omega

end Comultiplication

/-! ## Step 5: Lemma M for many inputs -/

section Typing

/-- **The literal at a leaf of `parList (i :: l)`**: the leaf `k` carries `X_{(i :: l)ₖ}^⊥`. -/
theorem Decomposition.literalAt_parList : ∀ (i : Nat) (l : List Nat) (w : SequentVertex) (k : Nat)
    (hk : k < (i :: l).length) (hk' : k < (parList (i :: l)).leafRoutes.length),
    LiteralAt (parList (i :: l)) w (.address (w.1, w.2 ++ (parList (i :: l)).leafRoutes[k]))
      (.negAtom (i :: l)[k]) (w.1, w.2 ++ (parList (i :: l)).leafRoutes[k])
  | i, [], w, k, hk, hk' => by
      obtain rfl : k = 0 := by simp at hk; omega
      exact ⟨rfl, by simp [parList, Formula.leafRoutes], by simp [parList, Formula.leafRoutes]⟩
  | i, j :: l, w, k, hk, hk' => by
      cases k with
      | zero => exact .inl ⟨rfl, rfl, rfl⟩
      | succ k =>
        have h₁ : k < (j :: l).length := Nat.lt_of_succ_lt_succ hk
        have h₂ : k < (parList (j :: l)).leafRoutes.length := by
          rw [Decomposition.length_cons] at hk'; omega
        have ih := Decomposition.literalAt_parList j l (child w .right) k h₁ h₂
        have e : (parList (i :: j :: l)).leafRoutes[k + 1] =
            .right :: (parList (j :: l)).leafRoutes[k] := by
          simp [Decomposition.leafRoutes_cons]
        refine .inr ?_
        rw [e]
        simpa [child] using ih

/-- **Step 5: Lemma M for many inputs.** If `Q_{k,q}`, with `q` unary, is an admissible arrow of
`(parList (i :: l))^⊥ ⊢ X_γ^⊥`, then `q ∈ M((i :: l)ₖ, γ)`. The patterned test of the placement
(the model's `exists_patternedTest`), with the ground `(i :: l)ₖ·b` at the input leaf `k` and
`γ·y` at the output leaf, makes with `Q` a one-class tree (`placed_test_oneClassTree`), so one
substitution per star solves its links (`OneClassTree.solvable`); both leaves of the star `k` are
linked (`placed_test_siteMatched`), so the substitution of that star sends `x` to `(i :: l)ₖ·b` and
`q[(i :: l)ₖ·b/x]` to `γ·κ(y)`. Lemma M from the ground instances (E7's `inM_of_ground`)
concludes. The multi-input analogue of E7's `inM_of_typedStar_placed`, with the model's test in
place of a new one. -/
theorem inM_of_rays_admissible {i : Nat} {l : List Nat} {γ : Nat} (k : Fin (i :: l).length)
    {q : Term signature} (hq : IsUnary q)
    (hQ : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
      (starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val q))) :
    InM (i :: l)[k] γ q := by
  have hN := isNegPar_parList (i :: l)
  have hΘ := rootPlacement_apart [(parList (i :: l)).dual, .negAtom γ] 0
  have hk' : k.val < (parList (i :: l)).leafRoutes.length := by
    rw [Decomposition.leafRoutes_length]; exact k.isLt
  refine inM_of_ground hq fun br => ?_
  obtain ⟨T, hT, hcov, hpat⟩ := exists_patternedTest (g := fun _ => branchTerm br)
    (fun _ => TermCategory.ground_branchTerm br) (fun _ => plainTerm_branchTerm br) _ hΘ
  have hQp := hQ.arrow.mem
  obtain ⟨κ, hκ⟩ := (placed_test_oneClassTree hΘ (List.cons_ne_nil _ _) hQp hT).solvable
  obtain ⟨M, hM⟩ :=
    SitePartition.placed_keys_bounded (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
  have hSM := placed_test_siteMatched hΘ hQp hT hM
  let π := (parList (i :: l)).leafRoutes[k.val]
  have hπ : π ∈ (parList (i :: l)).leafRoutes := List.getElem_mem _
  -- the two leaves of the star `k`
  have hℓ₁ : placedSites (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
      (.address (0, π)) := Decomposition.sites.mpr (.inl ⟨π, hπ, rfl⟩)
  have hℓ₂ : placedSites (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
      (.address (1, [])) := Decomposition.sites.mpr (.inr rfl)
  have hs₁ := Decomposition.sign_in hN γ hπ
  have hs₂ := Decomposition.sign_out (parList (i :: l)) γ
  -- the member's rays there
  have hq₁ : (starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val q)).rayRef k.val 0 =
      some (siteRay (placedSign (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
        (.address (0, π))) (.address (0, π)) X) := by
    rw [hs₁, MultiCut.rayRef_starsOf, dite_eq_left hk']
    simp [Decomposition.rays, π]
  have hq₂ : (starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val q)).rayRef k.val 1 =
      some (siteRay (placedSign (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
        (.address (1, []))) (.address (1, [])) q) := by
    rw [hs₂, MultiCut.rayRef_starsOf, dite_eq_left hk']
    simp [Decomposition.rays]
  -- the test's rays there
  obtain ⟨k₁, p₁, x₁, hx₁⟩ := hcov _ hℓ₁
  obtain ⟨k₂, p₂, x₂, hx₂⟩ := hcov _ hℓ₂
  -- their payloads: the patterns of the leaves' literals
  have hx₁' : x₁ = dot (indexTerm (i :: l)[k]) (branchTerm br) := by
    have hx := hx₁
    rw [hs₁] at hx
    obtain ⟨C, w, L, v, hC, hl, hpp⟩ := hpat hx
    simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Formula.dual_dual] at hl
      have hl' := Decomposition.literalAt_parList i l (0, []) k.val k.isLt hk'
      have eL := literalAt_unique hl hl'
      subst eL
      exact hpp
    · exact absurd (Prod.mk.inj (StableSite.address.inj hl.2.2)).1 (by decide)
  obtain ⟨y, hx₂'⟩ : ∃ y, x₂ = dot (indexTerm γ) (.var y) := by
    have hx := hx₂
    rw [hs₂] at hx
    obtain ⟨C, w, L, v, hC, hl, hpp⟩ := hpat hx
    simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hf := formulaSites_of_literalAt hl
      rw [Formula.dual_dual] at hf
      obtain ⟨π', -, e⟩ := (formulaSites_iff_route _ _).mp hf
      exact absurd (Prod.mk.inj (StableSite.address.inj e)).1 (by decide)
    · obtain ⟨rfl, -, -⟩ := hl
      exact hpp
  -- the links and their solutions
  have solve : ∀ {ℓ : StableSite} {p p' kk : Nat} {t t' : Term signature},
      (starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val q)).rayRef k.val p =
        some (siteRay (placedSign (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0) ℓ)
          ℓ t) →
      T.rayRef kk p' =
        some (siteRay (!placedSign (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0) ℓ)
          ℓ t') →
      PlainTerm t → PlainTerm t' →
      Term.subst (κ (2 * k.val)) t = Term.subst (κ (2 * kk + 1)) t' := by
    intro ℓ p p' kk t t' h₁ h₂ pt pt'
    have hd := hSM.dual h₁ h₂
    obtain ⟨r, -, hr⟩ :=
      RawConstellation.exists_ray_of_rayRef (ProofStructure.rayRef_even (Ψ := T) h₁)
    obtain ⟨r', -, hr'⟩ := RawConstellation.exists_ray_of_rayRef
      (rayRef_odd (Φ := starsOf (Decomposition.rays (parList (i :: l)) 0 1 k.val q)) h₂)
    have e := hκ r r' (by rw [hr, hr']; exact hd)
    rw [hr, hr'] at e
    exact subst_underlying_siteRay_inj pt pt' e
  have ptx₁ : PlainTerm x₁ := ((placedTests_located _ hT).rayRef_siteRay hx₁).1
  have ptx₂ : PlainTerm x₂ := ((placedTests_located _ hT).rayRef_siteRay hx₂).1
  have e₁ := solve hq₁ hx₁ plainTerm_X ptx₁
  have e₂ := solve hq₂ hx₂ hq.1 ptx₂
  have hg₁ : Term.Ground x₁ := by
    rw [hx₁']; exact ground_dot_indexTerm _ (TermCategory.ground_branchTerm br)
  rw [subst_eq_self_of_ground hg₁] at e₁
  -- `e₁ : κ (2k) 0 = (i :: l)ₖ·b`, `e₂ : q[κ (2k)] = γ·κ(y)`
  refine ⟨fun x => .var x, fun _ => κ (2 * k₂ + 1) y, ?_⟩
  rw [Term.subst_var]
  have hsub : substX q (dot (indexTerm (i :: l)[k]) (branchTerm br)) =
      Term.subst (κ (2 * k.val)) q := by
    unfold substX
    refine Term.subst_congr_hasVar _ _ fun x hx => ?_
    rw [hq.2 x hx, ← hx₁']
    exact e₁.symm
  rw [hsub, e₂, hx₂', subst_dot, subst_indexTerm, subst_dot, subst_indexTerm]
  rfl

end Typing

/-! ## The decomposition -/

section Decomposition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Step 4: the shape of a comonoid morphism `f : famObj (i :: l) → Y_γ`.** `f` is the class of
`Q_{j₀,q}` for some leaf `j₀` and some unary `q`: a representative is given by lists, one star per
input leaf (`Decomposition.exists_starsOf`, Lemma S); (M2) makes it `Q_{j₀,q}` for a plain `q`
(`Decomposition.normal_of_presEps`), and (M1) makes `q` unary
(`Decomposition.isUnary_of_presDelta_starsOf`). -/
theorem famCMor_eq_cls (i : Nat) (l : List Nat) (γ : Nat)
    (f : CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU γ)) :
    ∃ (j₀ : Fin (parList (i :: l)).leafRoutes.length) (q : Term signature), IsUnary q ∧
      ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0)
        (starsOf (Decomposition.rays (parList (i :: l)) 0 1 j₀.val q)),
        f.1 = (isAdmissibleArrow_closed hMGU).laws.cls h := by
  have K := isAdmissibleArrow_closed hMGU
  have hN := isNegPar_parList (i :: l)
  obtain ⟨⟨φ, hφ⟩, hφe⟩ := Quotient.exists_rep f.1
  have hφ' : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, .negAtom γ] 0) φ := hφ
  obtain ⟨zs, ezs, hin⟩ := Decomposition.exists_starsOf hN hφ'
  have hZ := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent ezs)).mp hφ'
  have e₁ : f.1 = K.laws.cls hZ :=
    hφe.symm.trans (K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent ezs))
  have hf₁ := UnaryComposites.isCMor_of_eq (X := famObj hMGU (i :: l)) (Y := literalObj hMGU γ) e₁
    f.2
  -- (M2)
  have hg := discardArrow_negAtom_isAdmissibleArrow γ
  have hd := (commParComonoid_copyArrow hMGU _ hN).2.1
  have hε := (K.laws.cls_eq_iff (repComp_mem hMGU K (A := .negAtom γ)
    (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) hg hZ) hd).mp hf₁.2
  obtain ⟨j₀, q, hqp, eq⟩ := Decomposition.normal_of_presEps hMGU hN hZ hin hε
  have hQ := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent eq)).mp hZ
  have e₂ : K.laws.cls hZ = K.laws.cls hQ :=
    K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent eq)
  have hf₂ := UnaryComposites.isCMor_of_eq (X := famObj hMGU (i :: l)) (Y := literalObj hMGU γ) e₂
    hf₁
  -- (M1)
  exact ⟨j₀, q, Decomposition.isUnary_of_presDelta_starsOf hMGU hN j₀.isLt hqp hQ hf₂.1, hQ,
    e₁.trans e₂⟩

/-- **Steps 4 and 5 with Step 2: `decompF` is surjective.** A comonoid morphism is the class of
`Q_{j₀,q}` with `q` unary (Step 4), `q ∈ M((i :: l)_{j₀}, γ)` (Step 5), and `Q_{j₀,q}` represents
`decompF (j₀, q)` (Step 2). -/
theorem decompF_surjective (i : Nat) (l : List Nat) (γ : Nat) :
    Function.Surjective (decompF hMGU i l γ) := by
  intro f
  obtain ⟨j₀, q, hu, hQ, e⟩ := famCMor_eq_cls hMGU i l γ f
  have hj : j₀.val < (i :: l).length := by rw [← Decomposition.leafRoutes_length]; exact j₀.isLt
  have hM := inM_of_rays_admissible (γ := γ) ⟨j₀.val, hj⟩ hu hQ
  refine ⟨⟨⟨j₀.val, hj⟩, ⟨q, hM⟩⟩, Subtype.ext ?_⟩
  obtain ⟨h, eh⟩ := decompF_eq_cls hMGU i l γ ⟨⟨j₀.val, hj⟩, ⟨q, hM⟩⟩
  exact eh.trans e.symm

/-- **K3's decomposition**: for every nonempty family `i :: l` and every `γ`,
`decompF : (j, t) ↦ F(t) ∘ π_j` is a bijection from `Σ j, M((i :: l)ⱼ, γ)` onto the comonoid
morphisms `famObj (i :: l) → Y_γ`, on each hom-set (pointwise). Its composites are computed by the
multi-link composite (`wiredCut_multi`). Its type is the probe's statement proposition
`DecompositionStatement hMGU` written out, binder names included, so later PRs of the package
discharge `D : DecompositionStatement hMGU` by `fun i l γ => decompF_bijective hMGU i l γ`. -/
theorem decompF_bijective :
    ∀ (i : Nat) (l : List Nat) (γ : Nat),
      Function.Injective (decompF hMGU i l γ) ∧ Function.Surjective (decompF hMGU i l γ) :=
  fun i l γ => ⟨decompF_injective hMGU i l γ, decompF_surjective hMGU i l γ⟩

end Decomposition

end TranscendentalSyntax.MLL.LocalisedStellar
