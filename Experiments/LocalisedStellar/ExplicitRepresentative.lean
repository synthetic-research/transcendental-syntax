import Experiments.LocalisedStellar.FamilyFunctor
import Experiments.LocalisedStellar.GeneralMultiCut

/-!
# The localised stellar model: the explicit representative of K3

In the localised stellar model ((V0) in #58, C3), in its regime R00: for nonempty families of
indices `i :: l` and `j :: l′` and a hom `f : FamHom (i :: l) (j :: l′)` of `Fam_×(M)`, the comonoid
morphism `famF f` of E9's K3 (`LocalisedStellar.FamilyFunctor`) is the class of one explicit
constellation, `⊎ₛ [explicitRays f s]`, with one star for each input leaf `s`: the input ray
`+0(π_s)(x)`, then the output rays `−1(π′_k)(t_k)` of the outputs `k` with `f.φ k = s`, in
increasing `k`. That constellation is shown to be an admissible arrow, unconditionally
(`explicitRays_isAdmissibleArrow`); its class is shown to be `famF f` (`famF_eq_cls_explicitRays`),
and so to be a comonoid morphism (`explicitRays_isCMor`). The representative is not defined as Fox's
pairing, and its admissibility and its class are not assumed: both are proved, through the
operational composites, which E8's multi-link composite (`LocalisedStellar.MultiCut`) and this
PR's composite with several cut rays per star (`LocalisedStellar.GeneralMultiCut`) compute on
representatives. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

`ExplicitRepresentative`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over
`ctxOfList` (E7), and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)` (E8). The
equivalence theorem is E12's `famF_isEquivalence`, in `LocalisedStellar.TermCategoryBridge`.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with its tools
in the module namespace `ExplicitRepresentative`. Write `N = parList (i :: l)`, with the leaf
routes `π_s`, `M = parList (j :: l′)`, with the leaf routes `π′_k`, `±r(π)(p)` for the site ray
`siteRay _ (.address (r, π)) p`, `±r(p)` for `±r([])(p)`, and `E = ⊎ₛ [explicitRays f s]`.
- *The representative* (`explicitRays f s : List (Term signature)`, for
  `s : Fin (parList (i :: l)).leafRoutes.length`): `+0(π_s)(x)`, then `−1(π′_k)(t_k)` for each `k`
  with `(f.φ k).val = s.val`, in increasing `k`; an input that no output uses keeps the discard
  `[+0(π_s)(x)]`. The star of the input `s` carries exactly the outputs `k` with `f.φ k = s`, so
  the input occurrence is part of the representative's data, ground terms `t_k` included.
- *One output* (`explicitRaysOneOutput`): for `f : FamHom (i :: l) [j]`,
  `explicitRays f s = Decomposition.rays N 0 1 (f.φ 0).val (f.t 0) s`, E9's representative
  `Q_{φ 0, t 0}` of `decompF (φ 0, t 0)`.
- *Admissibility* (`explicitRays_isAdmissibleArrow hMGU i l j l′ f`): `starsOf (explicitRays f)`
  is an admissible arrow over `rootPlacement [N.dual, M] 0`, with no hypothesis beyond `hMGU`. The
  proof is by induction on the outputs, by route (B) of the research proof: admissibility as a
  composite of admissible arrows (the model's `repComp_mem`), with no test built.
  - One output: `E` is `Q_{φ 0, t 0}`, admissible by E9's `decompF_eq_cls`.
  - Outputs `j :: j′ :: l″`, `M = X_j^⊥ ⅋ D` with `D = parList (j′ :: l″)` and `f_tail`
    (`ExplicitRepresentative.tail`) the hom on the outputs after the first: the unpacked pairing
    `P = E_{f_tail} ∘₂ (Q_{φ 0, t 0} ∘₁ δ_N)`, over `N^⊥, X_j^⊥, D`, is admissible (`repComp_mem`,
    with E3's `copyArrow` admissible by `commParComonoid_copyArrow` and `E_{f_tail}` by the
    induction hypothesis). Both of its cuts are at the input `N`, where each star of the first
    operand holds one cut ray, so E8's `wiredCut_multi` computes them (E9's
    `Decomposition.repComp_inner`, and `ExplicitRepresentative.repComp_outer` through E9's
    `Decomposition.repComp_starsOf`): `P ~ps ⊎ₛ [ExplicitRepresentative.qRays f 0 1 2 s]`. A
    relocation that moves the roots `1` and `2` to the children `(1, [l])` and `(1, [r])` sends that
    to `E` (`ExplicitRepresentative.qRays_reloc`, the model's `IsAdmissibleArrow.relocate`), and the
    model's par rule (`isAdmissibleArrow_par_iff`, `LocalisedStellar.ArrowTensor`) reads the two
    children as `M` (`ExplicitRepresentative.admissible_of_qRays`).
- *The class* (`famF_eq_cls_explicitRays hMGU`): for every `f`, there is an admissibility proof `h`
  of `starsOf (explicitRays f)` with `(famF hMGU i l j l′ f).1 = (isAdmissibleArrow_closed
  hMGU).laws.cls h`, the class of `E` up to `~ps` (`ExplicitRepresentative.cls`, with
  `explicitRays_isAdmissibleArrow`). The proof is by induction on the outputs, through the
  uniqueness of Fox's pairing (E5's `Cotensor.fox`).
  - One output: `famF f = decompF (φ 0, t 0)` (E9's `famF_eq_iff`), whose class is that of
    `Q_{φ 0, t 0}` (`decompF_eq_cls`).
  - Outputs `j :: j′ :: l″`: `famF f` is a comonoid morphism into Fox's object on `X_j^⊥ ⅋ D`,
    which has the structure of `famObj (j :: j′ :: l″)` (E6's `structure_eq_negParObj`,
    `ExplicitRepresentative.isCMor_of_structure`), with the projections `decompF (φ 0, t 0)`
    (E9's `famProj_famF`) and `famF f_tail` (`ExplicitRepresentative.famTail_famF`), so by the
    uniqueness clause of Fox's theorem it is the pairing `⟨a, b⟩` of those two. The class of `E`
    satisfies the pairing's characterisation: `∂ ∘ [E] = ∂ ∘ ⟨a, b⟩`, where `∂ ∘ ⟨a, b⟩` is
    `b ∘₂ (a ∘₁ δ_N)` (E5's `Cotensor.unpack_pair`), the class of `P` by the induction hypothesis,
    and `∂ ∘ E` is the cut at the compound output `M` with the cotensor's wires, one per leaf (E9's
    `Decomposition.cotensor_equiv`). The star `s` of `E` holds the cut rays of all the outputs `k`
    with `φ k = s`, so `wiredCut_genMulti` computes that cut (`ExplicitRepresentative.repComp_cot`,
    through `ExplicitRepresentative.repComp_gen`): it is `⊎ₛ [ExplicitRepresentative.qRays f 0 1 2
    s]` again. Composing with `∂` is injective (E5's `Cotensor.inj`), so `[E] = ⟨a, b⟩ = famF f`.
  - The data of that cut: the cut ray of the output leaf `q` is in the star `f.φ q`
    (`ExplicitRepresentative.cutStar`), at the position of `q` among the outputs that the star
    holds, plus one (`ExplicitRepresentative.cutPos`); those positions are exactly the star's
    positions past the input ray, so the star keeps its input ray alone
    (`ExplicitRepresentative.kept`), and the held leaves are its outputs in increasing order
    (`ExplicitRepresentative.genHeld`); the fused stars are those of the unpacked pairing
    (`ExplicitRepresentative.genFused_eq`).
- *The corollary* (`explicitRays_isCMor hMGU`): the class of `E` is a comonoid morphism
  `famObj (i :: l) → famObj (j :: l′)`, `(famF f).2` transported along the class equation (E7's
  `UnaryComposites.isCMor_of_eq`, `LocalisedStellar.ComonoidCategoryData`'s from #468's S4 on).

**The tools**, in the module namespace `ExplicitRepresentative`, stated for any homs, roots and
indices: the one constructor of the stars, at any roots, and its tools (`held`, `out`, `rays`,
`rays_zero_one`, `rays_reloc`, `rays_varBound`, `subst_out`); the hom on the outputs after the
first and the unpacked pairing (`tail`, `qOut`, `qRays`, `held_cons`, `route_succ_nat`,
`route_succ`, `route_zero`, `qOut_succ`, `qRays_reloc`); the composites (`admissible_of_qRays`,
`repComp_outer`, `repComp_gen`, `repComp_cot`); the data of the cut at the compound output
(`cutStar`, `cutPos`, `mem_held`, `nodup_held`, `cutPos_lt`, `cutRay_eq`, `kept`, `finRange_cast`,
`genHeld`, `genFused_eq`); and the class (`famTail_famF`, `cls`). The class also uses
`isCMor_of_structure`, in the same namespace, which is `LocalisedStellar.ComonoidCategoryData`'s
from #468's S4 on.

**What some names mean, exactly.**
- `explicitRays f s` is the star of the input leaf `s` as a list of rays: the ray order (the input
  ray first, then the outputs in increasing `k`) is a choice, that of E9's `Decomposition.rays`,
  and it is not canonical, since classes are taken up to `~ps`, which matches the rays of each star
  by a bijection.
- `explicitRays f s` is `ExplicitRepresentative.rays f 0 1 s` by definition, from #468's C3 on:
  `ExplicitRepresentative.rays f r₀ r₁` is the one constructor of the stars, at any roots, and
  `explicitRays` its view at the roots `0, 1` (`rays_zero_one`, by definition). The categorical
  `famF f` and this representative stay two things, linked by the proved equation
  `famF_eq_cls_explicitRays`.
- `ExplicitRepresentative.held f s`, the outputs that the star of `s` holds, is the cut layer's
  fibre enumeration `genHeldLeaves` (`LocalisedStellar.GeneralMultiCut`) of `φ`, read at the leaves
  of `parList (i :: l)` through `Fin.cast` along E9's `Decomposition.leafRoutes_length`, from
  #468's C3 on.
- `famF_eq_cls_explicitRays` and `explicitRays_isCMor` are existential in the admissibility proof
  `h`, as the research statements are; `explicitRays_isAdmissibleArrow` gives one, and by proof
  irrelevance any `h` gives the same class.
- `ExplicitRepresentative.qRays f r₀ r₁ r₂ s` is the unpacked pairing's star over
  `N^⊥, X_j^⊥, D` at the roots `r₀, r₁, r₂`: `+r₀(π_s)(x)`, then `−r₁(t_0)` if `φ 0 = s`, then
  `−r₂(π″_k)(t_{k+1})` for the `k` with `φ (k + 1) = s`, `π″_k` being the leaf routes of `D`. It is
  defined for every `f`; it is that star only for `f : FamHom (i :: l) (j :: j′ :: l″)`.
- `ExplicitRepresentative.cls` is a theorem, the equality of `(famF f).1` with the class of `E`,
  not the class itself.
- `FamHom δs γs` is TermCategory's ordinary `Hom` from `ctxOfList δs` to `ctxOfList γs` over every
  pair of lists (E7's abbreviation, with K3's accessors `φ`, `t` and `typed`), not `HomZero`, the
  arrows of the completion with a formal empty object. K3 uses it between nonempty lists, where it
  is a hom of `Fam_×(M)`, as in every statement here; with an empty list it would be a hom of C⁺.
- `famObj` combines nonempty contexts, through Fox's binary products: `famObj []` is a junk value,
  neither terminal nor a unit, and `C` has no terminal object (E6's `noTerminal_C`). Every family
  here is `i :: l`.
- `ExplicitRepresentative.isCMor_of_structure` rewrites the structure of the target object along
  equalities of its comultiplication and counit; it is not a statement about isomorphic objects.
  From #468's S4 on it is `LocalisedStellar.ComonoidCategoryData`'s, under the same name.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument wherever a composite, a class or an arrow of `admStar hMGU` occurs,
and it is never discharged: in the 9 declarations `explicitRays_isAdmissibleArrow`,
`famF_eq_cls_explicitRays`, `explicitRays_isCMor`, and `ExplicitRepresentative.admissible_of_qRays`,
`repComp_outer`, `repComp_gen`, `repComp_cot`, `famTail_famF` and `cls`. The other 28 do not take
it, nor does `ExplicitRepresentative.isCMor_of_structure`, `LocalisedStellar.ComonoidCategoryData`'s
from #468's S4 on, whose hypotheses that module's header states. Beyond it, and the indices, lists,
homs, formulas, constellations and arrows that each statement names, the theorems assume exactly:
- `explicitRays_isAdmissibleArrow`, `famF_eq_cls_explicitRays`, `explicitRays_isCMor`,
  `explicitRaysOneOutput`, `ExplicitRepresentative.cls` and `ExplicitRepresentative.famTail_famF`:
  nothing more;
- the composites: `admissible_of_qRays`: the unpacked pairing admissible (`hP`); `repComp_outer`:
  `E_{f_tail}` admissible (`hT`) and the inner composite `Q_{φ 0, t 0} ∘₁ δ_N` admissible (`hI`);
  `repComp_cot`: `E` admissible (`hE`); `repComp_gen`: `IsNegPar A` (`hA`), the operands
  admissible (`hf`, `hg`) and, named, `~ps` to constellations given by lists (`ef`, `eg`), the cut
  data (`hc`, `hd`, `hu`, `hv`) and the bounds `hN` and `hK` on the variables of the two sides;
- the tools: `qRays_reloc`: the relocation's three moves (`h₀`, `h₁`, `h₂`); `route_succ_nat`: two
  bounds (`h`, `h'`); `route_zero`: `k = 0` (`hk`); `finRange_cast`: `n = n'` (`h`); `rays_reloc`:
  the table's `hL : L.Nodup` (implicit); the others nothing more.

The admissibility hypotheses of the composite lemmas (`hP`, `hT`, `hI`, `hE`, `hf`, `hg`) are
about their operands, and each is discharged where the lemma is used: in
`explicitRays_isAdmissibleArrow`, `hT` by the induction hypothesis and `hI` and `hP` by
`repComp_mem`; in `ExplicitRepresentative.cls`, `hE` and `hT` by `explicitRays_isAdmissibleArrow`
itself. No step takes the admissibility of `E` or the identification of its class as a hypothesis:
the probe's hypotheses `G : GenMultiCutStatement hMGU` and `T₂ : MultiCutStatement hMGU`, the two
composites, are discharged by `wiredCut_genMulti hMGU` and E8's `wiredCut_multi hMGU` (PP's
addendum, §5).

**Source contract** (agent PP's package, §5, for K3). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` as above, never discharged. R00's `C` is up to `~ps`: its arrows are classes of admissible
arrows, and its objects and comonoid morphisms are E6's (`LocalisedStellar.ReusableComonoids`,
`LocalisedStellar.ComonoidCategoryData`). Nonempty families: a family is `i :: l`, and `famObj []`
is a junk value. The explicit representative, as the Lean statements give it:
`explicitRays f s`, the rays of the star of the input leaf `s`; `explicitRaysOneOutput`, the
agreement with E9's `Decomposition.rays` for one output; `explicitRays_isAdmissibleArrow`,
`⊎ₛ [explicitRays f s]` an admissible arrow, unconditionally; `famF_eq_cls_explicitRays`, `famF f`
its class; `explicitRays_isCMor`, a comonoid morphism. Classes are up to `~ps`, and the explicit
ray order is not canonical. The composites are E8's multi-link composite and
`LocalisedStellar.GeneralMultiCut`'s, with the hypotheses exactly as `wiredCut_multi` and
`wiredCut_genMulti` state them, and K3 is E9's, used as E9 states it. Admissibility is supplied from
outside, as the class of admissible arrows; nothing here shows that interaction tests alone
determine the reusable sector. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification.

**What is not claimed.**
- The equivalence of categories stated as one theorem, and essential surjectivity onto all the
  objects of `C`: E12's `famF_isEquivalence` and `reusableIsoFamObj`, in
  `LocalisedStellar.TermCategoryBridge`.
- That the ray order of `explicitRays` is canonical, or that the representative is unique beyond
  `~ps`: other constellations, `~ps` to it, represent the same class.
- Composites outside the stated hypotheses of `wiredCut_multi` and `wiredCut_genMulti`.
- That `famObj []` is terminal, a unit, or an object for the empty family; every family here is
  nonempty.
- Naturality or structure beyond the statements: no functor record, quasi-inverse or natural
  isomorphism is built; no dependent comprehension, exponential modality or natural copying for
  arbitrary arrows is stated or suggested; and no terminal object is recovered from unrestricted
  interaction.
- A product property proved again: the products are E6's and E8's, Fox's theorem is E5's, and K3 is
  E9's, each used as stated.
- Anything of Lemma S or D2: neither is used here; `IsNegPar` is E1's one inductive, and the copy
  `δ_N` is E3's `copyArrow`, admissible by E3's `commParComonoid_copyArrow`.
- Anything about other regimes.

**The public surface.** All 37 declarations are public, as the promotion's map keeps them: 5 in
the model's namespace and 32 tools in `ExplicitRepresentative`. The map's 38th,
`ExplicitRepresentative.isCMor_of_structure`, is `LocalisedStellar.ComonoidCategoryData`'s from
#468's S4 on, under its name.
- the representative and the headlines: `explicitRays`, `explicitRaysOneOutput`,
  `explicitRays_isAdmissibleArrow`, `famF_eq_cls_explicitRays` and `explicitRays_isCMor`;
- in `ExplicitRepresentative`: `held`, `out`, `rays`, `rays_zero_one`, `rays_reloc`,
  `rays_varBound`, `subst_out`, `tail`, `qOut`, `qRays`, `held_cons`, `route_succ_nat`,
  `route_succ`, `route_zero`, `qOut_succ`, `qRays_reloc`, `admissible_of_qRays`, `repComp_outer`,
  `cutStar`, `cutPos`, `mem_held`, `nodup_held`, `cutPos_lt`, `cutRay_eq`, `kept`, `finRange_cast`,
  `genHeld`, `genFused_eq`, `repComp_gen`, `repComp_cot`, `famTail_famF` and `cls`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`, and equal, for
each of the 37, to its research form's. All three for the headlines
`explicitRays_isAdmissibleArrow`, `famF_eq_cls_explicitRays` and `explicitRays_isCMor`, as the
research build's record has them for `explicitRays_isAdmissibleArrow`, `explicitRep_of`,
`explicitRepCMor_of` and the two wrappers, and for 15 of the tools; `propext` and `Quot.sound` for
`explicitRays`, `explicitRaysOneOutput` (as the record has it) and 16 of the tools; `propext` alone
for `ExplicitRepresentative.route_succ_nat`. The moved `isCMor_of_structure` keeps its `propext` and
`Quot.sound`.

**The records** (#58). Agent K stated K3 by hand: between negative `⅋`-products, the comonoid
morphisms are the typed unary term maps, `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 proved, in its phase 4 (issuecomment-7230482761), the
multi-link composite and K3 for every nonempty family (E8's and E9's), and, in its phase 6
(issuecomment-7232119622), the explicit representative [Lean research, branch
`research/c3-r00-products`]: its statements and that of the composite with several cut rays per
star were committed before any proof (`Probe/R00ExplicitRepStatements.lean`, in a8c8df1, which no
later commit touches); the representative was proved given that composite (7113a91), and so
unconditionally (408998d). Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004, PR E10, its contract in §5), review 33
(issuecomment-7236752909), PP's addendum (issuecomment-7237456343, its §5 for the discharges) and
PP's gate tools (issuecomment-7238176614) set their names, contracts and checks. The review of #464
(issuecomment-7258382249) asked that E10 prove the admissibility and the identification of the
explicit multi-output representatives, rather than assume the representation by the categorical
pairing; the reviews of #463 (issuecomment-7257417444) and #464 asked that the input occurrence
stay part of the morphism.

**Changes from the research proofs.** The probes `Probe/R00ExplicitRepStatements.lean` (blob
024ca65, last changed in a8c8df1), its second and third sections, `Probe/R00ExplicitRep.lean` (blob
defea69, last changed in 7113a91) and `Probe/R00ExplicitRepFinal.lean` (blob 6254934, last changed
in 408998d) of branch `research/c3-r00-products` at 408998d, with statements and proofs unchanged
but for these.
- *The statements are written out.* The probe's statement propositions are not ported: the
  contents of `ExplicitRaysOneOutputStatement`, `ExplicitRepStatement hMGU` and
  `ExplicitRepCMorStatement hMGU`, with their binder names, are the types of
  `explicitRaysOneOutput`, `famF_eq_cls_explicitRays` and `explicitRays_isCMor`.
- *The composites are discharged.* The probe's five theorems that took
  `G : GenMultiCutStatement hMGU` take it no more: `G` is `wiredCut_genMulti hMGU`
  (`LocalisedStellar.GeneralMultiCut`), used directly in `ExplicitRepresentative.repComp_gen` and
  passed on by `repComp_cot`, `cls`, `famF_eq_cls_explicitRays` (the probe's `explicitRep_of`) and
  `explicitRays_isCMor` (`explicitRepCMor_of`). `ExplicitRepresentative.repComp_outer` took
  `T₂ : MultiCutStatement hMGU`, which is E8's `wiredCut_multi hMGU`, through E9's discharged
  `Decomposition.repComp_starsOf`. Their other binders are unchanged, in order (PP's addendum, §5).
  The local `have T₂ : MultiCutStatement hMGU := wiredCut_multi hMGU` of
  `explicitRays_isAdmissibleArrow` and `ExplicitRepresentative.cls` is dropped, and so is the
  argument `T₂` (or `wiredCut_multi hMGU`) of the probe's `decompF_eq_cls_of`,
  `dc_repComp_inner_of` and `dc_repComp_of`, since E9's discharged forms take none.
- *The wrappers are merged.* `Probe/R00ExplicitRepFinal.lean`'s `explicitRep` and
  `explicitRepCMor` restated `explicitRep_of` and `explicitRepCMor_of` with `G` discharged; the
  discharged forms carry their statements, under the names `famF_eq_cls_explicitRays` and
  `explicitRays_isCMor`. Each wrapper's statement is the discharged form of its `_of` theorem, with
  no difference: equal type hashes and identical binder signatures, `(hMGU) (i) (l) (j) (l') (f)`.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's, and its prefix `er_`
  the module namespace `ExplicitRepresentative`, with `cutStar`, `cutPos`, `cutPos_lt` and
  `cutRay_eq` for `er_a`, `er_c`, `er_c_lt` and `er_hu` (the package's clash fixes); the `…_of`
  theorems drop the suffix; `explicitRep_of` is `famF_eq_cls_explicitRays`, `explicitRepCMor_of` is
  `explicitRays_isCMor`, and `famK3F…` are E9's `famF…` (so `er_famTail_famK3F` is
  `ExplicitRepresentative.famTail_famF`).
- The probe's references to other probes are their promoted forms: E9's `decompF`,
  `decompF_eq_cls`, `famF`, `famF_eq_iff`, `famProj_famF` and the `Decomposition` tools for the
  `dc_` ones; E8's `starsOf`, `fusedRays`, `wiredCut_multi`, `famObj`, `famTail`, `parList`,
  `isNegPar_parList` and `CHom`'s laws; E7's `UnaryComposites.isCMor_of_eq` and
  `UnaryComposites.subst_cutSubst_X_of_unary` for `k3_isCMor_of_eq` and
  `k3_subst_cutSubst_X_of_unary`, and `hasVar_of_siteRay` and `repComp_plainSite_congr`; the model's
  `subst_siteRay` (in `LocalisedStellar.Core` since #460) for the probe's `dc_subst_siteRay`; E6's
  `literalObj`, `admCotensor` and `structure_eq_negParObj`; E5's `Cotensor` laws; and E3's
  `copyArrow` and `commParComonoid_copyArrow` for L1's `copyArrow` and `d4_forward`.
- *`IsNegPar` is E1's one inductive*, so the probe's conversion `isNegPar_iff_L1.mp hN`, which is
  `Iff.rfl` since E1, is `hN`, in `commParComonoid_copyArrow hMGU _ hN` (twice).
- *`FamHom`* is E7's abbreviation of `TermCategory.Hom` over `ctxOfList`, with K3's accessors: the
  statements keep their text. `ExplicitRepresentative.genFused_eq`, `held_cons`, `cutRay_eq` and
  `repComp_outer`, and the definition `explicitRays`, which PP's addendum (§3) listed as items that
  a later change of `FamHom` would restate, keep their text, type hashes and binders, and
  `explicitRays` its value hash, as E10 ported them (#468's C3 changes `explicitRays`' value, and
  `cutRay_eq`'s type hash nominally: below). One value changes, declared:
  `ExplicitRepresentative.tail`'s anonymous constructor now builds a `TermCategory.Hom`
  (`TermCategory.Hom.mk`, its fields over `Fin (ctxOfList (j′ :: l″)).len`) where the probe's built
  its structure `FamHom`, with the same text, type and fields.
- The probe's `example`s, on closed homs by `rfl`, are not ported (they are not rows; one of them
  uses the bridge's `famIndexDotX`, E12's).
- The module header is new. Docstrings are made exact, with no change to any statement: the
  hypotheses `G` and `T₂` are named by the theorems that discharge them (`wiredCut_genMulti`,
  `wiredCut_multi`), and the docstrings no longer say "given `G`"; `explicitRays`' no longer cites
  the bridge's `leafAtoms_spec`, and states the input occurrence; the par rule is the model's
  `isAdmissibleArrow_par_iff`, not the main library's; `explicitRaysOneOutput`'s, `tail`'s, `cls`'s
  and the headlines' say what they state and use; and the four lemmas the probe left without one
  have one. Lines longer than 100 characters after the renames are broken, with no other change.

**Changes in #468's C3**: one parameterised constructor of the explicit rays (the plan,
issuecomment-7272529235, C3; its review, issuecomment-7272779396; the review of #466,
issuecomment-7260771042, "Architecture", item 3). Every statement is unchanged, and so are the
names.
- *`explicitRays` is the view at the roots `0, 1` of `ExplicitRepresentative.rays`*, a declared
  change of value: `explicitRays f s` is `ExplicitRepresentative.rays f 0 1 s`. It was written out,
  `+0(π_s)(x)` followed by the output rays at the root `1` of the outputs that the star holds, with
  the filter of `held` and the rays of `out` inlined; `rays_zero_one` equated the two by `rfl`, and
  now holds by definition. The new value is equal to the old one by definition, `held`'s new value
  (below) included. `ExplicitRepresentative.held`, `out` and `rays` come first in the module, so
  that `explicitRays` can be defined through them.
- *`ExplicitRepresentative.held` is the cut layer's fibre enumeration*, a declared change of value:
  `held f s` is `genHeldLeaves φ' s`, the outputs `k` with `φ' k = s`, for
  `φ' k = Fin.cast (Decomposition.leafRoutes_length i l).symm (f.φ k)`, `φ k` cast to the leaves of
  `parList (i :: l)`. It was
  `(List.finRange (j :: l′).length).filter fun k => decide ((f.φ k).val = s.val)`, equal to the new
  value by definition: Lean core decides an equality of `Fin`s by deciding that of their values, and
  `Fin.cast` keeps the value. The two conditions still differ as terms, so the proofs that rewrite
  with them change (below). It takes one cast, on the values of `φ`. `genHeld` keeps its
  statement, now the transport of one fibre enumeration to the other along `Fin.cast` of the
  outputs.
- *The proofs that unfold the two definitions*: `explicitRaysOneOutput` unfolds `rays`, `held`,
  `genHeldLeaves` and `out` as well; it and `held_cons` read the decided equality of `Fin`s as the
  equality of their values (`decide_eq_decide`, `Fin.ext_iff`); `mem_held` and `genHeld` unfold
  `genHeldLeaves`; `kept` takes the star of a held output from the filter, with no `Fin.ext`.
  `nodup_held`'s source is unchanged; its term holds `held`'s new filter.
- *Auxiliary proofs*, a remark: Lean names an auxiliary proof (here those of the bounds for `π_s`
  and `π′_k`, and of the cast along `Decomposition.leafRoutes_length`) after the first declaration
  of the module that needs it. With `held`, `out` and `rays` first, those are named after them
  (`ExplicitRepresentative.held._proof_1`, `out._proof_1`, `out._proof_2`, `rays._proof_1`,
  `rays._proof_2`), where they were named after `explicitRays` (`explicitRays._proof_1` to
  `_proof_5`). The statements of `kept`, `cutRay_eq` and `route_succ`, and the equations of `out`
  and `rays`, cite them: proofs of the same statements.

**Imports.** The module imports the two modules that own what it uses, minimised by the build and
CheckImports; when this module was ported, neither was in the other's closure:
- `LocalisedStellar.FamilyFunctor` (E9), which owns `famF`, `famF_eq_iff` and `famProj_famF`; in
  its closure are E9's `LocalisedStellar.Decomposition` (`decompF`, `decompF_eq_cls` and the
  `Decomposition` tools), E8's `LocalisedStellar.FamilyProducts` (`parList`, `isNegPar_parList`,
  `famObj`, `CHom` and its laws, `famTail`) and `LocalisedStellar.MultiCut` (`wiredCut_multi`;
  `starsOf` and `fusedRays` are E10's module's from #468's C2 on), E7's
  `LocalisedStellar.TermCategoryLists` (`FamHom` and its accessors),
  `LocalisedStellar.UnaryComposites` (`UnaryComposites.subst_cutSubst_X_of_unary`,
  `repComp_plainSite_congr`), `LocalisedStellar.TypedArrows` (`hasVar_of_siteRay`) and
  `LocalisedStellar.OneStarCut` (`cutSubst`), E6's `LocalisedStellar.ReusableComonoids`
  (`literalObj`, `structure_eq_negParObj`), `LocalisedStellar.AdmissibleCotensor` (`admStar`,
  `admCotensor`) and, from #468's S4 on, `LocalisedStellar.ComonoidCategoryData`
  (`ExplicitRepresentative.isCMor_of_structure`, `UnaryComposites.isCMor_of_eq`), E5's
  `LocalisedStellar.FoxTheorem` (`Cotensor.fox`, `Cotensor.pair`, `Cotensor.inj`,
  `Cotensor.unpack_pair`) and `LocalisedStellar.ComonoidCategory` (`IsCMor`, `IsComonoid`), E3's
  `LocalisedStellar.ReusableObjects` (`copyArrow`, `commParComonoid_copyArrow`), and the model's
  modules of arrows, composites and relocations (among them `ArrowStarPolycategory`: `repComp`,
  `repComp_mem`, `named`; `ArrowTensor`: `isAdmissibleArrow_par_iff`; `KernelStarPolycategory`:
  `rootCotensor_isCotensor`; `Admissibility`: `IsAdmissibleArrow.relocate`;
  `PlacementRelocation`: `exists_movesPlacement`);
- `LocalisedStellar.GeneralMultiCut` (this PR), which owns `genHeldLeaves`, `genKeptRays`,
  `genFusedRays` and `wiredCut_genMulti`, and, from #468's C2 on, `starsOf` and `fusedRays`. It was
  not in the closure of the first when this module was ported. From #468's C2 on it is, through
  `LocalisedStellar.MultiCut`, which imports E10's module by way of
  `LocalisedStellar.MultiCutSpecialisation`; the direct import is kept, for E10's composite, which
  this module uses itself.

The probe `Probe/R00ExplicitRep.lean` imported `Probe/R00ExplicitRepStatements.lean`, which imports
the bridge's probe `Probe/R00Bridge.lean` (E12's, `LocalisedStellar.TermCategoryBridge`); no
declaration of the bridge is used here, and `Probe/R00ExplicitRepFinal.lean` imported both
research modules.

**Changes in #468's S4** (the plan of #468's section 2, issuecomment-7278319056, S4, approved with
its constraints in issuecomment-7285254931). One lemma moves out; no other declaration, no
statement and no import changes.
- *`ExplicitRepresentative.isCMor_of_structure`* moves to `LocalisedStellar.ComonoidCategoryData`,
  next to `CObj.eq_of_structure`, with its full name, statement, proof and docstring unchanged. It
  is a model-free fact about the comonoid morphisms of any `S`, so it belongs with E6's adapter, the
  comonoid owner, as #468 asks.
- *Its one user*, `ExplicitRepresentative.cls`, here, uses it under the same name: this module has
  `LocalisedStellar.ComonoidCategoryData` in its closure, through `LocalisedStellar.FamilyFunctor`
  and, below it, `LocalisedStellar.AdmissibleCotensor`. No other declaration of the three libraries
  used it. `explicitRays_isCMor` uses `UnaryComposites.isCMor_of_eq`, which moves there from
  `LocalisedStellar.UnaryComposites` in the same step, likewise.
- *The header*: the tools, the hypotheses (28 declarations here without `hMGU`), the public surface
  (37 declarations), the axioms (16 tools with `propext` and `Quot.sound`) and the imports' closure.
  The account of the research port keeps the names and owners of that time.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The constructor, at any roots -/

section Constructor

variable {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}

/-- **The outputs that the star of the input leaf `s` holds**: the `k` with `φ k = s`, in increasing
order. It is the cut layer's fibre enumeration, `genHeldLeaves`, of `φ` read at the leaves of
`parList (i :: l)`: `φ k` is cast along E9's `Decomposition.leafRoutes_length`. -/
def ExplicitRepresentative.held (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    List (Fin (j :: l').length) :=
  genHeldLeaves (fun k => Fin.cast (Decomposition.leafRoutes_length i l).symm (f.φ k)) s

/-- **The output ray of `k` at the root `r`**: `−r(π′_k)(t_k)`. -/
def ExplicitRepresentative.out (f : FamHom (i :: l) (j :: l')) (r : Nat)
    (k : Fin (j :: l').length) :
    Term signature :=
  siteRay false
    (.address (r,
      (parList (j :: l')).leafRoutes[Fin.cast (Decomposition.leafRoutes_length j l').symm k]))
    (f.t k)

/-- **The star of the input leaf `s` at the roots `r₀, r₁`**: `+r₀(π_s)(x)`, then the output rays
at `r₁` of the outputs that it holds. The one constructor of the representative's stars:
`explicitRays` is its view at the roots `0, 1`. -/
def ExplicitRepresentative.rays (f : FamHom (i :: l) (j :: l')) (r₀ r₁ : Nat)
    (s : Fin (parList (i :: l)).leafRoutes.length) : List (Term signature) :=
  siteRay true (.address (r₀, (parList (i :: l)).leafRoutes[s])) X ::
    (ExplicitRepresentative.held f s).map (ExplicitRepresentative.out f r₁)

end Constructor

/-! ## The explicit representative -/

/-- **The explicit representative of `famF f`, star by star.** For `f : FamHom (i :: l) (j :: l′)`
and the input leaf `s`, the star is `+0(π_s)(x)`, followed by `−1(π′_k)(t_k)` for each output `k`
with `φ k = s`, in increasing `k`. An input that no output uses keeps the discard `[+0(π_s)(x)]`.
The star of `s` carries exactly the outputs `k` with `f.φ k = s`, whatever their terms, ground ones
included: the input occurrence is part of the data. It is the view at the roots `0, 1` of the one
parameterised constructor, `ExplicitRepresentative.rays f 0 1 s`.

The indices. The stars are indexed by the leaves of `parList (i :: l)`, as in E9's
`Decomposition.rays`, while `f` is indexed by `Fin (i :: l).length` and `Fin (j :: l′).length`. The
lengths agree, but not by definition (E9's `Decomposition.leafRoutes_length`). So `φ k = s`
compares the values (`ExplicitRepresentative.held`), and `π′_k` reads the leaf routes of
`parList (j :: l′)` at `k` through `Fin.cast` (`ExplicitRepresentative.out`). -/
def explicitRays {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}
    (f : FamHom (i :: l) (j :: l')) (s : Fin (parList (i :: l)).leafRoutes.length) :
    List (Term signature) :=
  ExplicitRepresentative.rays f 0 1 s

/-! ## One output -/

/-- **For one output, `explicitRays` is E9's `Decomposition.rays`.** For `f : i :: l → [j]`, the
star of the input leaf `s` is `[+0(π_s)(x), −1([])(t 0)]` if `s = φ 0`, and `[+0(π_s)(x)]`
otherwise, the one leaf route of `parList [j] = X_j^⊥` being `[]`: E9's `Q_{φ 0, t 0}`, the
representative of `decompF (φ 0, t 0)` in `decompF_eq_cls`. The proof: `List.finRange 1` is `[0]`,
and the star of `s` holds the output exactly when `φ 0 = s`. -/
theorem explicitRaysOneOutput :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (f : FamHom (i :: l) [j])
      (s : Fin (parList (i :: l)).leafRoutes.length),
      explicitRays f s =
        Decomposition.rays (parList (i :: l)) 0 1 (f.φ ⟨0, Nat.zero_lt_one⟩).val
          (f.t ⟨0, Nat.zero_lt_one⟩) s := by
  intro i l j f s
  unfold explicitRays ExplicitRepresentative.rays ExplicitRepresentative.held genHeldLeaves
    ExplicitRepresentative.out Decomposition.rays
  have h1 : List.finRange ([j] : List Nat).length = [⟨0, Nat.zero_lt_one⟩] := rfl
  have hd : decide (Fin.cast (Decomposition.leafRoutes_length i l).symm
      (f.φ ⟨0, Nat.zero_lt_one⟩) = s) = decide ((f.φ ⟨0, Nat.zero_lt_one⟩).val = s.val) :=
    decide_eq_decide.mpr Fin.ext_iff
  rw [h1, List.filter_cons, List.filter_nil, hd]
  by_cases h : (f.φ ⟨0, Nat.zero_lt_one⟩).val = s.val
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right (fun e => h (of_decide_eq_true e)), ite_eq_right (fun e => h e.symm)]
    rfl

/-! ## The rays, at any roots -/

section Rays

variable {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}

/-- **At the roots `0, 1` it is `explicitRays`**, by definition. -/
theorem ExplicitRepresentative.rays_zero_one (f : FamHom (i :: l) (j :: l')) :
    ExplicitRepresentative.rays f 0 1 = explicitRays f := rfl

/-- **Naming moves its roots by the table.** -/
theorem ExplicitRepresentative.rays_reloc {L : List Nat} {hL : L.Nodup}
    (f : FamHom (i :: l) (j :: l'))
    (r₀ r₁ : Nat) (s : Fin (parList (i :: l)).leafRoutes.length) :
    (ExplicitRepresentative.rays f r₀ r₁ s).map (tableReloc L hL).ray =
      ExplicitRepresentative.rays f (tableIndex L r₀) (tableIndex L r₁) s := by
  simp only [ExplicitRepresentative.rays, ExplicitRepresentative.out, List.map_cons, List.map_map,
    Function.comp_def, Decomposition.tableReloc_ray]
  rfl

/-- **The variables of its rays**: `x` alone, every `t_k` being unary. -/
theorem ExplicitRepresentative.rays_varBound (f : FamHom (i :: l) (j :: l')) (r₀ r₁ : Nat) :
    ∀ s, ∀ r ∈ ExplicitRepresentative.rays f r₀ r₁ s, ∀ y, r.HasVar y → y < 1 := by
  intro s r hr y hy
  simp only [ExplicitRepresentative.rays, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨k, -, rfl⟩
  · have : 0 = y := hasVar_of_siteRay hy
    omega
  · have := (f.typed k).isUnary.2 y (hasVar_of_siteRay hy)
    omega

/-- **An output ray is kept by a cut's substitution** `cutSubst X N`: its payload is unary. -/
theorem ExplicitRepresentative.subst_out (f : FamHom (i :: l) (j :: l')) (r N : Nat)
    (k : Fin (j :: l').length) :
    Term.subst (cutSubst X N) (ExplicitRepresentative.out f r k) =
      ExplicitRepresentative.out f r k := by
  unfold ExplicitRepresentative.out
  rw [subst_siteRay, UnaryComposites.subst_cutSubst_X_of_unary (f.typed k).isUnary.2]

/-- **`f` on the outputs after the first**, `k ↦ (φ (k + 1), t (k + 1))`, a hom of `Fam_×(M)`
(E7's `FamHom`, built as a `TermCategory.Hom`). -/
def ExplicitRepresentative.tail {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l'')) :
    FamHom (i :: l) (j' :: l'') :=
  ⟨fun k => f.φ k.succ, fun k => f.t k.succ, fun k => f.typed k.succ⟩

/-- **The output ray of `k` over `X_j^⊥, D`**: `−r₁(t_0)` for the first output, and
`−r₂(π″_{k−1})(t_k)` for the others, `π″_{k−1}` being `π′_k` without its first branch. -/
def ExplicitRepresentative.qOut (f : FamHom (i :: l) (j :: l')) (r₁ r₂ : Nat)
    (k : Fin (j :: l').length) :
    Term signature :=
  if k.val = 0 then siteRay false (.address (r₁, [])) (f.t k)
  else siteRay false (.address (r₂,
    ((parList (j :: l')).leafRoutes[Fin.cast (Decomposition.leafRoutes_length j l').symm k]).tail))
      (f.t k)

/-- **The unpacked pairing, star by star**: `+r₀(π_s)(x)`, then the output rays of
`ExplicitRepresentative.qOut`. -/
def ExplicitRepresentative.qRays (f : FamHom (i :: l) (j :: l')) (r₀ r₁ r₂ : Nat)
    (s : Fin (parList (i :: l)).leafRoutes.length) : List (Term signature) :=
  siteRay true (.address (r₀, (parList (i :: l)).leafRoutes[s])) X ::
    (ExplicitRepresentative.held f s).map (ExplicitRepresentative.qOut f r₁ r₂)

/-- **The held outputs, the first apart**: `0` if `φ 0 = s`, then the held outputs of `f_tail`,
each moved up by one. -/
theorem ExplicitRepresentative.held_cons {j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    ExplicitRepresentative.held f s = if (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val then
        ⟨0, Nat.zero_lt_succ _⟩ ::
          (ExplicitRepresentative.held (ExplicitRepresentative.tail f) s).map Fin.succ
      else (ExplicitRepresentative.held (ExplicitRepresentative.tail f) s).map Fin.succ := by
  have hfr : List.finRange (j :: j' :: l'').length =
      (⟨0, Nat.zero_lt_succ _⟩ : Fin (j :: j' :: l'').length) ::
        (List.finRange (j' :: l'').length).map Fin.succ := List.finRange_succ
  have hd : decide (Fin.cast (Decomposition.leafRoutes_length i l).symm
      (f.φ ⟨0, Nat.zero_lt_succ _⟩) = s) = decide ((f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val) :=
    decide_eq_decide.mpr Fin.ext_iff
  unfold ExplicitRepresentative.held genHeldLeaves
  rw [hfr, List.filter_cons, List.filter_map, hd]
  by_cases h : (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (of_decide_eq_true e)), ite_eq_right h]
    rfl

/-- **The leaf routes of `parList (j :: j′ :: l″)` past the first**: `r :: π″`. -/
theorem ExplicitRepresentative.route_succ_nat {j' : Nat} {l'' : List Nat} (n : Nat)
    (h : n + 1 < (parList (j :: j' :: l'')).leafRoutes.length)
    (h' : n < (parList (j' :: l'')).leafRoutes.length) :
    (parList (j :: j' :: l'')).leafRoutes[n + 1] =
      .right :: (parList (j' :: l'')).leafRoutes[n] := by
  simp only [Decomposition.leafRoutes_cons, List.getElem_cons_succ, List.getElem_map]

/-- **The same, read through the casts of the indices.** -/
theorem ExplicitRepresentative.route_succ {j' : Nat} {l'' : List Nat} (k : Fin (j' :: l'').length) :
    (parList (j :: j' :: l'')).leafRoutes[Fin.cast
        (Decomposition.leafRoutes_length j (j' :: l'')).symm k.succ] =
      .right ::
        (parList (j' :: l'')).leafRoutes[Fin.cast
          (Decomposition.leafRoutes_length j' l'').symm k] := by
  simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_succ]
  exact ExplicitRepresentative.route_succ_nat _ _ _

/-- **And the first**: `[l]`. -/
theorem ExplicitRepresentative.route_zero {j' : Nat} {l'' : List Nat}
    (k : Fin (j :: j' :: l'').length)
    (hk : k.val = 0) :
    (parList (j :: j' :: l'')).leafRoutes[Fin.cast
        (Decomposition.leafRoutes_length j (j' :: l'')).symm k] =
      [.left] := by
  obtain ⟨k, hk'⟩ := k
  simp only at hk
  subst hk
  rfl

/-- **`ExplicitRepresentative.qOut` past the first output is the output ray of `f_tail`.** -/
theorem ExplicitRepresentative.qOut_succ {j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    (r₁ r₂ : Nat) (k : Fin (j' :: l'').length) :
    ExplicitRepresentative.qOut f r₁ r₂ k.succ =
      ExplicitRepresentative.out (ExplicitRepresentative.tail f) r₂ k := by
  unfold ExplicitRepresentative.qOut ExplicitRepresentative.out
  rw [ite_eq_right (show ¬ (k.succ.val = 0) from Nat.succ_ne_zero k.val),
    ExplicitRepresentative.route_succ]
  rfl

/-- **The relocation of the unpacked pairing is `explicitRays`**: a relocation that keeps the root
`0` and moves the roots `1` and `2` to `(1, [l])` and `(1, [r])` sends `−1(t_0)` to `−1([l])(t_0)`
and `−2(π″)(t)` to `−1(r :: π″)(t)`. -/
theorem ExplicitRepresentative.qRays_reloc {j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    {ρ : SiteRelocation} (h₀ : ρ.MovesBelow (0, []) (0, []))
    (h₁ : ρ.MovesBelow (1, []) (1, [.left])) (h₂ : ρ.MovesBelow (2, []) (1, [.right]))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    (ExplicitRepresentative.qRays f 0 1 2 s).map ρ.ray = explicitRays f s := by
  rw [← ExplicitRepresentative.rays_zero_one]
  unfold ExplicitRepresentative.qRays ExplicitRepresentative.rays
  rw [List.map_cons, List.map_map]
  congr 1
  · rw [relocate_siteRay]
    exact congrArg (fun ℓ => siteRay true ℓ X) (h₀ _)
  · refine List.map_congr_left fun k _ => ?_
    show ρ.ray (ExplicitRepresentative.qOut f 1 2 k) = ExplicitRepresentative.out f 1 k
    by_cases hk : k.val = 0
    · unfold ExplicitRepresentative.qOut ExplicitRepresentative.out
      rw [ite_eq_left hk, relocate_siteRay, ExplicitRepresentative.route_zero k hk]
      exact congrArg (fun ℓ => siteRay false ℓ (f.t k)) (h₁ [])
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin (j' :: l'').length, k = k'.succ :=
        ⟨⟨k.val - 1, by have := k.isLt; simp at this ⊢; omega⟩, Fin.ext (by simp; omega)⟩
      rw [ExplicitRepresentative.qOut_succ]
      unfold ExplicitRepresentative.out
      rw [relocate_siteRay, ExplicitRepresentative.route_succ]
      exact congrArg (fun ℓ => siteRay false ℓ _) (h₂ _)

end Rays

/-! ## Admissibility, unconditionally -/

section Admissible

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **From the unpacked pairing to `E`**: if `⊎ₛ [ExplicitRepresentative.qRays f 0 1 2 s]` is an
admissible arrow over `N^⊥, X_j^⊥, D` at the roots, then `E` is one over `N^⊥, M`. A relocation
that moves `X_j^⊥` and `D` to the children of the root `1` sends the one to the other
(`ExplicitRepresentative.qRays_reloc`, the model's `IsAdmissibleArrow.relocate`), and the model's
par rule (`isAdmissibleArrow_par_iff`) reads the children as `M`. -/
theorem ExplicitRepresentative.admissible_of_qRays {i : Nat} {l : List Nat} {j j' : Nat}
    {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    (hP : IsAdmissibleArrow
      (rootPlacement [(parList (i :: l)).dual, .negAtom j, parList (j' :: l'')] 0)
      (starsOf (ExplicitRepresentative.qRays f 0 1 2))) :
    IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: j' :: l'')] 0)
      (starsOf (explicitRays f)) := by
  have hP' : IsAdmissibleArrow
      [(Formula.negAtom j, ((1, []) : SequentVertex)),
        (parList (j' :: l''), ((2, []) : SequentVertex)),
        ((parList (i :: l)).dual, ((0, []) : SequentVertex))]
      (starsOf (ExplicitRepresentative.qRays f 0 1 2)) :=
    hP.perm (List.perm_append_comm
      (l₁ := [((parList (i :: l)).dual, ((0, []) : SequentVertex))])
      (l₂ := [(Formula.negAtom j, ((1, []) : SequentVertex)),
        (parList (j' :: l''), ((2, []) : SequentVertex))]))
  have hΘ' : PlacedApart [(Formula.negAtom j, child ((1, []) : SequentVertex) .left),
      (parList (j' :: l''), child ((1, []) : SequentVertex) .right),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))] :=
    PlacedApart.children (C := parList (j :: j' :: l''))
      (rootsAt_apart (l := [(parList (j :: j' :: l''), 1), ((parList (i :: l)).dual, 0)])
        (by simp))
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement
    (Θ := [(Formula.negAtom j, ((1, []) : SequentVertex)),
      (parList (j' :: l''), ((2, []) : SequentVertex)),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))])
    (Θ' := [(Formula.negAtom j, child ((1, []) : SequentVertex) .left),
      (parList (j' :: l''), child ((1, []) : SequentVertex) .right),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))]) rfl hP'.arrow.apart hΘ' []
    (fun _ _ _ hc => absurd hc List.not_mem_nil)
  have hR := hP'.relocate hρ
  rw [Decomposition.relocate_starsOf] at hR
  have e : (fun s => (ExplicitRepresentative.qRays f 0 1 2 s).map ρ.ray) = explicitRays f :=
    funext (ExplicitRepresentative.qRays_reloc f hρ.tail.tail.head hρ.head hρ.tail.head)
  rw [e] at hR
  exact ((isAdmissibleArrow_par_iff hMGU).mp hR).perm (List.Perm.swap _ _ [])

/-- **`E_{f_tail} ∘₂ I`, on representatives**, `I = Q_{φ 0, t 0} ∘₁ δ_N` the inner composite: the
cut at `N`, index `3`, `I` at `0, 3, 1` and `E_{f_tail}` at `4, 2`. Each star `s` of `I` holds one
cut ray, `−3(π_s)(x)`, fused with the star `s` of `E_{f_tail}`; the result is the unpacked pairing.
As E9's `Decomposition.repComp_outer`, with `E_{f_tail}` in place of `Q`: E8's `wiredCut_multi`
computes the cut, through E9's `Decomposition.repComp_starsOf`. -/
theorem ExplicitRepresentative.repComp_outer {i : Nat} {l : List Nat}
    {j j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (hT : IsAdmissibleArrow
      (rootPlacement ([] ++ (parList (i :: l)).dual :: [parList (j' :: l'')]) 0)
      (starsOf (explicitRays (ExplicitRepresentative.tail f))))
    (hI : IsAdmissibleArrow
      (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [Formula.negAtom j]) 0)
      (starsOf (Decomposition.innerRays (parList (i :: l)) 0 1 2
        (f.φ ⟨0, Nat.zero_lt_succ _⟩).val (f.t ⟨0, Nat.zero_lt_succ _⟩)))) :
    PlainSiteEquivalent
      (repComp hMGU (parList (i :: l)) [] [parList (j' :: l'')] [(parList (i :: l)).dual]
        [.negAtom j] (starsOf (explicitRays (ExplicitRepresentative.tail f)))
        (starsOf (Decomposition.innerRays (parList (i :: l)) 0 1 2
          (f.φ ⟨0, Nat.zero_lt_succ _⟩).val (f.t ⟨0, Nat.zero_lt_succ _⟩))))
      (starsOf (ExplicitRepresentative.qRays f 0 1 2)) := by
  have hN := isNegPar_parList (i :: l)
  have hu₀ : ∀ x, (f.t ⟨0, Nat.zero_lt_succ _⟩).HasVar x → x = 0 :=
    (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2
  have ef := Decomposition.named_starsOf (Q := leftNames (parList (i :: l)) []
      [parList (j' :: l'')] [(parList (i :: l)).dual] [.negAtom j]) rfl (l := [0, 3, 1])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil))) hI (PlainSiteEquivalent.refl _)
  simp only [Decomposition.innerRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (Decomposition.innerRays (parList (i :: l)) 0 3 1
    (f.φ ⟨0, Nat.zero_lt_succ _⟩).val (f.t ⟨0, Nat.zero_lt_succ _⟩))) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames (parList (i :: l)) []
      [parList (j' :: l'')] [(parList (i :: l)).dual] [.negAtom j]) rfl (l := [4, 2])
      (hl := by decide)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil)) hT
      (xs := ExplicitRepresentative.rays (ExplicitRepresentative.tail f) 0 1)
      (PlainSiteEquivalent.refl _)
  simp only [ExplicitRepresentative.rays_reloc] at eg
  change PlainSiteEquivalent _
    (starsOf (ExplicitRepresentative.rays (ExplicitRepresentative.tail f) 4 2)) at eg
  have h := Decomposition.repComp_starsOf hMGU hN hI hT ef eg id some
    (fun s q' => by simp [eq_comm])
    (fun _ => 1) (fun _ => 0) (fun _ => by unfold Decomposition.innerRays; split <;> simp)
    (fun _ => by simp [ExplicitRepresentative.rays]) (fun _ => X)
    (fun q' => by unfold Decomposition.innerRays; split <;> simp [cutIdx])
    (fun q' => by simp [ExplicitRepresentative.rays, cutIdx]) (N := 1)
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
        · have := hu₀ y (hasVar_of_siteRay hy)
          omega
      · rcases hr with rfl | rfl
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have : 0 = y := hasVar_of_siteRay hy
          omega)
  refine h.trans (Decomposition.plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  have hmap : ((ExplicitRepresentative.held (ExplicitRepresentative.tail f) s).map
        (ExplicitRepresentative.out (ExplicitRepresentative.tail f) 2)).map
      (Term.subst (cutSubst X 1)) =
      ((ExplicitRepresentative.held (ExplicitRepresentative.tail f) s).map Fin.succ).map
        (ExplicitRepresentative.qOut f 1 2) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun k _ =>
      (ExplicitRepresentative.subst_out (ExplicitRepresentative.tail f) 2 1 k).trans
        (ExplicitRepresentative.qOut_succ f 1 2 k).symm
  unfold fusedRays
  show (Decomposition.innerRays (parList (i :: l)) 0 3 1 (f.φ ⟨0, Nat.zero_lt_succ _⟩).val
      (f.t ⟨0, Nat.zero_lt_succ _⟩) s).eraseIdx 1 ++
      ((ExplicitRepresentative.rays (ExplicitRepresentative.tail f) 4 2 s).eraseIdx 0).map
        (Term.subst (cutSubst X 1)) =
    ExplicitRepresentative.qRays f 0 1 2 s
  unfold ExplicitRepresentative.qRays
  rw [ExplicitRepresentative.held_cons f s]
  simp only [Decomposition.innerRays, ExplicitRepresentative.rays, List.cons_append,
    List.nil_append, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  rw [hmap]
  by_cases h0 : (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val
  · rw [ite_eq_left h0.symm, ite_eq_left h0]
    rfl
  · rw [ite_eq_right (fun e => h0 e.symm), ite_eq_right h0]
    rfl

include hMGU in
/-- **The explicit representative is an admissible arrow**, unconditionally:
`⊎ₛ [explicitRays f s]` over `(parList (i :: l))^⊥, parList (j :: l′)` at the roots, with no
hypothesis beyond `hMGU`. By induction on the outputs, as a composite of admissible arrows
(`repComp_mem`), with no test built: for one output it is `Q_{φ 0, t 0}` (E9's `decompF_eq_cls`);
for more, the unpacked pairing `E_{f_tail} ∘₂ (Q_{φ 0, t 0} ∘₁ δ_N)` is admissible
(`repComp_mem`), is `⊎ₛ [ExplicitRepresentative.qRays f 0 1 2 s]` (E9's
`Decomposition.repComp_inner`, `ExplicitRepresentative.repComp_outer`), and gives `E` by a
relocation and the model's par rule (`ExplicitRepresentative.admissible_of_qRays`). Its composites
are computed by E8's `wiredCut_multi`; `wiredCut_genMulti` is not used. -/
theorem explicitRays_isAdmissibleArrow (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) :
    IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
      (starsOf (explicitRays f)) := by
  induction l' generalizing j with
  | nil =>
    obtain ⟨h, -⟩ := decompF_eq_cls hMGU i l j
      ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩
    have e : explicitRays f = Decomposition.rays (parList (i :: l)) 0 1
        (f.φ ⟨0, Nat.zero_lt_one⟩).val (f.t ⟨0, Nat.zero_lt_one⟩) :=
      funext (explicitRaysOneOutput i l j f)
    rw [e]
    exact h
  | cons j' l'' ih =>
    have K := isAdmissibleArrow_closed hMGU
    have hN := isNegPar_parList (i :: l)
    obtain ⟨hQ, -⟩ := decompF_eq_cls hMGU i l j
      ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩, ⟨f.t ⟨0, Nat.zero_lt_succ _⟩,
        f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩
    have hδ : IsAdmissibleArrow
        (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [parList (i :: l)]) 0)
        (copyArrow (parList (i :: l))) :=
      (commParComonoid_copyArrow hMGU _ hN).1
    have eI := Decomposition.repComp_inner hMGU hN (γ := j) hQ
    rw [UnaryComposites.subst_cutSubst_X_of_unary
      (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2] at eI
    have hI := (IsAdmissibleArrow.congr eI).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [.negAtom j]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [parList (i :: l)]) hQ hδ)
    have hT := ih j' (ExplicitRepresentative.tail f)
    have eP := ExplicitRepresentative.repComp_outer hMGU f hT hI
    have hP := (IsAdmissibleArrow.congr eP).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [.negAtom j]) hT hI)
    exact ExplicitRepresentative.admissible_of_qRays hMGU f hP

end Admissible

/-! ## The cut at the compound output: the leaves and their stars -/

section Leaves

variable {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}

/-- **The star of `E` that holds the cut ray of the output leaf `q`**: that of the input `φ q`. -/
def ExplicitRepresentative.cutStar (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) :
    Fin (parList (i :: l)).leafRoutes.length :=
  Fin.cast (Decomposition.leafRoutes_length i l).symm
    (f.φ (Fin.cast (Decomposition.leafRoutes_length j l') q))

/-- **The position of that cut ray in its star**: one past the position of `q` among the held
outputs, the input ray being first. -/
def ExplicitRepresentative.cutPos (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) : Nat :=
  (ExplicitRepresentative.held f (ExplicitRepresentative.cutStar f q)).idxOf
    (Fin.cast (Decomposition.leafRoutes_length j l') q) + 1

/-- **The output `q` is held by its star.** -/
theorem ExplicitRepresentative.mem_held (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) :
    Fin.cast (Decomposition.leafRoutes_length j l') q ∈
      ExplicitRepresentative.held f (ExplicitRepresentative.cutStar f q) := by
  unfold ExplicitRepresentative.held genHeldLeaves ExplicitRepresentative.cutStar
  rw [List.mem_filter]
  exact ⟨List.mem_finRange _, decide_eq_true rfl⟩

/-- **The held outputs have no repetition.** -/
theorem ExplicitRepresentative.nodup_held (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) : (ExplicitRepresentative.held f s).Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

/-- **The position of the cut ray of `q` is in its star.** -/
theorem ExplicitRepresentative.cutPos_lt (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) :
    ExplicitRepresentative.cutPos f q <
      (ExplicitRepresentative.rays f 0 3 (ExplicitRepresentative.cutStar f q)).length := by
  have := List.idxOf_lt_length_of_mem (ExplicitRepresentative.mem_held f q)
  simp only [ExplicitRepresentative.cutPos, ExplicitRepresentative.rays, List.length_cons,
    List.length_map]
  omega

/-- **The cut ray of `q` is there**: `−3(π′_q)(t_q)`. -/
theorem ExplicitRepresentative.cutRay_eq (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) :
    (ExplicitRepresentative.rays f 0 3 (ExplicitRepresentative.cutStar f q))[
        ExplicitRepresentative.cutPos f q]'(ExplicitRepresentative.cutPos_lt f q) =
      siteRay false (.address (3, (parList (j :: l')).leafRoutes[q]))
        (f.t (Fin.cast (Decomposition.leafRoutes_length j l') q)) := by
  have hlt := List.idxOf_lt_length_of_mem (ExplicitRepresentative.mem_held f q)
  simp only [ExplicitRepresentative.rays, ExplicitRepresentative.cutPos, List.getElem_cons_succ,
    List.getElem_map, List.getElem_idxOf hlt]
  rfl

/-- **A star of `E` keeps its input ray alone**: every position past the first is that of a cut
ray, one past the position of a held output. -/
theorem ExplicitRepresentative.kept (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    genKeptRays (ExplicitRepresentative.rays f 0 3) (ExplicitRepresentative.cutStar f)
        (ExplicitRepresentative.cutPos f) s =
      [siteRay true (.address (0, (parList (i :: l)).leafRoutes[s])) X] := by
  unfold genKeptRays ExplicitRepresentative.rays
  rw [List.zipIdx_cons, List.filter_cons]
  have h0 : decide (∀ q, ExplicitRepresentative.cutStar f q = s →
      (siteRay true (.address (0, (parList (i :: l)).leafRoutes[s])) X, 0).2 ≠
        ExplicitRepresentative.cutPos f q) =
        true :=
    decide_eq_true fun q _ => by unfold ExplicitRepresentative.cutPos; omega
  rw [ite_eq_left h0, List.map_cons]
  congr 1
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨r, p⟩ hrp hdec
  have hall := of_decide_eq_true hdec
  obtain ⟨h1, h2, -⟩ := List.mem_zipIdx hrp
  simp only [List.length_map] at h2
  have hp : p - 1 < (ExplicitRepresentative.held f s).length := by omega
  obtain ⟨q, hq⟩ : ∃ q : Fin (parList (j :: l')).leafRoutes.length,
      Fin.cast (Decomposition.leafRoutes_length j l') q =
        (ExplicitRepresentative.held f s)[p - 1] :=
    ⟨Fin.cast (Decomposition.leafRoutes_length j l').symm _, rfl⟩
  have hk := List.getElem_mem hp
  rw [← hq] at hk
  have haq : ExplicitRepresentative.cutStar f q = s :=
    of_decide_eq_true (List.mem_filter.mp hk).2
  refine hall q haq ?_
  show p = (ExplicitRepresentative.held f (ExplicitRepresentative.cutStar f q)).idxOf
    (Fin.cast (Decomposition.leafRoutes_length j l') q) + 1
  rw [haq, hq, (ExplicitRepresentative.nodup_held f s).idxOf_getElem (p - 1) hp]
  omega

/-- **Casting the indices of `List.finRange n` along `n = n'`** gives `List.finRange n'`. -/
theorem ExplicitRepresentative.finRange_cast {n n' : Nat} (h : n = n') :
    (List.finRange n).map (Fin.cast h) = List.finRange n' := by
  apply List.ext_getElem (by simp [h])
  intro m h₁ h₂
  simp

/-- **The leaves that a star of `E` holds are its outputs**, in increasing order. -/
theorem ExplicitRepresentative.genHeld (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    (genHeldLeaves (ExplicitRepresentative.cutStar f) s).map
      (Fin.cast (Decomposition.leafRoutes_length j l')) = ExplicitRepresentative.held f s := by
  unfold ExplicitRepresentative.held genHeldLeaves
  rw [← ExplicitRepresentative.finRange_cast (Decomposition.leafRoutes_length j l'),
    List.filter_map]
  congr 1

/-- **The fused stars of `∂ ∘ E` are those of the unpacked pairing**: the input ray, then for each
held output `k` the wire of `π′_k` off its cut ray, `−1(x)` for `k = 0` and `−2(π″_{k−1})(x)` for
the others, under the substitution that sends `x` to `t_k`. -/
theorem ExplicitRepresentative.genFused_eq {j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    genFusedRays (ExplicitRepresentative.rays f 0 3)
        (Decomposition.cotRays (parList (j :: j' :: l'')) 4 1 2) (ExplicitRepresentative.cutStar f)
        (ExplicitRepresentative.cutPos f) (fun _ => 0)
        (fun q => f.t (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q)) 1 1 s =
      ExplicitRepresentative.qRays f 0 1 2 s := by
  have hF : ∀ (q : Fin (parList (j :: j' :: l'')).leafRoutes.length) (n : Nat),
      ((Decomposition.cotRays (parList (j :: j' :: l'')) 4 1 2 q).eraseIdx 0).map
        (Term.subst
          (cutSubst (f.t (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q)) n)) =
      [ExplicitRepresentative.qOut f 1 2
        (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q)] := by
    intro q n
    unfold Decomposition.cotRays ExplicitRepresentative.qOut
    by_cases hq : q.val = 0
    · rw [ite_eq_left hq,
        ite_eq_left
          (show (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q).val = 0 from hq)]
      rfl
    · rw [ite_eq_right hq,
        ite_eq_right
          (show ¬ (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q).val = 0 from hq)]
      rfl
  unfold genFusedRays ExplicitRepresentative.qRays
  simp only [hF]
  rw [ExplicitRepresentative.kept f s, ← List.map_eq_flatMap, ← ExplicitRepresentative.genHeld f s,
    List.map_map]
  rfl

end Leaves

/-! ## The class, through the multi-link composite with several cut rays per star -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A composite through the multi-link composite with several cut rays per star**: the analogue
of E9's `Decomposition.repComp_starsOf` for `wiredCut_genMulti`. `repComp` names the operands;
named, they are `~ps` to constellations of stars given by lists, members of the two sides of the
cut, and `wiredCut_genMulti` computes their wired cut. Only the cut rays are asked for: the free
rays come from the members' admissibility (E9's `Decomposition.free_X`, `Decomposition.free_Y`). -/
theorem ExplicitRepresentative.repComp_gen {A : Formula} (hA : IsNegPar A)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f)
    (hg : IsAdmissibleArrow (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    {m : Nat} {xs : Fin m → List (Term signature)}
    {ys : Fin A.leafRoutes.length → List (Term signature)}
    (ef : PlainSiteEquivalent (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) (starsOf xs))
    (eg : PlainSiteEquivalent (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, A.leafRoutes[q])) (u q))
    (hv : ∀ q, (ys q)[d q]'(hd q) =
      siteRay true (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, A.leafRoutes[q])) X)
    {N : Nat} (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    {K : Nat} (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (starsOf (genFusedRays xs ys a c d u N K)) := by
  have Kc := isAdmissibleArrow_closed hMGU
  have hF := Kc.perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU Kc hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := Kc.perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU Kc hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hX := (IsAdmissibleArrow.congr ef).mp hF
  have hY := (IsAdmissibleArrow.congr eg).mp hG
  have hap := repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂
  have e := wiredCut_genMulti hMGU hA hap xs ys hX.arrow.mem hY.arrow.mem a c d hc hd u hu hv
    (Decomposition.free_X hap hX a c hc u hu) (Decomposition.free_Y hap hY d hd hv) hN hK
  rw [repComp_eq]
  exact (PlainSiteEquivalent.wiredCut hMGU ef eg).trans (PlainSiteEquivalent.of_equivalent e)

/-- **`∂ ∘ E`, on representatives**: the cut at the compound output `M`, index `3`, `E` at `0, 3`
and the cotensor's arrow at `4, 1, 2`, one wire per leaf of `M` (E9's
`Decomposition.cotensor_equiv`). The star `s` of `E` holds the cut rays of all the outputs `k` with
`φ k = s`, so `wiredCut_genMulti` computes the cut (`ExplicitRepresentative.repComp_gen`); the
result is the unpacked pairing (`ExplicitRepresentative.genFused_eq`). -/
theorem ExplicitRepresentative.repComp_cot {i : Nat} {l : List Nat} {j j' : Nat}
    {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (hE : IsAdmissibleArrow
      (rootPlacement ([(parList (i :: l)).dual] ++ parList (j :: j' :: l'') :: []) 0)
      (starsOf (explicitRays f))) :
    PlainSiteEquivalent
      (repComp hMGU (parList (j :: j' :: l'')) [] [.negAtom j, parList (j' :: l'')]
        [(parList (i :: l)).dual] []
        (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, []))
        (starsOf (explicitRays f)))
      (starsOf (ExplicitRepresentative.qRays f 0 1 2)) := by
  have hM := isNegPar_parList (j :: j' :: l'')
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (parList (j :: j' :: l'')).dual ::
      [.negAtom j, parList (j' :: l'')]) 0)
      (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU _ _).over
  have ef := Decomposition.named_starsOf (Q := leftNames (parList (j :: j' :: l''))
      [] [.negAtom j, parList (j' :: l'')] [(parList (i :: l)).dual] []) rfl (l := [0, 3])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil)) hE
      (xs := ExplicitRepresentative.rays f 0 1) (PlainSiteEquivalent.refl _)
  simp only [ExplicitRepresentative.rays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (ExplicitRepresentative.rays f 0 3)) at ef
  have eg := Decomposition.named_starsOf (Q := rightNames (parList (j :: j' :: l''))
      [] [.negAtom j, parList (j' :: l'')] [(parList (i :: l)).dual] []) rfl (l := [4, 1, 2])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil))) hg
      (PlainSiteEquivalent.of_equivalent (Decomposition.cotensor_equiv j j' l'' 1 2))
  simp only [Decomposition.cotRays_reloc] at eg
  change PlainSiteEquivalent _
    (starsOf (Decomposition.cotRays (parList (j :: j' :: l'')) 4 1 2)) at eg
  have h := ExplicitRepresentative.repComp_gen hMGU hM hE hg ef eg
    (ExplicitRepresentative.cutStar f) (ExplicitRepresentative.cutPos f) (fun _ => 0)
    (ExplicitRepresentative.cutPos_lt f) (fun _ => by unfold Decomposition.cotRays; split <;> simp)
    (fun q => f.t (Fin.cast (Decomposition.leafRoutes_length j (j' :: l'')) q))
    (fun q => (ExplicitRepresentative.cutRay_eq f q).trans (by simp [cutIdx]))
    (fun q => by unfold Decomposition.cotRays; split <;> simp [cutIdx]) (N := 1)
    (ExplicitRepresentative.rays_varBound f 0 3) (K := 1)
    (fun q r hr y hy => by
      unfold Decomposition.cotRays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> exact Decomposition.varBound_X y hy)
  exact h.trans (Decomposition.plainSite_of_eq
    (congrArg starsOf (funext (ExplicitRepresentative.genFused_eq f))))

/-- **`π₂ ∘ famF f = famF f_tail`**: on the `k`-th projection, `πₖ ∘ π₂ = π_{k+1}`, by E9's
`famF_eq_iff` and `famProj_famF`, and the adapter's associativity (`CHom.comp_assoc`). -/
theorem ExplicitRepresentative.famTail_famF {i : Nat} {l : List Nat} {j j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l'')) :
    (famTail hMGU j j' l'').comp (famF hMGU i l j (j' :: l'') f) =
      famF hMGU i l j' l'' (ExplicitRepresentative.tail f) := by
  symm
  refine (famF_eq_iff hMGU i l j' l'' (ExplicitRepresentative.tail f) _).mpr fun k => ?_
  rw [CHom.comp_assoc]
  exact famProj_famF hMGU i l j (j' :: l'') f k.succ

/-- **The class of the explicit representative is `famF f`**: `(famF f).1` is the class of `E`,
with the admissibility proof `explicitRays_isAdmissibleArrow`. By induction on the outputs. One
output: `famF f = decompF (φ 0, t 0)` (E9's `famF_eq_iff`), the class of `Q_{φ 0, t 0}`. More:
`famF f` is Fox's pairing `⟨a, b⟩` of `a = decompF (φ 0, t 0)` and `b = famF f_tail`, by the
uniqueness clause of Fox's theorem (E5's `Cotensor.fox`), its projections being those (E9's
`famProj_famF`, `ExplicitRepresentative.famTail_famF`). The pairing is the arrow `h` with
`∂ ∘ h = b ∘₂ (a ∘₁ δ_N)` (E5's `Cotensor.unpack_pair`); on representatives both `∂ ∘ E`
(`ExplicitRepresentative.repComp_cot`, by `wiredCut_genMulti`) and the right side
(`ExplicitRepresentative.repComp_outer`, by E8's `wiredCut_multi`, with the induction hypothesis)
are the unpacked pairing, and `∂ ∘ −` is injective (E5's `Cotensor.inj`). -/
theorem ExplicitRepresentative.cls (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) (f : FamHom (i :: l) (j :: l')) :
    (famF hMGU i l j l' f).1 =
      (isAdmissibleArrow_closed hMGU).laws.cls
        (explicitRays_isAdmissibleArrow hMGU i l j l' f) := by
  have K := isAdmissibleArrow_closed hMGU
  induction l' generalizing j with
  | nil =>
    obtain ⟨hQ, eQ⟩ := decompF_eq_cls hMGU i l j
      ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩
    have e₁ : famF hMGU i l j [] f = decompF hMGU i l j
        ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩ := by
      refine (famF_eq_iff hMGU i l j [] f _).mpr fun k => ?_
      obtain ⟨k, hk⟩ := k
      obtain rfl : k = 0 := by simp at hk; omega
      exact CHom.id_comp _
    rw [e₁, eQ]
    exact K.laws.cls_eq _ _ (Decomposition.plainSite_of_eq (congrArg starsOf
      (funext fun s => (explicitRaysOneOutput i l j f s).symm)))
  | cons j' l'' ih =>
    have hN := isNegPar_parList (i :: l)
    have hE := explicitRays_isAdmissibleArrow hMGU i l j (j' :: l'') f
    have hT := explicitRays_isAdmissibleArrow hMGU i l j' l'' (ExplicitRepresentative.tail f)
    have eT := ih j' (ExplicitRepresentative.tail f)
    obtain ⟨hQ, eQ⟩ := decompF_eq_cls hMGU i l j
      ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩, ⟨f.t ⟨0, Nat.zero_lt_succ _⟩,
        f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩
    have hδ : IsAdmissibleArrow
        (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [parList (i :: l)]) 0)
        (copyArrow (parList (i :: l))) :=
      (commParComonoid_copyArrow hMGU _ hN).1
    -- the unpacked pairing, on representatives
    have eI := Decomposition.repComp_inner hMGU hN (γ := j) hQ
    rw [UnaryComposites.subst_cutSubst_X_of_unary
      (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2] at eI
    have hI := (IsAdmissibleArrow.congr eI).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [.negAtom j]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [parList (i :: l)]) hQ hδ)
    have eP := (repComp_plainSite_congr hMGU (A := parList (i :: l)) (Ψ₁ := [])
      (Ψ₂ := [parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [.negAtom j])
      (PlainSiteEquivalent.refl _) eI).trans (ExplicitRepresentative.repComp_outer hMGU f hT hI)
    -- `∂ ∘ E`, on representatives
    have hcot : IsAdmissibleArrow (rootPlacement ([] ++
        (Formula.par (.negAtom j) (parList (j' :: l''))).dual ::
          [.negAtom j, parList (j' :: l'')]) 0)
        (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, [])) :=
      (rootCotensor_isCotensor hMGU _ _).over
    have eC := ExplicitRepresentative.repComp_cot hMGU f hE
    -- `famF f` is the pairing of its two projections
    have ha := (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
      ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).2
    have hb := (famF hMGU i l j' l'' (ExplicitRepresentative.tail f)).2
    have hfox := ((admCotensor hMGU).fox (literalObj hMGU j) (famObj hMGU (j' :: l''))).2.2
      (famObj hMGU (i :: l)) _ _ ha hb
    have e₁ : (famF hMGU i l j (j' :: l'') f).1 =
        (admCotensor hMGU).pair (famObj hMGU (i :: l))
          (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
            ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).1
          (famF hMGU i l j' l'' (ExplicitRepresentative.tail f)).1 := by
      refine hfox.2.2.2 _ ?_ ?_ ?_
      · have hl := structure_eq_negParObj hMGU (isNegPar_parList (j :: j' :: l''))
          ((admCotensor hMGU).parObj (literalObj hMGU j) (famObj hMGU (j' :: l''))).laws
        exact ExplicitRepresentative.isCMor_of_structure hl.1.symm hl.2.symm
          (famF hMGU i l j (j' :: l'') f).2
      · exact congrArg Subtype.val
          (famProj_famF hMGU i l j (j' :: l'') f ⟨0, Nat.zero_lt_succ _⟩)
      · exact congrArg Subtype.val (ExplicitRepresentative.famTail_famF hMGU f)
    -- the class of `E` is that pairing, by the injectivity of `∂ ∘ −`
    have e₂ := (admCotensor hMGU).inj (literalObj hMGU j).carrier
      (famObj hMGU (j' :: l'')).carrier [(admStar hMGU).dual (famObj hMGU (i :: l)).carrier]
      (K.laws.cls hE)
      ((admCotensor hMGU).pair (famObj hMGU (i :: l))
        (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
          ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).1
        (famF hMGU i l j' l'' (ExplicitRepresentative.tail f)).1) (by
          rw [Cotensor.unpack_pair]
          unfold Cotensor.pairRaw
          rw [eQ, eT]
          exact K.laws.cls_eq
            (repComp_mem hMGU K (A := Formula.par (.negAtom j) (parList (j' :: l''))) (Ψ₁ := [])
              (Ψ₂ := [.negAtom j, parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual])
              (Δ₂ := []) hcot hE)
            (repComp_mem hMGU K (A := parList (i :: l)) (Ψ₁ := []) (Ψ₂ := [parList (j' :: l'')])
              (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [.negAtom j]) hT
              (repComp_mem hMGU K (A := parList (i :: l)) (Ψ₁ := []) (Ψ₂ := [.negAtom j])
                (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [parList (i :: l)]) hQ hδ))
            (eC.trans eP.symm))
    rw [e₁]
    exact e₂.symm

/-- **K3's explicit representative**: for every hom `f : i :: l → j :: l′` of `Fam_×(M)` between
nonempty families, `⊎ₛ [explicitRays f s]` is an admissible arrow over
`(parList (i :: l))^⊥, parList (j :: l′)` at the roots (`explicitRays_isAdmissibleArrow`,
unconditional), and its class, up to `~ps`, is the underlying arrow of `famF f`
(`ExplicitRepresentative.cls`). The statement is existential in the admissibility proof, which
`explicitRays_isAdmissibleArrow` supplies. -/
theorem famF_eq_cls_explicitRays :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
      ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
          (starsOf (explicitRays f)),
        (famF hMGU i l j l' f).1 = (isAdmissibleArrow_closed hMGU).laws.cls h :=
  fun i l j l' f => ⟨explicitRays_isAdmissibleArrow hMGU i l j l' f,
    ExplicitRepresentative.cls hMGU i l j l' f⟩

/-- **The class of the explicit representative is a comonoid morphism**
`famObj (i :: l) → famObj (j :: l′)`: it is the underlying arrow of `famF f`
(`ExplicitRepresentative.cls`), which is one (`(famF f).2`), transported along that equation (E7's
`UnaryComposites.isCMor_of_eq`). -/
theorem explicitRays_isCMor :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
      ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
          (starsOf (explicitRays f)),
        IsCMor (famObj hMGU (i :: l)) (famObj hMGU (j :: l'))
          ((isAdmissibleArrow_closed hMGU).laws.cls h) :=
  fun i l j l' f => ⟨explicitRays_isAdmissibleArrow hMGU i l j l' f,
    UnaryComposites.isCMor_of_eq (ExplicitRepresentative.cls hMGU i l j l' f)
      (famF hMGU i l j l' f).2⟩

end Classes

end TranscendentalSyntax.MLL.LocalisedStellar
