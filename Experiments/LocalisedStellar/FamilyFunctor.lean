import Experiments.LocalisedStellar.Decomposition

/-!
# The localised stellar model: K3 for every nonempty family

In the localised stellar model ((V0) in #58, C3), in its regime R00: for nonempty families of
indices `i :: l` and `j :: l′`, the map `famF` from the homs `i :: l → j :: l′` of `Fam_×(M)` to the
comonoid morphisms `famObj (i :: l) → famObj (j :: l′)` of R00's category `C`, which sends a hom
`f` to the comonoid morphism whose `k`-th projection is `F(f.t k) ∘ π_{f.φ k}`, is a bijection on
each hom-set (`famF_injective`, `famF_surjective`), and it preserves identities and composition
(`famF_id`, `famF_comp`); on one input it is E8's K3 for one input (`famF_singleton`). This is the
third part of the classification of `C`'s morphisms, after K3 on the literals (E7,
`LocalisedStellar.UnaryComposites`) and K3 for one input (E8, `LocalisedStellar.FamilyProducts`),
and its bijectivity rests on K3's decomposition (`LocalisedStellar.Decomposition`). The bijections
are pointwise; with the functoriality as stated, `famF` and `famObj` form a fully faithful functor
from `Fam_×(M)` on the nonempty families into `C`, not an equivalence of categories. Like the rest
of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

`FamilyFunctor`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over `ctxOfList` (E7),
and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)` (E8). The equivalence
theorem is `famF_isEquivalence`, in `LocalisedStellar.TermCategoryBridge` (E12).

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- *K3 on the literals, on `CHom`* (`unaryF_X`, `unaryF_comp_unaryF`): `F(x) = 1_{Yᵢ}` and
  `F(t′) ∘ F(t) = F(t′[t/x])`, with the adapter's identity and composite. They are the `CHom` forms
  of E7's `unaryF_functor`, which is stated on the underlying arrows: they are proved by subtype
  equality from E7's `typedClass_X` and `typedClass_comp`, through the adapter, not by a second
  proof of unary composition (the review of #463).
- *The map* (`famF`, `famProj_famF`, `famF_eq_iff`). For `f : FamHom (i :: l) (j :: l′)`,
  `famF hMGU i l j l′ f : CHom hMGU (famObj hMGU (i :: l)) (famObj hMGU (j :: l′))` is the comonoid
  morphism whose `k`-th projection `famProj j l′ k ∘ famF f` is
  `decompF (f.φ k, f.t k) = F(f.t k) ∘ π_{f.φ k}` (`famProj_famF`); it is chosen through E8's
  products of literals (`famProj_surjective`), and it is the only one (`famF_eq_iff`, by E8's
  `famProj_injective`), so the choice is immaterial. Its definition needs no decomposition.
- *Identities* (`famF_id`): the identity of `i :: l` goes to `1_{famObj (i :: l)}`, by
  `famF_eq_iff`, `unaryF_X` and the adapter's unit laws.
- *Composition* (`famF_comp`): for `f : i :: l → j :: l′` and `g : j :: l′ → m :: l″`,
  `famF (g ∘ f) = famF g ∘ famF f`. The proof is the probe's: on the `k`-th projection,
  `πₖ ∘ F(g) ∘ F(f) = F(g.t k) ∘ π_{g.φ k} ∘ F(f) = F(g.t k) ∘ F(f.t (g.φ k)) ∘ π_{f.φ (g.φ k)}`,
  which is `F((g.t k)[f.t (g.φ k)/x]) ∘ π_{f.φ (g.φ k)} = πₖ ∘ F(g ∘ f)`. Its steps use the joint
  uniqueness of the projections (`famF_eq_iff`, from E8's `famProj_injective`); the projections of
  `famF g` and of `famF f`, each in the decomposed form `F(t) ∘ π_j` by the definition of `famF`
  (`famProj_famF`); the adapter's associativity (`CHom.comp_assoc`); and unary composition
  (`unaryF_comp_unaryF`, from E7's `typedClass_comp`). The bijectivity of `decompF` is not used.
- *One input* (`decompF_singleton`, `famF_singleton`): on `[i]`, `decompF (0, t) = F(t)`, `π₀`
  being the identity of `Yᵢ`, and `famF` is E8's `oneInputFamF`, by `famF_eq_iff`, E8's
  `famProj_oneInputF` and `fam_typed_singleton`.
- *Bijectivity, from the decomposition* (`famF_injective`, `famF_surjective`): `famF` is injective
  and surjective on each hom-set between nonempty families. Two homs with the same image have, at
  each output `k`, the same `F(f.t k) ∘ π_{f.φ k}`, so the same `(f.φ k, f.t k)` by the injectivity
  of `decompF`, and `FamHom.ext` compares both fields. Conversely each projection `πₖ ∘ h` of a
  comonoid morphism `h` is some `F(tₖ) ∘ π_{jₖ}`, by the surjectivity of `decompF`, and the
  `(jₖ, tₖ)` form a hom of `Fam_×(M)` whose image is `h`, by `famF_eq_iff`. Both use
  `decompF_bijective` (`LocalisedStellar.Decomposition`), which the probe took as a hypothesis.
- *A regression for the input occurrence* (`famF_ne_of_ground_attachment`): for two inputs of one
  sort `δ`, the homs `[δ, δ] → [γ]` with the ground term `dot (indexTerm γ) (branchTerm .left)`,
  from the input `0` and from the input `1`, have one term and distinct images under `famF`, by
  `famF_injective` alone.
- *The package* (`famF_fullyFaithful`): the conjunction of the three, below.
- *The empty family of inputs, excluded on purpose* (`famHom_nil_input_fails`), the fixture beside
  the theorems it bounds (PP's §6): `FamHom [] (j :: l′)` is empty, as there is no
  `φ : Fin (j :: l′).length → Fin 0`, while `C(famObj [], famObj (j :: l′))`, with the junk value
  `famObj [] = Y₀`, is not: it holds `oneInputFamF` of the hom `k ↦ (0, (j :: l′)ₖ·x)` out of
  `[0]`. So no map from the first onto the second exists. It refutes K3 for the empty input family
  with that junk value, not with every conceivable object for `[]`; E8's `oneInputFamF_nil_fails`
  is the case of the empty output family.

**The input occurrence** (the reviews of #463, issuecomment-7257417444, and of #464). A hom of
`Fam_×(M)` is its input map `φ` with its terms `t`, and `famF_injective` compares both
(`FamHom.ext`), through the injectivity of `decompF` on the pairs `(f.φ k, f.t k)`. So two homs that
differ only in which of two inputs of one sort an output comes from, with one term, ground or not,
have distinct images; nothing is quotiented by the values of the terms. The step that separates the
positions is `Decomposition.rays_inj`, in `decompF_injective`: the input position is read off the
route of the input ray of the star that holds the output ray, whatever the term
(`LocalisedStellar.Decomposition`'s header). For example, for two inputs of one sort `δ`, the two
homs `[δ, δ] → [γ]` with the ground term `dot (indexTerm γ) (branchTerm .left)`, from the input `0`
and from the input `1`, have distinct images under `famF`, from `famF_injective` alone: this is the
regression `famF_ne_of_ground_attachment`, which the review of #465 (issuecomment-7259865721,
item 2) asked to keep from E9's scratch check.

**What some names mean, exactly.**
- `famF_fullyFaithful` is a conjunction of three statements, not a structure or a functor record:
  for all nonempty families, `famF hMGU i l j l′` is injective and surjective; `famF` sends
  identities to identities; and it sends composites to composites. With `famObj` on the objects,
  these say that `famF` is a fully faithful functor from `Fam_×(M)` on the nonempty families into
  `C`, onto the full subcategory on the objects `famObj (i :: l)`, in the standard sense, but stated
  on K3's list view (`FamHom` between lists `i :: l`), not on TermCategory's objects
  (`LocalisedStellar.TermCategoryBridge` reads it through `famHomOfHom`). It is not an equivalence
  of categories with `C`: that needs every object of `C` isomorphic to some `famObj (i :: l)`
  (`reusableIsoFamObj`, with E6's `cobj_isReusable`), and the equivalence as one theorem is
  `famF_isEquivalence`, both in `LocalisedStellar.TermCategoryBridge` (E12).
- *On each hom-set, and functorial.* `famF_injective` and `famF_surjective` are bijections on
  each hom-set, and `famF` with `famObj` is functorial, by `famF_id` and `famF_comp`. No naturality
  theorem is packaged separately: the naturality squares of these bijections in both families,
  `famF (g ∘ f ∘ h) = famF g ∘ famF f ∘ famF h`, follow from `famF_comp` by functoriality, a
  remark not proved here as a separate theorem.
- `FamHom δs γs` is TermCategory's ordinary `Hom` from `ctxOfList δs` to `ctxOfList γs` over every
  pair of lists (E7's abbreviation, with K3's accessors `φ`, `t` and `typed`), not `HomZero`, the
  arrows of the completion with a formal empty object. K3 uses it between nonempty lists, where it
  is a hom of `Fam_×(M)`, as in every statement here but the fixture; with an empty list it is a
  hom of C⁺, not an arrow between objects of `Fam_×(M)` or of R00's `C`, as in the fixture's
  `FamHom [] (j :: l′)`.
- `famObj` combines nonempty contexts, through Fox's binary products: `famObj []` is a junk value,
  neither terminal nor a unit, and `C` has no terminal object (E6's `noTerminal_C`). A terminal
  completion would be extra structure, which nothing here adds.
- `famF` is defined by choice (`Classical.choose`), and characterised by its projections
  (`famF_eq_iff`).

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of all 14 declarations, and it is never discharged. Beyond it, and
the indices, lists, homs, terms and arrows that each statement names, the theorems assume exactly:
`decompF_singleton`, the two typings of `t`, over `[i][a]` (`ht`) and over `i` (`ht'`); the others,
nothing more. In particular `famF_injective`, `famF_surjective` and `famF_fullyFaithful` assume no
decomposition: the probe's hypothesis `D : DecompositionStatement hMGU` is discharged by
`fun i l γ => decompF_bijective hMGU i l γ`. The typed terms are subtypes `{t // InM i i′ t}`, so
their typing is part of the data.

**Source contract** (agent PP's package, §5, for K3). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` as above, never discharged. R00's `C` is up to `~ps`: its arrows are classes of admissible
arrows, and its objects and comonoid morphisms are E6's (`LocalisedStellar.ReusableComonoids`,
`LocalisedStellar.ComonoidCategoryData`). Nonempty families: a family is `i :: l`, and `famObj []`
is a junk value. K3 for every nonempty family, as the Lean statements give it: `famF_injective` and
`famF_surjective`, a bijection on each hom-set between `FamHom (i :: l) (j :: l′)` and
`C(famObj (i :: l), famObj (j :: l′))`; `famF_id` and `famF_comp`, identities and composites
preserved; `famF_singleton`, E8's `oneInputFamF` on one input; and `famF_fullyFaithful`, the
package. The products and K3 for one input are E8's, used as E8 states them, and none of their
properties is proved again. Admissibility is supplied from outside, as the class of admissible
arrows; nothing here shows that interaction tests alone determine the reusable sector. R00 is one
of the regimes investigated (R00, R10, R01 and R11; `docs/phase-report-foundational.md`, §2.4).
Nothing here claims that R00 is the correct interpretation of stellar resolution, or that these
results hold for Eng–Seiller's calculus without qualification.

**What is not claimed.**
- The explicit representative of `F(φ, t)`, the class of the one constellation
  `⊎ⱼ [+pⱼ(x), −q_k(t_k) : φ(k) = j]`: `LocalisedStellar.ExplicitRepresentative` (E10).
- The equivalence of categories stated as one theorem, and essential surjectivity onto all the
  objects of `C`: `famF_isEquivalence` and `reusableIsoFamObj`, in
  `LocalisedStellar.TermCategoryBridge` (E12).
- The injectivity of `famObj` on objects, or that the explicit ray order is canonical: classes are
  up to `~ps`.
- That `famObj []` is terminal, a unit, or an object for the empty family: the fixture refutes K3
  for the empty input family with that junk value, not with every conceivable object for `[]`.
- Structure beyond the functoriality that is stated: no functor record, quasi-inverse or
  natural-isomorphism record is built, and no naturality theorem is packaged separately (its
  squares follow from `famF_comp` by functoriality, a remark not proved here as a separate
  theorem); no dependent comprehension, exponential modality or natural copying for arbitrary
  arrows is stated or suggested; and no terminal object is recovered from unrestricted interaction.
- A product property proved again: the products are E6's and E8's (`famObj_isProduct`,
  `famProj_injective`, `famProj_surjective`, from E6's one product source `admCotensor_fox_isProd`),
  used as stated, and so are E8's results for one input.
- Anything about other regimes.

**The public surface.** All 14 declarations are public: the 13 that the promotion's map keeps, and
the regression `famF_ne_of_ground_attachment`, new in E12's PR (#467):
- K3 on the literals, on `CHom`: `unaryF_X`, `unaryF_comp_unaryF`;
- the map: `famF`, `famProj_famF`, `famF_eq_iff`;
- the functoriality and one input: `famF_id`, `famF_comp`, `decompF_singleton`, `famF_singleton`;
- the bijectivity, its regression and the package: `famF_injective`,
  `famF_ne_of_ground_attachment`, `famF_surjective`, `famF_fullyFaithful`;
- the fixture: `famHom_nil_input_fails`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`. For each of the
13 ported declarations, equal to its research form's: all three for every one, as in the research
build's record for `famK3F_id`, `famK3F_comp`, `famK3F_singleton`, `famK3F_injective`,
`famK3F_surjective` and `generalK3`. The regression, which has no research form, uses all three,
through `famF_injective`.

**The records** (#58). Agent K stated K3 by hand: between negative `⅋`-products, the comonoid
morphisms are the typed unary term maps, `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 proved, in its phase 4 (issuecomment-7230482761), K3 for every
nonempty family, given the decomposition (9f483d5), then unconditionally, through the decomposition
and the multi-link composite (5afc57a) [Lean research, branch `research/c3-r00-products`]; the
decomposition's statement was committed before its proof (972d38c). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E9, its contract in §5), review 33 (issuecomment-7236752909), PP's
addendum (issuecomment-7237456343, its §5 for the discharges) and PP's gate tools
(issuecomment-7238176614) set their names, contracts and checks. The adapter is the one the reviews
of #455, #460 and #462 asked for; the reviews of #463 (issuecomment-7257417444) and #464
(issuecomment-7258382249) asked for the hom-level laws through it with subtype equality, for the
input occurrence as part of the morphism, and for one input before the general composition; the
review of #465 (issuecomment-7259865721) asked to keep the scratch check of the input occurrence as
a named regression (item 2), and for the wording that no naturality theorem is packaged
separately, its squares following from functoriality (item 4).

**Changes from the research proofs.** The probes `Probe/R00K3General.lean` (blob 8a3689e, last
changed in 9f483d5) and `Probe/R00GeneralK3.lean` (blob 2cdba01, last changed in 5afc57a) of branch
`research/c3-r00-products` at 408998d, with statements and proofs unchanged but for these.
- *The decomposition is discharged.* `famK3F_injective_of`, `famK3F_surjective_of` and
  `generalK3_of` took `D : DecompositionStatement hMGU`; they take it no more, `D` being
  `fun i l γ => decompF_bijective hMGU i l γ`, and they are `famF_injective`, `famF_surjective`
  and `famF_fullyFaithful`, with their other binders unchanged (PP's addendum, §5).
- *The wrappers are merged.* `Probe/R00GeneralK3.lean`'s five theorems are not ported:
  `decomposition`, `decompF_bijective`, `generalK3`, `famK3F_injective` and `famK3F_surjective`
  restated the `_of` theorems with the hypotheses discharged, and the discharged forms carry their
  names and statements (`decompF_bijective` in `LocalisedStellar.Decomposition`; here
  `famF_fullyFaithful`, `famF_injective` and `famF_surjective`). Each wrapper's statement is the
  discharged form of its `_of` theorem, with no difference: equal type hashes and identical binder
  signatures.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's; `famK3F…` are
  `famF…`, `generalK3_of` is `famF_fullyFaithful`, and the fixture's `oneInputK3` is E8's
  `oneInputFamF` (the package's K3 names).
- *One category of comonoid morphisms* (the reviews of #455, #460 and #462). `CHom`, `CHom.comp`
  and `CHom.id` are E8's, the adapter's hom-set, composite and identity. Two proof steps follow, in
  `famF_comp`: `rw [← CHom.comp_assoc (h := …)]` and `rw [CHom.comp_assoc (h := …) (g := …)]` name
  the `unaryF` arrows, since `rw` matches at reducible transparency, where `CHom` is the adapter's
  hom-set rather than the subtype that `unaryF` returns (as in E8's `oneInputF_comp_unaryF`).
- *`FamHom`* is E7's abbreviation of `TermCategory.Hom` over `ctxOfList`, with K3's accessors:
  the statements keep their text, and `famF_surjective`'s anonymous constructor builds a
  `TermCategory.Hom`. In the fixture the term map's binder is annotated,
  `fun (k : Fin (j :: l′).length) => …`, since the field's index now has the type
  `Fin (ctxOfList (j :: l′)).len`, over which the bound of `(j :: l′)[k]` is not found.
- *`famF_eq_iff` and `famProj_famF`*, which PP's addendum (§3) listed as statements that a later
  change of `FamHom` would restate: with E7's abbreviation and accessors their text, type hashes and
  binders are unchanged, equal to their research forms.
- *A regression is added* (E12's PR, #467): `famF_ne_of_ground_attachment` is new, with no research
  form and no row in the promotion's map. It is E9's uncommitted scratch check (#465) of the input
  occurrence, stated as a theorem, as the review of #465 asked (issuecomment-7259865721, item 2).
- The module header is new. Docstrings are made exact, with no change to any statement: the `CHom`
  laws name the adapter and E7's `unaryF_functor`; `famF`'s, `famF_eq_iff`'s, `famF_id`'s,
  `famF_comp`'s and `famF_singleton`'s say which results they use; the bijections' are no longer
  "given the decomposition", which is discharged, and `famF_injective`'s states the input
  occurrence; `famF_fullyFaithful`'s says what it states and what it is not; and the fixture's says
  what it refutes. Lines longer than 100 characters are broken, with no other change.

**Imports.** `LocalisedStellar.Decomposition` (this PR), which owns `decompF` and
`decompF_bijective`, minimised by the build and CheckImports. In its closure are E8's
`LocalisedStellar.FamilyProducts` (`famObj`, `CHom` with its composite, identities and laws,
`famProj`, `famProj_injective`, `famProj_surjective`, `oneInputF`, `oneInputFamF`,
`famProj_oneInputF`, `fam_typed_singleton`), E7's `LocalisedStellar.TermCategoryLists` (`FamHom`,
its accessors, `FamHom.ext`, `FamHom.id`, `FamHom.comp`, `ctxOfList`),
`LocalisedStellar.UnaryComposites` (`unaryF`, `typedClass_comp`), `LocalisedStellar.TypedArrows`
(`typedClass_X`) and `LocalisedStellar.TypedTerms` (`InM`, `substX`, `inM_X`, `inM_substX`,
`isUnary_X`), E11's `LocalisedStellar.TermCategory` (`TermCategory.Hom`) and E6's
`LocalisedStellar.ReusableComonoids` (`literalObj`). The probe `Probe/R00K3General.lean` imported
only `Probe/R00DecompositionStatement.lean`, as it took the decomposition as a hypothesis, and
`Probe/R00GeneralK3.lean` the decomposition's proof and the multi-link composite; here the
discharged theorems use `decompF_bijective`, so the module imports `LocalisedStellar.Decomposition`,
which brings in the multi-link composite.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## K3 on the literals, on `CHom` -/

section Unary

/-- **`F(x)` is the identity**, on `CHom`: `F(x) = 1_{Yᵢ}`, `CHom.id` being the identity of E6's
adapter. The `CHom` form of the first half of E7's `unaryF_functor`, which is stated on the
underlying arrows: by subtype equality from E7's `typedClass_X`, not by a second proof. -/
theorem unaryF_X (i : Nat) : unaryF hMGU i i ⟨X, inM_X i⟩ = CHom.id (literalObj hMGU i) :=
  Subtype.ext (typedClass_X hMGU i)

/-- **`F` preserves composition**, on `CHom`: `F(t′) ∘ F(t) = F(t′[t/x])`, `CHom.comp` being the
composite of E6's adapter. The `CHom` form of the second half of E7's `unaryF_functor`: by subtype
equality from E7's `typedClass_comp`, not by a second proof of unary composition. -/
theorem unaryF_comp_unaryF {i i' i'' : Nat} (a : {t : Term signature // InM i i' t})
    (b : {t : Term signature // InM i' i'' t}) :
    CHom.comp (unaryF hMGU i' i'' b) (unaryF hMGU i i' a) =
      unaryF hMGU i i'' ⟨substX b.1 a.1, inM_substX a.2 b.2⟩ :=
  Subtype.ext (typedClass_comp hMGU a.2 b.2)

end Unary

/-! ## `F` on every nonempty family -/

section Functor

/-- **K3 for every nonempty family, the map**: a hom `f : i :: l → j :: l′` of `Fam_×(M)`
(`FamHom`, between nonempty lists) goes to the comonoid morphism
`famObj (i :: l) → famObj (j :: l′)` whose `k`-th projection is `F(f.t k) ∘ π_{f.φ k}`, the
`decompF` of `(f.φ k, f.t k)`. It is chosen (`Classical.choose`) through E8's products of literals
(`famProj_surjective`) and characterised by its projections (`famF_eq_iff`). Its definition needs
no decomposition. -/
noncomputable def famF (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) : CHom hMGU (famObj hMGU (i :: l)) (famObj hMGU (j :: l')) :=
  Classical.choose (famProj_surjective hMGU (famObj hMGU (i :: l)) j l'
    fun k => decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩)

/-- **The projections of `famF f`** are the `F(f.t k) ∘ π_{f.φ k}`. -/
theorem famProj_famF (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) (k : Fin (j :: l').length) :
    (famProj hMGU j l' k).comp (famF hMGU i l j l' f) =
      decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ :=
  congrFun (Classical.choose_spec (famProj_surjective hMGU (famObj hMGU (i :: l)) j l'
    fun k => decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩)) k

/-- **`famF f` is the comonoid morphism whose projections are the `F(f.t k) ∘ π_{f.φ k}`**: the
choice in its definition is immaterial, by the joint uniqueness of the projections (E8's
`famProj_injective`). -/
theorem famF_eq_iff (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l'))
    (h : CHom hMGU (famObj hMGU (i :: l)) (famObj hMGU (j :: l'))) :
    famF hMGU i l j l' f = h ↔
      ∀ k, (famProj hMGU j l' k).comp h =
        decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ :=
  ⟨fun e k => e ▸ famProj_famF hMGU i l j l' f k, fun e =>
    famProj_injective hMGU _ j l'
      (funext fun k => (famProj_famF hMGU i l j l' f k).trans (e k).symm)⟩

end Functor

/-! ## Identities, composition and one input -/

section Functoriality

/-- **Identities**: the identity of `i :: l` in `Fam_×(M)` goes to `1_{famObj (i :: l)}`, as
`πₖ ∘ 1 = πₖ = F(x) ∘ πₖ`: by the joint uniqueness of the projections (`famF_eq_iff`),
`unaryF_X` and the adapter's unit laws. No decomposition is needed. -/
theorem famF_id (i : Nat) (l : List Nat) :
    famF hMGU i l i l (FamHom.id (i :: l)) = CHom.id (famObj hMGU (i :: l)) := by
  refine (famF_eq_iff hMGU i l i l _ _).mpr fun k => ?_
  show (famProj hMGU i l k).comp (CHom.id _) =
    CHom.comp (unaryF hMGU (i :: l)[k] (i :: l)[k] ⟨X, inM_X _⟩) (famProj hMGU i l k)
  rw [unaryF_X, CHom.comp_id, CHom.id_comp]

/-- **Composition**: for `f : i :: l → j :: l′` and `g : j :: l′ → m :: l″`, the composite
`g ∘ f` of `Fam_×(M)` goes to `famF g ∘ famF f`. On the `k`-th projection,
`πₖ ∘ F(g) ∘ F(f) = F(g.t k) ∘ π_{g.φ k} ∘ F(f) = F(g.t k) ∘ F(f.t (g.φ k)) ∘ π_{f.φ (g.φ k)}`,
which is `F((g.t k)[f.t (g.φ k)/x]) ∘ π_{f.φ (g.φ k)}`. The steps: the joint uniqueness of the
projections (`famF_eq_iff`, from E8's `famProj_injective`); the projections of `famF`, in the
decomposed form `F(t) ∘ π_j` by definition (`famProj_famF`, twice); the adapter's associativity
(`CHom.comp_assoc`); and unary composition (`unaryF_comp_unaryF`, from E7's `typedClass_comp`). The
bijectivity of `decompF` is not used. -/
theorem famF_comp (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat)
    (l'' : List Nat) (f : FamHom (i :: l) (j :: l')) (g : FamHom (j :: l') (m :: l'')) :
    famF hMGU i l m l'' (FamHom.comp g f) =
      (famF hMGU j l' m l'' g).comp (famF hMGU i l j l' f) := by
  refine (famF_eq_iff hMGU i l m l'' _ _).mpr fun k => ?_
  rw [CHom.comp_assoc, famProj_famF]
  show CHom.comp (CHom.comp (unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩)
      (famProj hMGU j l' (g.φ k))) (famF hMGU i l j l' f) = _
  rw [← CHom.comp_assoc (h := unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩),
    famProj_famF]
  show CHom.comp (unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩)
      (CHom.comp (unaryF hMGU (i :: l)[f.φ (g.φ k)] (j :: l')[g.φ k]
        ⟨f.t (g.φ k), f.typed (g.φ k)⟩) (famProj hMGU i l (f.φ (g.φ k)))) = _
  rw [CHom.comp_assoc (h := unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩)
    (g := unaryF hMGU (i :: l)[f.φ (g.φ k)] (j :: l')[g.φ k] ⟨f.t (g.φ k), f.typed (g.φ k)⟩),
    unaryF_comp_unaryF]
  rfl

/-- **`decompF` on one input**: `F(t) ∘ π₀ = F(t)`, `π₀` being the identity of `Yᵢ`. -/
theorem decompF_singleton (i γ : Nat) (a : Fin [i].length) (t : Term signature)
    (ht : InM [i][a] γ t) (ht' : InM i γ t) :
    decompF hMGU i [] γ ⟨a, ⟨t, ht⟩⟩ = unaryF hMGU i γ ⟨t, ht'⟩ :=
  match a, ht with
  | ⟨0, _⟩, _ => CHom.comp_id _

/-- **One input**: on `[i]`, `famF` is E8's K3 for one input, `oneInputFamF`: by the joint
uniqueness of the projections (`famF_eq_iff`), E8's `famProj_oneInputF` and `decompF_singleton`. -/
theorem famF_singleton (i j : Nat) (l' : List Nat) (f : FamHom [i] (j :: l')) :
    famF hMGU i [] j l' f = oneInputFamF hMGU i j l' f := by
  refine (famF_eq_iff hMGU i [] j l' f _).mpr fun k => ?_
  show (famProj hMGU j l' k).comp
      (oneInputF hMGU i j l' fun k => ⟨f.t k, fam_typed_singleton f k⟩) = _
  rw [famProj_oneInputF]
  exact (decompF_singleton hMGU i _ (f.φ k) (f.t k) (f.typed k) (fam_typed_singleton f k)).symm

end Functoriality

/-! ## Bijectivity, from the decomposition -/

section Bijectivity

/-- **Faithfulness**: `famF` is injective on each hom-set between nonempty families. Two homs of
`Fam_×(M)` with the same image have, at every output `k`, the same `F(f.t k) ∘ π_{f.φ k}`, so the
same pair `(f.φ k, f.t k)`, by the injectivity of `decompF` (`decompF_bijective`), and `FamHom.ext`
compares both fields. So the input occurrence `f.φ k` is part of the morphism even when `f.t k` is
ground: two homs that differ only in which of two inputs of one sort an output comes from have
different images (`Decomposition.rays_inj` separates the inputs by the routes of their rays), as
the regression `famF_ne_of_ground_attachment` checks for a ground term. -/
theorem famF_injective (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) : Function.Injective (famF hMGU i l j l') := by
  intro f f' e
  have hk : ∀ k : Fin (j :: l').length,
      (⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ : Σ a : Fin (i :: l).length,
        {t : Term signature // InM (i :: l)[a] (j :: l')[k] t}) =
        ⟨f'.φ k, ⟨f'.t k, f'.typed k⟩⟩ :=
    fun k => (decompF_bijective hMGU i l (j :: l')[k]).1
      ((famProj_famF hMGU i l j l' f k).symm.trans
        ((congrArg (CHom.comp (famProj hMGU j l' k)) e).trans (famProj_famF hMGU i l j l' f' k)))
  exact FamHom.ext (funext fun k => congrArg Sigma.fst (hk k))
    (funext fun k => congrArg (fun p => p.2.1) (hk k))

/-- **A regression for the input occurrence** (the review of #465, issuecomment-7259865721,
item 2): for two inputs of one sort `δ`, the homs `f₀, f₁ : [δ, δ] → [γ]` of `Fam_×(M)` with the
one ground term `t = dot (indexTerm γ) (branchTerm .left)`, `f₀` reading the output from the input
`0` and `f₁` from the input `1`, have distinct images under `famF`, by `famF_injective` alone: the
input occurrence is part of the morphism even when the term is ground. New, with no research row:
the scratch check of E9's PR (#465), stated as a theorem in E12's (#467). -/
theorem famF_ne_of_ground_attachment (δ γ : Nat) :
    let t : Term signature := dot (indexTerm γ) (branchTerm .left)
    let f₀ : FamHom [δ, δ] [γ] :=
      ⟨fun _ => ⟨0, by simp [ctxOfList]⟩, fun _ => t,
        fun ⟨0, _⟩ => TermCategory.M_dot _ _ (TermCategory.oneVar_branchTerm .left)⟩
    let f₁ : FamHom [δ, δ] [γ] :=
      ⟨fun _ => ⟨1, by simp [ctxOfList]⟩, fun _ => t,
        fun ⟨0, _⟩ => TermCategory.M_dot _ _ (TermCategory.oneVar_branchTerm .left)⟩
    Term.Ground t ∧ f₀.t = f₁.t ∧ famF hMGU δ [δ] γ [] f₀ ≠ famF hMGU δ [δ] γ [] f₁ := by
  intro t f₀ f₁
  refine ⟨TermCategory.ground_dot (ground_indexTerm γ) (TermCategory.ground_branchTerm .left),
    rfl, fun e => ?_⟩
  have h := congrArg (fun f : FamHom [δ, δ] [γ] => (f.φ ⟨0, by simp⟩).val)
    (famF_injective hMGU δ [δ] γ [] e)
  have h01 : (0 : Nat) = 1 := h
  exact absurd h01 (by decide)

/-- **Fullness**: `famF` is surjective on each hom-set between nonempty families. Every comonoid
morphism `h : famObj (i :: l) → famObj (j :: l′)` is `famF f` for a hom `f` of `Fam_×(M)`: at each
output `k`, `(f.φ k, f.t k)` is a decomposition of `πₖ ∘ h`, by the surjectivity of `decompF`
(`decompF_bijective`), chosen output by output, and `famF_eq_iff` concludes. -/
theorem famF_surjective (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) : Function.Surjective (famF hMGU i l j l') := by
  intro h
  have hs := fun k : Fin (j :: l').length =>
    (decompF_bijective hMGU i l (j :: l')[k]).2 ((famProj hMGU j l' k).comp h)
  refine ⟨⟨fun k => (Classical.choose (hs k)).1, fun k => (Classical.choose (hs k)).2.1,
    fun k => (Classical.choose (hs k)).2.2⟩, (famF_eq_iff hMGU i l j l' _ h).mpr fun k => ?_⟩
  exact (Classical.choose_spec (hs k)).symm

end Bijectivity

/-! ## K3 for every nonempty family -/

/-- **K3 for every nonempty family**: a conjunction of three statements, not a structure. On the
nonempty families, `famF` is a bijection from the homs `i :: l → j :: l′` of `Fam_×(M)` onto the
comonoid morphisms `famObj (i :: l) → famObj (j :: l′)`, on each hom-set (`famF_injective`,
`famF_surjective`); it preserves identities (`famF_id`) and composition (`famF_comp`). With
`famObj` on the objects, that is a fully faithful functor from `Fam_×(M)` on the nonempty families
into `C`, onto the full subcategory on the objects `famObj (i :: l)`, stated as these conjuncts on
K3's list view, not as a functor record. It is not an equivalence of categories with `C`: every
object of `C` isomorphic to some `famObj (i :: l)`, and the equivalence as one theorem, are
`LocalisedStellar.TermCategoryBridge`'s (E12: `reusableIsoFamObj`, `famF_isEquivalence`). `famF`
is characterised by its projections (`famF_eq_iff`); the identities and composition do not need
the decomposition, the bijectivity does. -/
theorem famF_fullyFaithful :
    (∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat),
        Function.Injective (famF hMGU i l j l') ∧ Function.Surjective (famF hMGU i l j l')) ∧
      (∀ (i : Nat) (l : List Nat),
        famF hMGU i l i l (FamHom.id (i :: l)) = CHom.id (famObj hMGU (i :: l))) ∧
      ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat) (l'' : List Nat)
        (f : FamHom (i :: l) (j :: l')) (g : FamHom (j :: l') (m :: l'')),
        famF hMGU i l m l'' (FamHom.comp g f) =
          (famF hMGU j l' m l'' g).comp (famF hMGU i l j l' f) :=
  ⟨fun i l j l' => ⟨famF_injective hMGU i l j l', famF_surjective hMGU i l j l'⟩,
    famF_id hMGU, famF_comp hMGU⟩

/-! ## The empty family of inputs -/

/-- **Why the inputs are nonempty**: with the junk value `famObj [] = Y₀`, there is no map from
`FamHom [] (j :: l′)` onto `C(Y₀, famObj (j :: l′))`. The first is empty, as a hom needs
`φ : Fin (j :: l′).length → Fin 0`; it is a hom-set of C⁺, not of `Fam_×(M)`. The second has the
element `oneInputFamF` (E8's K3 for one input) of the hom `k ↦ (0, (j :: l′)ₖ·x)` out of `[0]`. It
refutes K3 for the empty input family with that junk value, not with every conceivable object for
`[]`; E8's `oneInputFamF_nil_fails` is the case of the empty output family. -/
theorem famHom_nil_input_fails (j : Nat) (l' : List Nat) :
    ¬ ∃ F : FamHom [] (j :: l') → CHom hMGU (famObj hMGU []) (famObj hMGU (j :: l')),
      Function.Surjective F := by
  rintro ⟨F, hF⟩
  obtain ⟨f, -⟩ := hF (oneInputFamF hMGU 0 j l'
    ⟨fun _ => ⟨0, Nat.zero_lt_one⟩,
      fun (k : Fin (j :: l').length) => dot (indexTerm (j :: l')[k]) X,
      fun _ => .inr ⟨X, isUnary_X, rfl⟩⟩)
  exact (f.φ ⟨0, Nat.zero_lt_succ _⟩).elim0

end TranscendentalSyntax.MLL.LocalisedStellar
