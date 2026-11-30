import Experiments.LocalisedStellar.UnaryComposites
import Experiments.LocalisedStellar.TermCategoryLists

/-!
# The localised stellar model: products of literals and K3 for one input

In the localised stellar model ((V0) in #58, C3), in its regime R00: for a nonempty family of
indices `i :: l`, the reusable object on `X_{i}^⊥ ⅋ ⋯` is a product in R00's category `C` of the
literal objects `Y_{(i :: l)ₖ}`, with Fox's iterated projections; and K3 for one input: the comonoid
morphisms `Yᵢ → famObj (j :: l)` are exactly the tuples of typed unary terms, and
`C(Yᵢ, famObj (j :: l))` is in bijection with the homs `[i] → j :: l` of `Fam_×(M)`. This is the
second part of the classification of `C`'s morphisms, after K3 on the literals
(`LocalisedStellar.UnaryComposites`), and it is pointwise. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

`FamilyProducts`: stated with `FamHom`, which abbreviates `TermCategory.Hom` over `ctxOfList` (E7),
and `CHom`, the arrows of E6's adapter `comonoidCategory (admStar hMGU)`. The equivalence theorem is
`famF_isEquivalence`, in `LocalisedStellar.TermCategoryBridge` (E12).

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- *The objects* (`parList`, `famObj`). For a list `l` of indices, `parList l` is the right-nested
  `⅋` of the negative literals `X_{lₖ}^⊥`, a negative `⅋`-product (`isNegPar_parList`), and
  `famObj l` the reusable object on it (E6's `negParObj`). `famObj [i]` is `Yᵢ` by definition
  (`famObj_singleton`). A family is written `i :: l`, nonempty by its shape; `parList []`, and so
  `famObj []`, is the junk value `X₀^⊥`, `Y₀`.
- *One category of comonoid morphisms* (`CHom`, `CHom.comp`, `CHom.id` and the three laws).
  `CHom X Y` abbreviates the hom-set `(comonoidCategory (admStar hMGU)).Hom X Y` of E6's adapter
  (`LocalisedStellar.ComonoidCategoryData`), by definition the subtype of the unary arrows with
  `IsCMor`; `CHom.comp` and `CHom.id` are the adapter's `comp` and `id`, the unary composite
  `(admStar hMGU).ucomp` and the identities `(admStar hMGU).idt` on the underlying arrows; and
  `CHom.id_comp`, `CHom.comp_id` and `CHom.comp_assoc` are its `id_comp`, `comp_id` and `assoc`, the
  last read the other way round. No category record is added.
- *The projections* (`famHead`, `famTail`, `famProj`). On `i :: j :: l`, Fox's `π₁ : famObj
  (i :: j :: l) → Yᵢ` and `π₂ : famObj (i :: j :: l) → famObj (j :: l)`; and `famProj i l k`, the
  identity on `[i]`, and on `i :: j :: l`, `π₁` at position `0` and `famProj j l k ∘ π₂` at
  position `k + 1` (`famProj_nil`, `famProj_zero`, `famProj_succ`, all by definition). They are
  comonoid morphisms because `famObj (i :: j :: l)` is a product of `Yᵢ` and `famObj (j :: l)` with
  Fox's projections (`famObj_isProductIn`, from E6's `fox_negPar_canonical`).
- *Products of literals* (`famProj_injective`, `famProj_surjective`, `famObj_isProduct`). For every
  object `Z`, `h ↦ (k ↦ famProj i l k ∘ h)` is a bijection from `C(Z, famObj (i :: l))` onto the
  families of comonoid morphisms `Z → Y_{(i :: l)ₖ}`, by induction on `l`, from the existence and
  the uniqueness of Fox's pairing on `CHom` (`fam_pair_exists`, `fam_pair_ext`).
- *K3 for one input, on tuples of typed terms* (`oneInputF`). A tuple `(tₖ)ₖ`,
  `tₖ ∈ M(i, (j :: l)ₖ)`, goes to the comonoid morphism `Yᵢ → famObj (j :: l)` whose `k`-th
  projection is K3's `F(tₖ)` on the literals (`famProj_oneInputF`); it is the only one
  (`oneInputF_eq_iff`), so the choice in its definition is immaterial. It is injective and
  surjective (`oneInputF_injective`, `oneInputF_surjective`): the products, then E7's `unaryF` in
  each coordinate.
- *K3 for one input, on `Fam_×(M)`* (`oneInputFamF`, the headline `oneInputFamF_bijective`). A hom
  `f : [i] → j :: l` of `Fam_×(M)` goes to `oneInputF` of its terms, its `φ` being forced, `Fin 1`
  having one element (`fam_fin_singleton_eq`); its terms are typed out of `i`
  (`fam_typed_singleton`). For each `i`, `j` and `l`, `oneInputFamF hMGU i j l` is a bijection from
  `FamHom [i] (j :: l)` onto `CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l))`
  (`oneInputFamF_injective`, `oneInputFamF_surjective`). Both lists are nonempty, so these are homs
  of `Fam_×(M)` and arrows between objects of `C`; the empty output family is excluded (below).
  Faithfulness compares both fields of a hom, its input `φ` and its term `t` (`FamHom.ext`): with
  one input `φ` is forced, and no quotient by the values of the terms is taken.
- *Identities and unary composites, as stated* (`oneInputF_singleton`, `oneInputFamF_id`,
  `unaryF_comp_famProj_oneInputF`, `oneInputFamF_comp`, `oneInputF_comp_unaryF`,
  `oneInputFamF_comp_unary`). One output is K3 on the literals; the identity of `[i]` goes to
  `1_{Yᵢ}`; post-composition by a unary comonoid morphism on one coordinate,
  `F(t′) ∘ πₖ ∘ oneInputF ts = F(t′[tₖ/x])`, and on `Fam_×(M)` for `g : j :: l → [i′]`; and
  pre-composition by one, `oneInputF ts ∘ F(s) = oneInputF (tₖ[s/x])ₖ`, and on `Fam_×(M)` for
  `s : [i″] → [i]`. The general composition law needs K3 for several inputs: `famF_comp`, in
  `LocalisedStellar.FamilyFunctor` (E9).
- *The empty family, excluded on purpose* (`oneInputFamF_nil_fails`), the fixture beside the
  theorems it bounds (PP's §6): `FamHom [i] []`, a hom-set of C⁺ and not of `Fam_×(M)`, has one
  element, the empty family map, while `C(Yᵢ, famObj [])`, with the junk value `Y₀`, has the two
  distinct elements `F(0·x)` and `F(0·(0·x))`, so no map from the first onto the second exists.

**Products in `C`, read in the adapter.** `famObj_isProductIn` is E6's `IsProductIn`, which
`isProductIn_iff_isProd` (`LocalisedStellar.ComonoidCategoryData`) makes the product predicate
`IsProd (fun _ => True)` of `comonoidCategory (admStar hMGU)`: `(famHead i j l, famTail i j l)` is a
product of `Yᵢ` and `famObj (j :: l)` there, every object being a test object. Its source is E6's
`fox_negPar_canonical`, which E6 derives through the adapter (`Cotensor.isProductIn`, from
`admCotensor_fox_isProd`, the one product source); nothing here re-proves a product property.
`famObj_isProduct` is the product of the whole family, stated on the adapter's arrows, composite and
hom-sets (`CHom`, `CHom.comp`): for every object `Z` and every family of arrows `Z → Y_{(i :: l)ₖ}`,
a factorisation through the `famProj i l k` exists and is unique among the arrows
`Z → famObj (i :: l)`. `CategoryData` has a predicate for binary products only, so this one is
stated directly. Fox's theorem is classical (T. Fox, *Coalgebras and cartesian categories*, 1976);
its R00 form is E6's, and nothing here is claimed as new beyond its formalisation in this setting.

**What some names mean, exactly.**
- `CHom` is not a second category: its hom-sets, composite, identities and laws are the adapter's.
- "Faithfulness" and "fullness" in the docstrings, and the `_injective`, `_surjective` and
  `_bijective` theorems, are injectivity and surjectivity on each hom-set, for each `i`, `j` and
  `l`; `oneInputFamF_bijective` is the conjunction of the two, on each hom-set, and not a functor
  record (no `FullyFaithfulTransfer` is built). No naturality theorem is packaged separately. Of its
  squares, the composites below prove the one in the input, `oneInputFamF_comp_unary`
  (pre-composition by a hom `[i″] → [i]`), and the one in the outputs for a hom into one output,
  `oneInputFamF_comp`; for every nonempty family of outputs, the square follows from E9's
  `famF_comp` with `famF_singleton` (`LocalisedStellar.FamilyFunctor`) by functoriality, a remark
  not proved here as a separate theorem.
- `FamHom δs γs` is TermCategory's ordinary `Hom` from `ctxOfList δs` to `ctxOfList γs` over every
  pair of lists (E7's abbreviation, with K3's accessors `φ`, `t` and `typed`), not `HomZero`, the
  arrows of the completion with a formal empty object. K3 uses it between nonempty lists, where it
  is a hom of `Fam_×(M)`, as here between `[i]` and `j :: l`; with an empty list it is a hom of C⁺,
  not an arrow between objects of `Fam_×(M)` or of R00's `C`: for example, the empty family map in
  `FamHom [i] []`, the fixture's domain.
- `famObj` combines nonempty contexts, through Fox's binary products: `famObj []` is a junk value,
  neither terminal nor a unit, and `C` has no terminal object (E6's `noTerminal_C`). A terminal
  completion would be extra structure, which nothing here adds.
- `oneInputF` is defined by choice (`Classical.choose`), and characterised by its projections
  (`oneInputF_eq_iff`).

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is taken wherever an object, an arrow or a class of `admStar hMGU` occurs, and it is never
discharged. It is the first explicit argument of every declaration that takes it, except
`CHom.comp`, `CHom.id`, `CHom.id_comp`, `CHom.comp_id` and `CHom.comp_assoc`, where it is implicit,
read off the arrows' types, as on the research branch. `parList`, `isNegPar_parList`,
`fam_singleton_getElem`, `fam_fin_singleton_eq` and `fam_typed_singleton` do not take it. Beyond it,
and the indices, lists, objects, arrows, terms and homs that each statement names, the theorems
assume exactly: `fam_pair_ext`, the two equations `famHead ∘ h = famHead ∘ h'` and
`famTail ∘ h = famTail ∘ h'`; the others, nothing more. The typed terms are subtypes
`{t // InM i i' t}`, so their typing is part of the data.

**Source contract** (agent PP's package, §5, for K3). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` as above, never discharged. R00's `C` is up to `~ps`: its arrows are classes of admissible
arrows, and its objects and comonoid morphisms are E6's (`LocalisedStellar.ReusableComonoids`,
`LocalisedStellar.ComonoidCategoryData`); E6 classifies the objects (`cobj_isReusable`,
`negParObjBijection`), and E7 the morphisms between literals (`unaryF_fullyFaithful`). Nonempty
families: a family is `i :: l`. K3 for one input, as the Lean statements give it: a bijection on
each hom-set `C(Yᵢ, famObj (j :: l))`, with identities and the unary composites preserved as stated;
pointwise, not an equivalence of categories. Admissibility is supplied from outside, as the class of
admissible arrows; nothing here shows that interaction tests alone determine the reusable sector.
R00 is one of the regimes investigated (R00, R10, R01 and R11; `docs/phase-report-foundational.md`,
§2.4). Nothing here claims that R00 is the correct interpretation of stellar resolution, or that
these results hold for Eng–Seiller's calculus without qualification.

**What is not claimed.**
- K3 for several inputs, `C(famObj δs, famObj γs)` against `FamHom δs γs` for nonempty `δs` and
  `γs`, and the general composition law: `LocalisedStellar.FamilyFunctor` (E9), through K3's
  decomposition in `LocalisedStellar.Decomposition`. There the chosen input occurrence, `FamHom`'s
  `φ`, is part of the morphism even when the output term is ground, and faithfulness distinguishes
  such homs (`famF_injective`); nothing here quotients by the values of the terms.
- The explicit representative of the class `F(φ, t)`: `LocalisedStellar.ExplicitRepresentative`
  (E10).
- The family equivalence, with composition, identities, full faithfulness and essential
  surjectivity through E6's one adapter, and an equivalence of categories stated as one theorem:
  `LocalisedStellar.FamilyFunctor`'s `famF_fullyFaithful` (E9) gives the full faithfulness with
  identities and composition, and the rest is `LocalisedStellar.TermCategoryBridge`'s (E12:
  `famF_isEquivalence`).
- The injectivity of `famObj` on objects, or that the explicit ray order is canonical: classes are
  up to `~ps`.
- That `famObj []` is terminal, a unit, or an object for the empty family: the fixture
  `oneInputFamF_nil_fails` refutes K3 for the empty output family with that junk value, not with
  every conceivable object for `[]`.
- A naturality theorem packaged separately, or a natural-isomorphism or functor record: none is
  built, and the squares follow from the composites by functoriality (above), a remark not proved
  here as a separate theorem. No comprehension, exponential modality or natural copying for
  arbitrary arrows is stated or suggested; copying commutes with the comonoid morphisms only, by
  (M1), which is what makes them arrows of `C`.
- A product among all unary arrows: the products are in `C`, among comonoid morphisms.
- Anything of Lemma S or D2 beyond their use inside E7's K3 on the literals, which this module uses
  as E7 states it (`unaryF_injective`, `unaryF_surjective`, `typedClass_X`, `typedClass_comp`);
  `IsNegPar` is E1's one inductive, and the multi-link composite (`LocalisedStellar.MultiCut`) is
  not used.

**The public surface.** All 41 declarations are public, as the promotion's map and its re-audit
keep them:
- the objects: `parList`, `isNegPar_parList`, `famObj`, `famObj_singleton` (kept by the re-audit:
  `famObj [i]` is `Yᵢ` by definition);
- the category: `CHom`, `CHom.comp`, `CHom.id`, `CHom.id_comp`, `CHom.comp_id`, `CHom.comp_assoc`;
- the projections: `famObj_isProductIn`, `famHead`, `famTail`, `famProj`, `famProj_nil` and
  `famProj_zero` (kept by the re-audit: the definitional characterisation of `famProj`),
  `famProj_succ`;
- the products: `fam_pair_ext`, `fam_pair_exists`, `famProj_injective`, `famProj_surjective`,
  `famObj_isProduct`;
- K3 for one input: `oneInputF`, `famProj_oneInputF`, `oneInputF_eq_iff`, `oneInputF_injective`,
  `oneInputF_surjective`, `fam_singleton_getElem`, `fam_fin_singleton_eq`, `fam_typed_singleton`,
  `oneInputFamF`, `oneInputFamF_injective`, `oneInputFamF_surjective`, `oneInputFamF_bijective`;
- the compatibility: `oneInputF_singleton`, `oneInputFamF_id`, `unaryF_comp_famProj_oneInputF`,
  `oneInputFamF_comp`, `oneInputF_comp_unaryF`, `oneInputFamF_comp_unary`;
- the fixture: `oneInputFamF_nil_fails`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`, and equal, for
each of the 41, to its research form's. The headlines (`famProj_injective`, `famProj_surjective`,
`famObj_isProduct`, `oneInputF_eq_iff`, `oneInputFamF_bijective`, `oneInputFamF_id`,
`oneInputFamF_comp`, `oneInputFamF_comp_unary`, `oneInputFamF_nil_fails`) use all three, as in the
research build's record.

**The records** (#58). Agent K stated K3 by hand: between negative `⅋`-products, the comonoid
morphisms are the typed unary term maps, `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 proved, in its phase 3, K3 on the literals and, here, the
products of literals and K3 for one input, with the empty output family excluded
(issuecomment-7229628964) [Lean research, branch `research/c3-r00-products`]; its phase 4
(issuecomment-7230482761) proved K3 for every nonempty family, which
`LocalisedStellar.Decomposition` and `LocalisedStellar.FamilyFunctor` port (E9). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E8, its contract in §5), review 33 (issuecomment-7236752909), PP's
addendum (issuecomment-7237456343) and PP's gate tools (issuecomment-7238176614) set their names,
contracts and checks; the adapter is the one the reviews of #455, #460 and #462 asked for.

**Changes from the research proofs.** The probe `Probe/R00K3Fam.lean` of branch
`research/c3-r00-products` at 408998d (blob f60c493, last changed in 84667a1), with statements and
proofs unchanged but for these.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's, and its
  `oneInputK3…` are `oneInputFamF…` (the package's K3 names).
- *One category of comonoid morphisms* (the reviews of #455, #460 and #462). The probe's `CHom` was
  its own subtype, with its own composite, identities and laws; here `CHom` abbreviates the
  adapter's hom-set, `CHom.comp` and `CHom.id` are the adapter's `comp` and `id`, and the three laws
  its `id_comp`, `comp_id` and `assoc` (`.symm`). The values of `CHom`, `CHom.comp` and `CHom.id`
  change, declared; their kinds and every statement do not, and the probe's bodies equal the new
  ones by `rfl` (checked in an uncommitted scratch file). One proof step follows: in
  `oneInputF_comp_unaryF`, `rw [CHom.comp_assoc …]` names the third arrow, `unaryF hMGU i'' i s`,
  since `rw` matches at reducible transparency, where `CHom` is now the adapter's hom-set rather
  than the subtype that `unaryF` returns.
- *`FamHom`* is E7's abbreviation of `TermCategory.Hom` over `ctxOfList`, for the probe's
  structure, with K3's accessors: the statements keep their text, and the anonymous constructor in
  `oneInputFamF_surjective` now builds a `TermCategory.Hom`.
- The module header is new. Docstrings are made exact, with no change to any statement:
  "a `⅋` of negative literals" is "a negative `⅋`-product" (`IsNegPar`); `famObj`'s names its junk
  value; `CHom`'s, `CHom.comp`'s and `CHom.id`'s name the adapter, and the three laws have
  docstrings; `famObj_isProductIn`'s gives its reading as `IsProd`; `famObj_isProduct`'s says among
  which arrows the factorisation is unique; `fam_singleton_getElem`'s says what it states;
  `oneInputFamF`'s names `FamHom`; `oneInputFamF_bijective`'s says that it is on each hom-set,
  and how its naturality squares follow, with no such theorem packaged; and
  `oneInputFamF_nil_fails`' says what it refutes, and that `FamHom [i] []` is a hom-set of C⁺, not
  of `Fam_×(M)` (as the review of #463 asked of `FamHom`'s domain).

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.UnaryComposites` (E7), which owns `unaryF`, `unaryF_injective`,
  `unaryF_surjective` and `typedClass_comp`; in its closure are E7's `LocalisedStellar.TypedArrows`
  (`typedClass_X`) and `LocalisedStellar.TypedTerms` (`InM`, `InM.isUnary`, `isUnary_X`, `substX`,
  `inM_substX`), E6's `LocalisedStellar.ReusableComonoids` (`negParObj`, `literalObj`,
  `fox_negPar_canonical`), `LocalisedStellar.AdmissibleCotensor` (`admStar`, `admCotensor`) and
  `LocalisedStellar.ComonoidCategoryData` (`comonoidCategory`, `IsProductIn`), with
  `LocalisedStellar.CarrableTransfer` (`CategoryData`), `LocalisedStellar.ComonoidCategory`
  (`StarPoly`, `CObj`, `IsCMor`) and `LocalisedStellar.FoxTheorem` (`Cotensor.proj₁`,
  `Cotensor.proj₂`), E1's `LocalisedStellar.NegParArrows` (`IsNegPar`) and the model's `Core`
  (`indexTerm`); and in the main library `ProofStructureVehicle` (`X`, `dot`) and `CorrectionGraphs`
  (`dot_inj`);
- `LocalisedStellar.TermCategoryLists` (E7), which owns `FamHom`, its accessors `φ`, `t` and
  `typed`, `FamHom.ext`, `FamHom.id`, `FamHom.comp` and `ctxOfList`, and is not in the closure of
  the first. `LocalisedStellar.TermCategory` (`Hom`, `Ctx`, `OneVar`) is in both closures.

The probe imported `Probe/R00UnaryK3.lean` (now E7's `LocalisedStellar.UnaryComposites`), which
brought in its `FamHom` through `Probe/R00TypedTerms.lean`; here `FamHom` is in
`LocalisedStellar.TermCategoryLists`, so that module is imported for it.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The objects -/

section Objects

/-- **The right-nested `⅋` of negative literals** of a family of indices:
`[i] ↦ Xᵢ^⊥`, `i :: j :: l ↦ Xᵢ^⊥ ⅋ parList (j :: l)`. The value at `[]` is junk (`X₀^⊥`). -/
def parList : List Nat → Formula
  | [] => .negAtom 0
  | [i] => .negAtom i
  | i :: j :: l => .par (.negAtom i) (parList (j :: l))

/-- **`parList l` is a negative `⅋`-product** (`IsNegPar`), the junk value included. -/
theorem isNegPar_parList : ∀ l : List Nat, IsNegPar (parList l)
  | [] => .negAtom 0
  | [i] => .negAtom i
  | i :: j :: l => .par (.negAtom i) (isNegPar_parList (j :: l))

/-- **The object of a family**: the reusable object on `parList l`. For `[]` it is the junk value
`Y₀`, not an object for the empty family (`oneInputFamF_nil_fails`). -/
noncomputable def famObj (l : List Nat) : CObj (admStar hMGU) :=
  negParObj hMGU (parList l) (isNegPar_parList l)

/-- **One index**: `famObj [i]` is `Yᵢ`, by definition. -/
theorem famObj_singleton (i : Nat) : famObj hMGU [i] = literalObj hMGU i := rfl

/-- **The comonoid morphisms** `X → Y`, the arrows of `C`: the hom-set of E6's adapter
`comonoidCategory (admStar hMGU)`, by definition the unary arrows
`f ∈ (admStar hMGU).Hom [(admStar hMGU).dual X.carrier, Y.carrier]` with `IsCMor X Y f`, as a
subtype. -/
abbrev CHom (X Y : CObj (admStar hMGU)) : Type :=
  (comonoidCategory (admStar hMGU)).Hom X Y

end Objects

/-! ## The category `C` on `CHom`: E6's adapter -/

section Category

variable {hMGU}

/-- **The composite** `g ∘ f` of two comonoid morphisms: the adapter's, the unary composite
`(admStar hMGU).ucomp g.1 f.1` on the underlying arrows. -/
noncomputable def CHom.comp {X Y Z : CObj (admStar hMGU)} (g : CHom hMGU Y Z) (f : CHom hMGU X Y) :
    CHom hMGU X Z :=
  (comonoidCategory (admStar hMGU)).comp g f

/-- **The identity** `1_X`: the adapter's, `(admStar hMGU).idt X.carrier` on the underlying
arrow. -/
noncomputable def CHom.id (X : CObj (admStar hMGU)) : CHom hMGU X X :=
  (comonoidCategory (admStar hMGU)).id X

/-- **The left unit law**: the adapter's `id_comp`. -/
theorem CHom.id_comp {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : (CHom.id Y).comp f = f :=
  (comonoidCategory (admStar hMGU)).id_comp f

/-- **The right unit law**: the adapter's `comp_id`. -/
theorem CHom.comp_id {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : f.comp (CHom.id X) = f :=
  (comonoidCategory (admStar hMGU)).comp_id f

/-- **Associativity**: the adapter's `assoc`, read the other way round. -/
theorem CHom.comp_assoc {W X Y Z : CObj (admStar hMGU)} (h : CHom hMGU Y Z) (g : CHom hMGU X Y)
    (f : CHom hMGU W X) : h.comp (g.comp f) = (h.comp g).comp f :=
  ((comonoidCategory (admStar hMGU)).assoc h g f).symm

end Category

/-! ## The projections -/

section Projections

/-- **`famObj (i :: j :: l)` is a product of `Yᵢ` and `famObj (j :: l)`**, with Fox's projections:
`famObj (i :: j :: l)` is the reusable object on `Xᵢ^⊥ ⅋ parList (j :: l)`, by definition
(`fox_negPar_canonical`). Through `isProductIn_iff_isProd`, `famHead` and `famTail` are a
product, `IsProd (fun _ => True)`, in `comonoidCategory (admStar hMGU)`. -/
theorem famObj_isProductIn (i j : Nat) (l : List Nat) :
    IsProductIn (literalObj hMGU i) (famObj hMGU (j :: l)) (famObj hMGU (i :: j :: l))
      ((admCotensor hMGU).proj₁ (literalObj hMGU i) (famObj hMGU (j :: l)))
      ((admCotensor hMGU).proj₂ (literalObj hMGU i) (famObj hMGU (j :: l))) :=
  fox_negPar_canonical hMGU (.negAtom i) (isNegPar_parList (j :: l))

/-- **Fox's first projection** `π₁ : famObj (i :: j :: l) → Yᵢ`, a comonoid morphism. -/
noncomputable def famHead (i j : Nat) (l : List Nat) :
    CHom hMGU (famObj hMGU (i :: j :: l)) (literalObj hMGU i) :=
  ⟨_, (famObj_isProductIn hMGU i j l).1⟩

/-- **Fox's second projection** `π₂ : famObj (i :: j :: l) → famObj (j :: l)`, a comonoid
morphism. -/
noncomputable def famTail (i j : Nat) (l : List Nat) :
    CHom hMGU (famObj hMGU (i :: j :: l)) (famObj hMGU (j :: l)) :=
  ⟨_, (famObj_isProductIn hMGU i j l).2.1⟩

/-- **The projections of a family** `i :: l`: the identity on `[i]`; on `i :: j :: l`, `π₁` at
position `0`, and `famProj (j :: l) k ∘ π₂` at position `k + 1`. -/
noncomputable def famProj : ∀ (i : Nat) (l : List Nat) (k : Fin (i :: l).length),
    CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU (i :: l)[k])
  | i, [], ⟨0, _⟩ => CHom.id (literalObj hMGU i)
  | _, [], ⟨_ + 1, hk⟩ => absurd hk (by simp)
  | i, j :: l, ⟨0, _⟩ => famHead hMGU i j l
  | i, j :: l, ⟨k + 1, hk⟩ =>
      (famProj j l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).comp (famTail hMGU i j l)

theorem famProj_nil (i : Nat) (h : 0 < [i].length) :
    famProj hMGU i [] ⟨0, h⟩ = CHom.id (literalObj hMGU i) := rfl

theorem famProj_zero (i j : Nat) (l : List Nat) (h : 0 < (i :: j :: l).length) :
    famProj hMGU i (j :: l) ⟨0, h⟩ = famHead hMGU i j l := rfl

theorem famProj_succ (i j : Nat) (l : List Nat) (k : Fin (j :: l).length) :
    famProj hMGU i (j :: l) k.succ = (famProj hMGU j l k).comp (famTail hMGU i j l) := rfl

end Projections

/-! ## Products of literals -/

section Products

/-- **The uniqueness of Fox's pairing**, on `CHom`. -/
theorem fam_pair_ext (Z : CObj (admStar hMGU)) (i j : Nat) (l : List Nat)
    {h h' : CHom hMGU Z (famObj hMGU (i :: j :: l))}
    (e₁ : (famHead hMGU i j l).comp h = (famHead hMGU i j l).comp h')
    (e₂ : (famTail hMGU i j l).comp h = (famTail hMGU i j l).comp h') : h = h' := by
  obtain ⟨-, -, hP⟩ := famObj_isProductIn hMGU i j l
  obtain ⟨p, -, -, -, hu⟩ :=
    hP Z _ _ ((famHead hMGU i j l).comp h).2 ((famTail hMGU i j l).comp h).2
  exact Subtype.ext ((hu h.1 h.2 rfl rfl).trans
    (hu h'.1 h'.2 (congrArg Subtype.val e₁).symm (congrArg Subtype.val e₂).symm).symm)

/-- **The existence of Fox's pairing**, on `CHom`. -/
theorem fam_pair_exists (Z : CObj (admStar hMGU)) (i j : Nat) (l : List Nat)
    (f : CHom hMGU Z (literalObj hMGU i)) (g : CHom hMGU Z (famObj hMGU (j :: l))) :
    ∃ h : CHom hMGU Z (famObj hMGU (i :: j :: l)),
      (famHead hMGU i j l).comp h = f ∧ (famTail hMGU i j l).comp h = g := by
  obtain ⟨-, -, hP⟩ := famObj_isProductIn hMGU i j l
  obtain ⟨p, hp, e₁, e₂, -⟩ := hP Z f.1 g.1 f.2 g.2
  exact ⟨⟨p, hp⟩, Subtype.ext e₁, Subtype.ext e₂⟩

/-- **The projections are jointly injective**: for every object `Z`, a comonoid morphism
`Z → famObj (i :: l)` is determined by its projections. -/
theorem famProj_injective (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat) :
    Function.Injective fun (h : CHom hMGU Z (famObj hMGU (i :: l))) (k : Fin (i :: l).length) =>
      (famProj hMGU i l k).comp h := by
  induction l generalizing i with
  | nil =>
    intro h h' e
    exact (CHom.id_comp h).symm.trans ((congrFun e ⟨0, Nat.zero_lt_one⟩).trans (CHom.id_comp h'))
  | cons j l ih =>
    intro h h' e
    refine fam_pair_ext hMGU Z i j l (congrFun e ⟨0, Nat.zero_lt_succ _⟩)
      (ih j (funext fun k => ?_))
    have ek := congrFun e k.succ
    simp only [famProj_succ, ← CHom.comp_assoc] at ek
    exact ek

/-- **The projections are jointly surjective**: for every object `Z`, every family of comonoid
morphisms `Z → Y_{(i :: l)ₖ}` is the projections of a comonoid morphism `Z → famObj (i :: l)`. -/
theorem famProj_surjective (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat) :
    Function.Surjective fun (h : CHom hMGU Z (famObj hMGU (i :: l))) (k : Fin (i :: l).length) =>
      (famProj hMGU i l k).comp h := by
  induction l generalizing i with
  | nil =>
    intro g
    refine ⟨g ⟨0, Nat.zero_lt_one⟩, funext fun k => ?_⟩
    match k with
    | ⟨0, _⟩ => exact CHom.id_comp _
    | ⟨_ + 1, hk⟩ => exact absurd hk (by simp)
  | cons j l ih =>
    intro g
    obtain ⟨h₂, e₂⟩ := ih j fun k => g k.succ
    obtain ⟨h, eh₁, eh₂⟩ := fam_pair_exists hMGU Z i j l (g ⟨0, Nat.zero_lt_succ _⟩) h₂
    refine ⟨h, funext fun k => ?_⟩
    match k with
    | ⟨0, _⟩ => exact eh₁
    | ⟨k + 1, hk⟩ =>
      have ek := congrFun e₂ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      show ((famProj hMGU j l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).comp (famTail hMGU i j l)).comp h =
        g ⟨k + 1, hk⟩
      rw [← CHom.comp_assoc, eh₂]
      exact ek

/-- **`famObj (i :: l)` is a product of the `Y_{(i :: l)ₖ}`** in `C`, with the projections
`famProj`: for every object `Z`, every family of comonoid morphisms `Z → Y_{(i :: l)ₖ}` factors
through them, uniquely among the comonoid morphisms `Z → famObj (i :: l)`. -/
theorem famObj_isProduct (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat)
    (g : ∀ k : Fin (i :: l).length, CHom hMGU Z (literalObj hMGU (i :: l)[k])) :
    ∃ h : CHom hMGU Z (famObj hMGU (i :: l)), (∀ k, (famProj hMGU i l k).comp h = g k) ∧
      ∀ h' : CHom hMGU Z (famObj hMGU (i :: l)), (∀ k, (famProj hMGU i l k).comp h' = g k) →
        h' = h := by
  obtain ⟨h, e⟩ := famProj_surjective hMGU Z i l g
  exact ⟨h, congrFun e, fun h' e' => famProj_injective hMGU Z i l ((funext e').trans e.symm)⟩

end Products

/-! ## K3 for one input -/

section OneInput

/-- **K3 for one input, on tuples of typed terms**: `(tₖ)ₖ`, `tₖ ∈ M(i, (j :: l)ₖ)`, goes to the
comonoid morphism `Yᵢ → famObj (j :: l)` whose `k`-th projection is `F(tₖ)`. -/
noncomputable def oneInputF (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t}) :
    CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l)) :=
  Classical.choose (famProj_surjective hMGU (literalObj hMGU i) j l
    fun k => unaryF hMGU i (j :: l)[k] (ts k))

/-- **The projections of `oneInputF ts`** are the `F(tₖ)`. -/
theorem famProj_oneInputF (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (k : Fin (j :: l).length) :
    (famProj hMGU j l k).comp (oneInputF hMGU i j l ts) = unaryF hMGU i (j :: l)[k] (ts k) :=
  congrFun (Classical.choose_spec (famProj_surjective hMGU (literalObj hMGU i) j l
    fun k => unaryF hMGU i (j :: l)[k] (ts k))) k

/-- **`oneInputF ts` is the comonoid morphism whose projections are the `F(tₖ)`**: the choice in
its definition is immaterial. -/
theorem oneInputF_eq_iff (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (h : CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l))) :
    oneInputF hMGU i j l ts = h ↔
      ∀ k, (famProj hMGU j l k).comp h = unaryF hMGU i (j :: l)[k] (ts k) :=
  ⟨fun e k => e ▸ famProj_oneInputF hMGU i j l ts k, fun e =>
    famProj_injective hMGU _ j l
      (funext fun k => (famProj_oneInputF hMGU i j l ts k).trans (e k).symm)⟩

/-- **Faithfulness**: `oneInputF` is injective. -/
theorem oneInputF_injective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputF hMGU i j l) := by
  intro ts ts' e
  funext k
  apply unaryF_injective hMGU i (j :: l)[k]
  rw [← famProj_oneInputF hMGU i j l ts k, ← famProj_oneInputF hMGU i j l ts' k, e]

/-- **Fullness**: every comonoid morphism `Yᵢ → famObj (j :: l)` is `oneInputF ts` for a tuple of
typed terms. -/
theorem oneInputF_surjective (i j : Nat) (l : List Nat) :
    Function.Surjective (oneInputF hMGU i j l) := by
  intro h
  have hs := fun k : Fin (j :: l).length =>
    unaryF_surjective hMGU i (j :: l)[k] ((famProj hMGU j l k).comp h)
  refine ⟨fun k => Classical.choose (hs k),
    famProj_injective hMGU (literalObj hMGU i) j l (funext fun k => ?_)⟩
  exact (famProj_oneInputF hMGU i j l _ k).trans (Classical.choose_spec (hs k))

/-- **The entry of `[i]` at its one position is `i`**: the one input of a family hom out of
`[i]`. -/
theorem fam_singleton_getElem (i : Nat) (k : Fin [i].length) : [i][k] = i := by
  match k with
  | ⟨0, _⟩ => rfl

/-- **`Fin [i].length` has one element.** -/
theorem fam_fin_singleton_eq {i : Nat} (a : Fin [i].length) : a = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.mp a.isLt)

/-- **The typing of a family hom out of `[i]`**, with its input read off: `f.t k ∈ M(i, lₖ)`. -/
theorem fam_typed_singleton {i : Nat} {l : List Nat} (f : FamHom [i] l) (k : Fin l.length) :
    InM i l[k] (f.t k) := by
  have h := f.typed k
  rwa [fam_singleton_getElem] at h

/-- **K3 for one input, on `Fam_×(M)`**: a hom `[i] → j :: l` of `Fam_×(M)` (`FamHom`) goes to
`oneInputF` of its terms; its `φ` is forced. -/
noncomputable def oneInputFamF (i j : Nat) (l : List Nat) (f : FamHom [i] (j :: l)) :
    CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l)) :=
  oneInputF hMGU i j l fun k => ⟨f.t k, fam_typed_singleton f k⟩

/-- **K3 for one input, faithfulness**: `oneInputFamF` is injective. -/
theorem oneInputFamF_injective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputFamF hMGU i j l) := by
  intro f g e
  have e' := oneInputF_injective hMGU i j l e
  refine FamHom.ext (funext fun k => (fam_fin_singleton_eq (f.φ k)).trans
    (fam_fin_singleton_eq (g.φ k)).symm) (funext fun k => congrArg Subtype.val (congrFun e' k))

/-- **K3 for one input, fullness**: every comonoid morphism `Yᵢ → famObj (j :: l)` is
`oneInputFamF f` for a hom `f : [i] → j :: l` of `Fam_×(M)`. -/
theorem oneInputFamF_surjective (i j : Nat) (l : List Nat) :
    Function.Surjective (oneInputFamF hMGU i j l) := by
  intro h
  obtain ⟨ts, rfl⟩ := oneInputF_surjective hMGU i j l h
  exact ⟨⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun k => (ts k).1, fun k => (ts k).2⟩, rfl⟩

/-- **K3 for one input**: for each `i`, `j` and `l`, `oneInputFamF` is a bijection from the homs
`[i] → j :: l` of `Fam_×(M)` onto `C(Yᵢ, famObj (j :: l))`, on each hom-set. No naturality theorem
is packaged separately: its squares follow by functoriality from the composites below
(`oneInputFamF_comp_unary` in the input, `oneInputFamF_comp` for one output) and from E9's
`famF_comp` for every nonempty family of outputs, a remark not proved here as a separate
theorem. -/
theorem oneInputFamF_bijective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputFamF hMGU i j l) ∧ Function.Surjective (oneInputFamF hMGU i j l) :=
  ⟨oneInputFamF_injective hMGU i j l, oneInputFamF_surjective hMGU i j l⟩

end OneInput

/-! ## Compatibility with identities and with unary composites -/

section Compatibility

/-- **One output**: on `[j]`, `oneInputF` is K3 on the literals. -/
theorem oneInputF_singleton (i j : Nat)
    (ts : ∀ k : Fin [j].length, {t : Term signature // InM i [j][k] t}) :
    oneInputF hMGU i j [] ts = unaryF hMGU i j (ts ⟨0, Nat.zero_lt_one⟩) :=
  (CHom.id_comp _).symm.trans (famProj_oneInputF hMGU i j [] ts ⟨0, Nat.zero_lt_one⟩)

/-- **Identities**: the identity of `[i]` in `Fam_×(M)` goes to `1_{Yᵢ}`. -/
theorem oneInputFamF_id (i : Nat) :
    oneInputFamF hMGU i i [] (FamHom.id [i]) = CHom.id (literalObj hMGU i) :=
  (oneInputF_singleton hMGU i i _).trans (Subtype.ext (typedClass_X hMGU i))

/-- **Post-composition by a unary comonoid morphism, on one coordinate**:
`F(t′) ∘ πₖ ∘ oneInputF ts = F(t′[tₖ/x])`. -/
theorem unaryF_comp_famProj_oneInputF (i i' j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (k : Fin (j :: l).length) (t' : {t : Term signature // InM (j :: l)[k] i' t}) :
    CHom.comp (unaryF hMGU (j :: l)[k] i' t')
        ((famProj hMGU j l k).comp (oneInputF hMGU i j l ts)) =
      unaryF hMGU i i' ⟨substX t'.1 (ts k).1, inM_substX (ts k).2 t'.2⟩ := by
  rw [famProj_oneInputF]
  exact Subtype.ext (typedClass_comp hMGU (ts k).2 t'.2)

/-- **Post-composition, on `Fam_×(M)`**: for `f : [i] → j :: l` and `g : j :: l → [i′]`, the
composite `g ∘ f` of `Fam_×(M)` goes to `F(g.t 0) ∘ π_{g.φ 0} ∘ oneInputFamF f`; the comonoid
morphism `F(g.t 0) ∘ π_{g.φ 0}` is the unary one on one coordinate. -/
theorem oneInputFamF_comp (i i' j : Nat) (l : List Nat) (f : FamHom [i] (j :: l))
    (g : FamHom (j :: l) [i']) :
    oneInputFamF hMGU i i' [] (FamHom.comp g f) =
      CHom.comp (unaryF hMGU (j :: l)[g.φ ⟨0, Nat.zero_lt_one⟩] i'
          ⟨g.t ⟨0, Nat.zero_lt_one⟩, g.typed ⟨0, Nat.zero_lt_one⟩⟩)
        ((famProj hMGU j l (g.φ ⟨0, Nat.zero_lt_one⟩)).comp (oneInputFamF hMGU i j l f)) :=
  (oneInputF_singleton hMGU i i' _).trans
    (unaryF_comp_famProj_oneInputF hMGU i i' j l (fun k => ⟨f.t k, fam_typed_singleton f k⟩)
      (g.φ ⟨0, Nat.zero_lt_one⟩) ⟨g.t ⟨0, Nat.zero_lt_one⟩, g.typed ⟨0, Nat.zero_lt_one⟩⟩).symm

/-- **Pre-composition by a unary comonoid morphism**:
`oneInputF ts ∘ F(s) = oneInputF (tₖ[s/x])ₖ`. -/
theorem oneInputF_comp_unaryF (i'' i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (s : {t : Term signature // InM i'' i t}) :
    CHom.comp (oneInputF hMGU i j l ts) (unaryF hMGU i'' i s) =
      oneInputF hMGU i'' j l fun k => ⟨substX (ts k).1 s.1, inM_substX s.2 (ts k).2⟩ := by
  refine ((oneInputF_eq_iff hMGU i'' j l _ _).mpr fun k => ?_).symm
  rw [CHom.comp_assoc (f := unaryF hMGU i'' i s), famProj_oneInputF]
  exact Subtype.ext (typedClass_comp hMGU s.2 (ts k).2)

/-- **Pre-composition, on `Fam_×(M)`**: for `s : [i″] → [i]` and `f : [i] → j :: l`, the composite
`f ∘ s` of `Fam_×(M)` goes to `oneInputFamF f ∘ oneInputFamF s`. -/
theorem oneInputFamF_comp_unary (i'' i j : Nat) (l : List Nat) (f : FamHom [i] (j :: l))
    (s : FamHom [i''] [i]) :
    oneInputFamF hMGU i'' j l (FamHom.comp f s) =
      CHom.comp (oneInputFamF hMGU i j l f) (oneInputFamF hMGU i'' i [] s) := by
  have e₁ : oneInputFamF hMGU i'' i [] s =
      unaryF hMGU i'' i ⟨s.t ⟨0, Nat.zero_lt_one⟩, fam_typed_singleton s ⟨0, Nat.zero_lt_one⟩⟩ :=
    oneInputF_singleton hMGU i'' i _
  rw [e₁]
  refine Eq.trans ?_ (oneInputF_comp_unaryF hMGU i'' i j l
    (fun k => ⟨f.t k, fam_typed_singleton f k⟩)
    ⟨s.t ⟨0, Nat.zero_lt_one⟩, fam_typed_singleton s ⟨0, Nat.zero_lt_one⟩⟩).symm
  refine congrArg (oneInputF hMGU i'' j l) (funext fun k => Subtype.ext ?_)
  show substX (f.t k) (s.t (f.φ k)) = substX (f.t k) (s.t ⟨0, Nat.zero_lt_one⟩)
  rw [fam_fin_singleton_eq (f.φ k)]

end Compatibility

/-! ## The empty family -/

section Empty

/-- **Why the family is nonempty**: with the junk value `famObj [] = Y₀`, there is no map from
`FamHom [i] []`, a hom-set of C⁺ (not of `Fam_×(M)`) whose one element is the empty family map,
onto `C(Yᵢ, Y₀)`, which has the two distinct elements `F(0·x)` and `F(0·(0·x))`. It refutes K3 for
the empty output family with that junk value, not with every conceivable object for `[]`; that `C`
has no terminal object is E6's `noTerminal_C`. -/
theorem oneInputFamF_nil_fails (i : Nat) :
    ¬ ∃ F : FamHom [i] [] → CHom hMGU (literalObj hMGU i) (famObj hMGU []),
      Function.Surjective F := by
  rintro ⟨F, hF⟩
  have h₁ : InM i 0 (dot (indexTerm 0) X) := .inr ⟨X, isUnary_X, rfl⟩
  have h₂ : InM i 0 (dot (indexTerm 0) (dot (indexTerm 0) X)) := .inr ⟨_, h₁.isUnary, rfl⟩
  obtain ⟨a, ea⟩ := hF (unaryF hMGU i 0 ⟨_, h₁⟩)
  obtain ⟨b, eb⟩ := hF (unaryF hMGU i 0 ⟨_, h₂⟩)
  have hab : a = b := FamHom.ext (funext fun k => k.elim0) (funext fun k => k.elim0)
  subst hab
  have e := (dot_inj (congrArg Subtype.val (unaryF_injective hMGU i 0 (ea.symm.trans eb)))).2
  unfold X dot at e
  cases e

end Empty

end TranscendentalSyntax.MLL.LocalisedStellar
