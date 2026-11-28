**Addendum to the promotion package: review 33's amendments 3–8 (agent PP). Read-only; nothing was built or posted.**

**Labels.**
- [measured]: computed by my scripts from the research builds' reference tables and sources.
- [read]: read in the sources or the #58 records.
- [plan]: not built; each PR's build decides.

**In short.**
- **API:** 28 declarations are added back (121 declaration lines) and 1 is dropped.
- **`theoremN2General`:** kept as a corollary, but its attribution needs correcting. It is L3's phase-1 form, not N's.
- **G5:** becomes E0, a model-free records module in Experiments beside `LawRecords`. It is not built on `CategoryLaws`, because the two do different jobs.
- **Presentation:** TermCategory is canonical. The term level is merged now, with no statement change. `FamHom` is folded into `TermCategory.Hom` by a new last PR, E15.
- **Equivalence:** one new theorem, `famF_isEquivalence`, in E12.
- **Discharges:** 69, not 65 (66 theorems and 3 definitions).
- **Rename map:** the amended map, `rename-map-v2.tsv`, accounts for all 1,675 research declarations.

## 1. Public API re-audit (amendment 3)

**Criterion.**
- **(a) Kept:** a statement a reader would cite. That is a recorded formulation of a headline (D's, N's or L3's records), the defining property or API of a promoted definition (characterisations, `ext`, `symm`/`trans`, a carrier or `rfl` fact its header states), or a result recorded on #58. It is kept even when another kept theorem implies it.
- **(b) Dropped:**
  - a proof step with no recorded or header-stated role;
  - a copy of a library declaration;
  - a restatement identical to a kept one, meaning the same statement with its binders closed;
  - a statement proposition whose content becomes the type of the theorem it named.

**Count** [measured]. There are 136 declarations to classify. The full table, with one reason per row, is `api-reaudit.tsv`.

| Set | (a) | (b) | Outcome |
|---|---|---|---|
| outside the closure: 40 | 29 | 11 | 26 added back; 3 already carried by discharged forms; 1 (b) ported only as a dependency; 3 (b) inlined into kept corollaries; 7 not promoted |
| merged wrappers: 25 | 21 | 4 | (a) the discharged `_of` form carries the name and statement; (b) identical restatements |
| inlined statements: 39 | 0 | 39 | content written out in the theorem's type |
| copies: 32 | 1 | 31 | the (a) copy is kept in G2 |

The net change is +28 declarations and −1 (`oneVar_iff_isUnary`, see §3).

**Outside the closure, (a): added back** (research name → final name, then the reason).
- **E2:**
  - `d2a` → `erasedEquivalent_iff_orthogonal_apart`: D's formulation of D2 (a) (record 7224838632 §3.1), with its `PlacedApart` and Θ ≠ [] hypotheses.
  - `d2b` → `separated_both_ways_starCount`: D's formulation of D2 (b), with equal star counts.
  - `not_singleClass_of_not_reach` → `not_singleClass_hub_of_not_reach`: one of the four hub-test verdicts the header lists. It is renamed because main already has `SourceStellar.RawConstellation.not_singleClass_of_not_reach`.
  - `VariantOn.instanceOn`, `VariantOn.symm`, `InstanceOn.trans`: the API of the promoted `VariantOn` and `InstanceOn`.
  - `instanceOn_freeze` → `instanceOn_freezeTerm`: the easy converse of Lemma G. The name follows the package's `freeze` → `freezeTerm`.
- **E3:** `copyArrow_polar`: δ_A has a polar pair in every star, as the header states.
- **E4:**
  - `IsNegPar.tensorCount_eq_zero`: the easy direction of D4's no-tensor step.
  - `starCount_discard`: D4's step 1 for ε (record 7227598704). Its helper `ReusableShape.placedTensors_discard` is class (b) but ported as its dependency.
- **E6:**
  - `Generated.isReusable`: a recorded result (the R00Axioms list).
  - `negParObj_carrier`: the carrier of `negParObj`, by `rfl`.
- **E7:**
  - `typedStar_X`: h_x is the axiom's vehicle wire (`rfl`).
  - `typedClass_X_isCMor`: recorded in 7228641003, and implied by `typedClass_isCMor`.
  - `inst_eq_substX`: the term-level identification (`rfl`). It goes to `TermCategoryLists` (§3).
- **E8:** `famObj_singleton`, `famProj_nil`, `famProj_zero`: definitional characterisations the header states.
- **E11:**
  - `TermCategory.Hom.ext_iff'`: pointwise extensionality of `Hom`.
  - `comp_term_of_ground`: what F3.7 and F3.8 rest on.
  - `SliceCone.over_snd`: the commutation of `SliceCone` over the base.
  - `indexDotX_zero_term`: r·x (F's E2, E's κ).
- **E12:** `bt_reach_all` → `TermCategoryBridge.reach_all`: essential surjectivity in the transfer core's form.
- **E13:**
  - `singleClass_hasVertexAt`: the defining property of `singleClass`.
  - `theoremN2General` → `no_uniform_duplicator_of_atMostOnePartner_both`: resolved below.
- **E14:** `posCount_dual`: beside the model's `parCount_dual`.

**Outside the closure, (a), already carried.** `famK3F_injective` is carried as `famF_injective`. `typedClass_presEps` and `typedClass_presDelta` are carried under their own names. In each case the discharged `_of` form takes the name and the statement.

**Outside the closure, (b).**
- `d2bStrong` and `D2bStrongStatement`: an intermediate step (D2 (b) with apartness and no count). It is neither D's formulation nor the strongest form.
- `exists_wiring_ray`: an unused helper of N2's proof, immediate from `rayRef_wiring`.
- `arity_dot`, `arity_branchTerm`: `rfl` facts written for a local `simp`; unused.
- `FreeTermLifts.Bijection.toFun_injective`: a copy of `IndexBijection.forward_injective`.
- The `cut⟦…⟧` macro: syntax local to R00Fox's proofs, which travels with the file.
- `D2aStatement`, `D2bStatement`, `TheoremN2General`: inlined into the kept corollaries.
- `placedTensors_discard`: a dependency, as above.

**`theoremN2General`, resolved** [read].
- **I agree it should be kept, but not as N's formulation.**
  - Record 7223562759 states only the special form: d with at most one site ray per site. That form is promoted as `no_uniform_duplicator`.
  - N's general form is the one-union form. `UniformDuplicator.lean` quotes N: "more generally I need only that U_a := a ⊎ K ⊎ d has AtMostOnePartner". L3's record 7228250117 §2 calls it "the general form as N states it". It is `theoremN2GeneralOneUnion`, promoted as `no_uniform_duplicator_of_atMostOnePartner`.
  - The two-union form is L3's phase-1 reading (7227273746 §2). Its precision (i), "Both unions", was withdrawn on 2026-11-27 ("N was right").
- **Resolution.** Keep it, under amendment 3, as a short corollary of the one-union form: `no_uniform_duplicator_of_atMostOnePartner_both`.
  - Proposed docstring: "the symmetric form, with at most one partner in U_a and in U_b, as L3's phase 1 stated it (7227273746); it follows from N's one-union form, and its U_b hypothesis is unused".
  - Review 33's §2 calls this form "N's own two-union statement". That record may want the same correction.

**Merged wrappers, (a): 21.** Each name and statement is carried by the discharged form. There is one declaration per name and no wrapper.
- `decompF_bijective`, from `decomposition_of`;
- `eq_negParObj`, `fox_negPar_canonical`, `parObj_negParObj`, `structure_eq_negParObj`;
- `eq_typedClass_of_isCMor`, `typedClass_comp`, `typedClass_isCMor`;
- `unaryK3` → `unaryF_fullyFaithful`, `famK3F_surjective` → `famF_surjective`, `generalK3` → `famF_fullyFaithful`;
- `explicitRep` → `famF_eq_cls_explicitRays`, `explicitRepCMor` → `explicitRays_isCMor`;
- the eight `_R00` forms:
  - `carrable_transfer_R00` → `cCarrable_famF_iff_carrable`;
  - `carrable_iff_injective_X_R00` → `cCarrable_famF_iff`;
  - `carrable_iff_projection_R00` → `cCarrable_iff_projection`;
  - `sliceCarrable_iff_projection_R00` → `cSliceCarrable_iff_projection`;
  - `not_carrable_of_ground_R00` → `not_cCarrable_of_ground`;
  - `no_weak_pullback_of_ground_R00` → `no_weak_cPullback_of_ground`;
  - `not_carrable_indexDotX_R00` → `not_cCarrable_indexDotX`;
  - `indexDotX_pullback_or_noCone_R00` → `indexDotX_cPullback_or_noCone`.

**Merged wrappers, (b): 4.** These are identical restatements, not merely implied ones.
- `fact0` = `erasedEquivalent_iff_blocks`;
- `shapedOfAdmissible` = `admissibleShaped_of_isAdmissibleArrow`;
- `d4Unique` = `commParComonoid_unique` (D4 step 8), which is `(comonoid_classification hMGU A).2.2.2`;
- `decomposition` = `decompF_bijective`.

**Inlined statement propositions, (b): 39.** Each one's content is the type of the theorem it named, and after the discharges no hypothesis uses it.
- **E2:** `D2AdmissibleStatement`, `Fact0Statement`, `ShapedOfAdmissibleStatement`.
- **E3:** `D4ForwardStatement`.
- **E4:** `D4Statement`, `D4CounitPartitionStatement`, `D4NoTensorStatement`, `D4PayloadStatement`, `D4SignStatement`, `D4SymmetryStatement`, `D4TriplesStatement`.
- **E6:** `D4Unique`.
- **E7:** `OneStarCutStatement`, plus these four, which now go to E7 with the identification: `CtxOfListStatement`, `HomFamHomBijectionStatement`, `HomFamHomFunctorStatement`, `MIffInMStatement`.
- **E8:** `MultiCutStatement`.
- **E9:** `DecompositionStatement`.
- **E10:** `ExplicitRaysOneOutputStatement`, `ExplicitRepCMorStatement`, `ExplicitRepStatement`, `GenMultiCutStatement`.
- **E12:** the other 14 bridge statements.
- **E13:** `TheoremN2`, `TheoremN2GeneralOneUnion`.

**Copies, (b): 31.** Each is dropped in favour of the declaration named.
- **E2:** `isSome_erasePlain`, `rename_siteRay` (the model's); `Term.subst_of_ground` → `SourceStellar.Term.subst_of_ground` (G2); `Term.subst_subst` → `SourceDualDescent.subst_subst`.
- **E3:** `IsNegPar` (one inductive, in E1); `d4_subst_siteRay` → `subst_siteRay`.
- **E4:** `subst_siteRay`, `tensorCount_dual`.
- **E6:** `isNegPar_iff_L1` (`Iff.rfl`).
- **E7:** `k3_plainTerm_cutSubst`.
- **E8:** the nine `mc_` position lemmas and `mc_plainTerm_cutSubst` → the `OneStarCut` ones (E7).
- **E9:** `dc_rayRef_starsOf`, `dc_starsOf_apply` (→ E8's), `dc_subst_siteRay`.
- **E11:** `ground_indexTerm`, `hasVar_iff_main` (`Iff.rfl`).
- **E14:** `parCount_dual`.
- **G2:** `FreeTermLifts.Bijection` and `.trans` → `IndexBijection`; `Ground`, `HasVar`, `subst_congr`, `subst_subst` → main's.

**Copies, (a): 1.** `Term.ground_subst` is kept in G2 as `SourceStellar.Term.ground_subst`, because it is more general than the model's `ground_subst` (any signature).

## 2. G5 against existing infrastructure (amendment 4)

**`CategoryLaws`** [read; `LawRecords.lean` l. 60].
- It has one arrow type `Arr` with a typing predicate `Hom A B f`.
- Equality is a given relation `Same`, with `refl`, `symm`, `trans` and congruences.
- Composition `comp B f g` ("f then g") and identities `ident B` are total.
- Associativity and the unit laws hold up to `Same`, and no quotient is taken.
- `MapLaws`, its companion, describes a map of a class of arrows into a `CategoryLaws` target, up to `Same'`. It has no injectivity or surjectivity on hom-sets, and no transfer theorems.
- Its instances are on raw constellations (`admissible_category`: `IsRootAdmissible` up to `PlainSiteEquivalent`).
- Its header: "not a library of generic category theory, and it is not meant to compete with one".

**The core** [read; `R00BridgeTransport` ll. 74–641; 48 declarations, 484 declaration lines].
- `bt_Cat` bundles `Obj`, `Hom : Obj → Obj → Type`, `comp g f` and `id`, with three laws as Lean equalities.
- On it are `IsIso`, `Cone`, `IsPullback`, `HasPullback`, `Carrable`, `NoCone`, `Weak`/`NoWeak`, `IsProd`, `Reach` and `CospanEquiv`. Their uniqueness clauses are equalities of arrows.
- `bt_Transfer` is a functor on an indexed family of objects (`I`, `a`, `b`, `F`), bijective on hom-sets (`inj`, `surj`), with `map_comp` and `map_id`. Its theorems move each universal property: `carrable_iff`, `hasPullback_iff`, `isIso_iff`, `isProd_map`, `noCone_iff`, `noWeak_iff`, `comm_iff`.
- All three instances have hom-types with Lean equality. They are `FamHom`; `TermCategory.Hom`; and `CHom`, a subtype of `(admStar hMGU).Hom [...]`, that is, arrows after the quotient that `CategoryLaws` does not take.

**Can the core be expressed over `CategoryLaws`?** Only by re-encoding it.
- The encoding would be `Arr := Σ X Y, Hom X Y`, with "the ends match" as the typing predicate, `Same := Eq`, and composition made total by cases with casts.
- Each hom-set bijection would become a bijection between subtypes cut out by the predicate.
- Each uniqueness clause, and each rewrite along `map_comp` or `assoc`, would go through the predicate and casts.
- Of `CategoryLaws`, only the unit and associativity fields would be used.
- The ≈ 570-line core and the ≈ 685 lines of `R00BridgeTransport` that use it would have to be redeveloped.
- The converse fails too: the admissible category has no hom-types until the quotient is taken, which is why `CategoryLaws` exists.

**So the two do different jobs.**
- `CategoryLaws` records laws of a presentation by representatives, up to a relation, before any quotient.
- The core states universal properties in categories with hom-types and Lean's equality, and transfers them along fully faithful functors.
- Neither restates a result of the other. They overlap only in the three category laws.

**Recommendation: E0, in Experiments.**
- A model-free records module, `Experiments/LocalisedStellar/CarrableTransfer.lean`, in namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with `CategoryData` (formerly `bt_Cat`) and `FullyFaithfulTransfer` (formerly `bt_Transfer`). It has no imports and is otherwise unchanged.
- **Not in main.** Main has no categorical structures, and the only users are R00's bridge. A first category record in main would be a separate library decision.
- **Not on `CategoryLaws`**, for the reasons above. The clash check finds 0 hits for these names in main [measured].
- **Its header states the job split:** "categories with hom-types and Lean's equality: universal properties and their transfer along fully faithful functors; for laws up to a relation with no quotient, see `LawRecords` (`CategoryLaws`, `MapLaws`)". It also says that the module is model-free.
- **`LawRecords`' "Not here" list gains one line,** pointing to `CarrableTransfer`. This is a docstring edit to a merged module, with no hash change.
- **An optional link lemma, `CategoryData.categoryLaws`** (≈ 40–60 lines), would make every `CategoryData` a `CategoryLaws` instance on Σ-encoded arrows with `Same := Eq`. Nothing would use it, so I recommend leaving it out unless you want the relationship stated in Lean.

## 3. One canonical presentation of Fam_×^{≠∅}(M) (amendment 5)

**Facts** [read and measured].
- **Term level.** `InM`/`IsUnary`/`substX` and `M`/`OneVar`/`inst` have one shape and the same main constants. They differ only in the notion of occurrence (`FreeTermLifts.HasVar` against `Term.HasVar`), and G2 removes that difference. After G2 they are literally equal: `InM` ≡ `M`, `IsUnary` ≡ `OneVar`, and `substX t' t` ≡ `inst t t'`.
- **Hom level.** `FamHom δs γs` (fields φ, t) and `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)` (fields att, term) carry the same data.
  - The conversions are inverse by `rfl` and functorial by `rfl`.
  - `ctxOfList` and `listOfCtx` are inverse.
  - The identification's closure is TermCategory plus TypedTerms. The R00Fox hits in it are artefacts of section variables.
- **Where the list view is used.**
  - Statements mention `InM` (E7 29, E8 7, E9 6, E12 1), `IsUnary` (E7 13, E9 4, E12 1) and `FamHom` (E7 13, E8 6, E9 8, E10 29, E12 14).
  - 12 ported statements, 3 inlined ones and 2 definitions use FamHom's fields.
  - The sources have ≈ 200 field uses: R00K3General 73, R00ExplicitRep 43, R00TypedTerms 30, R00K3Fam 24, the bridge ≈ 28.
  - FamHom has 13 API declarations (E7).

**Recommendation: TermCategory is canonical.**

**Now, in this package, with no statement change:**
1. **The term level is merged** in TypedTerms (E7): `abbrev InM := TermCategory.M`, `abbrev IsUnary := TermCategory.OneVar`, `abbrev substX t' t := TermCategory.inst t t'`.
   - About 10 proof steps that unfold the old bodies need adjusting: R00Composites 3, R00Decomposition 1, R00TypedArrows 3, R00TypedTerms 3.
   - Only the values of these three definitions change.
2. **`oneVar_iff_isUnary` is dropped,** since it only restates `IsUnary`'s definition. `mIffInM` is kept, proved by `Iff.rfl`.
3. **The identification moves from E12 to a new E7 module, `TermCategoryLists`:** `ctxOfList`, `listOfCtx`, `ctx_ext`, `ctxOfList_spec`, `homOfFamHom`, `famHomOfHom`, `mIffInM`, `homFamHom_bijection`, `homFamHom_functor`, `inst_eq_substX`.
   - `homOfFamHom`, `famHomOfHom` and `identificationTransfer` lose their `hM` argument, because the typing is now the same proposition.
   - With that argument, the inner `∀ hM : MIffInMStatement` disappears from four statements: `HomFamHomBijectionStatement`, `HomFamHomFunctorStatement`, `CarrableTransferStatement`, `FamGroundSigmaMatchesStatement`.
4. **E7 now depends on E11.**
5. **The equivalence theorem is stated against TermCategory** (§4).

**Later, as PR E15, after E10 and E12:**
- `abbrev FamHom δs γs := TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`, with comp, id and ext taken from Hom.
- The 13 FamHom API declarations are replaced.
  - `fst`, `snd` and `pair` over `δs ++ γs` need Hom-level forms.
  - `ctxOfList (δs ++ γs)` and `Ctx.append` agree only up to a cast of lengths (`List.length_append` is propositional). This is the main risk [not checked in Lean].
- About 200 field renames (φ → att, t → term), in about 8 files.

**Statements that change in E15:**
- E8: `fam_typed_singleton`, `oneInputFamF_comp`;
- E9: `famF_eq_iff`, `famProj_famF`;
- E10: `ExplicitRepresentative.genFused_eq`, `held_cons`, `cutRay_eq`, `repComp_outer`;
- E12: `TermCategoryBridge.famGroundSigma`, `getElem_groundAtt_ne`, `groundAtt_val`, `no_weak_cPullback_of_ground_reusable`;
- the inlined `cCarrable_famF_iff`, `not_cCarrable_of_ground`, `no_weak_cPullback_of_ground`;
- the definitions `explicitRays` and `IsFamGroundSigma`, and `famF`'s body.

Statements that mention `FamHom` only by name keep their text.

**Why not now.**
- About 30 "ported as is" declarations would become declared changes before they are compared with the research builds.
- The cast risk would block all of E7–E12.

**Why E15 still meets amendment 5.**
- As a refactor of already-gated code, E15's hash diff is exactly the list above.
- Until it lands, the headers make TermCategory the only authority, and FamHom is a view whose laws transfer by `rfl`.

**Header texts.**
- **TermCategory (E11):** "The canonical presentation of Fam_×(M): sorts `M`, families `Ctx`, homs `Hom`, and the stages `ObC`, `ObCPlus`. K3's list-indexed `FamHom` is a view of it (`TermCategoryLists`)."
- **TypedTerms (E7):** "`InM`, `IsUnary` and `substX` are K3's names for TermCategory's `M`, `OneVar` and `inst` (abbreviations). `FamHom` is K3's list-indexed view of `TermCategory.Hom`; the identification is in `TermCategoryLists`."
- **TermCategoryLists (E7, new):** "The identification of K3's list view with the canonical presentation:
  - `ctxOfList` and `listOfCtx` are inverse;
  - `ctxOfList l` is an object exactly when `l ≠ []`;
  - `homOfFamHom` and `famHomOfHom` are inverse and functorial, by `rfl`;
  - the terms agree by definition (`inst_eq_substX`, `mIffInM`)."
- **FamilyProducts (E8), FamilyFunctor (E9), ExplicitRepresentative (E10):** "Stated in K3's list view (`FamHom`); read in the canonical presentation through `famHomOfHom`. The equivalence theorem is `famF_isEquivalence`."
- **TermCategoryBridge (E12):** "The transported statements and the equivalence theorem, against TermCategory on its objects `ObC`."
- **After E15,** TypedTerms says "`FamHom` abbreviates `TermCategory.Hom` over `ctxOfList`".

## 4. The named equivalence theorem (amendment 6)

**Statement** [plan], in E12's `TermCategoryBridge`, namespace `TranscendentalSyntax.MLL.LocalisedStellar`. `famHomOfHom` here is the version without `hM` (§3).
```lean
/-- **K3 as an equivalence** (R00): `famF`, read through `famHomOfHom`, is a bijection on every
hom-set of `TermCategory` between nonempty families and preserves identities and composition; the
objects of `TermCategory` are exactly the families `ctxOfList (i :: l)`; every object of `C` is
isomorphic to some `famObj (i :: l)`. So `famObj` and `famF` form a fully faithful, essentially
surjective functor `Fam_×^{≠∅}(M) → C`. No quasi-inverse is constructed. -/
theorem famF_isEquivalence
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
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
        ∃ (i : Nat) (l : List Nat) (θ : CHom hMGU Z (famObj hMGU (i :: l))), CIsIso θ
```

**Form: a plain named conjunction.**
- It follows the shape of `famF_fullyFaithful` and adds no structure.
- **Not `CategoryLaws` or `MapLaws`.** Both categories have hom-types with Lean's equality, and those records state neither bijectivity on hom-sets nor essential surjectivity.
- **Not the transfer core.** A `FullyFaithfulTransfer` from TermCategory to C would need a new instance or a composite of two transfers, so more than one declaration.
- **A possible later corollary:** `∃ T : FullyFaithfulTransfer termCat (cCat hMGU), (∀ Γ, ObC Γ ↔ T.InA Γ) ∧ (cCat hMGU).Reach (fun _ => True) T.InB`.

**Proof outline** (about 20 lines).
1. `famHomOfHom` is a bijection, both ways by `rfl` (`homFamHom_bijection`). Compose it with `(famF_fullyFaithful hMGU).1 i l j l'`.
2. `famHomOfHom (Hom.id _) = FamHom.id _` (`homFamHom_functor`, `rfl`), then `(famF_fullyFaithful hMGU).2.1`.
3. `famHomOfHom (g.comp f) = (famHomOfHom g).comp (famHomOfHom f)` (`rfl`), then `(famF_fullyFaithful hMGU).2.2`.
4. Objects: in one direction `TermCategoryBridge.ctx_cases`; in the other `(ctxOfList_spec.2.2 (i :: l)).2 (List.cons_ne_nil i l)`.
5. Essential surjectivity: `reusableIsoFamObj hMGU Z (everyObjectReusable hMGU Z)`.

**PR: E12.** It is one new declaration, using E7, E9, E11 and E12's own lemmas. E12's ledger entry for K3 points to it.

## 5. Traceability of the discharges (amendment 8)

**69 rows, not 65** [measured; `discharges.tsv`]:
- the package's 65 theorems;
- `bt_reach_ctxOfList`, which the package missed because its statement hypotheses are section variables;
- 3 definitions that take a statement hypothesis: `homOfFamHom`, `famHomOfHom`, and `bt_l4T` (now `identificationTransfer`).

Each row reads: final name ← research name (the other binders, unchanged). Every proved statement used is in the same PR or an earlier one.

**E6.** Hypothesis `(hu : D4Unique hMGU X)` := `(comonoid_classification hMGU X).2.2.2`, from E4. In the research this is `d4Unique hMGU X`, which equals `commParComonoid_unique`.
- `eq_negParObj` ← `eq_negParObj_of_D4Unique`, X = A (A hA Z hZ).
- `fox_negPar_canonical` ← `fox_negPar_canonical_of_D4Unique`, X = .par A B (A B hA hB).
- `parObj_negParObj` ← `parObj_negParObj_of_D4Unique`, X = .par A B (A B hA hB).
- `structure_eq_negParObj` ← `structure_eq_of_D4Unique`, X = A (A hA δ ε l).

**E7.** Hypothesis `(T : OneStarCutStatement hMGU)` := `wiredCut_oneStar hMGU`, from E7. Each research name is the final name with `_of` added, except the last.
- `eq_typedClass_of_isCMor` (i i' f hf)
- `exists_typedArrow_of_presEps` (i i' rs hrs hε)
- `isUnary_of_presDelta` (i i' q hq hqp hδ)
- `presDelta_cls_iff` (i i' q hq hqp N hN0 hN)
- `repComp_copy_typed` (i i' q hq)
- `repComp_discard` (i i' rs hrs c₁ hc₁ u hu hfree N hN)
- `repComp_discard_typed` (i i' t h)
- `repComp_oneStar` (j Ψ₁ Ψ₂ Δ₁ Δ₂ f g hf hg rs₁ rs₂ ef eg c₁ c₂ hc₁ hc₂ u hu₁ hu₂ hfree₁ hfree₂ N hN)
- `repComp_typed_copy` (i i' q hq hqp)
- `repComp_typed_inner` (i i' q s hq hqp hsp hs N hN0 hN)
- `repComp_typed_typed` (i i' i'' t t' h h')
- `typedClass_comp` (i i' i'' t t' h h')
- `typedClass_isCMor` (i i' t h)
- `typedClass_presDelta` (i i' t h)
- `typedClass_presEps` (i i' t h)
- `unaryF_fullyFaithful` ← `unaryK3_of` (none)

**E7, the identification's definitions.** `(hM : MIffInMStatement)` := `mIffInM`, then the argument is removed (§3).
- `famHomOfHom` (δs γs f)
- `homOfFamHom` (δs γs f)

**E9.** Hypothesis `(T₂ : MultiCutStatement hMGU)` := `wiredCut_multi hMGU`, from E8.
- `Decomposition.isUnary_of_presDelta_starsOf` ← `dc_isUnary_of_presDelta_of` (N hN γ j₀ hj₀ q hqp hQ hδ)
- `Decomposition.normal_of_presEps` ← `dc_normal_of_presEps` (N hN γ zs hZ hin hε)
- `Decomposition.presDelta` ← `dc_presDelta_of` (N hN γ j₀ hj₀ q hQ M hM0 hM hδ)
- `Decomposition.repComp_copy` ← `dc_repComp_copy_of` (N γ j₀ hj₀ q hQ)
- `Decomposition.repComp_discard_starsOf` ← `dc_repComp_discard_of` (N γ zs hZ s₀ c₀ hc₀ q hq)
- `Decomposition.repComp_head` ← `dc_repComp_head_of` (i j l)
- `Decomposition.repComp_inner` ← `dc_repComp_inner_of` (N hN γ j₀ q hQ)
- `Decomposition.repComp_starsOf` ← `dc_repComp_of` (A hA Ψ₁ Ψ₂ Δ₁ Δ₂ f g hf hg m xs ys ef eg a b hab c d hc hd u hu hv N hN)
- `Decomposition.repComp_outer` ← `dc_repComp_outer_of` (N hN γ j₀ q t hQ hI M hM0 hM)
- `Decomposition.repComp_succ` ← `dc_repComp_succ_of` (i j l k δ hP hR)
- `Decomposition.repComp_tail` ← `dc_repComp_tail_of` (i j l)
- `Decomposition.repComp_typed` ← `dc_repComp_typed_of` (N j hj δ γ t ht hP)
- `decompF_eq_cls` ← `decompF_eq_cls_of` (i l γ p)
- `decompF_injective` ← `decompF_injective_of` (i l γ)
- `decompF_surjective` ← `decompF_surjective_of` (i l γ)
- `decompF_bijective` ← `decomposition_of` (none)
- `famCMor_eq_cls` ← `famCMor_eq_cls_of` (i l γ f)
- `famProj_eq_cls` ← `famProj_eq_cls_of` (i l k)

**E9.** Hypothesis `(D : DecompositionStatement hMGU)` := `fun i l γ => decompF_bijective hMGU i l γ`, from E9 (research: `decomposition hMGU`).
- `famF_injective` ← `famK3F_injective_of` (i l j l')
- `famF_surjective` ← `famK3F_surjective_of` (i l j l')
- `famF_fullyFaithful` ← `generalK3_of` (none)

**E10.** Hypothesis `(G : GenMultiCutStatement hMGU)` := `wiredCut_genMulti hMGU`, from E10.
- `ExplicitRepresentative.cls` ← `er_cls_of` (i l j l' f)
- `.repComp_cot` ← `er_repComp_cot_of` (i l j j' l'' f hE)
- `.repComp_gen` ← `er_repComp_gen_of` (A hA Ψ₁ Ψ₂ Δ₁ Δ₂ f g hf hg m xs ys ef eg a c d hc hd u hu hv N hN K hK)
- `explicitRays_isCMor` ← `explicitRepCMor_of` (none)
- `famF_eq_cls_explicitRays` ← `explicitRep_of` (none)

One E10 row uses `(T₂ : MultiCutStatement hMGU)` := `wiredCut_multi hMGU` instead: `.repComp_outer` ← `er_repComp_outer_of` (i l j j' l'' f hT hI).

**E12.** The proved statements, by abbreviation:
- from E7: hM := `mIffInM` (then removed); hBij := `homFamHom_bijection`; hFun := `homFamHom_functor`; hCtx := `ctxOfList_spec`;
- from E12: hR := `reusableIsoFamObj hMGU`; hEvery := `everyObjectReusable hMGU`; hMatch := `famGroundSigma_matches`.

`TermCategoryBridge` rows:
- `ctx_cases` ← `bt_ctx_cases`: hCtx (B hB)
- `famProjection` ← `bt_famProjection`: hM hBij hFun hCtx hR (e₀ g₀ es gs f hf)
- `fst_appendIso` ← `bt_fst_appendIso`: hM (γs βs)
- `indexDotX_comp` ← `bt_indexDotX_comp`: hM (i e)
- `indexDotX_eq` ← `bt_indexDotX_eq`: hM (i e)
- `isProd_famAppend` ← `bt_isProd_famAppend`: hR (g₀ gs b₀ bs)
- `identificationTransfer` ← `bt_l4T` (a definition): hM hBij hFun (none)
- `projection_of_carrable` ← `bt_projection_of_carrable`: hM hBij hFun hCtx hR (E Γ hE hΓ p hp)
- `reach_ctxOfList` ← `bt_reach_ctxOfList`: hM hBij hFun, as section variables (none)
- `reach_obC` ← `bt_reach_obC`: hM hBij hFun hCtx (none)
- `reach_reusable` ← `bt_reach_reusable`: hR (none)

Top-level rows (no other binders):
- `cCarrable_famF_iff` ← `carrableIffInjectiveX_of`: hM hBij hFun hCtx hR
- `cCarrable_iff_projection` ← `carrableIffProjection_of`: hM hBij hFun hCtx hR
- `cCarrable_famF_iff_carrable` ← `carrableTransfer_of`: hBij hFun hCtx hR, plus the inner hM of its statement
- `indexDotX_cPullback_or_noCone` ← `indexDotXPullbackOrNoCone_of`: hM hBij hFun hCtx hR
- `no_weak_cPullback_of_ground` ← `noWeakPullbackOfGround_of`: hM hBij hFun hR hEvery hMatch
- `no_weak_cPullback_of_ground_reusable` ← `noWeakPullbackOfGround_reusable_of`: hM hBij hFun hR hMatch
- `not_cCarrable_indexDotX` ← `notCarrableIndexDotX_of`: hM hBij hFun hCtx hR
- `not_cCarrable_of_ground` ← `notCarrableOfGround_of`: hM hBij hFun hCtx hR
- `cSliceCarrable_iff_projection` ← `sliceCarrableIffProjection_of`: hM hBij hFun hCtx hR

**Are the other hypotheses unchanged?**
- The bracketed binders are read from the research signatures [measured].
- The plan keeps them in order, with only their constants renamed, and `hMGU` stays explicit.
- Nothing is ported yet, so this is not yet checked on built code. §6 step 5 checks it mechanically for every row: the research type, with exactly the listed binders removed and then renamed, must hash equal to the ported type.

## 6. The cumulative gate

**When.**
- After every PR of a wave has passed its own gate, and before the next wave opens.
- Again after each merge into main while PRs stay open, as the landing check (steps 1–4).
- Once at the end.

**Where.**
- A fresh detached worktree `$W` in the coordinator's scratchpad, created like the porters' worktrees and never in the user's checkout.
- Nothing is pushed from it. It is removed once the record is posted.

**Steps.**
1. **Set up.** `git fetch origin`, then `git worktree add --detach $W origin/main`. Record main's head.
2. **Merge.** In `$W`, merge every open PR branch of the package, from all waves so far, in dependency order (G before E, the bottom of each stack first): `git merge --no-ff --no-edit origin/<branch>`.
   - A conflict only in the shared lists (`docs/module-roles.tsv`, the library roots, Core's header lists, the blueprint ledger) is resolved by keeping both sides' lines.
   - Any other conflict fails the gate.
3. **Local CI.** `bash $S/pr1-tools/ci_local_I.sh $W` must pass 7/7: boundary, `--wfail` build, bridge, imports, ledger, axioms, self-test.
4. **Hashes against main.** Run `TypeHashes.lean` on `$W` and on main, then `cmp_hash.py main.tsv W.tsv 1`.
   - Missing must be 0 and changed must be 0. No main type changes; G1's moves keep names and types.
   - Added must equal exactly the ported and new names of the merged PRs in `rename-map-v2.tsv`.
5. **Against the research builds** (products at 408998d, obstructions at 3af604e). Use a variant of `TypeHashesProbeInst.lean` with `rename-map-v2.tsv` and these rules:
   - R1: unfold the 42 inlined statement propositions.
   - R2: erase the `hM` argument of `homOfFamHom`, `famHomOfHom` and `bt_l4T`, then remove every ∀-binder of type `MIffInMStatement`, at any depth.
   - R3: remove the non-dependent ∀-binders of the 69 rows' other statement hypotheses, and check that exactly the binders in `discharges.tsv` were removed.
   - R4: apply the package's G2 vocabulary rules (Ground, HasVar, IndexBijection, the deprecated names).

   Then:
   - every ported row is equal;
   - merged, inlined, replaced, dropped and not-promoted rows are absent, and their replacements present;
   - the 2 new declarations exist only in `$W`.

   R1–R3 and step 6's value hashes are new meta code, ≈ 50 lines each, following `instFL` [to do].
6. **Definitional comparison.** Compare value hashes of every ported or moved def, abbrev, structure and inductive.
   - G1's moves must be identical.
   - Only these changes are declared:
     - `InM`, `IsUnary`, `substX`, each also checked by `example … := rfl` against its research body in an uncommitted scratch file;
     - `homOfFamHom`, `famHomOfHom` and `identificationTransfer`, without `hM`;
     - the package's own: leafPayload's explicit witness, Ground → `Term.Ground`, Bijection → `IndexBijection`.
7. **Assumption comparison.**
   - `discharges.tsv` row by row: R3's check, and step 5's equality on the remaining binders.
   - `hMGU` explicit exactly where executions appear (`hmgu.py`).
   - `#print axioms` on each headline equal to the research builds' results (`axioms-products.txt`, and the obstructions run).
8. **Clash check** (`clash.py`): 0.
9. **Public-API review.**
   - The new modules' public names must equal the ported and new names for the merged PRs.
   - Every (a) row of `api-reaudit.tsv` must be present.
   - There must be no other public names.
10. **Record on #58:** each head, `git -C $W rev-parse HEAD^{tree}`, the 7 logs and the comparison outputs.

**At the end,** run steps 3–9 on main against the research builds.
- Every one of the 1,675 research declarations must be accounted for: 1,566 ported, 28 merged, 42 inlined, 31 replaced, 7 not promoted, 1 dropped.
- The 2 new declarations are reviewed by hand.

## 7. Corrections to the package

**Contents** [measured].
- **+28 declarations (§1):**
  - G2: `Term.ground_subst`;
  - E2: 7; E3: 1; E4: 3; E6: 2; E7: 3; E8: 3; E11: 4; E12: `reach_all`; E13: 2; E14: 1.
- **−1:** `oneVar_iff_isUnary`.
- **2 new declarations:**
  - `famF_isEquivalence` (E12);
  - G2's `Term.ground_iff_forall_not_hasVar`, which the map's notes already planned but the package did not count.
- **Moves and declared changes:**
  - the identification moves E12 → E7 (new module `TermCategoryLists`);
  - the term-level abbreviations;
  - `hM` dropped from 3 definitions.
- **G5 → E0** (§2).
- **New PR E15** (§3).
- **Discharges:** 69 rows: 66 theorems and 3 definitions.

**Names.**
- G5's `TranscendentalSyntax.CategoryData` and `TranscendentalSyntax.FullyFaithfulTransfer`, with their 46 members, move to `TranscendentalSyntax.MLL.LocalisedStellar.*`, in `CarrableTransfer.lean`.
- `SourceStellar.FreeTermLifts.subst_of_ground` → `SourceStellar.Term.subst_of_ground`, beside the kept `SourceStellar.Term.ground_subst`.
- `TermCategoryBridge.ctx_ext` → `TermCategoryLists.ctx_ext`.
- The kept names in §1, including `not_singleClass_hub_of_not_reach` and `no_uniform_duplicator_of_atMostOnePartner_both`.

**Name checks on the amended map** [measured]:
- 0 duplicate final names;
- 0 full-name clashes with main's 18,892 declarations;
- two last-name coincidences, `VariantOn.symm` and `InstanceOn.trans`, matching other structures' `symm`/`trans` in the usual way.

**Sizes** (declarations / declaration lines; the package's figures in brackets where changed):

| PR | Declarations | Lines |
|---|---|---|
| G2 | 40 (+1 new) [39] | 303 [298] |
| G3 | 29 | 425 |
| G4 | 23 | 228 |
| E0 | 48 [G5] | 484 |
| E1 | 17 | 295 |
| E2 | 154 [147] | 1,711 [1,678] |
| E3 | 137 [136] | 1,815 [1,808] |
| E4 | 83 [80] | 1,528 [1,512] |
| E5 | 90 | 1,915 |
| E6 | 44 [42] | 621 [613] |
| E7 | 170 [158] | 2,260 [2,191] |
| E8 | 99 [96] | 1,171 [1,165] |
| E9 | 98 | 1,719 |
| E10 | 84 | 1,349 |
| E11 | 165 [161] | 1,301 [1,286] |
| E12 | 88 (+1 new) [97] | 930 [987] |
| E13 | 116 [114] | 1,439 [1,430] |
| E14 | 81 [80] | 650 [645] |
| E15 | ≈ 300–400 changed lines in about 8 files [estimate] | |

The total is 1,566 ported plus 2 new, against the package's 1,539. E7 is now the largest PR.

**Order.**
- **Wave 1** (G1, G3, G4) is unaffected: none of the amended declarations is in it.
- **Wave 2:** G2, E1, E0. E0 takes G5's slot.
- **Waves 3 and 4:** I recommend swapping E11 and E13, because E7 now needs E11 and E13 has no dependents. Wave 3 is E2, E5, E11; wave 4 is E3, E13, E14.
- **Then** E4 → E6 → E7 → E8 → E9 → E10, and E12 after E9 (needing E0 and E11). E15 comes last, after E10 and E12.

**Text in the package that changes.**
- §1's "65 with a statement hypothesis discharged" becomes 66 + 3.
- §1's G5 row becomes E0 (Experiments, X).
- §2's "K3 does not state the equivalence of categories as one theorem" becomes "K3's equivalence is `famF_isEquivalence`: a fully faithful, essentially surjective functor; no quasi-inverse is constructed".
- §4's decisions 1 (implied forms left out), 4 (G5 in main) and 6 (both presentations kept) are superseded by §1, §2 and §3 above.
- §3's per-PR gate gains steps 5–9 of §6.

## Files

All are in `/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP/`:
- `api-reaudit.tsv`: 136 rows, one reason each. The PR labels are now in G/E form, and one research name is fixed.
- `discharges.tsv`: 69 rows, regenerated from the amended map, with the `D4Unique` argument per row fixed.
- `rename-map-v2.tsv`: 1,677 rows, one per research declaration plus the 2 new ones. It supersedes `rename-map-final.tsv` from wave 2 on.
- Scripts: `amend.py` (new), `discharges.py` (edited), `condscan.py`, `famsig.py`, `famfields.py`. Also `final40.txt`.
- Records used: `c-7236752909.md` (review 33), `c-7236523004.md` (the package), `c-7223562759.md` (N's record).
- The package's other files are unchanged.

## Slips

- **One stdin run.** `python3 -I - </dev/null`, the stdin form the brief forbids, during the addendum before the context compaction. Stdin was empty, so no code ran.
- **Reads outside my folder, all read-only:**
  - the research worktrees `c3-r00-products` and `c3-r00-obstructions`;
  - `d2-reading` (`LawRecords.lean` and a grep of Experiments);
  - your `pr1-tools` folder, to write §6;
  - three `gh api` comment reads: 7236752909, 7236523004 and 7223562759;
  - a grep of my own pre-compaction transcript, `/root/.claude/projects/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/subagents/agent-a3374573e19716510.jsonl`, for the package's module table. It sits beside the memory notes but is not one of them.
- **The memory index.** When this session resumed after compaction, the harness put your memory index (`MEMORY.md`, one-line entries) into my context unasked. I opened no memory note, and nothing in this addendum relies on the index.
- **Writes** were only in my folder: the files above and `__pycache__`.
- **Nothing ran in your checkout.** Every command began with the `cd` line. I ran no builds, no lake, no state-changing git and no GitHub writes, and launched no agents.
