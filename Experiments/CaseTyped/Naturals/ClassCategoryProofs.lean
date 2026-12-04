import Experiments.CaseTyped.Naturals.ClassCategory
import Experiments.CaseTyped.Naturals.PMCutsProofs
import Experiments.CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs
import Experiments.CaseTyped.ArrowQuotientUniversalProofs

/-!
# R_c⁺ with N: composition and pairing on the classes, with no `HMGU`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.ClassCategory`, each as `ClassCategory.X_holds`, in the brief's order: the
review of #555's item 6 (b) (6176968952).

**What it proves.**
- *Item 1, composition on the classes at N, with no `HMGU`.*
  - *The unit and associativity equations* (`ClassCategory.laws_holds`), for every proof of #558's
    class-level interface at N, by the route through separation, which needs no closure argument:
    the relation of the class-level composite is the relational composite (#558's
    `PMCuts.classCompositionNat`); a class is determined by its relation (`NatHom.rel_injective`,
    the owner's Result S at N, `arrowQuotientSeparation_at`, D1-b, with no `HMGU`); the identity's
    relation is the diagonal of the closed values (`NatHom.rel_id`), and related terms are closed
    values (`ClassCategory.isValue_of_rel`, from #555's `ArrowQuotientUniversal.isValue_of_rel`).
    So the unit laws hold of the relations (`ClassCategory.id_comp`, `ClassCategory.comp_id`), and
    associativity is that of relational composition (`ClassCategory.assoc`). The longer route that
    #558's porter proposed, through closure of linear guards under execution, is not used.
  - *Congruence* (`ClassCategory.congruence_holds`): #558's `PMCuts.classComposition`, its second
    clause, at the owner's congruence at N (`arrowQuotientCongr_at`), with no `HMGU`.
  - *The category*: the experimental bundle `ClassCategory.categoryOf`, at #558's proof of the
    interface at N (`PMCuts.classExecutionsNat_holds`, its last clause) and at the equations
    above, is a `LocalisedStellar.CategoryData` with no `HMGU`; no other bundle is defined.
  - *The comparison under `HMGU`* (`ClassCategory.comparison_holds`): the two bundles have one
    record of objects, hom-types and identities, by definition, and one composition, by #558's
    `PMCuts.classCompositionNat`, its last clause; their law fields are proofs. So
    `categoryOf hcl hl = natCaseArrowCategory hMGU`.
- *Item 2, pairing on the classes at N.*
  - *The cuts against the projections exist, with no `HMGU`*: a projection's guard `pair(x, y)` is
    linear (`ClassCategory.linearGuards_projArrow`), so every representative into `B × C` cuts
    it (`ClassCategory.exists_cut_projArrow`, #558's `PMCuts.linearCutExecutions`).
  - *The pairing laws through actual cuts* (`ClassCategory.pairLaws_holds`): #555's pairing on the
    classes is well defined (`ArrowQuotientUniversal.pair_ofRep`); β through an actual cut of the
    chosen pairing execution against each projection, whose class is the class-level composite by
    congruence (`ArrowQuotientUniversal.pairing_beta`); η through the actual cuts of a
    representative against the two projections (`ArrowQuotientUniversal.pairRel_unique`). Given
    existence of pairings on the classes, as #555's `products` takes it.
  - *The product* (`ClassCategory.products_holds`): `B × C` is a product in the bundle, the pairing
    class mediating, uniquely by η.
  - *The comparison under `HMGU`* (`ClassCategory.productComparison_holds`): the product's
    universal property in the bundle and in `natCaseArrowCategory hMGU` are equivalent, their
    compositions being equal; and the class of every joint refinement, `Naturals.productsNat`'s
    mediating arrow, is the pairing class, by Result S on the two relations.
  - *Pairing executions of representatives with linear guards, with no `HMGU`*
    (`ClassCategory.linearPairings_holds`), over every sort signature with a sort oracle, a code
    and closed values. #555 takes four existences from `HMGU`; each is given here by #538's unifier:
    - *the two projections' cuts* are upstream hub chains whose arrow side has linear guards. At
      each class, the guard and the projection's output, read in their scopes, unify principally
      (`pmUnified_of_linear`), and the unifier, extended at the wire's variable, is a principal
      solution of the diagram's equations (`ClassCategory.upChain_line_equations`,
      `ClassCategory.upChain_principal`, the hub chains' form of #558's step 5); an execution is
      built from these solutions (`ClassCategory.hubChain_exists_execution`, the construction of
      `HubChain.exists_execution` with the chosen solutions in place of `HMGU`'s). Its guards,
      `pair(x, y)` under the solution, are linear (`ClassCategory.projCut_exists_execution_linear`):
      *linear guards are kept by these cuts*;
    - *the joint refinement*: two linear guards apart unify principally, the first's image linear
      (`ClassCategory.exists_principalUnifier_linear`), so the two executions have a joint
      refinement whose guards are linear (`ClassCategory.exists_jointRefinement_linear`), an
      `f × g`;
    - *the copy's cut*: `pair(x, x)` against a linear guard
      (`ClassCategory.pairingCut_exists_execution_linear`).
  - *Pairings on the classes at N* (`ClassCategory.pairingClasses_holds`): every class has a
    representative with linear guards (#558's `PMCuts.exists_linearRep_nat`), so every two classes
    have a pairing execution of such representatives: #555's `PairingClassesAt natSignature`, with
    no `HMGU`. So `B × C` is a product in the bundle with no hypothesis of existence
    (`ClassCategory.isProd`).
- *Item 3, the terminal object and coproducts, with no `HMGU`.*
  - *`1` is terminal* (`ClassCategory.terminalObject_holds`): `IsTerminal` reads the hom-types
    only, which are the owner's, so #555's argument holds as it is.
  - *`B + C` is a coproduct* (`ClassCategory.coproducts_holds`): an injection's output `inl x` or
    `inr x` is linear (`ClassCategory.facingLinear_injArrow`), so every representative out of
    `B + C` is cut by each injection (`ClassCategory.exists_cut_injArrow`); β and uniqueness through
    these actual cuts, with #555's written-out copairing (`ArrowQuotientUniversal.copairOf_beta`,
    `ArrowQuotientUniversal.copairOf_eta`).
- *After items 1 and 2, #558's no-retraction results in the bundle, with no `HMGU`*
  (`ClassCategory.noRetraction_holds`, `ClassCategory.notRetract_holds`): #558's proofs, with the
  class-level composite for `NatHom.comp hMGU`: a retraction would make the relational composite
  the diagonal (`PMCuts.classCompositionNat`, `NatHom.rel_id`), which #558's relational step
  refutes with no `HMGU` (`PMCuts.generatedEmbeddingNoRetractionRelations_holds`); through an
  isomorphic object, by #558's `PMCuts.retraction_through_iso` in the bundle.

**Source contract.** `CaseTyped.Naturals.ClassCategory`'s, whose statements these are the proofs
of: the review of #555 (6176968952), item 6 (b); the review of #558 (c7391521504), item 4, for the
no-retraction results; the reviews of #542 (6171532939, item 8 (iv)),
#538 (6169801694, item 7) and #551 (6175459804, item 6); and the files and lines it cites.

**What is not claimed.** What the specification does not claim: not the owner's hypothesis
`arrowQuotientExecutionsAt` at N with no `HMGU`, no pairing execution of every two representatives
with no `HMGU` (#555's `PairingsAt`), only of those with linear guards; that a pairing execution
needs both factors' guards linear (one may suffice, by unifying `pair(x, x)` one component at a
time; not stated); no exponentials, distributivity or recursion, nothing about dependent or higher
types, identity types or univalence, and no closure of C3 or B1.5.

**Choices made here.**
- *The laws go through the relation of a class*, the route the brief sets to check first: it holds,
  with no closure argument. Composition stays execution: the relation is what Result S reads of the
  classes, never the definition of the composite.
- *One bundle* (the reviews of #558, its item 4: "Do not create a second permanent competing
  category API; consolidate at the owner once laws are proved", and of #559, its item 5: "Do not
  introduce a fourth category or repeat N proofs"): the specification's `ClassCategory.categoryOf`,
  whose hypotheses are proved here; no closed copy of it, no functor and no further wrapper.
- *The four existences of a pairing are proved over any sort signature*, as #555's
  `pairing_exists_execution` is; only the linear representatives are N's.
- *An execution is built with chosen principal solutions*: `HubChain.exists_execution`'s
  construction, restated with a property of the solution
  (`ClassCategory.hubChain_exists_execution`), so that the guards of the projections' executions
  are known to be linear; the base lemma is unchanged. #555's `exists_jointRefinement` is restated
  likewise, with the unifiers given (`ClassCategory.exists_jointRefinement_linear`): two copies,
  candidates to move beside their originals, which they would then generalise.

**Choice.** `Classical.choice` is in every declaration here, by the axiom probe, except
`ClassCategory.exists_principalUnifier_linear`, `ClassCategory.linearGuards_projArrow` and
`ClassCategory.facingLinear_injArrow`: the upstream chain's lemmas mention its cut union and
`upChain`, which use it; the class-level composite chooses by `Classical.choose`, the pairing on
the classes too, the constructions of an execution and of a joint refinement choose their
diagrams, solutions and unifiers, the statements mention executions (`freezeRay`,
`SiteRelocation.relocate`), and the proofs read Result S at N (D1-b), Lemma A and congruence at N,
which use it.

**Ledger** (plan §4). Scope: naturals. Generated here: `ClassCategory.laws_holds`,
`ClassCategory.congruence_holds`, `ClassCategory.id_comp`, `ClassCategory.comp_id` and
`ClassCategory.assoc` (G3.PM, given S0.*, S1.wire and S3.N); `ClassCategory.comparison_holds`
(G3.PM, given S0.*, S1.wire, L.hMGU and S3.N); `ClassCategory.pairLaws_holds`,
`ClassCategory.products_holds`, `ClassCategory.exists_cut_projArrow`,
`ClassCategory.pairingClasses_holds`, `ClassCategory.isProd`, `ClassCategory.terminalObject_holds`,
`ClassCategory.coproducts_holds` and `ClassCategory.exists_cut_injArrow` (G3.PM, given S0.*,
S1.syntax, S1.wire and S3.N); `ClassCategory.productComparison_holds` (G3.PM, given S0.*,
S1.syntax, S1.wire, L.hMGU and S3.N); `ClassCategory.linearPairings_holds`,
`ClassCategory.projCut_exists_execution_linear` and
`ClassCategory.pairingCut_exists_execution_linear` (G3.PM, given S0.*, S1.syntax and S1.wire);
`ClassCategory.upChain_principal` (G3.PM, given S0.* and S1.wire);
`ClassCategory.exists_principalUnifier_linear` and `ClassCategory.exists_jointRefinement_linear`
(G3.PM, given S0.* and S1.syntax). Support, proved: `ClassCategory.isValue_of_rel` (S0.pres);
`ClassCategory.linearGuards_projArrow`, `ClassCategory.facingLinear_injArrow`,
`ClassCategory.upChain_line_arrow`, `ClassCategory.upChain_line_equations` and
`ClassCategory.hubChain_exists_execution` (S0.exec). After the review of #558:
`ClassCategory.noRetraction_holds` and `ClassCategory.notRetract_holds` (G3.PM, given S0.*, S1.wire
and S3.N). The twelve targets of `CaseTyped.Naturals.ClassCategory` are proved here. Supplied here:
nothing.

**Imports.** `CaseTyped.Naturals.ClassCategory`, for the statements;
`CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`, for #558's no-retraction lemmas
(`PMCuts.generatedEmbeddingNoRetractionRelations_holds`, `PMCuts.retraction_through_iso`);
`CaseTyped.Naturals.PMCutsProofs`, for #558's theorems (`PMCuts.classExecutionsNat_holds`,
`PMCuts.classComposition_holds`, `PMCuts.classCompositionNat_holds`,
`PMCuts.linearCutExecutions_holds`, `PMCuts.exists_linearRep_nat` and the route's lemmas
`PMCuts.reified_iff_solves`, `PMCuts.apartScopedVariables_holds`, `PMCuts.principal_extendAt`,
`PMCuts.principalFamily_of_unscoped`), and through it #538's unifier (`pmUnified_of_linear`) and
`CaseTyped.ChainExecutions`' scoped transport (`liftTerm`, `scopedSubst_lift`, `toSource_liftTerm`,
`exists_fin_family`); `CaseTyped.ArrowQuotientUniversalProofs`, for #555's lemmas
(`ArrowQuotientUniversal.isValue_of_rel`, `caseArrow_projArrow`, `pair_ofRep`, `pairing_beta`,
`pairing_caseArrow`, `pairRel_unique`, `pairingClosure_at`, `jointRefinement_caseArrow`), and
through it the hub chains (`CaseTyped.HubChains`: `upChain`, `UpArrow`, `HubChain.Line`,
`outputStar_ray`, `twoRayStar_rayRef`), the projections' and the copy's cuts
(`CaseTyped.ProductExecutions`: `projChainPerStar`, `projSortedPerStar`,
`projCut_execution_perStar`, `projCut_isArrowStar_perStar`, `jointStar_ray_cases`) and the pairing
(`CaseTyped.ProductPairing`: `ProdOf`, `PairingExecution`, `pairingCutChain`, `pairingCutSorted`,
`prodOf_execution_perStar`); and the main library's `rayRef_starAt`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace ClassCategory

/-! ## Item 1: composition on the classes at N, with no `HMGU` -/

section Composition

variable (hcl : PMCuts.ClassExecutionsAt natSignature) {A B C D : CaseSort natSignature.Base}

/-- **The relation of a class at N relates closed values** (support; ledger S0.pres): #555's
`ArrowQuotientUniversal.isValue_of_rel` on a representative, the relation of a class being its
representatives' (`NatHom.rel_ofRep`, by definition). -/
theorem isValue_of_rel {p : NatHom A B} {x y : Term signature} (h : NatHom.rel p x y) :
    IsValue natSignature A x ∧ IsValue natSignature B y :=
  (Quotient.inductionOn p (motive := fun p : NatHom A B => NatHom.rel p x y →
      IsValue natSignature A x ∧ IsValue natSignature B y)
    fun _ h => ArrowQuotientUniversal.isValue_of_rel h) h

/-- **The identity class is a left unit of the class-level composite at N, with no `HMGU`**
(generated; ledger G3.PM, given S0.*, S1.wire and S3.N): the relation of `id ; p` is the relational
composite of the diagonal of the closed values (`NatHom.rel_id`) and `p`'s relation (#558's
`PMCuts.classCompositionNat`), which is `p`'s relation, `p` relating closed values
(`ClassCategory.isValue_of_rel`); a class is determined by its relation (`NatHom.rel_injective`,
Result S at N). An equality of `≃_c`-classes. -/
theorem id_comp (p : NatHom A B) : ClassCategory.comp hcl (NatHom.id A) p = p := by
  have h := (PMCuts.classCompositionNat_holds.2 hcl).1
  refine NatHom.rel_injective (funext fun x => funext fun z => propext ?_)
  refine (h A A B (NatHom.id A) p x z).trans ⟨fun ⟨y, hxy, hyz⟩ => ?_, fun hxz => ?_⟩
  · obtain ⟨rfl, -⟩ := (NatHom.rel_id A x y).mp hxy
    exact hyz
  · exact ⟨x, (NatHom.rel_id A x x).mpr ⟨rfl, (isValue_of_rel hxz).1⟩, hxz⟩

/-- **The identity class is a right unit of the class-level composite at N, with no `HMGU`**
(generated; ledger G3.PM, given S0.*, S1.wire and S3.N): as `ClassCategory.id_comp`, on the other
side. An equality of `≃_c`-classes. -/
theorem comp_id (p : NatHom A B) : ClassCategory.comp hcl p (NatHom.id B) = p := by
  have h := (PMCuts.classCompositionNat_holds.2 hcl).1
  refine NatHom.rel_injective (funext fun x => funext fun z => propext ?_)
  refine (h A B B p (NatHom.id B) x z).trans ⟨fun ⟨y, hxy, hyz⟩ => ?_, fun hxz => ?_⟩
  · obtain ⟨rfl, -⟩ := (NatHom.rel_id B y z).mp hyz
    exact hxy
  · exact ⟨z, hxz, (NatHom.rel_id B z z).mpr ⟨rfl, (isValue_of_rel hxz).2⟩⟩

/-- **The class-level composite at N is associative, with no `HMGU`** (generated; ledger G3.PM,
given S0.*, S1.wire and S3.N): both sides relate `x` to `w` exactly when some `y` and `z` have
`p x y`, `q y z` and `r z w` (#558's `PMCuts.classCompositionNat`, twice on each side), and a class
is determined by its relation (`NatHom.rel_injective`). An equality of `≃_c`-classes. -/
theorem assoc (p : NatHom A B) (q : NatHom B C) (r : NatHom C D) :
    ClassCategory.comp hcl (ClassCategory.comp hcl p q) r =
      ClassCategory.comp hcl p (ClassCategory.comp hcl q r) := by
  have h := (PMCuts.classCompositionNat_holds.2 hcl).1
  refine NatHom.rel_injective (funext fun x => funext fun w => propext ?_)
  refine (h A C D _ r x w).trans (Iff.trans ⟨fun ⟨z, hxz, hzw⟩ => ?_, fun ⟨y, hxy, hyw⟩ => ?_⟩
    (h A B D p _ x w).symm)
  · obtain ⟨y, hxy, hyz⟩ := (h A B C p q x z).mp hxz
    exact ⟨y, hxy, (h B C D q r y w).mpr ⟨z, hyz, hzw⟩⟩
  · obtain ⟨z, hyz, hzw⟩ := (h B C D q r y w).mp hyw
    exact ⟨z, (h A B C p q x z).mpr ⟨y, hxy, hyz⟩, hzw⟩

end Composition

/-- **`ClassCategory.laws`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; the
review of #555, 6176968952, item 6 (b)): `ClassCategory.id_comp`, `ClassCategory.comp_id` and
`ClassCategory.assoc`, at every proof of the class-level interface at N. No `HMGU`, and no closure
of linear guards under execution: the relation of a class, which Result S makes injective, carries
the equations. -/
theorem laws_holds : laws :=
  fun hcl => ⟨fun _ _ p => ⟨id_comp hcl p, comp_id hcl p⟩, fun _ _ _ _ p q r => assoc hcl p q r⟩

/-- **`ClassCategory.congruence`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N):
#558's `PMCuts.classComposition`, its second clause, at Lemma A and congruence at N
(`arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`), which take no `HMGU`. -/
theorem congruence_holds : congruence :=
  fun hcl A B C f g _ hE => (PMCuts.classComposition_holds natSignature).2.1 hcl
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) A B C f g _ hE

/-- **`ClassCategory.comparison`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; the review of #542, 6171532939, item 8 (iv)): `ClassCategory.categoryOf hcl hl` and
`natCaseArrowCategory hMGU` are `arrowQuotientCategoryOf`'s record with the same objects,
hom-types and identity classes, by definition; their compositions are equal, by #558's
`PMCuts.classCompositionNat`, its last clause; and their law fields are proofs. An equality of two
`LocalisedStellar.CategoryData`. -/
theorem comparison_holds : comparison := by
  intro hcl hl hMGU
  have hc : ∀ {A B C : CaseSort natSignature.Base} (p : NatHom A B) (q : NatHom B C),
      ClassCategory.comp hcl p q = NatHom.comp hMGU p q :=
    fun p q => ((PMCuts.classCompositionNat_holds.2 hcl).2 hMGU _ _ _ p q).symm
  unfold categoryOf natCaseArrowCategory arrowQuotientCategory arrowQuotientCategoryOf
  congr 1
  funext X Y Z g f
  exact hc f g

/-! ## Item 2: pairing on the classes at N, with no `HMGU` -/

/-- **The projections' guards are linear** (support; ledger S0.exec): `π_j`'s one guard is
`pair(x, y)`, whose variables `0` and `1` occur once each. So every representative cuts each
projection, with no `HMGU` (#558's `PMCuts.linearCutExecutions`, its last clause). No choice. -/
theorem linearGuards_projArrow (j : Bool) : PMCuts.LinearGuards (projArrow j) := by
  intro k q u hu
  obtain ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ := twoRayStar_rayRef hu
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences (pairTerm X (.var 1))).Nodup
    rw [show varOccurrences (pairTerm X (.var 1)) = [0, 1] from rfl]
    exact List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨(fun h => nomatch h), .nil⟩⟩
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **Every representative into `B × C` cuts each projection, with no `HMGU`** (generated; ledger
G3.PM, given S0.*, S1.syntax, S1.wire and S3.N): the projection, a representative
(`ArrowQuotientUniversal.caseArrow_projArrow`), has linear guards
(`ClassCategory.linearGuards_projArrow`), so #558's `PMCuts.linearCutExecutions`, its last clause,
gives an actual execution of the wired cut. For every representative, not only on classes. -/
theorem exists_cut_projArrow {A B C : CaseSort natSignature.Base}
    (h : ArrowQuotientRep A (.prod B C)) (j : Bool) :
    ∃ E, CompositeExecution 1 h.1 (projArrow j) E :=
  PMCuts.linearCutExecutions_holds.2.2 natSignature A (.prod B C) _ h
    ⟨projArrow j, ArrowQuotientUniversal.caseArrow_projArrow isValue_natValue j B C⟩
    (linearGuards_projArrow j)

/-- **`ClassCategory.pairLaws`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire
and S3.N; the review of #555, 6176968952, item 1):
1. `ClassCategory.exists_cut_projArrow`;
2. #555's `ArrowQuotientUniversal.pair_ofRep`, at N's sort oracle, code and values;
3. *β through an actual cut*: the chosen pairing is a pairing execution `P` of representatives `f`
   of `p` and `g` of `q`; its cut against `π₁` has an actual execution `E`
   (`ClassCategory.exists_cut_projArrow`), whose class is the class-level composite
   (`ClassCategory.congruence_holds`), and `E ≃_c f` (#555's `ArrowQuotientUniversal.pairing_beta`);
   likewise for `π₂`;
4. *η through actual cuts*: for a representative `h`, the cuts of `h` against `π₁` and `π₂` have
   actual executions `E₁` and `E₂`, the class-level composites; the chosen pairing of their classes
   is a pairing execution of representatives `≃_c` to `E₁` and `E₂`, so `≃_c` to `h` (#555's
   `ArrowQuotientUniversal.pairRel_unique`, with `ArrowQuotientUniversal.pairing_caseArrow`).
No `HMGU`: every execution is supplied, or exists by #558's route. -/
theorem pairLaws_holds : pairLaws := by
  intro hcl hπ hpc hpk
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue
  refine ⟨fun A B C h => ⟨exists_cut_projArrow h false, exists_cut_projArrow h true⟩,
    fun A B C f g P hP => ArrowQuotientUniversal.pair_ofRep hpc hpk natOracle SortCode.nat
      isValue_natValue f g hP, fun A B C p q => ?_, fun A B C h => ?_⟩
  · obtain ⟨f₀, g₀, hf₀, hg₀, hP₀⟩ := Classical.choose_spec (hpc A B C p q)
    have hβ := ArrowQuotientUniversal.pairing_beta natOracle SortCode.nat isValue_natValue hA f₀.2
      g₀.2 hP₀
    let P₀ : ArrowQuotientRep A (.prod B C) :=
      ⟨Classical.choose (hpc A B C p q), hpk A B C f₀ g₀ _ hP₀⟩
    obtain ⟨E₁, hE₁⟩ := exists_cut_projArrow P₀ false
    obtain ⟨E₂, hE₂⟩ := exists_cut_projArrow P₀ true
    refine ⟨Eq.trans (congruence_holds hcl A (.prod B C) B P₀ ⟨projArrow false, (hπ B C).1⟩ E₁ hE₁)
      ((ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr (hβ.1 E₁ hE₁)).trans hf₀),
      Eq.trans (congruence_holds hcl A (.prod B C) C P₀ ⟨projArrow true, (hπ B C).2⟩ E₂ hE₂)
      ((ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr (hβ.2 E₂ hE₂)).trans hg₀)⟩
  · refine Quotient.inductionOn h (motive := fun h : NatHom A (.prod B C) =>
      ArrowQuotientUniversal.pair hpc hpk
        (ClassCategory.comp hcl h (ArrowQuotientUniversal.fst hπ B C))
        (ClassCategory.comp hcl h (ArrowQuotientUniversal.snd hπ B C)) = h) fun h₀ => ?_
    obtain ⟨E₁, hE₁⟩ := exists_cut_projArrow h₀ false
    obtain ⟨E₂, hE₂⟩ := exists_cut_projArrow h₀ true
    have e₁ := congruence_holds hcl A (.prod B C) B h₀ ⟨projArrow false, (hπ B C).1⟩ E₁ hE₁
    have e₂ := congruence_holds hcl A (.prod B C) C h₀ ⟨projArrow true, (hπ B C).2⟩ E₂ hE₂
    show ArrowQuotientUniversal.pair hpc hpk
      (ClassCategory.comp hcl (ArrowQuotientHom.ofRep h₀)
        (ArrowQuotientHom.ofRep ⟨projArrow false, (hπ B C).1⟩))
      (ClassCategory.comp hcl (ArrowQuotientHom.ofRep h₀)
        (ArrowQuotientHom.ofRep ⟨projArrow true, (hπ B C).2⟩)) = ArrowQuotientHom.ofRep h₀
    rw [e₁, e₂]
    obtain ⟨f, g, hf, hg, hP⟩ := Classical.choose_spec (hpc A B C _ _)
    obtain ⟨hPc, hPrel⟩ := ArrowQuotientUniversal.pairing_caseArrow natOracle SortCode.nat
      isValue_natValue f.2 g.2 hP
    exact Quotient.sound (ArrowQuotientUniversal.pairRel_unique natOracle isValue_natValue hA f.2
      g.2 hPc hPrel h₀.2 hE₁ (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hf).symm hE₂
      (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hg).symm).symm

/-- **`ClassCategory.products`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire
and S3.N): in `ClassCategory.categoryOf hcl hl`, whose `comp π₁ h` is `ClassCategory.comp hcl h π₁`,
the pairing class factors every two classes through the projections (`ClassCategory.pairLaws_holds`,
β), and every factorisation is the pairing of its two composites (η), at #555's pairing closure at
N (`ArrowQuotientUniversal.pairingClosure_at`). No `HMGU`: the existence of pairings on the classes
is the hypothesis. -/
theorem products_holds : products := by
  intro hcl hl hπ hpc B C Z _ p q
  obtain ⟨-, -, hβ, hη⟩ := pairLaws_holds hcl hπ hpc
    (ArrowQuotientUniversal.pairingClosure_at natOracle SortCode.nat isValue_natValue)
  refine ⟨_, hβ Z B C p q, fun h' h₁ h₂ => ?_⟩
  rw [← h₁, ← h₂]
  exact (hη Z B C h').symm

/-- **`ClassCategory.productComparison`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax,
S1.wire, L.hMGU and S3.N; the review of #542, 6171532939, item 8 (iv)):
1. under `HMGU`, the two universal properties read the same hom-types, and compositions equal by
   #558's `PMCuts.classCompositionNat`, its last clause: each factorisation of one is a
   factorisation of the other;
2. a joint refinement `h` of representatives `f` and `g` is case-defined with the pairing's
   relation (#555's `ArrowQuotientUniversal.jointRefinement_caseArrow`), and so is the chosen
   pairing, a pairing execution of representatives `f₀ ≃_c f` and `g₀ ≃_c g`
   (`ArrowQuotientUniversal.pairing_caseArrow`); their relations agree, `≃_c` keeping the factors'
   relations (Result S at N, `arrowQuotientSeparation_at`), so they are one class. No `HMGU`. -/
theorem productComparison_holds : productComparison := by
  refine ⟨fun hcl hl hMGU hπ B C => ?_, fun hpc hpk A B C f g h hJR => ?_⟩
  · have hc : ∀ {X Y Z : CaseSort natSignature.Base} (p : NatHom X Y) (q : NatHom Y Z),
        ClassCategory.comp hcl p q = NatHom.comp hMGU p q :=
      fun p q => ((PMCuts.classCompositionNat_holds.2 hcl).2 hMGU _ _ _ p q).symm
    constructor
    · intro H Z hZ p q
      obtain ⟨k, ⟨h₁, h₂⟩, hu⟩ := H Z hZ p q
      refine ⟨k, ⟨(hc k _).symm.trans h₁, (hc k _).symm.trans h₂⟩, fun k' h₁' h₂' => ?_⟩
      exact hu k' ((hc k' _).trans h₁') ((hc k' _).trans h₂')
    · intro H Z hZ p q
      obtain ⟨k, ⟨h₁, h₂⟩, hu⟩ := H Z hZ p q
      refine ⟨k, ⟨(hc k _).trans h₁, (hc k _).trans h₂⟩, fun k' h₁' h₂' => ?_⟩
      exact hu k' ((hc k' _).symm.trans h₁') ((hc k' _).symm.trans h₂')
  · obtain ⟨hhc, hhrel⟩ := ArrowQuotientUniversal.jointRefinement_caseArrow natOracle SortCode.nat
      isValue_natValue f.2 g.2 hJR
    refine ⟨hhc, ?_⟩
    obtain ⟨f₀, g₀, hf₀, hg₀, hP₀⟩ :=
      Classical.choose_spec (hpc A B C (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g))
    obtain ⟨hPc, hPrel⟩ := ArrowQuotientUniversal.pairing_caseArrow natOracle SortCode.nat
      isValue_natValue f₀.2 g₀.2 hP₀
    have hfr := (arrowQuotientSeparation_at natOracle A B f₀ f).mp
      (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hf₀)
    have hgr := (arrowQuotientSeparation_at natOracle A C g₀ g).mp
      (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hg₀)
    refine ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr ((arrowQuotientSeparation_at natOracle A
      (.prod B C) ⟨_, hPc⟩ ⟨h, hhc⟩).mpr fun x y => ?_)
    rw [hPrel, hhrel]
    exact ⟨fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mp h₁, (hgr x e₂).mp h₂⟩,
      fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mpr h₁, (hgr x e₂).mpr h₂⟩⟩

/-! ## Item 2: pairing executions of representatives with linear guards, with no `HMGU`

A pairing execution is three cuts and a joint refinement (`PairingExecution`, `ProdOf`): `f ∘ π₁`,
`g ∘ π₂`, a joint refinement of the two, and the copy `Diag_A` against it. #555 builds each under
`HMGU`. Here each has principal solutions by #538's unifier (`pmUnified_of_linear`), with linear
guards: the three cuts are upstream hub chains whose arrow side's guards are linear
(`ClassCategory.upChain_principal`), the projections' executions keep their guards linear
(`ClassCategory.projCut_exists_execution_linear`), and two linear guards apart unify principally,
their image linear (`ClassCategory.exists_principalUnifier_linear`). -/

section UpChains

variable {S : SortSignature} {a : Nat} {w w' : SequentVertex} {ℓh : StableSite}
  {g h : Term signature} {Φ : RawConstellation signature} {hΦ : UpArrow w w' ℓh Φ}
  {hne : ∃ j, Occurs Φ j} {hww : (StableSite.address w) ≠ .address w'}
  {hℓw : ℓh ≠ .address w} {hℓw' : ℓh ≠ .address w'} {hg : PlainTerm g} {hh : PlainTerm h}
  {δ : LinkDiagram (cutUnion (.negAtom a) w w' (CaseTyped.twoRayStar ℓh g (.address w) h) Φ) DualD}

/-- **The first star of a line of an upstream chain is a star of the arrow side** (support; ledger
S0.exec): at an odd index `2j + 1`, `j` a star of `Φ` (`upCut_isSome`). No choice. -/
theorem upChain_line_arrow (l : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).Line δ) :
    ∃ j, δ.map.vertex l.v₀ = 2 * j + 1 ∧ Occurs Φ j := by
  have h0 : upSlot (δ.map.vertex l.v₀) = 0 := l.slot₀
  have hodd : δ.map.vertex l.v₀ % 2 = 1 := by
    unfold upSlot at h0
    split at h0
    · assumption
    · split at h0 <;> cases h0
  rcases upCut_isSome (δ.map.vertexDefined l.v₀) with ⟨-, hj⟩ | h' | h'
  · exact ⟨δ.map.vertex l.v₀ / 2, by omega, hj⟩
  · rw [h'] at hodd
    cases hodd
  · rw [h'] at hodd
    cases hodd

/-- **The equations of a line of an upstream chain, reified** (support; ledger S0.exec): an
unscoped substitution solves them exactly when it sends the arrow side's guard `π`, read in the
scope of the first vertex, the wire's variable, and the hub's output `h`, read in the scope of the
hub's vertex, to one term (`HubChain.Line.solves_iff`, `PMCuts.reified_iff_solves`): the arrow
side's star has one input (`UpArrow.uniq`), and the hub one left port (`upChain_lPort_hub`). The
form for hub chains of #558's `PMCuts.wireEquations`. No choice. -/
theorem upChain_line_equations (hsat : δ.Saturated)
    (l : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).Line δ) {j p : Nat} {π : Term signature}
    (hj : δ.map.vertex l.v₀ = 2 * j + 1)
    (hp : Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π))
    (ρ : Nat → Term signature) :
    (∀ e, Term.subst ρ ((δ.equation e).lhs.toSource (ScopeCode.forFin δ.graph.vertexCount)) =
        Term.subst ρ ((δ.equation e).rhs.toSource (ScopeCode.forFin δ.graph.vertexCount))) ↔
      Term.subst ρ (PMCuts.inScope δ.graph.vertexCount l.v₀ π) =
          ρ ((ScopeCode.forFin δ.graph.vertexCount).encode l.v₁ 0) ∧
        ρ ((ScopeCode.forFin δ.graph.vertexCount).encode l.v₁ 0) =
          Term.subst ρ (PMCuts.inScope δ.graph.vertexCount l.v₂ h) := by
  rw [PMCuts.reified_iff_solves, l.solves_iff hsat, PMCuts.subst_inScope, PMCuts.subst_inScope]
  have hR : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.RPort (δ.map.vertex l.v₀) p π := by
    rw [hj]
    exact upChain_rPort_arrow.mpr hp
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁ p π hR, h₂ 1 h (upChain_lPort_hub.mpr ⟨rfl, rfl⟩)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p' t hR' => ?_, fun q t hL => ?_⟩
    · rw [hj] at hR'
      have hp' := upChain_rPort_arrow.mp hR'
      obtain rfl := hΦ.uniq j p p' π t hp hp'
      rw [hp] at hp'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj hp')).2.2
      exact h₁
    · obtain ⟨rfl, rfl⟩ := upChain_lPort_hub.mp hL
      exact h₂

/-- **A principal solution of a line of an upstream chain whose arrow side's guards are linear,
with no `HMGU`** (generated; ledger G3.PM, given S0.* and S1.wire): for a sorted upstream chain,
the arrow side's guards linear, and a correct saturated diagram with its line, there is an unscoped
`θ`, #538's principal unifier of the guard `π` and the hub's output `h` in their scopes
(`pmUnified_of_linear`, `PMCuts.apartScopedVariables_holds`) extended at the wire's variable
(`PMCuts.principal_extendAt`), whose reading through `liftTerm` is a principal solution of the
diagram's equations (`PMCuts.principalFamily_of_unscoped`); and if the hub's free payload `g` is
linear and holds `h`'s variables, its image under `θ`, in the hub's scope, is linear
(`PMKeepsLinear`). The unifier's other alternative, no unifier, contradicts correctness. The form
for hub chains of #558's `PMCuts.principalFactorisation`. -/
theorem upChain_principal {L : Location S}
    (SC : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.Sorted L (cutSites (.negAtom a) w w'))
    (hsort : SC.sort 0 = SC.sort 1)
    (hlin : ∀ j p π, Φ.rayRef j p = some (LocalisedStellar.siteRay true (.address w') π) →
      LinearTerm π)
    (hδ : δ.CorrectSaturated) (l : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).Line δ) :
    ∃ θ : Nat → Term signature,
      (LinearTerm g → (∀ x, h.HasVar x → g.HasVar x) →
        LinearTerm (Term.subst θ (PMCuts.inScope δ.graph.vertexCount l.v₂ g))) ∧
      ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y,
        u.substitution v y =
          liftTerm δ.connected.1 (θ ((ScopeCode.forFin δ.graph.vertexCount).encode v y)) := by
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  have hcode : ∀ {v v' : Fin δ.graph.vertexCount} {y y' : Nat},
      (ScopeCode.forFin δ.graph.vertexCount).encode v y =
        (ScopeCode.forFin δ.graph.vertexCount).encode v' y' → v = v' ∧ y = y' :=
    fun e => (ScopeCode.forFin δ.graph.vertexCount).injective e
  obtain ⟨j, hj, hjo⟩ := upChain_line_arrow l
  obtain ⟨p, π, hp⟩ := hΦ.input j hjo
  have hR : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.RPort (δ.map.vertex l.v₀) p π := by
    rw [hj]
    exact upChain_rPort_arrow.mpr hp
  have hL : (upChain (a := a) hΦ hne hww hℓw hℓw' hg hh).C.LPort (δ.map.vertex l.v₂) 1 h := by
    rw [l.hub₂]
    exact upChain_lPort_hub.mpr ⟨rfl, rfl⟩
  obtain ⟨Γ₀, hΓ₀, -, -⟩ := SC.ctx (δ.map.vertex l.v₀) (δ.map.vertexDefined l.v₀)
  obtain ⟨Γ₂, -, hΓ₂, -⟩ := SC.ctx (δ.map.vertex l.v₂) (δ.map.vertexDefined l.v₂)
  have hπT : InT S Γ₀ (SC.sort 0) π := by
    have h' := hΓ₀ p π hR
    rwa [l.slot₀] at h'
  have hhT : InT S Γ₂ (SC.sort 0) h := by
    have h' : InT S Γ₂ (SC.sort 1) h := by
      have h'' := hΓ₂ 1 h hL
      rw [l.slot₂] at h''
      exact h''
    rwa [← hsort] at h'
  obtain ⟨hap, hw₀, hw₂, ⟨Δ, -, -, hπΔ, hhΔ⟩, hlπ, -⟩ :=
    PMCuts.apartScopedVariables_holds S _ l.v₀ l.v₁ l.v₂ (SC.sort 0) Γ₀ Γ₂ π h l.v₀_ne_v₂
      l.v₀_ne_v₁.symm l.v₁_ne_v₂ hπT hhT
  have heq := upChain_line_equations hδ.2 l hj hp
  rcases pmUnified_of_linear hπΔ (hlπ (hlin j p π hp)) _ hhΔ (fun z hz hz' => hap z hz' hz) with
    hno | ⟨θ₁, hθ₁, hkeep⟩
  · exfalso
    obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ.1
    let σ : Nat → Term signature := fun z =>
      ξ (ScopeCode.forFinDecode _ hn z).1 (ScopeCode.forFinDecode _ hn z).2
    have hσ : δ.Solves fun v y => σ ((ScopeCode.forFin δ.graph.vertexCount).encode v y) := by
      have e : (fun v y => σ ((ScopeCode.forFin δ.graph.vertexCount).encode v y)) = ξ :=
        funext fun v => funext fun y => by
          show ξ (ScopeCode.forFinDecode _ hn _).1 (ScopeCode.forFinDecode _ hn _).2 = ξ v y
          rw [ScopeCode.forFinDecode_encode]
      rw [e]
      exact hξ
    obtain ⟨e₁, e₂⟩ := (heq σ).mp ((PMCuts.reified_iff_solves δ σ).mpr hσ)
    exact hno ⟨σ, (e₁.trans e₂).symm⟩
  · obtain ⟨⟨hs₁, hs₂⟩, hpr⟩ := PMCuts.principal_extendAt
      (hθ₁.mono (fun _ hz => hz.symm) fun _ => eq_comm) (hw₀ 0) (hw₂ 0)
    obtain ⟨u, hu⟩ := PMCuts.principalFamily_of_unscoped hn (P := δ.equation) _
      ((heq _).mpr ⟨hs₁, hs₂⟩) fun ρ hρ => hpr ρ ((heq ρ).mp hρ)
    refine ⟨_, fun hgl hhg => ?_, u, hu⟩
    have e : Term.subst (PMCuts.extendAt θ₁ ((ScopeCode.forFin δ.graph.vertexCount).encode l.v₁ 0)
          (Term.subst θ₁ (PMCuts.inScope δ.graph.vertexCount l.v₀ π)))
          (PMCuts.inScope δ.graph.vertexCount l.v₂ g) =
        Term.subst θ₁ (PMCuts.inScope δ.graph.vertexCount l.v₂ g) :=
      Term.subst_congr_hasVar _ _ fun x hx => by
        obtain ⟨y, -, rfl⟩ := PMCuts.hasVar_inScope.mp hx
        exact ite_eq_right fun e' => l.v₁_ne_v₂ (hcode e').1.symm
    rw [e]
    show (varOccurrences _).Nodup
    rw [pmVarOccurrences_subst]
    refine hkeep _ (pmLinearTerm_rename (fun _ _ e' => (hcode e').2) hgl) (fun z hz hz' => ?_)
      fun x hx => ?_
    · obtain ⟨y, -, rfl⟩ := PMCuts.hasVar_inScope.mp (mem_varOccurrences_iff.mp hz)
      obtain ⟨y', -, e'⟩ := PMCuts.hasVar_inScope.mp hz'
      exact l.v₀_ne_v₂ (hcode e').1
    · obtain ⟨y, hy, rfl⟩ := PMCuts.hasVar_inScope.mp hx
      exact mem_varOccurrences_iff.mpr (PMCuts.hasVar_inScope.mpr ⟨y, hhg y hy, rfl⟩)

end UpChains

/-- **A hub chain has an execution whose stars are output stars under chosen principal solutions,
with no `HMGU`** (support; ledger S0.exec): `HubChain.exists_execution`'s construction, with each
class's principal solution chosen among those with a property `Q`, when every correct saturated
diagram has one, in place of `HMGU`'s. The execution's stars are those output stars, literally. -/
theorem hubChain_exists_execution {U : RawConstellation signature} (H : HubChain U)
    (Lcut : StableSite → Prop) {M : Nat} (hM : U.SupportBelow M)
    (Q : (δ : LinkDiagram U DualD) → ScopedEquation.PrincipalFamilySolution δ.equation → Prop)
    (hQ : ∀ δ : LinkDiagram U DualD, δ.CorrectSaturated → ∃ u, Q δ u) :
    ∃ E, IsExecution DualD Lcut U E ∧ ∀ o : E.Occurrence,
      ∃ (δ : LinkDiagram U DualD) (u : ScopedEquation.PrincipalFamilySolution δ.equation),
        Q δ u ∧ E.starAt o = δ.outputStar u Lcut := by
  have hfam : ∀ i : Fin M, ∃ x : Option (Σ δ : LinkDiagram U DualD,
      ScopedEquation.PrincipalFamilySolution δ.equation),
      (∀ y, x = some y → y.1.CorrectSaturated ∧ Q y.1 y.2 ∧
        ∀ v, y.1.map.vertex v = H.key i.val (H.C.slot (y.1.map.vertex v))) ∧
      (x.isSome = true ↔ ((U i.val).isSome = true ∧ H.C.slot i.val = 0 ∧
        ∃ θ, H.C.ChainSolves θ (H.key i.val))) := by
    intro i
    by_cases hi : (U i.val).isSome = true ∧ H.C.slot i.val = 0 ∧
        ∃ θ, H.C.ChainSolves θ (H.key i.val)
    · obtain ⟨hk, h0, θ, hθ⟩ := hi
      obtain ⟨δ, hδ, hv⟩ :=
        H.C.exists_chainDiagram (by rw [H.three]; decide) (H.choice_key hk h0) hθ
      obtain ⟨u, hu⟩ := hQ δ hδ
      refine ⟨some ⟨δ, u⟩, fun y hy => ?_, ⟨fun _ => ⟨hk, h0, θ, hθ⟩, fun _ => rfl⟩⟩
      cases hy
      exact ⟨hδ, hu, hv⟩
    · refine ⟨none, fun y hy => ?_, ⟨fun h => ?_, fun h => absurd h hi⟩⟩
      · cases hy
      · cases h
  obtain ⟨F, hF⟩ := exists_fin_family hfam
  let E : RawConstellation signature := fun k =>
    if h : k < M then (F ⟨k, h⟩).map (fun y => y.1.outputStar y.2 Lcut) else none
  have hlt : ∀ o : E.Occurrence, o.val < M := fun o => by
    have h := o.property
    by_cases hk : o.val < M
    · exact hk
    · have h' : E o.val = none := dite_eq_right hk
      rw [h'] at h
      cases h
  have hsome : ∀ o : E.Occurrence, (F ⟨o.val, hlt o⟩).isSome = true := fun o => by
    have h := o.property
    have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
      dite_eq_left (hlt o)
    rw [h', Option.isSome_map] at h
    exact h
  let rep : E.Occurrence → LinkDiagram U DualD := fun o => ((F ⟨o.val, hlt o⟩).get (hsome o)).1
  have hrep : ∀ o, (rep o).CorrectSaturated ∧ Q (rep o) ((F ⟨o.val, hlt o⟩).get (hsome o)).2 ∧
      ∀ v, (rep o).map.vertex v = H.key o.val (H.C.slot ((rep o).map.vertex v)) := fun o =>
    (hF ⟨o.val, hlt o⟩).1 _ (Option.some_get (hsome o)).symm
  have hzero : ∀ o : E.Occurrence, ∃ v, H.C.slot ((rep o).map.vertex v) = 0 ∧
      (rep o).map.vertex v = o.val := fun o => by
    obtain ⟨v, hv⟩ := H.C.exists_slot_zero (hrep o).1.2
    refine ⟨v, hv, ?_⟩
    rw [(hrep o).2.2 v, hv]
    rfl
  have hstar : ∀ o : E.Occurrence,
      E.starAt o = (rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut := fun o => by
    have hE : E o.val =
        some ((rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut) := by
      have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
        dite_eq_left (hlt o)
      rw [h', option_map_eq_some_get _ _ (hsome o)]
    exact Option.get_of_eq_some o.property hE
  refine ⟨E, ⟨rep, fun o => (hrep o).1, fun o o' hoo => ?_, fun δ hδ => ?_, fun o => ?_⟩,
    fun o => ⟨rep o, _, (hrep o).2.1, hstar o⟩⟩
  · obtain ⟨v, hv, hvk⟩ := hzero o
    obtain ⟨v', hv', hvk'⟩ := hzero o'
    have hs := H.C.sameSlots_of_isoRel (hrep o').1.2 hoo v v' (by rw [hv, hv'])
    exact Subtype.ext (hvk.symm.trans (hs.trans hvk'))
  · obtain ⟨l⟩ := HubChain.exists_line (H := H) hδ.2
    have hkM : δ.map.vertex l.v₀ < M := hM _ (δ.map.vertexDefined l.v₀)
    have hsk : (F ⟨δ.map.vertex l.v₀, hkM⟩).isSome = true :=
      (hF ⟨δ.map.vertex l.v₀, hkM⟩).2.mpr
        ⟨δ.map.vertexDefined l.v₀, l.slot₀, l.exists_chainSolves hδ⟩
    have hEk : (E (δ.map.vertex l.v₀)).isSome = true := by
      have h' : E (δ.map.vertex l.v₀) = (F ⟨δ.map.vertex l.v₀, hkM⟩).map
          (fun y => y.1.outputStar y.2 Lcut) := dite_eq_left hkM
      rw [h', Option.isSome_map]
      exact hsk
    let o : E.Occurrence := ⟨δ.map.vertex l.v₀, hEk⟩
    obtain ⟨w, hw, hwk⟩ := hzero o
    exact ⟨o, H.C.isoRel_of_slot_zero H.keyedBy hδ (hrep o).1 l.slot₀ hw hwk.symm⟩
  · refine ⟨((F ⟨o.val, hlt o⟩).get (hsome o)).2, ?_⟩
    rw [hstar o]
    exact RawStar.Variant.refl _

/-- **`f ∘ π_j` has an execution whose guards are linear, for `f` with linear guards, with no
`HMGU`** (generated; ledger G3.PM, given S0.*, S1.syntax and S1.wire): the cut is an upstream hub
chain (`projChainPerStar`), sorted at one sort (`projSortedPerStar`), whose arrow side, `f`, has
linear guards; each class has a principal solution by #538's unifier
(`ClassCategory.upChain_principal`), chosen for the execution
(`ClassCategory.hubChain_exists_execution`).
Its output star's guard is the projection's guard `pair(x, y)` under it, read at the hub
(`HubChain.Line.outputStar_ray`, `upChain_freeHub`; the arrow side's free rays are no guards,
`upChain_free₀`), which is linear (`PMKeepsLinear`, `pair(x, y)` holding the projection's output).
So the execution's guards are linear: linear guards are kept by this cut. -/
theorem projCut_exists_execution_linear {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} {f : RawConstellation signature} (O : SortOracle S)
    (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A)
    (hB : κ b = some B) (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k)
    (hlin : ∀ k q π, f.rayRef k q = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      LinearTerm π) :
    ∃ G, WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G ∧
      ∀ k q π, G.rayRef k q = some (LocalisedStellar.siteRay true (rootSite 5) π) →
        LinearTerm π := by
  obtain ⟨N, hN⟩ := hf.support
  let SC := projSortedPerStar hinh j hA hB hf hne
  have hgl : LinearTerm (pairTerm X (.var 1)) := by
    show (varOccurrences (pairTerm X (.var 1))).Nodup
    rw [show varOccurrences (pairTerm X (.var 1)) = [0, 1] from rfl]
    exact List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨(fun h => nomatch h), .nil⟩⟩
  have hhg : ∀ x, (Term.var j.toNat : Term signature).HasVar x →
      (pairTerm X (.var 1)).HasVar x := fun x hx => by
    have hx' : j.toNat = x := hx
    subst hx'
    rw [hasVar_pairTerm]
    cases j
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨G, hG, hstar⟩ := hubChain_exists_execution (projChainPerStar j hf hne)
    (cutSites (.negAtom a) (6, []) (0, [])) (upCut_supportBelow hN)
    (fun δ u => ∀ i π, (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))).2 i =
      LocalisedStellar.siteRay true (rootSite 5) π → LinearTerm π)
    (fun δ hδ => by
      obtain ⟨l⟩ := HubChain.exists_line (H := projChainPerStar j hf hne) hδ.2
      obtain ⟨θ, hθ, u, hu⟩ := upChain_principal SC rfl hlin hδ l
      refine ⟨u, fun i π hi => ?_⟩
      obtain ⟨Γv, hΓv⟩ :=
        exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
      obtain ⟨Γ', hσs, hσn⟩ :=
        (projChainPerStar j hf hne).C.exists_principalCtx SC O K hinh u Γv hΓv
      rcases (l.outputStar_ray SC hδ.2 u hΓv hσs hσn i).2 with
        ⟨p, x, hx, -, -, he, hs⟩ | ⟨p, x, hx, -, -, he, hs⟩
      · rw [he] at hi
        obtain ⟨t, rfl, -⟩ := hs true (rootSite 5) π hi
        obtain ⟨k', hk', -⟩ := upChain_line_arrow l
        rw [hk'] at hx
        obtain ⟨hxr, hxn⟩ := upChain_free₀.mp hx
        rcases (upArrow_of_perStarArrow hf).rays _ _ _ hxr with ⟨π', he', -⟩ | ⟨ℓ, t', he', -⟩ | hp
        · exact absurd he' (hxn π')
        · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
        · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, rfl⟩ := upChain_freeHub.mp hx
        rw [he] at hi
        obtain ⟨t, ht, rfl⟩ := hs true (rootSite 5) π hi
        obtain rfl := (LocalisedStellar.siteRay_inj ht).2.2
        have hsol : δ.solutionAt u l.v₂ =
            fun y => θ ((ScopeCode.forFin δ.graph.vertexCount).encode l.v₂ y) :=
          funext fun y => by
            unfold LinkDiagram.solutionAt
            rw [hu, toSource_liftTerm]
        have h' := hθ hgl hhg
        rw [PMCuts.subst_inScope] at h'
        rw [hsol]
        exact h')
  refine ⟨G, hG, fun k q π hkq => ?_⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hkq)
  obtain ⟨δ, u, hQ, hst⟩ := hstar ⟨k, by rw [hs]; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hst
  subst hst
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hkq)
  exact hQ i π hi

/-- **Two linear guards that unify have a principal unifier, with no `HMGU`, under which the
first's image is linear** (generated; ledger G3.PM, given S0.* and S1.syntax): #538's unifier
(`pmUnified_of_linear`) of the two guards, read in the scopes `0` and `1` of `guardEquation`,
apart and typed under one joined context (`PMCuts.joinCtx`); its other alternative, no unifier,
contradicts `Unifiable`; read back through `liftTerm` (`PMCuts.principalFamily_of_unscoped`, at the
one equation), a principal unifier of the guard equation, as a joint refinement asks one
(`IsJointRefinement`). The image of the first guard keeps it linear (`PMKeepsLinear`). -/
theorem exists_principalUnifier_linear {S : SortSignature} {σ : CaseSort S.Base}
    {Γ₁ Γ₂ : SortCtx S} {π₁ π₂ : Term signature} (h₁ : InT S Γ₁ σ π₁) (h₂ : InT S Γ₂ σ π₂)
    (hl₁ : LinearTerm π₁) (hl₂ : LinearTerm π₂) (hu : LocalisedStellar.Unifiable π₁ π₂) :
    ∃ u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂),
      LinearTerm (unifiedTerm u 0 π₁) := by
  have hn : 0 < 2 := by decide
  have hcode : ∀ {v v' : Fin 2} {y y' : Nat},
      (ScopeCode.forFin 2).encode v y = (ScopeCode.forFin 2).encode v' y' → v = v' ∧ y = y' :=
    fun e => (ScopeCode.forFin 2).injective e
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hap : ∀ z, (PMCuts.inScope 2 0 π₁).HasVar z → ¬ (PMCuts.inScope 2 1 π₂).HasVar z :=
    fun z hz hz' => by
      obtain ⟨y, -, rfl⟩ := PMCuts.hasVar_inScope.mp hz
      obtain ⟨y', -, e⟩ := PMCuts.hasVar_inScope.mp hz'
      exact h01 (hcode e).1.symm
  have ht₁ : InT S (PMCuts.joinCtx hn 0 1 Γ₁ Γ₂) σ (PMCuts.inScope 2 0 π₁) :=
    InTWith.subst h₁ fun x _ hx =>
      .var ⟨(PMCuts.joinCtx_left hn 0 1 Γ₁ Γ₂ x).trans hx.1, hx.2⟩
  have ht₂ : InT S (PMCuts.joinCtx hn 0 1 Γ₁ Γ₂) σ (PMCuts.inScope 2 1 π₂) :=
    InTWith.subst h₂ fun x _ hx =>
      .var ⟨(PMCuts.joinCtx_right hn h01 Γ₁ Γ₂ x).trans hx.1, hx.2⟩
  have hl₁' : LinearTerm (PMCuts.inScope 2 0 π₁) :=
    pmLinearTerm_rename (fun _ _ e => (hcode e).2) hl₁
  have hl₂' : LinearTerm (PMCuts.inScope 2 1 π₂) :=
    pmLinearTerm_rename (fun _ _ e => (hcode e).2) hl₂
  have hreif : ∀ ρ : Nat → Term signature,
      (∀ e : Unit,
        Term.subst ρ (((fun _ : Unit => guardEquation π₁ π₂) e).lhs.toSource
          (ScopeCode.forFin 2)) =
        Term.subst ρ (((fun _ : Unit => guardEquation π₁ π₂) e).rhs.toSource
          (ScopeCode.forFin 2))) ↔
        Term.subst ρ (PMCuts.inScope 2 0 π₁) = Term.subst ρ (PMCuts.inScope 2 1 π₂) := fun ρ => by
    rw [PMCuts.subst_inScope, PMCuts.subst_inScope]
    show (∀ _ : Unit, Term.subst ρ ((ScopedTerm.fromTerm 0 π₁).toSource (ScopeCode.forFin 2)) =
      Term.subst ρ ((ScopedTerm.fromTerm 1 π₂).toSource (ScopeCode.forFin 2))) ↔ _
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, Term.subst_rename,
      Term.subst_rename]
    exact ⟨fun h => h (), fun h _ => h⟩
  rcases pmUnified_of_linear ht₂ hl₂' _ ht₁ hap with hno | ⟨θ, hθ, hkeep⟩
  · exfalso
    obtain ⟨α, β, e⟩ := hu
    let ρ : Nat → Term signature := fun z =>
      if (ScopeCode.forFinDecode 2 hn z).1 = 0 then α (ScopeCode.forFinDecode 2 hn z).2
      else β (ScopeCode.forFinDecode 2 hn z).2
    have e₁ : Term.subst ρ (PMCuts.inScope 2 0 π₁) = Term.subst α π₁ := by
      rw [PMCuts.subst_inScope]
      refine congrArg (fun θ => Term.subst θ π₁) (funext fun y => ?_)
      show (if (ScopeCode.forFinDecode 2 hn _).1 = 0 then _ else _) = _
      rw [ScopeCode.forFinDecode_encode]
      rfl
    have e₂ : Term.subst ρ (PMCuts.inScope 2 1 π₂) = Term.subst β π₂ := by
      rw [PMCuts.subst_inScope]
      refine congrArg (fun θ => Term.subst θ π₂) (funext fun y => ?_)
      show (if (ScopeCode.forFinDecode 2 hn _).1 = 0 then _ else _) = _
      rw [ScopeCode.forFinDecode_encode]
      rfl
    exact hno ⟨ρ, e₁.trans (e.trans e₂.symm)⟩
  · obtain ⟨w, hw⟩ := PMCuts.principalFamily_of_unscoped hn
      (P := fun _ : Unit => guardEquation π₁ π₂) θ ((hreif θ).mpr hθ.2.1)
      fun ρ hρ => hθ.2.2.1 ρ ((hreif ρ).mp hρ)
    refine ⟨⟨w.substitution, w.solves (), fun η hη => w.principal η fun _ => hη⟩, ?_⟩
    have hws : w.substitution =
        fun v y => liftTerm hn (θ ((ScopeCode.forFin 2).encode v y)) :=
      funext fun v => funext fun y => hw v y
    have e : unifiedTerm (⟨w.substitution, w.solves (), fun η hη => w.principal η fun _ => hη⟩ :
        ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) 0 π₁ =
        Term.subst θ (PMCuts.inScope 2 0 π₁) := by
      show ScopedTerm.toSource (ScopeCode.forFin 2)
        (ScopedTerm.subst w.substitution (ScopedTerm.fromTerm 0 π₁)) = _
      rw [hws, scopedSubst_lift hn θ, toSource_liftTerm, ScopedTerm.toSource_fromTerm,
        Term.subst_rename, PMCuts.subst_inScope]
    rw [e]
    show (varOccurrences _).Nodup
    rw [pmVarOccurrences_subst]
    exact hkeep _ hl₁' (fun z hz hz' => hap z (mem_varOccurrences_iff.mp hz) hz')
      fun x hx => mem_varOccurrences_iff.mpr hx

/-- **A joint refinement of two constellations of arrow stars whose guards are typed at one sort
and linear, with no `HMGU`, its guards linear** (generated; ledger G3.PM, given S0.* and
S1.syntax): #555's `exists_jointRefinement`'s construction, one star for each pair of stars whose
guards unify, coded `(M + 1) * k₁ + k₂`, with each pair's principal unifier given by
`ClassCategory.exists_principalUnifier_linear` in place of `HMGU`'s; each joint star's guard, the
first guard's image, is linear. The guards and outputs of the operand stars, the decision whether
two guards unify and the unifiers are taken by choice, as there. -/
theorem exists_jointRefinement_linear {S : SortSignature} {σ : CaseSort S.Base}
    {i o₁ o₂ o : StableSite} {G₁ G₂ : RawConstellation signature} {M₂ : Nat}
    (hM₂ : G₂.SupportBelow M₂)
    (h₁ : ∀ k : G₁.Occurrence, ∃ π t, IsArrowStar i o₁ (G₁.starAt k) π t)
    (h₂ : ∀ k : G₂.Occurrence, ∃ π t, IsArrowStar i o₂ (G₂.starAt k) π t)
    (hT₁ : ∀ (k : G₁.Occurrence) (π t : Term signature), IsArrowStar i o₁ (G₁.starAt k) π t →
      (∃ Γ, InT S Γ σ π) ∧ LinearTerm π)
    (hT₂ : ∀ (k : G₂.Occurrence) (π t : Term signature), IsArrowStar i o₂ (G₂.starAt k) π t →
      (∃ Γ, InT S Γ σ π) ∧ LinearTerm π) :
    ∃ F, IsJointRefinement i o₁ o₂ o G₁ G₂ F ∧
      ∀ c q π, F.rayRef c q = some (LocalisedStellar.siteRay true i π) → LinearTerm π := by
  classical
  let gd₁ : G₁.Occurrence → Term signature := fun k => Classical.choose (h₁ k)
  let ot₁ : G₁.Occurrence → Term signature := fun k =>
    Classical.choose (Classical.choose_spec (h₁ k))
  have ha₁ : ∀ k, IsArrowStar i o₁ (G₁.starAt k) (gd₁ k) (ot₁ k) := fun k =>
    Classical.choose_spec (Classical.choose_spec (h₁ k))
  let gd₂ : G₂.Occurrence → Term signature := fun k => Classical.choose (h₂ k)
  let ot₂ : G₂.Occurrence → Term signature := fun k =>
    Classical.choose (Classical.choose_spec (h₂ k))
  have ha₂ : ∀ k, IsArrowStar i o₂ (G₂.starAt k) (gd₂ k) (ot₂ k) := fun k =>
    Classical.choose_spec (Classical.choose_spec (h₂ k))
  have hex : ∀ (k₁ : G₁.Occurrence) (k₂ : G₂.Occurrence),
      LocalisedStellar.Unifiable (gd₁ k₁) (gd₂ k₂) →
        ∃ u : ScopedEquation.PrincipalUnifier (guardEquation (gd₁ k₁) (gd₂ k₂)),
          LinearTerm (unifiedTerm u 0 (gd₁ k₁)) := fun k₁ k₂ hu => by
    obtain ⟨⟨Γ₁, hΓ₁⟩, hl₁⟩ := hT₁ k₁ _ _ (ha₁ k₁)
    obtain ⟨⟨Γ₂, hΓ₂⟩, hl₂⟩ := hT₂ k₂ _ _ (ha₂ k₂)
    exact exists_principalUnifier_linear hΓ₁ hΓ₂ hl₁ hl₂ hu
  let uF : ∀ (k₁ : G₁.Occurrence) (k₂ : G₂.Occurrence),
      LocalisedStellar.Unifiable (gd₁ k₁) (gd₂ k₂) →
        ScopedEquation.PrincipalUnifier (guardEquation (gd₁ k₁) (gd₂ k₂)) :=
    fun k₁ k₂ hu => Classical.choose (hex k₁ k₂ hu)
  have huF : ∀ k₁ k₂ hu, LinearTerm (unifiedTerm (uF k₁ k₂ hu) 0 (gd₁ k₁)) :=
    fun k₁ k₂ hu => Classical.choose_spec (hex k₁ k₂ hu)
  let N := M₂ + 1
  let F : RawConstellation signature := fun n =>
    if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then
      if hu : LocalisedStellar.Unifiable (gd₁ ⟨n / N, h.1⟩) (gd₂ ⟨n % N, h.2⟩) then
        some (jointStar i o (uF ⟨n / N, h.1⟩ ⟨n % N, h.2⟩ hu) (ot₁ ⟨n / N, h.1⟩)
          (ot₂ ⟨n % N, h.2⟩))
      else none
    else none
  have hcond : ∀ n, (F n).isSome = true →
      (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true := fun n hn => by
    refine Decidable.byContradiction fun h => ?_
    have : F n = none := dite_eq_right h
    rw [this] at hn
    cases hn
  have hunif : ∀ n (hn : (F n).isSome = true), LocalisedStellar.Unifiable
      (gd₁ ⟨n / N, (hcond n hn).1⟩) (gd₂ ⟨n % N, (hcond n hn).2⟩) := fun n hn => by
    refine Decidable.byContradiction fun hu => ?_
    have : F n = none := by
      show (if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then _ else none) = _
      rw [dite_eq_left (hcond n hn), dite_eq_right hu]
    rw [this] at hn
    cases hn
  have hF_eq : ∀ n (hn : (F n).isSome = true), F n = some (jointStar i o
      (uF ⟨n / N, (hcond n hn).1⟩ ⟨n % N, (hcond n hn).2⟩ (hunif n hn))
      (ot₁ ⟨n / N, (hcond n hn).1⟩) (ot₂ ⟨n % N, (hcond n hn).2⟩)) := fun n hn => by
    show (if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then _ else none) = _
    rw [dite_eq_left (hcond n hn), dite_eq_left (hunif n hn)]
  refine ⟨F, ⟨h₁, h₂, fun c => (⟨c.val / N, (hcond c.val c.property).1⟩,
    ⟨c.val % N, (hcond c.val c.property).2⟩), fun c c' h => ?_,
    fun k₁ k₂ π₁ t₁ π₂ t₂ hk₁ hk₂ hu => ?_, fun c => ?_⟩, fun c q π hcq => ?_⟩
  · have e₁ := congrArg (fun x => x.1.val) h
    have e₂ := congrArg (fun x => x.2.val) h
    simp only at e₁ e₂
    exact Subtype.ext (by rw [← Nat.div_add_mod c.val N, ← Nat.div_add_mod c'.val N, e₁, e₂])
  · have hk₂lt : k₂.val < N := by have := hM₂ _ k₂.property; omega
    have hdiv : (N * k₁.val + k₂.val) / N = k₁.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk₂lt, Nat.add_zero]
    have hmod : (N * k₁.val + k₂.val) % N = k₂.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk₂lt]
    have hocc : (G₁ ((N * k₁.val + k₂.val) / N)).isSome = true ∧
        (G₂ ((N * k₁.val + k₂.val) % N)).isSome = true := by
      rw [hdiv, hmod]
      exact ⟨k₁.property, k₂.property⟩
    have hk₁' : (⟨(N * k₁.val + k₂.val) / N, hocc.1⟩ : G₁.Occurrence) = k₁ := Subtype.ext hdiv
    have hk₂' : (⟨(N * k₁.val + k₂.val) % N, hocc.2⟩ : G₂.Occurrence) = k₂ := Subtype.ext hmod
    have hu' : LocalisedStellar.Unifiable (gd₁ ⟨(N * k₁.val + k₂.val) / N, hocc.1⟩)
        (gd₂ ⟨(N * k₁.val + k₂.val) % N, hocc.2⟩) := by
      rw [hk₁', hk₂', (IsArrowStar.unique (ha₁ k₁) hk₁).1, (IsArrowStar.unique (ha₂ k₂) hk₂).1]
      exact hu
    have hsome : (F (N * k₁.val + k₂.val)).isSome = true := by
      show (if h : (G₁ ((N * k₁.val + k₂.val) / N)).isSome = true ∧
          (G₂ ((N * k₁.val + k₂.val) % N)).isSome = true then _ else none).isSome = true
      rw [dite_eq_left hocc, dite_eq_left hu']
      rfl
    exact ⟨⟨_, hsome⟩, Prod.ext hk₁' hk₂'⟩
  · refine ⟨gd₁ _, ot₁ _, gd₂ _, ot₂ _, ha₁ _, ha₂ _, uF _ _ (hunif c.val c.property), ?_⟩
    have hs : F.starAt c = jointStar i o (uF _ _ (hunif c.val c.property)) (ot₁ _) (ot₂ _) :=
      Option.get_of_eq_some c.property (hF_eq c.val c.property)
    rw [hs]
    exact RawStar.Variant.refl _
  · have hc : (F c).isSome = true := RawConstellation.isSome_of_rayRef hcq
    rw [rayRef_eq_rayAt (hF_eq c hc) q] at hcq
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt hcq
    rcases jointStar_ray_cases _ _ _ j with ⟨-, hj'⟩ | ⟨-, hj'⟩
    · rw [hj'] at hj
      obtain rfl := (LocalisedStellar.siteRay_inj hj).2.2
      rw [← unifiedTerm_eq]
      exact huF _ _ (hunif c hc)
    · rw [hj'] at hj
      exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)

/-- **The copy's cut against a joint shape whose guards are linear has an execution, with no
`HMGU`** (generated; ledger G3.PM, given S0.*, S1.syntax and S1.wire): the pairing's cut is an
upstream hub chain (`pairingCutChain`), sorted at `A × A` (`pairingCutSorted`), whose arrow side
`F` has linear guards; so each class has a principal solution by #538's unifier
(`ClassCategory.upChain_principal`), the copy's output `pair(x, x)` against a linear guard, and the
execution is built from them (`ClassCategory.hubChain_exists_execution`). -/
theorem pairingCut_exists_execution_linear {S : SortSignature}
    {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A τ : CaseSort S.Base}
    {F : RawConstellation signature} (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A)
    (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c)
    (hlin : ∀ c q π, F.rayRef c q = some (LocalisedStellar.siteRay true (rootSite 5) π) →
      LinearTerm π) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E := by
  obtain ⟨N, hN⟩ := hU.2
  let SC := pairingCutSorted (a := a) hinh hA hτ hJ hU.1 hne
  obtain ⟨E, hE, -⟩ := hubChain_exists_execution (pairingCutChain (a := a) hJ hU.1 hne)
    (cutSites (.negAtom a) (4, []) (5, [])) (upCut_supportBelow hN) (fun _ _ => True)
    fun δ hδ => by
      obtain ⟨l⟩ := HubChain.exists_line (H := pairingCutChain (a := a) hJ hU.1 hne) hδ.2
      obtain ⟨-, -, u, -⟩ := upChain_principal SC rfl hlin hδ l
      exact ⟨u, trivial⟩
  exact ⟨E, hE⟩

/-- **`ClassCategory.linearPairings`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax and
S1.wire; the review of #555, 6176968952, item 6 (b)): for representatives `f : A → B` and
`g : A → C` with linear guards, per-star arrows with a star each:
1. `f ∘ π₁` and `g ∘ π₂` have executions `G₁` and `G₂` whose guards are linear
   (`ClassCategory.projCut_exists_execution_linear`), typed at `A × A` and arrow stars
   (`projCut_execution_perStar`, `projCut_isArrowStar_perStar`);
2. they have a joint refinement `F`, whose guards are linear
   (`ClassCategory.exists_jointRefinement_linear`): so `F` is an `f × g` (`ProdOf`), of the joint
   shape, typed and finite (`prodOf_execution_perStar`);
3. the copy's cut against `F` has an execution `P`
   (`ClassCategory.pairingCut_exists_execution_linear`).
So `P` is a pairing execution of `f` and `g`. Each of the four existences that #555 takes from
`HMGU` is given by #538's unifier: no `HMGU`. -/
theorem linearPairings_holds : linearPairings := by
  intro S O K d hd A B C f g hlf hlg
  have hinh : ∀ τ, SortInhabited S τ := fun τ => ⟨d τ, hd τ⟩
  have hfs := f.2.1.toRcShaped
  have hgs := g.2.1.toRcShaped
  have hf : PerStarArrow (arrowQuotientTyping A B) 0 1 f.1 := perStarArrow_of_rcShaped rfl hfs
  have hg : PerStarArrow (arrowQuotientTyping A C) 0 1 g.1 := perStarArrow_of_rcShaped rfl hgs
  have hfne := exists_occurs_of_rcShaped hfs
  have hgne := exists_occurs_of_rcShaped hgs
  obtain ⟨G₁, hG₁, hl₁⟩ := projCut_exists_execution_linear O K hinh false rfl rfl hf hfne hlf
  obtain ⟨G₂, hG₂, hl₂⟩ := projCut_exists_execution_linear O K hinh true rfl rfl hg hgne hlg
  obtain ⟨-, hU₁, -, -⟩ := projCut_execution_perStar O K hinh false rfl rfl hf hfne hG₁
  obtain ⟨-, hU₂, -, -⟩ := projCut_execution_perStar O K hinh true rfl rfl hg hgne hG₂
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  have hT : ∀ {B' : CaseSort S.Base} {G : RawConstellation signature},
      MemberUniverse (projLoc A B') G →
      (∀ k q π, G.rayRef k q = some (LocalisedStellar.siteRay true (rootSite 5) π) →
        LinearTerm π) →
      ∀ (k : G.Occurrence) (π t : Term signature),
        IsArrowStar (rootSite 5) (rootSite 1) (G.starAt k) π t →
          (∃ Γ, InT S Γ (.prod A A) π) ∧ LinearTerm π := by
    rintro B' G hU hl k π t ⟨p, -, hp, -, -⟩
    obtain ⟨Γ, hΓ⟩ := hU.1 k.val _ (Option.some_get k.property).symm
    have hΓp : RayTyped S (projLoc A B') Γ ((G.starAt k).2 p) := hΓ p
    rw [hp] at hΓp
    refine ⟨⟨Γ, inT_of_rayTyped union_single_sortAt_left hΓp⟩, hl k.val p.val π ?_⟩
    rw [rayRef_starAt k p, hp]
  obtain ⟨F, hF, hlF⟩ := exists_jointRefinement_linear (o := rootSite 1) hM₂
    (projCut_isArrowStar_perStar O K hinh false rfl rfl hf hfne hG₁)
    (projCut_isArrowStar_perStar O K hinh true rfl rfl hg hgne hG₂) (hT hU₁ hl₁) (hT hU₂ hl₂)
  have hPO : ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
      (rootSite 1) f.1 g.1 F := ⟨G₁, G₂, hG₁, hG₂, hF⟩
  obtain ⟨hJ, hUF, hFne, -⟩ := prodOf_execution_perStar O K hinh rfl rfl hf hfne rfl rfl hg hgne hPO
  obtain ⟨P, hP⟩ := pairingCut_exists_execution_linear (κ := arrowQuotientTyping A (.prod B C))
    (a := 0) (b := 1) hinh rfl rfl hJ hUF hFne hlF
  exact ⟨P, F, hPO, hP⟩

/-- **`ClassCategory.pairingClasses`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax,
S1.wire and S3.N; the review of #555, 6176968952, item 6 (b): "via a proved suitable
representative existence theorem"): every class at N has a representative with linear guards
(#558's `PMCuts.exists_linearRep_nat`), and every two such representatives have a pairing
execution (`ClassCategory.linearPairings_holds`, at N's sort oracle, code and values); so #555's
`PairingClassesAt natSignature`. Existence on classes, no `HMGU`. -/
theorem pairingClasses_holds : pairingClasses := by
  have h₁ : ∀ (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom A C),
      ∃ (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C) (P : RawConstellation signature),
        ArrowQuotientHom.ofRep f = p ∧ ArrowQuotientHom.ofRep g = q ∧ PMCuts.LinearGuards f.1 ∧
          PMCuts.LinearGuards g.1 ∧ PairingExecution 0 f.1 g.1 P := by
    intro A B C p q
    obtain ⟨f, hf, hlf⟩ := PMCuts.exists_linearRep_nat A B p
    obtain ⟨g, hg, hlg⟩ := PMCuts.exists_linearRep_nat A C q
    obtain ⟨P, hP⟩ := linearPairings_holds natSignature natOracle SortCode.nat natValue
      isValue_natValue A B C f g hlf hlg
    exact ⟨f, g, P, hf, hg, hlf, hlg, hP⟩
  refine ⟨h₁, fun A B C p q => ?_⟩
  obtain ⟨f, g, P, hf, hg, -, -, hP⟩ := h₁ A B C p q
  exact ⟨P, f, g, hf, hg, hP⟩

/-- **`B × C` is a product in the category on the classes at N, with no `HMGU` and no hypothesis of
existence** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire and S3.N; the review of #555,
6176968952, item 6 (b)): `ClassCategory.products_holds` at the existence of pairings on the classes
that `ClassCategory.pairingClasses_holds` proves at N. Relative to every sort, at every proof of
the class-level interface at N and of its equations, which #558 and `ClassCategory.laws_holds`
prove. On classes: no pairing execution of every two representatives is claimed. -/
theorem isProd (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl)
    (hπ : ArrowQuotientUniversal.ProjectionsAt natSignature) (B C : CaseSort natSignature.Base) :
    (categoryOf hcl hl).IsProd (fun _ => True) (ArrowQuotientUniversal.fst hπ B C)
      (ArrowQuotientUniversal.snd hπ B C) :=
  products_holds hcl hl hπ pairingClasses_holds.2 B C

/-! ## Item 3: the terminal object and coproducts, with no `HMGU` -/

/-- **`ClassCategory.terminalObject`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax,
S1.wire and S3.N): `IsTerminal` reads the hom-types only, the bundle's being the owner's, so #555's
proof holds as it is: every sort has the class of the arrow into `1`
(`ArrowQuotientUniversal.toUnit`), and it is the only class into `1`
(`ArrowQuotientUniversal.eq_toUnit`, at N's sort oracle and values). No `HMGU`, and no composite. -/
theorem terminalObject_holds : terminalObject :=
  fun _ _ => ⟨trivial, fun Z _ => ⟨ArrowQuotientUniversal.toUnit
    (ArrowQuotientUniversal.caseArrow_toUnitArrow isValue_natValue) Z,
    fun f' => ArrowQuotientUniversal.eq_toUnit natOracle isValue_natValue _ f'⟩⟩

/-- **An injection's output is linear, so every guard faces it with a linear side** (support;
ledger S0.exec): `ι_c`'s one output is `inl x` or `inr x`. No choice. -/
theorem facingLinear_injArrow (c : Bool) (h : RawConstellation signature) :
    PMCuts.FacingLinear (injArrow c) h := by
  intro k q t j q' u ht _
  left
  obtain ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ := twoRayStar_rayRef ht
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    cases c
    · show (varOccurrences (inlTerm X)).Nodup
      rw [show varOccurrences (inlTerm X) = [0] from rfl]
      exact List.nodup_cons.mpr ⟨(fun h => nomatch h), .nil⟩
    · show (varOccurrences (inrTerm X)).Nodup
      rw [show varOccurrences (inrTerm X) = [0] from rfl]
      exact List.nodup_cons.mpr ⟨(fun h => nomatch h), .nil⟩

/-- **Every representative out of `B + C` is cut by each injection, with no `HMGU`** (generated;
ledger G3.PM, given S0.*, S1.syntax, S1.wire and S3.N): the injection, a representative
(`ArrowQuotientUniversal.caseArrow_injArrow`), has a linear output
(`ClassCategory.facingLinear_injArrow`), so #558's `PMCuts.linearCutExecutions`, its second
clause, gives an actual execution of the wired cut. For every representative. -/
theorem exists_cut_injArrow {A B C : CaseSort natSignature.Base}
    (h : ArrowQuotientRep (.sum B C) A) (c : Bool) :
    ∃ E, CompositeExecution 1 (injArrow c) h.1 E :=
  PMCuts.linearCutExecutions_holds.2.1 natSignature _ (.sum B C) A
    ⟨injArrow c, ArrowQuotientUniversal.caseArrow_injArrow isValue_natValue c B C⟩ h
    (facingLinear_injArrow c h.1)

/-- **`ClassCategory.coproducts`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax,
S1.wire and S3.N):
1. `ClassCategory.exists_cut_injArrow`;
2. the mediating class is #555's copairing, written out (`ArrowQuotientUniversal.copair`, with
   no execution). β through an actual cut: the cut of `ι₁` against the copairing of
   representatives `f` and `g` has an execution `E`, whose class is the class-level composite
   (`ClassCategory.congruence_holds`), and `E ≃_c f` (#555's
   `ArrowQuotientUniversal.copairOf_beta`);
   likewise for `ι₂`. Uniqueness through actual cuts: for a representative `h`, the cuts of `ι₁` and
   `ι₂` against it have executions `E₁` and `E₂`, the class-level composites, whose copairing is
   `≃_c` to `h` (#555's `ArrowQuotientUniversal.copairOf_eta`).
No `HMGU`. -/
theorem coproducts_holds : coproducts := by
  intro hcl hl hj
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue
  have hk := ArrowQuotientUniversal.copairings_at isValue_natValue
  have hkc := ArrowQuotientUniversal.copairCongr_at natOracle isValue_natValue
  refine ⟨fun A B C h => ⟨exists_cut_injArrow h false, exists_cut_injArrow h true⟩,
    fun B C Z _ p q => ⟨ArrowQuotientUniversal.copair hk hkc p q, ⟨?_, ?_⟩, fun h' h₁ h₂ => ?_⟩⟩
  · refine Quotient.inductionOn₂ p q (motive := fun p q =>
      ClassCategory.comp hcl (ArrowQuotientUniversal.inl hj B C)
        (ArrowQuotientUniversal.copair hk hkc p q) = p) fun f g => ?_
    obtain ⟨E, hE⟩ := exists_cut_injArrow (ArrowQuotientUniversal.copairRep hk f g) false
    have hβ := ArrowQuotientUniversal.copairOf_beta natOracle isValue_natValue hA f.2 g.2
      (copairOf_copairing (rootSite 0) f.1 g.1)
    show ClassCategory.comp hcl (ArrowQuotientHom.ofRep ⟨injArrow false, (hj B C).1⟩)
      (ArrowQuotientHom.ofRep (ArrowQuotientUniversal.copairRep hk f g)) = ArrowQuotientHom.ofRep f
    rw [congruence_holds hcl B (.sum B C) Z ⟨injArrow false, (hj B C).1⟩ _ E hE]
    exact ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr (hβ.1 E hE)
  · refine Quotient.inductionOn₂ p q (motive := fun p q =>
      ClassCategory.comp hcl (ArrowQuotientUniversal.inr hj B C)
        (ArrowQuotientUniversal.copair hk hkc p q) = q) fun f g => ?_
    obtain ⟨E, hE⟩ := exists_cut_injArrow (ArrowQuotientUniversal.copairRep hk f g) true
    have hβ := ArrowQuotientUniversal.copairOf_beta natOracle isValue_natValue hA f.2 g.2
      (copairOf_copairing (rootSite 0) f.1 g.1)
    show ClassCategory.comp hcl (ArrowQuotientHom.ofRep ⟨injArrow true, (hj B C).2⟩)
      (ArrowQuotientHom.ofRep (ArrowQuotientUniversal.copairRep hk f g)) = ArrowQuotientHom.ofRep g
    rw [congruence_holds hcl C (.sum B C) Z ⟨injArrow true, (hj B C).2⟩ _ E hE]
    exact ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr (hβ.2 E hE)
  · refine Quotient.inductionOn h' (motive := fun h' : ArrowQuotientHom (.sum B C) Z =>
      ClassCategory.comp hcl (ArrowQuotientUniversal.inl hj B C) h' = p →
      ClassCategory.comp hcl (ArrowQuotientUniversal.inr hj B C) h' = q →
        h' = ArrowQuotientUniversal.copair hk hkc p q) (fun h₀ h₁ h₂ => ?_) h₁ h₂
    obtain ⟨E₁, hE₁⟩ := exists_cut_injArrow h₀ false
    obtain ⟨E₂, hE₂⟩ := exists_cut_injArrow h₀ true
    have e₁ := congruence_holds hcl B (.sum B C) Z ⟨injArrow false, (hj B C).1⟩ h₀ E₁ hE₁
    have e₂ := congruence_holds hcl C (.sum B C) Z ⟨injArrow true, (hj B C).2⟩ h₀ E₂ hE₂
    rw [← h₁, ← h₂]
    show ArrowQuotientHom.ofRep h₀ = ArrowQuotientUniversal.copair hk hkc
      (ClassCategory.comp hcl (ArrowQuotientHom.ofRep ⟨injArrow false, (hj B C).1⟩)
        (ArrowQuotientHom.ofRep h₀))
      (ClassCategory.comp hcl (ArrowQuotientHom.ofRep ⟨injArrow true, (hj B C).2⟩)
        (ArrowQuotientHom.ofRep h₀))
    rw [e₁, e₂]
    exact (Quotient.sound (ArrowQuotientUniversal.copairOf_eta natOracle isValue_natValue hA h₀.2
      hE₁ hE₂ (copairOf_copairing (rootSite 0) E₁ E₂))).symm

/-! ## After items 1 and 2: #558's no-retraction results in the bundle, with no `HMGU` -/

/-- **`ClassCategory.noRetraction`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N;
the review of #558, c7391521504, item 4): a retraction `r` of `θ` in the bundle,
`ClassCategory.comp hcl θ r = 1_τ`, makes the relational composite of `θ`'s relation then `r`'s
the diagonal of the closed values of `τ` (#558's `PMCuts.classCompositionNat`, the class-level
composite's relation; `NatHom.rel_id`, the identity's), which #558's
`PMCuts.generatedEmbeddingNoRetractionRelations_holds` refutes, on relations, with no `HMGU`. The
original's proof with the class-level composite for `NatHom.comp hMGU`. -/
theorem noRetraction_holds : noRetraction := by
  intro hcl hl τ hτ A θ ⟨r, hr⟩
  have hr' : ClassCategory.comp hcl θ r = NatHom.id τ := hr
  have hrel := (PMCuts.classCompositionNat_holds.2 hcl).1 τ (liftGenSort natSignature A) τ θ r
  exact PMCuts.generatedEmbeddingNoRetractionRelations_holds τ hτ A θ r fun x z =>
    (hrel x z).symm.trans
      ((Iff.of_eq (congrArg (fun p => NatHom.rel p x z) hr')).trans (NatHom.rel_id τ x z))

/-- **`ClassCategory.notRetract`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N;
the review of #558, c7391521504, item 4): `r ∘ s = 1_N` through a lift would be a retraction of `s`,
against `ClassCategory.noRetraction_holds` at `N`, a base sort; through an object isomorphic to a
lift, `(r ∘ θ) ∘ (θ' ∘ s) = 1_N` is one through the lift (#558's `PMCuts.retraction_through_iso`,
in any category data, here the bundle). The original's proof, in the bundle. No `HMGU`. -/
theorem notRetract_holds : notRetract := by
  intro hcl hl
  have h₁ : ∀ (x : CaseSort genSignature.Base)
      (s : (categoryOf hcl hl).Hom sortNat (liftGenSort natSignature x))
      (r : (categoryOf hcl hl).Hom (liftGenSort natSignature x) sortNat),
      (categoryOf hcl hl).comp r s ≠ (categoryOf hcl hl).id sortNat :=
    fun x s r hrs => noRetraction_holds hcl hl sortNat rfl x s ⟨r, hrs⟩
  exact ⟨h₁, fun Y x θ ⟨θ', hθθ', _⟩ s r hrs =>
    h₁ x _ _ (PMCuts.retraction_through_iso (categoryOf hcl hl) hθθ' hrs)⟩

end ClassCategory

end TranscendentalSyntax.MLL.CaseTyped.Naturals
