import Experiments.CaseTyped.Naturals.ClassCategory
import Experiments.CaseTyped.Naturals.PMCutsProofs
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

**Source contract.** `CaseTyped.Naturals.ClassCategory`'s, whose statements these are the proofs
of: the review of #555 (6176968952), item 6 (b); the reviews of #542 (6171532939, item 8 (iv)),
#538 (6169801694, item 7) and #551 (6175459804, item 6); and the files and lines it cites.

**What is not claimed.** What the specification does not claim: not the owner's hypothesis
`arrowQuotientExecutionsAt` at N with no `HMGU`, no pairing execution of every two representatives
with no `HMGU`, no exponentials, distributivity or recursion, nothing about dependent or higher
types, identity types or univalence, and no closure of C3 or B1.5.

**Choices made here.**
- *The laws go through the relation of a class*, the route the brief sets to check first: it holds,
  with no closure argument. Composition stays execution: the relation is what Result S reads of the
  classes, never the definition of the composite.
- *One bundle* (the reviews of #558, its item 4: "Do not create a second permanent competing
  category API; consolidate at the owner once laws are proved", and of #559, its item 5: "Do not
  introduce a fourth category or repeat N proofs"): the specification's `ClassCategory.categoryOf`,
  whose hypotheses are proved here; no closed copy of it, no functor and no further wrapper.

**Choice.** `Classical.choice` is in every declaration here, by the axiom probe, except where
noted: the class-level composite chooses by `Classical.choose`, the pairing on the classes too, and
the proofs read Result S at N (D1-b), Lemma A and congruence at N, which use it.
`ClassCategory.isValue_of_rel` uses it only through `NatHom.rel`, Result S at N, and
`ClassCategory.exists_cut_projArrow` through the executions it states.

**Ledger** (plan §4). Scope: naturals. Generated here: `ClassCategory.laws_holds`,
`ClassCategory.congruence_holds`, `ClassCategory.id_comp`, `ClassCategory.comp_id` and
`ClassCategory.assoc` (G3.PM, given S0.*, S1.wire and S3.N); `ClassCategory.comparison_holds`
(G3.PM, given S0.*, S1.wire, L.hMGU and S3.N); `ClassCategory.pairLaws_holds`,
`ClassCategory.products_holds` and `ClassCategory.exists_cut_projArrow` (G3.PM, given S0.*,
S1.syntax, S1.wire and S3.N); `ClassCategory.productComparison_holds` (G3.PM, given S0.*,
S1.syntax, S1.wire, L.hMGU and S3.N). Support, proved: `ClassCategory.isValue_of_rel` (S0.pres);
`ClassCategory.linearGuards_projArrow` (S0.exec). The targets `ClassCategory.laws`,
`ClassCategory.congruence`, `ClassCategory.comparison`, `ClassCategory.pairLaws`,
`ClassCategory.products` and `ClassCategory.productComparison` are proved here. Supplied here:
nothing.

**Imports.** `CaseTyped.Naturals.ClassCategory`, for the statements;
`CaseTyped.Naturals.PMCutsProofs`, for #558's theorems (`PMCuts.classExecutionsNat_holds`,
`PMCuts.classComposition_holds`, `PMCuts.classCompositionNat_holds`,
`PMCuts.linearCutExecutions_holds`); `CaseTyped.ArrowQuotientUniversalProofs`, for #555's lemmas
(`ArrowQuotientUniversal.isValue_of_rel`, `caseArrow_projArrow`, `pair_ofRep`, `pairing_beta`,
`pairing_caseArrow`, `pairRel_unique`, `pairingClosure_at`, `jointRefinement_caseArrow`), and
through it `twoRayStar_rayRef` (`CaseTyped.HubChains`). No calibration module.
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

end ClassCategory

end TranscendentalSyntax.MLL.CaseTyped.Naturals
