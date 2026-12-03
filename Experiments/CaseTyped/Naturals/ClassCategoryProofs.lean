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

**Choice.** `Classical.choice` is in every declaration here: the class-level composite chooses by
`Classical.choose`, and the proofs read Result S at N (D1-b), Lemma A and congruence at N, which use
it. `ClassCategory.isValue_of_rel` uses it only through `NatHom.rel`, Result S at N.

**Ledger** (plan §4). Scope: naturals. Generated here: `ClassCategory.laws_holds`,
`ClassCategory.congruence_holds`, `ClassCategory.id_comp`, `ClassCategory.comp_id` and
`ClassCategory.assoc` (G3.PM, given S0.*, S1.wire and S3.N); `ClassCategory.comparison_holds`
(G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). Support, proved: `ClassCategory.isValue_of_rel`
(S0.pres). The targets `ClassCategory.laws`, `ClassCategory.congruence` and
`ClassCategory.comparison` are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.ClassCategory`, for the statements;
`CaseTyped.Naturals.PMCutsProofs`, for #558's theorems (`PMCuts.classExecutionsNat_holds`,
`PMCuts.classComposition_holds`, `PMCuts.classCompositionNat_holds`);
`CaseTyped.ArrowQuotientUniversalProofs`, for #555's `ArrowQuotientUniversal.isValue_of_rel`. No
calibration module.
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

end ClassCategory

end TranscendentalSyntax.MLL.CaseTyped.Naturals
