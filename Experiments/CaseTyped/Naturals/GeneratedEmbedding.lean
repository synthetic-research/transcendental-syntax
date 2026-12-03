import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.GeneratedEmbedding
import Experiments.CaseTyped.Naturals.GeneratedEmbeddingTargets

/-!
# R_c⁺ with N: the embedding of the generated types' category of case-defined arrows, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three targets of
`CaseTyped.Naturals.GeneratedEmbeddingTargets`, each in full, and bundles them: the category of
case-defined arrows between generated types up to `≃_c` is embedded, fully and faithfully, in the
category at N, and in the quotient owner's category at any sort signature, as the reviews of #525
and #531 ask (6164060826, item 7; 6165264900, item 8: "P1 fully faithful embedding of the finite
generated subcategory (transport typed terms, arrows, EquivC and actual composition; no new value
enumeration at N)").

**What it proves at N.**
- *The embedding at N, for the two existing categories*
  (`arrowQuotientGeneratedEmbedding_holds`), and bundled (`arrowQuotientGeneratedTransfer`): a
  `LocalisedStellar.FullyFaithfulTransfer` from #498's `caseArrowCategory hMGU` to #531's
  `natCaseArrowCategory hMGU`, indexed by the generated types, the identity on the first's
  objects and `liftGenSort natSignature` on the second's. It is the owner's bundle at N's sort
  oracle, code and values (`arrowQuotientGeneratedTransfer_eq`, by `rfl`).

**The generic embedding, and its old names here.** Its proofs over every sort signature are the
base's since the helpers' consolidation (the review of #548, 6173764333, item 6; the review of
#542, 6171532939, item 7: "then the generic embedding spec/proofs can live below both instances"):
`CaseTyped.GeneratedEmbedding` proves them, with the same text and the same names in the base
namespace. This module keeps each old name at its type, as a thin wrapper of the base declaration
of the same name:
- *on terms and representatives, over every sort signature*: `arrowQuotientLocation_liftGen`,
  `arrowQuotientLiftArrows_at`, `arrowQuotientLiftEquivC_at`,
  `arrowQuotientArrowRel_liftGenLocation_iff`, `arrowQuotientRel_liftGen_iff`,
  `arrowQuotientLiftGenSort_injective` and the target `arrowQuotientLiftConservative_holds`;
- *on classes, between the owner's instances*: `arrowQuotientLift_ofRep`,
  `arrowQuotientLift_injective`, `arrowQuotientLift_surjective`, `arrowQuotientLift_id`,
  `arrowQuotientLift_comp`, `arrowQuotientLift_rel` and the target
  `arrowQuotientLiftClasses_holds`;
- *the embedding, bundled at the owner*: `arrowQuotientLiftTransferOf` and
  `arrowQuotientLiftTransfer`.

**What it is, and what it is not.** Full and faithful on the generated types: a bijection of
classes on each hom-type between two lifted sorts, the identity on the underlying constellations,
keeping identities and composition. Injective on objects, onto the sorts in which no base sort
occurs (`unliftGenSort`, in `CaseTyped.Naturals.Conservativity`): this is the reading here of
"M_c^gen is the full subcategory of M_c^N on the finite types" (IK report l. 445), with a
bijection of classes where the report has one hom-set. It says nothing about the arrows from or
to `N`, or between any sorts in which a base sort occurs. No equivalence of categories is stated;
that the embedding is not essentially surjective is `CaseTyped.Naturals.GeneratedEmbeddingImage`'s
(`generatedEmbeddingNotEssentiallySurjective_holds`).

**Source contract.** `CaseTyped.Naturals.GeneratedEmbeddingTargets`', whose statements these are
the proofs of: IK's report, §1.9, ll. 443–445, and ll. 112–113; VIK's report, l. 40 and §1.8,
ll. 230–231; the reviews of #525 (6164060826, item 7) and of #531 (6165264900, item 8). The proofs
are the bundle of the base's conservativity over every sort signature
(`CaseTyped.GeneratedLiftProofs`), whose header says how the Lean proof departs from the sources'
argument.

**What is not claimed.**
- *Anything about arrows from or to `N`*, an equivalence of categories, or an inverse functor.
- *A new enumeration of the values at N*: no carrier is listed, and no value type is built.
- *Products, a terminal object or coproducts*, at N or at the owner, or that the embedding keeps
  them: `LocalisedStellar.FullyFaithfulTransfer`'s theorems carry isomorphisms, and pullbacks and
  products with the indexed objects as the only test objects. So they do not show that a product
  of generated types stays a product against the sorts in which a base sort occurs; and none is
  instantiated here.
- *Anything about PM beyond #531 and #538*, a natural-number object, recursion, or anything about
  dependent or higher types or univalence.
- *That composites exist with no `HMGU`*: `arrowQuotientLift_comp` takes the existence of
  composites on both sides as hypotheses, and the bundles take `HMGU`.

**Choices made here.**
- *The embedding at N reads the two existing categories through their existing laws*
  (`composite_arrowTyping`, `composite_congr_arrowTyping`, `composite_natTyping`,
  `composite_congr_natTyping`), which are the owner's statements at the two signatures.
- *The old names stay, as wrappers*, as the switch-over kept the old names of the category at N.
  Removing them is an API decision gated on its own (the review of #548, 6173764333, item 3).

**Choice.** No `Classical.choice`: `arrowQuotientLocation_liftGen`, `arrowQuotientLiftArrows_at`,
`arrowQuotientLiftEquivC_at`, `arrowQuotientArrowRel_liftGenLocation_iff`,
`arrowQuotientRel_liftGen_iff`, `arrowQuotientLiftGenSort_injective`,
`arrowQuotientLiftConservative_holds`, `arrowQuotientLift_ofRep`, `arrowQuotientLift_injective`,
`arrowQuotientLift_surjective`, `arrowQuotientLift_id` and `arrowQuotientLift_rel`. The others,
`arrowQuotientLift_comp`, `arrowQuotientLiftClasses_holds`, `arrowQuotientGeneratedEmbedding_holds`
and the three bundles, with `arrowQuotientGeneratedTransfer_eq`, use it, through
`CompositeExecution` and the chosen composite.

**Ledger** (plan §4). Scope: naturals. Generated here: `arrowQuotientLiftArrows_at`,
`arrowQuotientLiftEquivC_at`, `arrowQuotientRel_liftGen_iff`,
`arrowQuotientLiftConservative_holds`, `arrowQuotientLift_injective`,
`arrowQuotientLift_surjective`, `arrowQuotientLift_id` and `arrowQuotientLift_rel` (G3.PM, given
S0.*); `arrowQuotientLift_comp` and `arrowQuotientLiftClasses_holds` (G3.PM, given S0.*, S1.wire
and L.hMGU); `arrowQuotientGeneratedEmbedding_holds` (G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N). Support, proved: `arrowQuotientLocation_liftGen` and `arrowQuotientLiftGenSort_injective`
(G3.IC); `arrowQuotientArrowRel_liftGenLocation_iff` and `arrowQuotientLift_ofRep` (G3.PM);
`arrowQuotientGeneratedTransfer_eq` (G3.PM, given L.hMGU). Support, data:
`arrowQuotientLiftTransferOf` and `arrowQuotientLiftTransfer` (G3.PM, given S0.*, S1.wire and
L.hMGU) and `arrowQuotientGeneratedTransfer` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). Each
row is unchanged; the base declarations of the same names have rows of their own. The three
targets of `CaseTyped.Naturals.GeneratedEmbeddingTargets` are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.GeneratedEmbeddingTargets`, for the statements and the map's old
names, and through it `CaseTyped.ArrowCategory` and `CaseTyped.Naturals.Category` (the two
categories and their laws). `CaseTyped.GeneratedEmbedding`, for the base's proofs, which the old
names here wrap. `CaseTyped.ArrowQuotientProofs`, for
`arrowQuotientExecutions_at` and `arrowQuotientCategory`. Through `CaseTyped.Naturals.Category`,
`CaseTyped.Naturals.Instances` (`natOracle`, `SortCode.nat`) and
`CaseTyped.Naturals.InternalCompletenessAt` (`isValue_natValue`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## On terms and representatives -/

section Representatives

variable {S : SortSignature}

/-- **The location of `⊢ A^⊥, B` between two lifted sorts is the lifted location** (support;
ledger G3.IC). An equality of locations. The base's `CaseTyped.arrowQuotientLocation_liftGen`,
under its old name. No choice. -/
theorem arrowQuotientLocation_liftGen (A B : CaseSort genSignature.Base) :
    arrowLocation (arrowQuotientTyping (liftGenSort S A) (liftGenSort S B)) 0 1 =
      liftGenLocation S (arrowLocation (arrowQuotientTyping A B) 0 1) :=
  CaseTyped.arrowQuotientLocation_liftGen A B

/-- **The case-defined arrows between two lifted sorts are those between the generated types, over
every sort signature** (generated; ledger G3.PM, given S0.*; IK report l. 445, "the same
hom-sets"). The same constellations: an iff. The base's `CaseTyped.arrowQuotientLiftArrows_at`,
under its old name. No choice. -/
theorem arrowQuotientLiftArrows_at (S : SortSignature) : arrowQuotientLiftArrowsAt S :=
  CaseTyped.arrowQuotientLiftArrows_at S

/-- **`≃_c` between two lifted sorts is `≃_c` between the generated types, over every sort
signature** (generated; ledger G3.PM, given S0.*; IK report l. 445, "the same … ≃_c"). Kept and
reflected: an iff. The base's `CaseTyped.arrowQuotientLiftEquivC_at`, under its old name. No
choice. -/
theorem arrowQuotientLiftEquivC_at (S : SortSignature) : arrowQuotientLiftEquivCAt S :=
  CaseTyped.arrowQuotientLiftEquivC_at S

/-- **The relation of a constellation at a lifted location is its relation at the location**
(support; ledger G3.PM): an equality of relations between closed terms, at any location of
generated types and any two sites. The base's
`CaseTyped.arrowQuotientArrowRel_liftGenLocation_iff`, under its old name. No choice. -/
theorem arrowQuotientArrowRel_liftGenLocation_iff {L : Location genSignature} {i o : StableSite}
    {Φ : RawConstellation signature} {x y : Term signature} :
    ArrowRel S (liftGenLocation S L) i o Φ x y ↔ ArrowRel genSignature L i o Φ x y :=
  CaseTyped.arrowQuotientArrowRel_liftGenLocation_iff

/-- **A constellation has one relation between two lifted sorts and between the generated types,
over every sort signature** (generated; ledger G3.PM, given S0.*). An equality of relations between
closed terms. The base's `CaseTyped.arrowQuotientRel_liftGen_iff`, under its old name. No
choice. -/
theorem arrowQuotientRel_liftGen_iff (A B : CaseSort genSignature.Base)
    (f : RawConstellation signature) (x y : Term signature) :
    arrowQuotientRel (liftGenSort S A) (liftGenSort S B) f x y ↔ arrowQuotientRel A B f x y :=
  CaseTyped.arrowQuotientRel_liftGen_iff A B f x y

/-- **The lift of the generated types into a sort signature is injective** (support; ledger
G3.IC). An equality of generated types. The base's `CaseTyped.arrowQuotientLiftGenSort_injective`,
under its old name. No choice. -/
theorem arrowQuotientLiftGenSort_injective {A B : CaseSort genSignature.Base}
    (h : liftGenSort S A = liftGenSort S B) : A = B :=
  CaseTyped.arrowQuotientLiftGenSort_injective h

end Representatives

/-- **`arrowQuotientLiftConservative`, proved** (generated; ledger G3.PM, given S0.*; IK report
§1.9, ll. 443–445; the review of #531, 6165264900, item 8): over every sort signature, the values,
the arrows, `≃_c` and the relations are kept and reflected, and the lift is injective. The base's
`CaseTyped.arrowQuotientLiftConservative_holds`, under its old name. No choice, and no value is
enumerated. -/
theorem arrowQuotientLiftConservative_holds : arrowQuotientLiftConservative :=
  CaseTyped.arrowQuotientLiftConservative_holds

/-! ## On classes, between the owner's instances -/

section Classes

variable {S : SortSignature} (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S)
  {A B C : CaseSort genSignature.Base}

/-- **The class of a representative goes to the class of the same constellation** (support;
ledger G3.PM): by definition. An equality of classes. The base's
`CaseTyped.arrowQuotientLift_ofRep`, under its old name. No choice. -/
theorem arrowQuotientLift_ofRep (f : ArrowQuotientRep A B) :
    arrowQuotientLift ha he (ArrowQuotientHom.ofRep f) =
      ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha f) :=
  CaseTyped.arrowQuotientLift_ofRep ha he f

/-- **Faithful: the embedding is injective on each hom-type** (generated; ledger G3.PM, given
S0.*). The base's `CaseTyped.arrowQuotientLift_injective`, under its old name. No choice. -/
theorem arrowQuotientLift_injective :
    Function.Injective (arrowQuotientLift ha he : ArrowQuotientHom A B → _) :=
  CaseTyped.arrowQuotientLift_injective ha he

/-- **Full on the generated types: the embedding is surjective onto the classes between two
lifted sorts** (generated; ledger G3.PM, given S0.*). Onto the classes between lifted sorts only:
nothing is said of the other hom-types. The base's `CaseTyped.arrowQuotientLift_surjective`, under
its old name. No choice. -/
theorem arrowQuotientLift_surjective :
    Function.Surjective (arrowQuotientLift ha he : ArrowQuotientHom A B → _) :=
  CaseTyped.arrowQuotientLift_surjective ha he

/-- **The embedding keeps identities** (generated; ledger G3.PM, given S0.*): the identity class
at `A` goes to the identity class at `liftGenSort S A`, at every proof of the two statements that
the identities read. An equality of classes. The base's `CaseTyped.arrowQuotientLift_id`, under its
old name. No choice. -/
theorem arrowQuotientLift_id (hι : arrowQuotientIdentityAt genSignature)
    (hι' : arrowQuotientIdentityAt S) (A : CaseSort genSignature.Base) :
    arrowQuotientLift ha he (ArrowQuotientHom.id hι A) =
      ArrowQuotientHom.id hι' (liftGenSort S A) :=
  CaseTyped.arrowQuotientLift_id ha he hι hι' A

/-- **The embedding keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire and L.hMGU;
IK report l. 445, "the same … composition"): the composite of two classes at the generated types
goes to the composite of their images at `S`, at every proof of the statements that the two
compositions read. An equality of classes. The existence of composites is a hypothesis on both
sides, which `HMGU` gives. The base's `CaseTyped.arrowQuotientLift_comp`, under its old name. -/
theorem arrowQuotientLift_comp (hex : arrowQuotientExecutionsAt genSignature)
    (hA : arrowQuotientLemmaAAt genSignature) (hc : arrowQuotientCongrAt genSignature)
    (hex' : arrowQuotientExecutionsAt S) (hA' : arrowQuotientLemmaAAt S)
    (hc' : arrowQuotientCongrAt S) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C) :
    arrowQuotientLift ha he (ArrowQuotientHom.comp hex hA hc p q) =
      ArrowQuotientHom.comp hex' hA' hc' (arrowQuotientLift ha he p)
        (arrowQuotientLift ha he q) :=
  CaseTyped.arrowQuotientLift_comp ha he hex hA hc hex' hA' hc' p q

/-- **The embedding keeps the relation of a class** (generated; ledger G3.PM, given S0.*): a
class and its image have one relation, at every proof of Result S on the two sides. An equality of
relations between closed terms. The base's `CaseTyped.arrowQuotientLift_rel`, under its old name.
No choice. -/
theorem arrowQuotientLift_rel (hs : arrowQuotientSeparationAt genSignature)
    (hs' : arrowQuotientSeparationAt S) (p : ArrowQuotientHom A B) :
    ArrowQuotientHom.rel hs' (arrowQuotientLift ha he p) = ArrowQuotientHom.rel hs p :=
  CaseTyped.arrowQuotientLift_rel ha he hs hs' p

end Classes

/-- **`arrowQuotientLiftClasses`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and
L.hMGU; IK report l. 445): over every sort signature and every proof of the two statements that
the map reads, the map is a bijection of classes on each hom-type with the same actual composites,
keeping identities, composition and the relation of a class. The base's
`CaseTyped.arrowQuotientLiftClasses_holds`, under its old name. -/
theorem arrowQuotientLiftClasses_holds : arrowQuotientLiftClasses :=
  CaseTyped.arrowQuotientLiftClasses_holds

/-! ## The embedding, bundled -/

/-- **The embedding of the owner's category at the generated types in its category at `S`, as a
fully faithful functor, at every proof of the two categories' hypotheses** (support; ledger G3.PM,
given S0.*, S1.wire and L.hMGU): a `LocalisedStellar.FullyFaithfulTransfer` between the two
`arrowQuotientCategoryOf`, indexed by the generated types. Not an equivalence: its objects at `S`
are the lifted types only. The base's `CaseTyped.arrowQuotientLiftTransferOf`, under its old
name. -/
def arrowQuotientLiftTransferOf {S : SortSignature} (ha : arrowQuotientLiftArrowsAt S)
    (he : arrowQuotientLiftEquivCAt S) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hι' : arrowQuotientIdentityAt S) (hex' : arrowQuotientExecutionsAt S)
    (hA' : arrowQuotientLemmaAAt S) (hc' : arrowQuotientCongrAt S)
    (hl' : arrowQuotientClassLawsAt hι' hex' hA' hc') :
    LocalisedStellar.FullyFaithfulTransfer (arrowQuotientCategoryOf hι hex hA hc hl)
      (arrowQuotientCategoryOf hι' hex' hA' hc' hl') :=
  CaseTyped.arrowQuotientLiftTransferOf ha he hι hex hA hc hl hι' hex' hA' hc' hl'

/-- **The embedding of the owner's category at the generated types in its category at a sort
signature with a sort oracle, a code of its sorts and a closed value of each sort, with principal
unifiers** (support; ledger G3.PM, given S0.*, S1.wire and L.hMGU): between
`arrowQuotientCategory` at `SortOracle.gen`, `SortCode.gen` and `isValue_genValue`, which is #498's
`caseArrowCategory hMGU`, and `arrowQuotientCategory O K hd hMGU`; `HMGU` is the existence of
composites on both sides. The base's `CaseTyped.arrowQuotientLiftTransfer`, under its old name. -/
noncomputable def arrowQuotientLiftTransfer {S : SortSignature} (O : SortOracle S)
    (K : SortCode S) {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s))
    (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer
      (arrowQuotientCategory SortOracle.gen SortCode.gen isValue_genValue hMGU)
      (arrowQuotientCategory O K hd hMGU) :=
  CaseTyped.arrowQuotientLiftTransfer O K hd hMGU

/-- **`arrowQuotientGeneratedEmbedding`, proved** (generated; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; IK report §1.9, l. 445; the review of #531, 6165264900, item 8): the map
`CaseHom A B → NatHom (liftGenSort natSignature A) (liftGenSort natSignature B)` is injective and
surjective (`arrowQuotientLift_injective`, `arrowQuotientLift_surjective`); it sends the class of a
constellation to the class of the same constellation; it keeps identities, by definition; and
under `HMGU` it keeps composition (`arrowQuotientLift_comp`, at the existence of composites that
`HMGU` gives, and at the two categories' own Lemma A and congruence, `composite_arrowTyping`,
`composite_congr_arrowTyping`, `composite_natTyping` and `composite_congr_natTyping`). `CaseHom`
and `NatHom` are the owner's hom-types, and `CaseHom.comp hMGU` and `NatHom.comp hMGU` its
compositions, by definition. `HMGU` enters the last clause only. -/
theorem arrowQuotientGeneratedEmbedding_holds : arrowQuotientGeneratedEmbedding :=
  fun ha he => ⟨fun _ _ => ⟨arrowQuotientLift_injective ha he,
      arrowQuotientLift_surjective ha he⟩,
    fun _ _ _ _ h => congrArg NatHom.ofRep (Subtype.ext h.symm),
    fun _ => rfl,
    fun hMGU _ _ _ p q => arrowQuotientLift_comp ha he (arrowQuotientExecutions_at hMGU)
      (fun _ _ _ f g _ hE => composite_arrowTyping f.2 g.2 hE)
      (fun _ _ _ f f' g g' hff hgg _ _ hE hE' =>
        composite_congr_arrowTyping f.2 f'.2 g.2 g'.2 hff hgg hE hE')
      (arrowQuotientExecutions_at hMGU)
      (fun _ _ _ f g _ hE => composite_natTyping f.2 g.2 hE)
      (fun _ _ _ f f' g g' hff hgg _ _ hE hE' =>
        composite_congr_natTyping f.2 f'.2 g.2 g'.2 hff hgg hE hE') p q⟩

/-- **The embedding of #498's category of case-defined arrows between generated types in #531's
category at N, bundled as a fully faithful functor** (support; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; IK report §1.9, l. 445: "M_c^gen is the full subcategory of M_c^N on the finite
types, with the same hom-sets, ≃_c and composition"; the review of #531, 6165264900, item 8): a
`LocalisedStellar.FullyFaithfulTransfer` from `caseArrowCategory hMGU` to
`natCaseArrowCategory hMGU`. Its indices are the generated types; on the objects of the first it
is the identity, and on those of the second `liftGenSort natSignature`, which is injective
(`arrowQuotientLiftGenSort_injective`); on arrows it is `arrowQuotientLift`, a class to the class
of the same constellation: injective, surjective onto the classes between lifted types, keeping
composition and identities (`arrowQuotientGeneratedEmbedding_holds`). `HMGU` is the parameter of
both categories' composition. Full and faithful on the generated types: nothing about the arrows
from or to `N`, and no equivalence of categories. With it `FullyFaithfulTransfer`'s theorems carry
isomorphisms, and pullbacks and products with the lifted generated types as the only test objects:
universality against every object of the category at N does not follow from them. None is
instantiated here. -/
def arrowQuotientGeneratedTransfer (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer (caseArrowCategory hMGU)
      (natCaseArrowCategory hMGU) where
  I := CaseSort genSignature.Base
  a := fun A => A
  b := liftGenSort natSignature
  F := fun _ _ p => arrowQuotientLift (arrowQuotientLiftArrows_at natSignature)
    (arrowQuotientLiftEquivC_at natSignature) p
  inj := fun _ _ => (arrowQuotientGeneratedEmbedding_holds _ _).1 _ _ |>.1
  surj := fun _ _ => (arrowQuotientGeneratedEmbedding_holds _ _).1 _ _ |>.2
  map_comp := fun _ _ _ g f => (arrowQuotientGeneratedEmbedding_holds _ _).2.2.2 hMGU _ _ _ f g
  map_id := fun A => (arrowQuotientGeneratedEmbedding_holds _ _).2.2.1 A

/-- **The embedding at N is the owner's, at N's sort oracle, code and values** (support; ledger
G3.PM, given L.hMGU): `arrowQuotientGeneratedTransfer hMGU`, between the two existing categories,
is `arrowQuotientLiftTransfer` between the owner's categories at `genSignature` and at
`natSignature`, the two pairs of categories being equal by definition
(`arrowQuotientCategory_gen`, `arrowQuotientCategory_nat`): an equality of the two records, by
`rfl`. -/
theorem arrowQuotientGeneratedTransfer_eq (hMGU : HMGU) :
    arrowQuotientGeneratedTransfer hMGU =
      arrowQuotientLiftTransfer natOracle SortCode.nat isValue_natValue hMGU :=
  rfl

end TranscendentalSyntax.MLL.CaseTyped.Naturals
