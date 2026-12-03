import Experiments.CaseTyped.ArrowQuotientNoInitial
import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.Naturals.PMCategory

/-!
# R_c⁺ with N: #531's category of case-defined arrows is the quotient owner's instance, by `rfl`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves that the bundled category of the
case-defined arrows of `M_c^N` (#531, `CaseTyped.Naturals.Category`: `NatHom`,
`natCaseArrowCategory`) is the instance at `natSignature` of the quotient owner over a sort
signature (`CaseTyped.ArrowQuotient`, `CaseTyped.ArrowQuotientProofs`), as the review of #531 asks
(6165264900, item 7: "Instantiate both old CaseHom and NatHom; preserve existing public
types/definitions where possible and test any proposed definitional compatibility, not merely
matching statement types"). **Every equality here is `rfl`.** With it, #538's comparison with PM
(`NatHom.toPMHom`, `natPMTransfer`) is read at the owner's instance, and #538's two statements on
initial objects are the owner's at N.

**After the switch-over** (the review of #542, 6171532939, item 3). These equalities were proved
while `CaseTyped.Naturals.Category` built its own quotient beside the owner. It is now defined
from the owner: its setoid, its hom-type, its operations, the relation of a class, its category
and its laws are the owner's declarations at `natSignature`, under their own names. So the
equalities on those hold by the definitions' own text, and those on `natArrowTyping`,
`NatArrowRep` and `natArrowRel`, which keep their own text in
`CaseTyped.Naturals.CategoryTargets`, still compare two texts. All of them stay, unchanged, as
the regression that the instance is definitional.

**What it proves.**
- *The hom-types, as equalities of types and of data*: `natArrowTyping` is the owner's fixed
  typing (`arrowQuotientTyping_nat`), `NatArrowRep` its type of representatives
  (`arrowQuotientRep_nat`), `natArrowRel` its `R_f` (`arrowQuotientRel_nat`), `natArrowSetoid` its
  setoid (`arrowQuotientSetoid_nat`), `NatHom` its hom-type (`arrowQuotientHom_nat`), and
  `NatHom.ofRep` its class map (`arrowQuotientOfRep_nat`).
- *The operations, at every proof of the statements that they read*: the identity representative
  and class (`arrowQuotientRepId_nat`, `arrowQuotientHomId_nat`); for every proof of `HMGU`, the
  chosen composite and the composition on the classes (`arrowQuotientRepComp_nat`,
  `arrowQuotientHomComp_nat`); and the relation of a class (`arrowQuotientHomRel_nat`).
- *The category, as an equality of the two `LocalisedStellar.CategoryData`*:
  `natCaseArrowCategory hMGU` is `arrowQuotientCategoryOf` at every proof of its hypotheses
  (`arrowQuotientCategoryOf_nat`), so it is `arrowQuotientCategory` at N's sort oracle, code and
  values (`arrowQuotientCategory_nat`).
- *The comparison with PM, at the owner's instance*: the map from the owner's classes at N to the
  homs of PM (`arrowQuotientToPMHom`, which is `NatHom.toPMHom`), a class to its relation
  (`arrowQuotientToPMHom_val`), with #538's four properties: it is injective and surjective on
  each hom-type (`arrowQuotientToPMHom_injective`, `arrowQuotientToPMHom_surjective`); some class
  has the relation `R` exactly when `R` is a function of PM (`arrowQuotientExistsRel_iff`); it
  keeps identities (`arrowQuotientToPMHom_id`); and it keeps composition
  (`arrowQuotientToPMHom_comp`), at every proof of the statements that the owner's composition
  reads, so under `HMGU`. Bundled: the transfer from the owner's category at N to `pmCategory`
  (`arrowQuotientPMTransfer`), which is `natPMTransfer` (`arrowQuotientPMTransfer_eq`).
- *No initial object*: #538's `NatHom.exists_ne_two` and `NatHom.no_initial` are the owner's
  theorems at N's sort oracle and values (`arrowQuotientExistsNeTwo_nat`,
  `arrowQuotientNoInitial_nat`).

**What the switch-over replaced, and where it is recorded.** `CaseTyped.Naturals.Category`'s
header has the account: of its 42 declarations, 37 are the owner's or the typing transport's
under their own names, each in a line or two (the six typing lemmas over a signature, the two at
the fixed typing, `natArrowTypingImmaterial_holds`, the laws at the fixed typing with the
identity's membership, Result S and the identity's relation, the setoid, the hom-type, the
operations, the relation of a class, the category and the eleven lemmas on representatives and
classes), and five are its own. `natArrowTyping`, `NatArrowRep` and `natArrowRel` stay in
`CaseTyped.Naturals.CategoryTargets`, the specification, and are the owner's by definition. Until
the switch-over this module held that list as a forecast, with an `example` for each replaced
theorem: its statement, copied, proved from the owner's declaration. Those are gone, since each
is now the proof of the theorem itself, in its own module.

What the owner does not give, and stays N's own: the specification `IsNatArrowCategory` and the
targets `natArrowCategory_holds`, `isNatArrowCategory_natCaseArrowCategory` and
`natArrowCategoryComparison_holds`, which are proved on the names that are now the owner's; and
the comparison with PM (`NatHom.isPMFunction_rel`, `NatHom.exists_rel_of_isPMFunction`,
`NatHom.toPMHom` and its properties, `natPMTransfer`), which is N's and reads the owner's
relation. `natConstArrowsApart` is already the instance of the base's
`CoproductContexts.constArrowsApart_at`. Still proved apart from the owner, in
`CaseTyped.Naturals.NoInitialObject`: `NatHom.exists_ne_two` and `NatHom.no_initial`, which
`arrowQuotientExistsNeTwo_nat` and `arrowQuotientNoInitial_nat` prove from it here; that is the
helpers' consolidation, the step after the switch-over.

**Source contract.** The review of #531 (6165264900), item 7, quoted above; #538's description
("It would replace `NatHom.exists_ne_two`, `NatHom.no_initial` and `natConstArrowsApart` by its
own form of `noInitialType_at`, and restate `NatHom.toPMHom` and `natPMTransfer` on its instance
at N with the same proofs"). The two sides are `CaseTyped.Naturals.Category` (#531, after the
review of #525) with `CaseTyped.Naturals.PMCategory` and `CaseTyped.Naturals.NoInitialObject`
(#538), and `CaseTyped.ArrowQuotient` with its proofs. No source is read here.

**What is not claimed.**
- *Anything about PM beyond #531 and #538*: the map and the transfer are theirs, read at the
  owner's types, with their proofs. The comparison is full onto PM and not full into sets
  (`not_isPMFunction_additionGraph`).
- *Products, a terminal object or coproducts at N*, a natural-number object, recursion, an
  equivalence of categories, or anything about dependent or higher types or univalence.
- *That `natArrowTyping`, `NatArrowRep` and `natArrowRel` are written as the owner's*: they are
  the owner's by definition, which `arrowQuotientTyping_nat`, `arrowQuotientRep_nat` and
  `arrowQuotientRel_nat` check, and stay written out in `CaseTyped.Naturals.CategoryTargets`, the
  specification. Every definition of `CaseTyped.Naturals.Category`'s bundled category is written
  as the owner's.
- *The embedding of the generated types' category*: `CaseTyped.Naturals.GeneratedEmbedding`'s.

**Choices made here.**
- *Equalities by `rfl`, not a bijection*, as at the generated types
  (`CaseTyped.ArrowQuotientGenerated`).
- *The map to PM is defined as `NatHom.toPMHom`, at the owner's type*, the two hom-types being one
  type; its value is the owner's relation of a class, at every proof of Result S
  (`arrowQuotientToPMHom_val`).
- *The clause on composites is stated at every proof of the owner's hypotheses*, of which the
  existence of composites under `HMGU` is one; `NatHom.toPMHom_comp` is its instance.
- *The `example`s of the switch-over are removed, and the `rfl` theorems kept*, as at the
  generated types (`CaseTyped.ArrowQuotientGenerated`): an `example` restated a theorem that is
  now proved by that very term in `CaseTyped.Naturals.Category`.

**Choice.** No `Classical.choice`: `arrowQuotientTyping_nat`, `arrowQuotientRep_nat`,
`arrowQuotientRel_nat`, `arrowQuotientSetoid_nat`, `arrowQuotientHom_nat` and
`arrowQuotientOfRep_nat`. The others use it: `arrowQuotientRepId_nat` and
`arrowQuotientHomId_nat` through `NatArrowRep.id` (the identity's membership, IC6), and
`arrowQuotientHomRel_nat` through `NatHom.rel` (D1-b), where the owner's identity and relation
take those statements as hypotheses and use none; the equalities on composition and the
categories through the chosen composite; the comparison with PM through `NatHom.toPMHom` (Lemma
L's Ramsey step, IC6); and the two theorems on initial objects through IC6 and D1-b.

**Ledger** (plan §4). Scope: naturals. Support, proved: `arrowQuotientTyping_nat` (S0.sequent);
`arrowQuotientRep_nat`, `arrowQuotientRel_nat`, `arrowQuotientSetoid_nat`, `arrowQuotientHom_nat`,
`arrowQuotientOfRep_nat`, `arrowQuotientRepId_nat`, `arrowQuotientHomId_nat`,
`arrowQuotientHomRel_nat` and `arrowQuotientToPMHom_val` (G3.PM); `arrowQuotientRepComp_nat` and
`arrowQuotientPMTransfer_eq` (G3.PM, given L.hMGU); `arrowQuotientHomComp_nat`,
`arrowQuotientCategoryOf_nat` and `arrowQuotientCategory_nat` (G3.PM, given S0.*, S1.wire, L.hMGU
and S3.N). Support, data: `arrowQuotientToPMHom` (G3.PM) and `arrowQuotientPMTransfer` (G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N). Generated here: `arrowQuotientToPMHom_injective`,
`arrowQuotientToPMHom_surjective`, `arrowQuotientExistsRel_iff` and `arrowQuotientToPMHom_id`
(G3.PM, given S0.* and S3.N); `arrowQuotientToPMHom_comp` (G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N); `arrowQuotientExistsNeTwo_nat` and `arrowQuotientNoInitial_nat` (G3.noinit, given S0.* and
S3.N). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.PMCategory`, for #538's comparison (`natPMTransfer`,
`pmCategory`, `NatHom.toPMHom_injective`, `NatHom.toPMHom_surjective`, `NatHom.exists_rel_iff`,
`NatHom.toPMHom_id`), and through it `CaseTyped.Naturals.Category` (#531's declarations),
`CaseTyped.Naturals.Instances` (`natOracle`, `SortCode.nat`) and
`CaseTyped.Naturals.InternalCompletenessAt` (`isValue_natValue`);
`CaseTyped.ArrowQuotientProofs`, for the owner's (`arrowQuotientCategory`,
`arrowQuotientSeparation_at`, `ArrowQuotientHom.rel_comp`), and through it
`CaseTyped.ArrowQuotient` (the owner's definitions); `CaseTyped.ArrowQuotientNoInitial`, for
`ArrowQuotientHom.exists_ne_two` and `ArrowQuotientHom.no_initial`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The hom-types, the operations and the category, by `rfl` -/

section Instance

variable {A B C : CaseSort natSignature.Base}

/-- **`natArrowTyping` is the owner's fixed typing at N** (support; ledger S0.sequent): an
equality of functions `Nat → Option (CaseSort natSignature.Base)`, by `rfl`. No choice. -/
theorem arrowQuotientTyping_nat (A B : CaseSort natSignature.Base) :
    arrowQuotientTyping A B = natArrowTyping A B :=
  rfl

/-- **`NatArrowRep` is the owner's type of representatives at N** (support; ledger G3.PM): an
equality of types, by `rfl`. No choice. -/
theorem arrowQuotientRep_nat (A B : CaseSort natSignature.Base) :
    ArrowQuotientRep A B = NatArrowRep A B :=
  rfl

/-- **`natArrowRel` is the owner's `R_f` at N** (support; ledger G3.PM): an equality of maps from
constellations to relations, by `rfl`. No choice. -/
theorem arrowQuotientRel_nat (A B : CaseSort natSignature.Base) :
    arrowQuotientRel A B = natArrowRel A B :=
  rfl

/-- **`natArrowSetoid` is the owner's setoid at N** (support; ledger G3.PM): an equality of two
setoids on one type, by `rfl`. No choice. -/
theorem arrowQuotientSetoid_nat (A B : CaseSort natSignature.Base) :
    arrowQuotientSetoid A B = natArrowSetoid A B :=
  rfl

/-- **`NatHom` is the owner's hom-type at N** (support; ledger G3.PM): an equality of types, by
`rfl`. No choice. -/
theorem arrowQuotientHom_nat (A B : CaseSort natSignature.Base) :
    ArrowQuotientHom A B = NatHom A B :=
  rfl

/-- **`NatHom.ofRep` is the owner's class map** (support; ledger G3.PM): an equality of classes,
by `rfl`. No choice. -/
theorem arrowQuotientOfRep_nat (f : NatArrowRep A B) :
    ArrowQuotientHom.ofRep f = NatHom.ofRep f :=
  rfl

/-- **`NatArrowRep.id` is the owner's identity representative** (support; ledger G3.PM), at every
proof of the statement that it reads: an equality of representatives, by `rfl`. -/
theorem arrowQuotientRepId_nat (hι : arrowQuotientIdentityAt natSignature)
    (A : CaseSort natSignature.Base) : ArrowQuotientRep.id hι A = NatArrowRep.id A :=
  rfl

/-- **`NatArrowRep.comp hMGU` is the owner's chosen composite** (support; ledger G3.PM, given
L.hMGU), at every proof of the statements that it reads and every proof of `HMGU`: an equality of
representatives, by `rfl`. Both sides are `Classical.choose` of one existence statement, whose
proof is immaterial. -/
theorem arrowQuotientRepComp_nat (hex : arrowQuotientExecutionsAt natSignature)
    (hA : arrowQuotientLemmaAAt natSignature) (hMGU : HMGU) (f : NatArrowRep A B)
    (g : NatArrowRep B C) : ArrowQuotientRep.comp hex hA f g = NatArrowRep.comp hMGU f g :=
  rfl

/-- **`NatHom.id` is the owner's identity class** (support; ledger G3.PM), at every proof of the
statement that it reads: an equality of classes, by `rfl`. -/
theorem arrowQuotientHomId_nat (hι : arrowQuotientIdentityAt natSignature)
    (A : CaseSort natSignature.Base) : ArrowQuotientHom.id hι A = NatHom.id A :=
  rfl

/-- **`NatHom.comp hMGU` is the owner's composition on the classes** (support; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N), at every proof of the statements that it reads and every proof of
`HMGU`: an equality of classes, by `rfl`. -/
theorem arrowQuotientHomComp_nat (hex : arrowQuotientExecutionsAt natSignature)
    (hA : arrowQuotientLemmaAAt natSignature) (hc : arrowQuotientCongrAt natSignature)
    (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) :
    ArrowQuotientHom.comp hex hA hc p q = NatHom.comp hMGU p q :=
  rfl

/-- **`NatHom.rel` is the owner's relation of a class** (support; ledger G3.PM), at every proof of
Result S: an equality of relations between closed terms, by `rfl`. -/
theorem arrowQuotientHomRel_nat (hs : arrowQuotientSeparationAt natSignature) (p : NatHom A B) :
    ArrowQuotientHom.rel hs p = NatHom.rel p :=
  rfl

/-- **`natCaseArrowCategory hMGU` is the owner's category at N** (support; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N), at every proof of its hypotheses: an equality of the two
`LocalisedStellar.CategoryData`, objects, hom-types, identities and composition, by `rfl`. -/
theorem arrowQuotientCategoryOf_nat (hι : arrowQuotientIdentityAt natSignature)
    (hex : arrowQuotientExecutionsAt natSignature) (hA : arrowQuotientLemmaAAt natSignature)
    (hc : arrowQuotientCongrAt natSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hMGU : HMGU) : arrowQuotientCategoryOf hι hex hA hc hl = natCaseArrowCategory hMGU :=
  rfl

/-- **`natCaseArrowCategory hMGU` is the owner's category at N's sort oracle, code and values**
(support; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N): an equality of the two
`LocalisedStellar.CategoryData`, by `rfl`. So #531's category is the instance of
`arrowQuotientCategory` at `natOracle`, `SortCode.nat` and `isValue_natValue`, by definition. -/
theorem arrowQuotientCategory_nat (hMGU : HMGU) :
    arrowQuotientCategory natOracle SortCode.nat isValue_natValue hMGU =
      natCaseArrowCategory hMGU :=
  rfl

end Instance

/-! ## The comparison with PM, at the owner's instance

#538's map `NatHom.toPMHom` and its transfer `natPMTransfer`, read at the owner's hom-types and
category at N: the same map, with the same proofs. Nothing about PM is added. -/

section PM

variable {A B C : CaseSort natSignature.Base}

/-- **The map from the owner's classes at N to the homs of PM** (support; ledger G3.PM; IK report
l. 299, `[f] ↦ f̄`): #538's `NatHom.toPMHom`, at the owner's hom-type, which is `NatHom` by
definition. A class goes to its relation, a function of PM. -/
def arrowQuotientToPMHom (p : ArrowQuotientHom A B) : PMHom A B :=
  NatHom.toPMHom p

/-- **It sends a class to the owner's relation of the class** (support; ledger G3.PM), at every
proof of Result S: an equality of relations, by `rfl`. -/
theorem arrowQuotientToPMHom_val (hs : arrowQuotientSeparationAt natSignature)
    (p : ArrowQuotientHom A B) : (arrowQuotientToPMHom p).1 = ArrowQuotientHom.rel hs p :=
  rfl

/-- **Faithful: the map is injective on each hom-type** (generated; ledger G3.PM, given S0.* and
S3.N; IK report l. 301, "faithful, by S"): #538's `NatHom.toPMHom_injective`, at the owner's
hom-type. -/
theorem arrowQuotientToPMHom_injective :
    Function.Injective (arrowQuotientToPMHom : ArrowQuotientHom A B → PMHom A B) :=
  NatHom.toPMHom_injective

/-- **Full onto PM: the map is surjective on each hom-type** (generated; ledger G3.PM, given S0.*
and S3.N; IK report l. 304, "PM ⊆ image"): #538's `NatHom.toPMHom_surjective`, at the owner's
hom-type. Onto the homs of PM, not onto the functions between the sets of values: addition's graph
is the relation of no class (`not_isPMFunction_additionGraph`). -/
theorem arrowQuotientToPMHom_surjective :
    Function.Surjective (arrowQuotientToPMHom : ArrowQuotientHom A B → PMHom A B) :=
  NatHom.toPMHom_surjective

/-- **Some class of the owner at N has the relation `R` exactly when `R` is a function of PM**
(generated; ledger G3.PM, given S0.* and S3.N; IK report l. 304, "Its image is PM"): #538's
`NatHom.exists_rel_iff`, with the owner's relation of a class, at every proof of Result S. -/
theorem arrowQuotientExistsRel_iff (hs : arrowQuotientSeparationAt natSignature)
    {R : Term signature → Term signature → Prop} :
    (∃ p : ArrowQuotientHom A B, ∀ x y, ArrowQuotientHom.rel hs p x y ↔ R x y) ↔
      IsPMFunction A B R :=
  NatHom.exists_rel_iff

/-- **The map keeps identities** (generated; ledger G3.PM, given S0.* and S3.N): the owner's
identity class at `A`, at every proof of the statement that it reads, goes to the identity of PM,
equality on the values of `A`. #538's `NatHom.toPMHom_id`. An equality of homs of PM, so of
relations. -/
theorem arrowQuotientToPMHom_id (hι : arrowQuotientIdentityAt natSignature)
    (A : CaseSort natSignature.Base) :
    arrowQuotientToPMHom (ArrowQuotientHom.id hι A) = PMHom.id pmIdentity_holds A :=
  NatHom.toPMHom_id A

/-- **The map keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
IK report l. 300, "a functor, by A4"): the owner's composite of two classes by execution, at every
proof of the statements that it reads, goes to the composite of their images in PM, relational
composition, by the owner's `ArrowQuotientHom.rel_comp`. Under `HMGU`, which gives the existence
of composites, it is #538's `NatHom.toPMHom_comp`. The composition of PM takes no hypothesis. An
equality of homs of PM, so of relations. -/
theorem arrowQuotientToPMHom_comp (hex : arrowQuotientExecutionsAt natSignature)
    (hA : arrowQuotientLemmaAAt natSignature) (hc : arrowQuotientCongrAt natSignature)
    (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C) :
    arrowQuotientToPMHom (ArrowQuotientHom.comp hex hA hc p q) =
      PMHom.comp pmComposition_holds (arrowQuotientToPMHom p) (arrowQuotientToPMHom q) :=
  Subtype.ext (funext fun x => funext fun z => propext
    (ArrowQuotientHom.rel_comp (arrowQuotientSeparation_at natOracle) hex hA hc p q x z))

/-- **The comparison with PM, bundled at the owner's category at N** (support; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N; the review of #531, 6165264900, items 6 and 8): #538's
`natPMTransfer hMGU`, a `LocalisedStellar.FullyFaithfulTransfer` to `pmCategory`, read from
`arrowQuotientCategory` at N's sort oracle, code and values, which is `natCaseArrowCategory hMGU`
by definition. The identity on objects; on arrows it is `arrowQuotientToPMHom`. Fully faithful
onto PM, and not full into the category of sets. -/
def arrowQuotientPMTransfer (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer
      (arrowQuotientCategory natOracle SortCode.nat isValue_natValue hMGU) pmCategory :=
  natPMTransfer hMGU

/-- **It is #538's transfer** (support; ledger G3.PM, given L.hMGU): an equality of the two
records, by `rfl`. -/
theorem arrowQuotientPMTransfer_eq (hMGU : HMGU) :
    arrowQuotientPMTransfer hMGU = natPMTransfer hMGU :=
  rfl

end PM

/-! ## No initial object -/

/-- **#538's `NatHom.exists_ne_two` is the owner's theorem at N** (generated; ledger G3.noinit,
given S0.* and S3.N; IK report l. 335): every type of `M_c^N` has two distinct classes into `2`,
by `ArrowQuotientHom.exists_ne_two` at N's sort oracle and values; `NatHom` is the owner's
hom-type and `sortTwo` the sort `1 + 1`, by definition. -/
theorem arrowQuotientExistsNeTwo_nat (A : CaseSort natSignature.Base) :
    ∃ f g : NatHom A sortTwo, f ≠ g :=
  ArrowQuotientHom.exists_ne_two natOracle isValue_natValue A

/-- **#538's `NatHom.no_initial` is the owner's theorem at N** (generated; ledger G3.noinit, given
S0.* and S3.N; IK report l. 90, "there is no initial object"): no type of `M_c^N` has exactly one
class into every type, by `ArrowQuotientHom.no_initial` at N's sort oracle and values. The initial
*object*, not the initial algebra. -/
theorem arrowQuotientNoInitial_nat (I : CaseSort natSignature.Base) :
    ¬ ∀ Z : CaseSort natSignature.Base, ∃ f : NatHom I Z, ∀ f' : NatHom I Z, f' = f :=
  ArrowQuotientHom.no_initial natOracle isValue_natValue I

end TranscendentalSyntax.MLL.CaseTyped.Naturals
