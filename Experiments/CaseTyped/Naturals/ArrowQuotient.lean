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
initial objects are the owner's at N. No declaration of `CaseTyped.Naturals.Category` is changed;
making the instance the definition is a later step, the switch-over, which this module records
and checks.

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
- *The switch-over, checked* (the last sections): each theorem of `CaseTyped.Naturals.Category`
  that the owner covers is proved again, with its statement unchanged, from the owner's
  declaration that would replace its proof. They are anonymous: no name is added for them.

**The switch-over, declaration by declaration.** What a later step would replace in
`CaseTyped.Naturals.Category`, each with the owner's declaration that gives it:
- the six typing lemmas over a sort signature, `arrowLocation_congr_at`,
  `rcShaped_arrow_congr_at`, `determinate_arrow_congr_at`, `rcAdmissible_arrow_congr_at`,
  `arrowSequent_congr_at` and `caseArrow_congr_at`: the owner's `arrowQuotientLocation_congr`,
  `arrowQuotientRcShaped_congr`, `arrowQuotientDeterminate_congr`,
  `arrowQuotientRcAdmissible_congr`, `arrowQuotientSequent_congr` and
  `arrowQuotientCaseArrow_congr`, which have the same statements: the six move below, to one copy
  in the base;
- `arrowLocation_natArrowTyping` and `caseArrow_natArrowTyping_iff`:
  `arrowQuotientLocation_typing` and `arrowQuotientCaseArrow_typing_iff`;
- `natArrowTypingImmaterial_holds`: `arrowQuotientTypingImmaterial_holds`, at `natSignature`;
- `exists_composite_natTyping`: `arrowQuotientExecutions_at hMGU`;
- `composite_natTyping`, `composite_congr_natTyping`, `units_natTyping` and `assoc_natTyping`:
  `arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`, `arrowQuotientUnits_at` and
  `arrowQuotientAssoc_at`, at `natOracle`, `SortCode.nat` and `isValue_natValue`;
- `caseArrow_idArrow_natTyping`: `arrowQuotientIdentity_at isValue_natValue`;
- `equivC_iff_natArrowRel`: `arrowQuotientSeparation_at natOracle`;
- `natArrowRel_idArrow`: `arrowQuotientRel_idArrow`;
- `natArrowSetoid`, `NatHom`, `NatHom.ofRep`, `NatArrowRep.id`, `NatArrowRep.comp`, `NatHom.id`,
  `NatHom.comp`, `NatHom.rel` and `natCaseArrowCategory`: the owner's `arrowQuotientSetoid`,
  `ArrowQuotientHom`, `ArrowQuotientHom.ofRep`, `ArrowQuotientRep.id`, `ArrowQuotientRep.comp`,
  `ArrowQuotientHom.id`, `ArrowQuotientHom.comp`, `ArrowQuotientHom.rel` and
  `arrowQuotientCategory`, by the equalities above; and, in
  `CaseTyped.Naturals.CategoryTargets`, `natArrowTyping`, `NatArrowRep` and `natArrowRel`: the
  owner's `arrowQuotientTyping`, `ArrowQuotientRep` and `arrowQuotientRel`;
- `NatArrowRep.comp_spec`, `NatHom.ofRep_eq_ofRep_iff`, `NatHom.exists_rep`, `NatHom.comp_ofRep`,
  `NatHom.id_comp`, `NatHom.comp_id`, `NatHom.comp_assoc`, `NatHom.rel_ofRep`,
  `NatHom.rel_injective`, `NatHom.rel_id` and `NatHom.rel_comp`: `ArrowQuotientRep.comp_spec` and
  the owner's `ArrowQuotientHom.…` of the same names;
- in `CaseTyped.Naturals.NoInitialObject`, `NatHom.exists_ne_two` and `NatHom.no_initial`:
  `ArrowQuotientHom.exists_ne_two` and `ArrowQuotientHom.no_initial`, at `natOracle` and
  `isValue_natValue`.

What the owner does not give, and stays N's own: the specification `IsNatArrowCategory` and the
targets `natArrowCategory_holds`, `isNatArrowCategory_natCaseArrowCategory` and
`natArrowCategoryComparison_holds`, whose proofs would read the owner's lemmas as the last check
below does; and the comparison with PM (`NatHom.isPMFunction_rel`,
`NatHom.exists_rel_of_isPMFunction`, `NatHom.toPMHom` and its properties, `natPMTransfer`), which
is N's and reads the owner's relation. `natConstArrowsApart` is already the instance of the base's
`CoproductContexts.constArrowsApart_at`. No statement would change: each replaced declaration
keeps its type, and gets its value from the owner.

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
- *That `CaseTyped.Naturals.Category` is defined through the owner*: it is not, yet.
- *The embedding of the generated types' category*: `CaseTyped.Naturals.GeneratedEmbedding`'s.

**Choices made here.**
- *Equalities by `rfl`, not a bijection*, as at the generated types
  (`CaseTyped.ArrowQuotientGenerated`).
- *The map to PM is defined as `NatHom.toPMHom`, at the owner's type*, the two hom-types being one
  type; its value is the owner's relation of a class, at every proof of Result S
  (`arrowQuotientToPMHom_val`).
- *The clause on composites is stated at every proof of the owner's hypotheses*, of which the
  existence of composites under `HMGU` is one; `NatHom.toPMHom_comp` is its instance.
- *The checks of the switch-over are `example`s*, as at the generated types.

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
`arrowQuotientSeparation_at`, `ArrowQuotientHom.rel_comp`, and the theorems of the checks), and
through it `CaseTyped.ArrowQuotient`; `CaseTyped.ArrowQuotientNoInitial`, for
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

/-! ## The switch-over, checked: the typing lemmas over a sort signature

`CaseTyped.Naturals.Category`'s six, their statements copied unchanged, each from the owner's
lemma, which has the same statement. They are `example`s: nothing is declared. -/

section SwitchOver

variable {S : SortSignature} {κ κ' : Nat → Option (CaseSort S.Base)} {a b a' b' : Nat}

-- `arrowLocation_congr_at`
example (ha : κ a = κ' a') (hb : κ b = κ' b') : arrowLocation κ a b = arrowLocation κ' a' b' :=
  arrowQuotientLocation_congr ha hb

-- `rcShaped_arrow_congr_at`
example (ha : κ a = κ' a') (hb : κ b = κ' b') {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f :=
  arrowQuotientRcShaped_congr ha hb

-- `determinate_arrow_congr_at`
example (ha : κ a = κ' a') (hb : κ b = κ' b') {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f :=
  arrowQuotientDeterminate_congr ha hb

-- `rcAdmissible_arrow_congr_at`
example (ha : κ a = κ' a') (hb : κ b = κ' b') {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  arrowQuotientRcAdmissible_congr ha hb

-- `arrowSequent_congr_at`
example {A B : CaseSort S.Base} (ha : κ a = some A) (ha' : κ' a' = some A) (hb : κ b = some B)
    (hb' : κ' b' = some B) : arrowSequent κ a b = arrowSequent κ' a' b' :=
  arrowQuotientSequent_congr ha ha' hb hb'

-- `caseArrow_congr_at`
example {A B : CaseSort S.Base} (ha : κ a = some A) (ha' : κ' a' = some A) (hb : κ b = some B)
    (hb' : κ' b' = some B) {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f :=
  arrowQuotientCaseArrow_congr ha ha' hb hb'

end SwitchOver

/-! ## The switch-over, checked: the laws, the classes and the relation at N

Each theorem of `CaseTyped.Naturals.Category` at N that the owner covers, its statement copied
unchanged, proved from the owner's declaration that would replace its proof; and, last, #531's
specification `IsNatArrowCategory` at the owner's category. -/

section SwitchOverNat

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B C D : CaseSort natSignature.Base} {f g h E : RawConstellation signature}

-- `arrowLocation_natArrowTyping`
example (ha : κ a = some A) (hb : κ b = some B) :
    arrowLocation κ a b = arrowLocation (natArrowTyping A B) 0 1 :=
  arrowQuotientLocation_typing ha hb

-- `caseArrow_natArrowTyping_iff`
example (ha : κ a = some A) (hb : κ b = some B) :
    CaseArrow κ a b f ↔ CaseArrow (natArrowTyping A B) 0 1 f :=
  arrowQuotientCaseArrow_typing_iff ha hb

-- `natArrowTypingImmaterial_holds`
example : natArrowTypingImmaterial :=
  ⟨arrowQuotientTypingImmaterial_holds.1 natSignature, arrowQuotientTypingImmaterial_holds.2⟩

-- `exists_composite_natTyping`
example (hMGU : HMGU) (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) : ∃ E, CompositeExecution 1 f g E :=
  arrowQuotientExecutions_at hMGU A B C ⟨f, hf⟩ ⟨g, hg⟩

-- `composite_natTyping`
example (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hg : CaseArrow (natArrowTyping B C) 0 1 g)
    (hE : CompositeExecution 1 f g E) :
    CaseArrow (natArrowTyping A C) 0 1 E ∧ ∀ x z,
      natArrowRel A C E x z ↔ ∃ y, natArrowRel A B f x y ∧ natArrowRel B C g y z :=
  arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue A B C ⟨f, hf⟩ ⟨g, hg⟩ E hE

-- `composite_congr_natTyping`
example {f' g' E' : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hf' : CaseArrow (natArrowTyping A B) 0 1 f')
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) (hg' : CaseArrow (natArrowTyping B C) 0 1 g')
    (hff : EquivC (arrowLocation (natArrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (natArrowTyping B C) 0 1) g g')
    (hE : CompositeExecution 1 f g E) (hE' : CompositeExecution 1 f' g' E') :
    EquivC (arrowLocation (natArrowTyping A C) 0 1) E E' :=
  arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue A B C ⟨f, hf⟩ ⟨f', hf'⟩
    ⟨g, hg⟩ ⟨g', hg'⟩ hff hgg E E' hE hE'

-- `caseArrow_idArrow_natTyping`
example (A : CaseSort natSignature.Base) :
    CaseArrow (natArrowTyping A A) 0 1 CaseTyped.Fixtures.idArrow :=
  arrowQuotientIdentity_at isValue_natValue A

-- `units_natTyping`
example (hf : CaseArrow (natArrowTyping A B) 0 1 f) :
    (∀ E, CompositeExecution 1 CaseTyped.Fixtures.idArrow f E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 f CaseTyped.Fixtures.idArrow E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f :=
  arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue A B ⟨f, hf⟩

-- `assoc_natTyping`
example {E₁ E₂ E₃ E₄ : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hg : CaseArrow (natArrowTyping B C) 0 1 g)
    (hh : CaseArrow (natArrowTyping C D) 0 1 h) (h₁ : CompositeExecution 1 f g E₁)
    (h₂ : CompositeExecution 1 E₁ h E₂) (h₃ : CompositeExecution 1 g h E₃)
    (h₄ : CompositeExecution 1 f E₃ E₄) :
    EquivC (arrowLocation (natArrowTyping A D) 0 1) E₂ E₄ :=
  arrowQuotientAssoc_at natOracle SortCode.nat isValue_natValue A B C D ⟨f, hf⟩ ⟨g, hg⟩
    ⟨h, hh⟩ E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄

-- `equivC_iff_natArrowRel`
example (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hg : CaseArrow (natArrowTyping A B) 0 1 g) :
    EquivC (arrowLocation (natArrowTyping A B) 0 1) f g ↔
      ∀ x y, natArrowRel A B f x y ↔ natArrowRel A B g x y :=
  arrowQuotientSeparation_at natOracle A B ⟨f, hf⟩ ⟨g, hg⟩

-- `natArrowRel_idArrow`
example (A : CaseSort natSignature.Base) (x y : Term signature) :
    natArrowRel A A CaseTyped.Fixtures.idArrow x y ↔ x = y ∧ IsValue natSignature A x :=
  arrowQuotientRel_idArrow A x y

-- `NatArrowRep.comp_spec`
example (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C) :
    CompositeExecution 1 f.1 g.1 (NatArrowRep.comp hMGU f g).1 :=
  ArrowQuotientRep.comp_spec (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) f g

-- `NatHom.ofRep_eq_ofRep_iff`
example {f g : NatArrowRep A B} :
    NatHom.ofRep f = NatHom.ofRep g ↔ EquivC (arrowLocation (natArrowTyping A B) 0 1) f.1 g.1 :=
  ArrowQuotientHom.ofRep_eq_ofRep_iff

-- `NatHom.exists_rep`
example (p : NatHom A B) : ∃ f : NatArrowRep A B, NatHom.ofRep f = p :=
  ArrowQuotientHom.exists_rep p

-- `NatHom.comp_ofRep`
example (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    NatHom.comp hMGU (NatHom.ofRep f) (NatHom.ofRep g) =
      NatHom.ofRep ⟨E, (composite_natTyping f.2 g.2 hE).1⟩ :=
  ArrowQuotientHom.comp_ofRep (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) f g hE

-- `NatHom.id_comp`
example (hMGU : HMGU) (p : NatHom A B) : NatHom.comp hMGU (NatHom.id A) p = p :=
  ArrowQuotientHom.id_comp (arrowQuotientIdentity_at isValue_natValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue) p

-- `NatHom.comp_id`
example (hMGU : HMGU) (p : NatHom A B) : NatHom.comp hMGU p (NatHom.id B) = p :=
  ArrowQuotientHom.comp_id (arrowQuotientIdentity_at isValue_natValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue) p

-- `NatHom.comp_assoc`
example (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) (r : NatHom C D) :
    NatHom.comp hMGU (NatHom.comp hMGU p q) r = NatHom.comp hMGU p (NatHom.comp hMGU q r) :=
  ArrowQuotientHom.comp_assoc (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientAssoc_at natOracle SortCode.nat isValue_natValue) p q r

-- `NatHom.rel_ofRep`
example (f : NatArrowRep A B) : NatHom.rel (NatHom.ofRep f) = natArrowRel A B f.1 :=
  ArrowQuotientHom.rel_ofRep (arrowQuotientSeparation_at natOracle) f

-- `NatHom.rel_injective`
example : Function.Injective (NatHom.rel : NatHom A B → _) :=
  ArrowQuotientHom.rel_injective (arrowQuotientSeparation_at natOracle)

-- `NatHom.rel_id`
example (A : CaseSort natSignature.Base) (x y : Term signature) :
    NatHom.rel (NatHom.id A) x y ↔ x = y ∧ IsValue natSignature A x :=
  ArrowQuotientHom.rel_id (arrowQuotientSeparation_at natOracle)
    (arrowQuotientIdentity_at isValue_natValue) A x y

-- `NatHom.rel_comp`
example (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) (x z : Term signature) :
    NatHom.rel (NatHom.comp hMGU p q) x z ↔ ∃ y, NatHom.rel p x y ∧ NatHom.rel q y z :=
  ArrowQuotientHom.rel_comp (arrowQuotientSeparation_at natOracle)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) p q x z

-- `isNatArrowCategory_natCaseArrowCategory`, at the owner's category
example (hMGU : HMGU) :
    IsNatArrowCategory (arrowQuotientCategory natOracle SortCode.nat isValue_natValue hMGU)
      (fun A => A) fun _ _ f => ArrowQuotientHom.ofRep f :=
  ⟨⟨fun _ _ h => h, fun A => ⟨A, rfl⟩⟩, fun _ _ p => ArrowQuotientHom.exists_rep p,
    fun _ _ _ _ => ArrowQuotientHom.ofRep_eq_ofRep_iff,
    fun _ _ hι => congrArg ArrowQuotientHom.ofRep (Subtype.ext hι.symm),
    fun _ _ _ f g _ hE => ArrowQuotientHom.comp_ofRep (arrowQuotientExecutions_at hMGU)
      (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
      (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) f g hE⟩

end SwitchOverNat

end TranscendentalSyntax.MLL.CaseTyped.Naturals
