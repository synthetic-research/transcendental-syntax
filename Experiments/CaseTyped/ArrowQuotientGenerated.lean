import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ArrowQuotientNoInitial
import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.CoproductContexts

/-!
# R_c⁺: #498's category of case-defined arrows is the quotient owner's instance, by `rfl`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves that the bundled category of case-defined
arrows between generated types (#498, `CaseTyped.ArrowCategory`: `CaseHom`, `caseArrowCategory`) is
the instance at `genSignature` of the quotient owner over a sort signature
(`CaseTyped.ArrowQuotient`, `CaseTyped.ArrowQuotientProofs`), as the review of #531 asks
(6165264900, item 7: "Instantiate both old CaseHom and NatHom; preserve existing public
types/definitions where possible and test any proposed definitional compatibility, not merely
matching statement types"). **Every equality here is `rfl`**: the two constructions are one, by
definition, and not only through a bijection.

**After the switch-over** (the review of #542, 6171532939, item 3). These equalities were proved
while `CaseTyped.ArrowCategory` built its own quotient beside the owner. It is now defined from
the owner: its setoid, its operations, its category and its laws are the owner's declarations at
`genSignature`, under their own names. So the equalities on those hold by the definitions' own
text, and those on `arrowTyping`, `CaseArrowRep`, `CaseHom` and `CaseHom.ofRep`, which keep their
own text, still compare two texts. All of them stay, unchanged, as the regression that the
instance is
definitional: a change of either module that made a type, an operation or the category of the
generated types anything but the owner's by definition would break one.

**What it proves.**
- *The hom-types, as equalities of types and of data*: `arrowTyping` is the owner's fixed typing
  (`arrowQuotientTyping_gen`, an equality of functions), `CaseArrowRep` its type of
  representatives (`arrowQuotientRep_gen`, an equality of types), `caseArrowSetoid` its setoid
  (`arrowQuotientSetoid_gen`), `CaseHom` its hom-type (`arrowQuotientHom_gen`, an equality of
  types), and `CaseHom.ofRep` its class map (`arrowQuotientOfRep_gen`).
- *The operations, at every proof of the statements that they read*: the identity representative
  and class (`arrowQuotientRepId_gen`, `arrowQuotientHomId_gen`), and, for every proof `hMGU` of
  `HMGU`, the chosen composite and the composition on the classes (`arrowQuotientRepComp_gen`,
  `arrowQuotientHomComp_gen`). The owner's operations take the statements that they read as
  hypotheses, and depend on them through proofs only, so the equalities hold whatever proofs are
  given: the chosen composite is `Classical.choose` of one existence statement on both sides.
- *The category, as an equality of the two `LocalisedStellar.CategoryData`*:
  `caseArrowCategory hMGU` is `arrowQuotientCategoryOf` at every proof of its hypotheses
  (`arrowQuotientCategoryOf_gen`), so it is `arrowQuotientCategory` at the generated types' sort
  oracle, code and values (`arrowQuotientCategory_gen`). Stronger than a fully faithful transfer
  that is the identity on objects: objects, hom-types, identities and composition are equal.
- *No initial object*: #534's `CoproductContexts.noInitialCaseHom` is the owner's statement at the
  generated types, and the owner proves it (`arrowQuotientNoInitial_gen`).

**What the switch-over replaced, and where it is recorded.** `CaseTyped.ArrowCategory`'s header
has the account: of its 69 declarations, 28 are the owner's or the typing transport's under their
own names, each in a line or two (the six typing lemmas, the two at the fixed typing,
`compositeExecution_cutAtom`, the laws at the fixed typing with Result S and the identity's
relation, the setoid, the operations, the category and the six lemmas on classes); the carrier,
which is the types `CaseArrowRep` and `CaseHom` and the class map `CaseHom.ofRep`, is the owner's
by definition and keeps its own text; five lemmas on the placement alone are
`CaseTyped.ArrowPlacement`'s; and 33 are its own. Until the switch-over
this module held that list as a forecast, with an `example` for each replaced theorem: its
statement, copied, proved from the owner's declaration. Those are gone, since each is now the
proof of the theorem itself, in its own module.

What the owner does not give, and stays the generated types' own: `arrowTyping` itself, a
definition of `CaseTyped.Targets`, which the owner cannot be imported by; and the comparison with
FinSet_{≠∅}, with its value types (`enumeratesValues_genValues` to
`arrowCategoryEquivFinSet_holds`, `ValueSet`, `CaseArrowRep.toFun` to `CaseHom.toFun_surjective`,
`valuePair`, and "objects are syntax"). Still proved apart from the owner, in
`CaseTyped.NoInitialObject`: `CoproductContexts.noInitialCaseHom_holds`, which
`arrowQuotientNoInitial_gen` proves from it here; that is the helpers' consolidation, the step
after the switch-over.

**Source contract.** The review of #531 (6165264900), item 7, quoted above. The two sides are
`CaseTyped.ArrowCategory` (#498, after the reviews of #496 and #498) and `CaseTyped.ArrowQuotient`
with its proofs. No source is read here: the statement is about two Lean constructions.

**What is not claimed.**
- *That `CaseArrowRep`, `CaseHom` and `CaseHom.ofRep` are written as the owner's*: they are the
  owner's by definition, which `arrowQuotientRep_gen`, `arrowQuotientHom_gen` and
  `arrowQuotientOfRep_gen` check, and keep their own text in `CaseTyped.ArrowCategory`, whose
  header says why. Every other definition of the bundled category is written as the owner's.
- *Anything about the comparison with FinSet_{≠∅}*, products, the terminal object or coproducts:
  they are the generated types', on `CaseHom`, and are not restated at the owner.
- *An equivalence of categories*, or anything about N, dependent or higher types, or univalence.

**Choices made here.**
- *Equalities by `rfl`, not a bijection.* The owner's definitions are those that #498 had, with
  `S` for `genSignature`, and #498's are now the owner's or unfold to the same terms, so each
  comparison is checked by the kernel as a definitional equality.
- *The operations' equalities quantify the proofs of the owner's hypotheses.* They hold for all of
  them, which says that the owner's operations depend on nothing but the statements.
- *The `example`s of the switch-over are removed, and the `rfl` theorems kept.* An `example`
  restated a theorem that is now proved by that very term in `CaseTyped.ArrowCategory`, so it
  checked nothing that the module's own compilation does not, and was a second copy of a
  statement to keep in step. A `rfl` theorem is no copy: it is the one place that says that an
  old name and the owner's are equal by definition.

**Choice.** No `Classical.choice`: `arrowQuotientTyping_gen`, `arrowQuotientRep_gen`,
`arrowQuotientSetoid_gen`, `arrowQuotientHom_gen` and `arrowQuotientOfRep_gen`. The others use
it: `arrowQuotientRepId_gen` and `arrowQuotientHomId_gen` through `CaseArrowRep.id`, whose proof
that the identity star is a member rests on IC6, where the owner's identity takes that statement
as a hypothesis and uses none; `arrowQuotientRepComp_gen`, `arrowQuotientHomComp_gen` and the two
equalities of categories through the chosen composite; and `arrowQuotientNoInitial_gen` through
IC6 and D1-b.

**Ledger** (plan §4). Scope: base. Support, proved: `arrowQuotientTyping_gen` (S0.sequent);
`arrowQuotientRep_gen`, `arrowQuotientSetoid_gen`, `arrowQuotientHom_gen`,
`arrowQuotientOfRep_gen`, `arrowQuotientRepId_gen` and `arrowQuotientHomId_gen` (G1.comp);
`arrowQuotientRepComp_gen` (G1.comp, given L.hMGU); `arrowQuotientHomComp_gen`,
`arrowQuotientCategoryOf_gen` and `arrowQuotientCategory_gen` (G1.comp, given S0.*, S1.wire and
L.hMGU). Generated here: `arrowQuotientNoInitial_gen` (G1.comp, given S0.*). Supplied here:
nothing.

**Imports.** `CaseTyped.ArrowCategory`, for #498's declarations; `CaseTyped.ArrowQuotientProofs`,
for the owner's `arrowQuotientCategory`, and through it `CaseTyped.ArrowQuotient` (the owner's
definitions); `CaseTyped.ArrowQuotientNoInitial`, for `arrowQuotientNoInitial_holds`;
`CaseTyped.CoproductContexts`, for the statement `CoproductContexts.noInitialCaseHom`. No module of
an extension, and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The hom-types, the operations and the category, by `rfl` -/

section Instance

variable {A B C : CaseSort genSignature.Base}

/-- **`arrowTyping` is the owner's fixed typing at the generated types** (support; ledger
S0.sequent): an equality of functions `Nat → Option (CaseSort genSignature.Base)`, by `rfl`. No
choice. -/
theorem arrowQuotientTyping_gen (A B : CaseSort genSignature.Base) :
    arrowQuotientTyping A B = arrowTyping A B :=
  rfl

/-- **`CaseArrowRep` is the owner's type of representatives at the generated types** (support;
ledger G1.comp): an equality of types, by `rfl`. No choice. -/
theorem arrowQuotientRep_gen (A B : CaseSort genSignature.Base) :
    ArrowQuotientRep A B = CaseArrowRep A B :=
  rfl

/-- **`caseArrowSetoid` is the owner's setoid at the generated types** (support; ledger G1.comp):
an equality of two setoids on one type, by `rfl`. No choice. -/
theorem arrowQuotientSetoid_gen (A B : CaseSort genSignature.Base) :
    arrowQuotientSetoid A B = caseArrowSetoid A B :=
  rfl

/-- **`CaseHom` is the owner's hom-type at the generated types** (support; ledger G1.comp): an
equality of types, by `rfl`. No choice. -/
theorem arrowQuotientHom_gen (A B : CaseSort genSignature.Base) :
    ArrowQuotientHom A B = CaseHom A B :=
  rfl

/-- **`CaseHom.ofRep` is the owner's class map** (support; ledger G1.comp): an equality of
classes, by `rfl`. No choice. -/
theorem arrowQuotientOfRep_gen (f : CaseArrowRep A B) :
    ArrowQuotientHom.ofRep f = CaseHom.ofRep f :=
  rfl

/-- **`CaseArrowRep.id` is the owner's identity representative** (support; ledger G1.comp), at
every proof of the statement that it reads: an equality of representatives, by `rfl`. -/
theorem arrowQuotientRepId_gen (hι : arrowQuotientIdentityAt genSignature)
    (A : CaseSort genSignature.Base) : ArrowQuotientRep.id hι A = CaseArrowRep.id A :=
  rfl

/-- **`CaseArrowRep.comp hMGU` is the owner's chosen composite** (support; ledger G1.comp, given
L.hMGU), at every proof of the statements that it reads and every proof of `HMGU`: an equality of
representatives, by `rfl`. Both sides are `Classical.choose` of one existence statement, whose
proof is immaterial. -/
theorem arrowQuotientRepComp_gen (hex : arrowQuotientExecutionsAt genSignature)
    (hA : arrowQuotientLemmaAAt genSignature) (hMGU : HMGU) (f : CaseArrowRep A B)
    (g : CaseArrowRep B C) : ArrowQuotientRep.comp hex hA f g = CaseArrowRep.comp hMGU f g :=
  rfl

/-- **`CaseHom.id` is the owner's identity class** (support; ledger G1.comp), at every proof of
the statement that it reads: an equality of classes, by `rfl`. -/
theorem arrowQuotientHomId_gen (hι : arrowQuotientIdentityAt genSignature)
    (A : CaseSort genSignature.Base) : ArrowQuotientHom.id hι A = CaseHom.id A :=
  rfl

/-- **`CaseHom.comp hMGU` is the owner's composition on the classes** (support; ledger G1.comp,
given S0.*, S1.wire and L.hMGU), at every proof of the statements that it reads and every proof of
`HMGU`: an equality of classes, by `rfl`. -/
theorem arrowQuotientHomComp_gen (hex : arrowQuotientExecutionsAt genSignature)
    (hA : arrowQuotientLemmaAAt genSignature) (hc : arrowQuotientCongrAt genSignature)
    (hMGU : HMGU) (p : CaseHom A B) (q : CaseHom B C) :
    ArrowQuotientHom.comp hex hA hc p q = CaseHom.comp hMGU p q :=
  rfl

/-- **`caseArrowCategory hMGU` is the owner's category at the generated types** (support; ledger
G1.comp, given S0.*, S1.wire and L.hMGU), at every proof of its hypotheses: an equality of the two
`LocalisedStellar.CategoryData`, objects, hom-types, identities and composition, by `rfl`. -/
theorem arrowQuotientCategoryOf_gen (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hMGU : HMGU) : arrowQuotientCategoryOf hι hex hA hc hl = caseArrowCategory hMGU :=
  rfl

/-- **`caseArrowCategory hMGU` is the owner's category at the generated types' sort oracle, code
and values** (support; ledger G1.comp, given S0.*, S1.wire and L.hMGU): an equality of the two
`LocalisedStellar.CategoryData`, by `rfl`. So #498's category is the instance of
`arrowQuotientCategory` at `SortOracle.gen`, `SortCode.gen` and `isValue_genValue`, by
definition. -/
theorem arrowQuotientCategory_gen (hMGU : HMGU) :
    arrowQuotientCategory SortOracle.gen SortCode.gen isValue_genValue hMGU =
      caseArrowCategory hMGU :=
  rfl

end Instance

/-! ## No initial object -/

/-- **#534's `noInitialCaseHom` is the owner's statement at the generated types, and the owner
proves it** (generated; ledger G1.comp, given S0.*; IK report l. 335; the review of #529, item 9):
`arrowQuotientNoInitial_holds` at `genSignature`, its sort oracle and its values. The statement is
the owner's by definition, `CaseHom` being the owner's hom-type and `Fixtures.two` the sort
`1 + 1`; `CoproductContexts.noInitialCaseHom_holds` is so an instance of the form over a sort
signature. -/
theorem arrowQuotientNoInitial_gen : CoproductContexts.noInitialCaseHom :=
  arrowQuotientNoInitial_holds genSignature SortOracle.gen genValue isValue_genValue

end TranscendentalSyntax.MLL.CaseTyped
