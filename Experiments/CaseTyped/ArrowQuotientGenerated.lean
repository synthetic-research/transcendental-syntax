import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ArrowQuotientNoInitial
import Experiments.CaseTyped.ArrowQuotientProofs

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
definition, and not only through a bijection. No declaration of `CaseTyped.ArrowCategory` is
changed, and `CaseHom`'s consumers are untouched; making the instance the definition is a later
step, the switch-over, which this module records and checks.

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
- *The switch-over, checked* (the last section): each theorem of `CaseTyped.ArrowCategory` that
  the owner covers is proved again, with its statement unchanged, from the owner's declaration that
  would replace its proof. They are anonymous: no name is added for them.

**The switch-over, declaration by declaration.** What a later step would replace in
`CaseTyped.ArrowCategory`, each with the owner's declaration that gives it:
- the six typing lemmas `arrowLocation_congr`, `rcShaped_arrow_congr`, `determinate_arrow_congr`,
  `rcAdmissible_arrow_congr`, `arrowSequent_congr` and `caseArrow_congr`: the owner's
  `arrowQuotientLocation_congr`, `arrowQuotientRcShaped_congr`,
  `arrowQuotientDeterminate_congr`, `arrowQuotientRcAdmissible_congr`,
  `arrowQuotientSequent_congr` and `arrowQuotientCaseArrow_congr`, at `genSignature`. With
  `CaseTyped.Naturals.Category`'s `…_congr_at`, three copies become one, below both categories;
- `compositeExecution_cutAtom`: the second clause of `arrowQuotientTypingImmaterial_holds`;
- `arrowLocation_arrowTyping` and `caseArrow_arrowTyping_iff`: `arrowQuotientLocation_typing` and
  `arrowQuotientCaseArrow_typing_iff`;
- `exists_composite_arrowTyping`: `arrowQuotientExecutions_at hMGU`;
- `composite_arrowTyping`, `composite_congr_arrowTyping` and `assoc_arrowTyping`:
  `arrowQuotientLemmaA_at`, `arrowQuotientCongr_at` and `arrowQuotientAssoc_at`, at
  `SortOracle.gen`, `SortCode.gen` and `isValue_genValue`;
- `units_arrowTyping`: `arrowQuotientIdentity_at isValue_genValue` with `arrowQuotientUnits_at`;
- `equivC_iff_arrowRel_arrowTyping`: `arrowQuotientSeparation_at SortOracle.gen`;
- `arrowRel_identity`: `arrowQuotientRel_idArrow`;
- `CaseArrowRep`, `caseArrowSetoid`, `CaseHom`, `CaseHom.ofRep`, `CaseArrowRep.id`,
  `CaseArrowRep.comp`, `CaseHom.id`, `CaseHom.comp` and `caseArrowCategory`: the owner's
  `ArrowQuotientRep`, `arrowQuotientSetoid`, `ArrowQuotientHom`, `ArrowQuotientHom.ofRep`,
  `ArrowQuotientRep.id`, `ArrowQuotientRep.comp`, `ArrowQuotientHom.id`, `ArrowQuotientHom.comp`
  and `arrowQuotientCategory`, by the equalities above;
- `CaseArrowRep.comp_spec`, `CaseHom.ofRep_eq_ofRep_iff`, `CaseHom.comp_ofRep`, `CaseHom.id_comp`,
  `CaseHom.comp_id` and `CaseHom.comp_assoc`: `ArrowQuotientRep.comp_spec` and
  `ArrowQuotientHom.ofRep_eq_ofRep_iff`, `.comp_ofRep`, `.id_comp`, `.comp_id` and `.comp_assoc`;
- in `CaseTyped.NoInitialObject`, `CoproductContexts.noInitialCaseHom_holds`:
  `arrowQuotientNoInitial_holds` at `genSignature`.

What the owner does not give, and stays the generated types' own: the lemmas on the placement
alone (`placedSites_arrow_congr`, `placedSign_arrow_congr`, `inputSite_arrow_congr`,
`inputRayAt_arrow_congr`, `admissibleShaped_arrow_congr`), which mention no signature and move
below with the six; `arrowTyping` itself, a definition of `CaseTyped.Targets`, which the owner
cannot be imported by; and the comparison with FinSet_{≠∅}, with its value types
(`enumeratesValues_genValues` to `arrowCategoryEquivFinSet_holds`, `ValueSet`,
`CaseArrowRep.toFun` to `CaseHom.toFun_surjective`, `valuePair`, and "objects are syntax"). No
statement would change: each replaced declaration keeps its type, and gets its value from the
owner.

**Source contract.** The review of #531 (6165264900), item 7, quoted above. The two sides are
`CaseTyped.ArrowCategory` (#498, after the reviews of #496 and #498) and `CaseTyped.ArrowQuotient`
with its proofs. No source is read here: the statement is about two Lean constructions.

**What is not claimed.**
- *That `CaseTyped.ArrowCategory` is defined through the owner*: it is not, yet. The equalities
  say that the switch-over changes no type, hom-type or operation.
- *Anything about the comparison with FinSet_{≠∅}*, products, the terminal object or coproducts:
  they are the generated types', on `CaseHom`, and are not restated at the owner.
- *An equivalence of categories*, or anything about N, dependent or higher types, or univalence.

**Choices made here.**
- *Equalities by `rfl`, not a bijection.* The owner's definitions are #498's with `S` for
  `genSignature`, so each comparison is checked by the kernel as a definitional equality.
- *The operations' equalities quantify the proofs of the owner's hypotheses.* They hold for all of
  them, which says that the owner's operations depend on nothing but the statements.
- *The checks of the switch-over are `example`s*: they restate existing theorems, and a second
  name for each would be a second declaration of one statement.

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
for the owner's (`arrowQuotientCategory`, and the theorems of the checks), and through it
`CaseTyped.ArrowQuotient`; `CaseTyped.ArrowQuotientNoInitial`, for `arrowQuotientNoInitial_holds`,
and through it `CaseTyped.CoproductContexts` (`CoproductContexts.noInitialCaseHom`). No module of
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

/-! ## The switch-over, checked

Each theorem of `CaseTyped.ArrowCategory` that the owner covers, its statement copied unchanged,
proved from the owner's declaration that would replace its proof. The comment above each names the
theorem. They are `example`s: nothing is declared, and no existing theorem changes. -/

section SwitchOver

variable {κ κ' : Nat → Option (CaseSort genSignature.Base)} {a b a' b' : Nat}
  {A B C D : CaseSort genSignature.Base} {f g h E : RawConstellation signature}

-- `arrowLocation_congr`
example (ha : κ a = κ' a') (hb : κ b = κ' b') : arrowLocation κ a b = arrowLocation κ' a' b' :=
  arrowQuotientLocation_congr ha hb

-- `rcShaped_arrow_congr`
example (ha : κ a = κ' a') (hb : κ b = κ' b') :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f :=
  arrowQuotientRcShaped_congr ha hb

-- `determinate_arrow_congr`
example (ha : κ a = κ' a') (hb : κ b = κ' b') :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f :=
  arrowQuotientDeterminate_congr ha hb

-- `rcAdmissible_arrow_congr`
example (ha : κ a = κ' a') (hb : κ b = κ' b') :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  arrowQuotientRcAdmissible_congr ha hb

-- `arrowSequent_congr`
example (ha : κ a = some A) (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' :=
  arrowQuotientSequent_congr ha ha' hb hb'

-- `caseArrow_congr`
example (ha : κ a = some A) (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f :=
  arrowQuotientCaseArrow_congr ha ha' hb hb'

-- `compositeExecution_cutAtom`
example (b b' : Nat) (f g E : RawConstellation signature) :
    CompositeExecution b f g E ↔ CompositeExecution b' f g E :=
  arrowQuotientTypingImmaterial_holds.2 b b' f g E

-- `arrowLocation_arrowTyping`
example (ha : κ a = some A) (hb : κ b = some B) :
    arrowLocation κ a b = arrowLocation (arrowTyping A B) 0 1 :=
  arrowQuotientLocation_typing ha hb

-- `caseArrow_arrowTyping_iff`
example (ha : κ a = some A) (hb : κ b = some B) :
    CaseArrow κ a b f ↔ CaseArrow (arrowTyping A B) 0 1 f :=
  arrowQuotientCaseArrow_typing_iff ha hb

-- `exists_composite_arrowTyping`
example (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping B C) 0 1 g) : ∃ E, CompositeExecution 1 f g E :=
  arrowQuotientExecutions_at hMGU A B C ⟨f, hf⟩ ⟨g, hg⟩

-- `composite_arrowTyping`
example (hf : CaseArrow (arrowTyping A B) 0 1 f) (hg : CaseArrow (arrowTyping B C) 0 1 g)
    (hE : CompositeExecution 1 f g E) :
    CaseArrow (arrowTyping A C) 0 1 E ∧ ∀ x z,
      ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
            f x y ∧
          ArrowRel genSignature (arrowLocation (arrowTyping B C) 0 1) (rootSite 0) (rootSite 1)
            g y z :=
  arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue A B C ⟨f, hf⟩ ⟨g, hg⟩ E hE

-- `composite_congr_arrowTyping`
example {f' g' E' : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hf' : CaseArrow (arrowTyping A B) 0 1 f')
    (hg : CaseArrow (arrowTyping B C) 0 1 g) (hg' : CaseArrow (arrowTyping B C) 0 1 g')
    (hff : EquivC (arrowLocation (arrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowTyping B C) 0 1) g g')
    (hE : CompositeExecution 1 f g E) (hE' : CompositeExecution 1 f' g' E') :
    EquivC (arrowLocation (arrowTyping A C) 0 1) E E' :=
  arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue A B C ⟨f, hf⟩ ⟨f', hf'⟩
    ⟨g, hg⟩ ⟨g', hg'⟩ hff hgg E E' hE hE'

-- `units_arrowTyping`
example {ι : RawConstellation signature}
    (hι : ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]]) (A : CaseSort genSignature.Base) :
    CaseArrow (arrowTyping A A) 0 1 ι ∧
      ∀ (B : CaseSort genSignature.Base) (f : RawConstellation signature),
        CaseArrow (arrowTyping A B) 0 1 f →
        (∀ E, CompositeExecution 1 ι f E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
        ∀ E, CompositeExecution 1 f ι E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f := by
  rw [hι, ← idArrow_eq_listStar]
  exact ⟨arrowQuotientIdentity_at isValue_genValue A, fun B f hf =>
    arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue A B ⟨f, hf⟩⟩

-- `assoc_arrowTyping`
example {E₁ E₂ E₃ E₄ : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hg : CaseArrow (arrowTyping B C) 0 1 g)
    (hh : CaseArrow (arrowTyping C D) 0 1 h) (h₁ : CompositeExecution 1 f g E₁)
    (h₂ : CompositeExecution 1 E₁ h E₂) (h₃ : CompositeExecution 1 g h E₃)
    (h₄ : CompositeExecution 1 f E₃ E₄) :
    EquivC (arrowLocation (arrowTyping A D) 0 1) E₂ E₄ :=
  arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue A B C D ⟨f, hf⟩ ⟨g, hg⟩
    ⟨h, hh⟩ E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄

-- `equivC_iff_arrowRel_arrowTyping`
example (hf : CaseArrow (arrowTyping A B) 0 1 f) (hg : CaseArrow (arrowTyping A B) 0 1 g) :
    EquivC (arrowLocation (arrowTyping A B) 0 1) f g ↔ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f x y ↔
        ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) g
          x y :=
  arrowQuotientSeparation_at SortOracle.gen A B ⟨f, hf⟩ ⟨g, hg⟩

-- `arrowRel_identity`
example {ι : RawConstellation signature}
    (hι : ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]]) (A : CaseSort genSignature.Base)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0) (rootSite 1) ι x y ↔
      x = y ∧ IsValue genSignature A x := by
  rw [hι, ← idArrow_eq_listStar]
  exact arrowQuotientRel_idArrow A x y

-- `CaseArrowRep.comp_spec`
example (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep B C) :
    CompositeExecution 1 f.1 g.1 (CaseArrowRep.comp hMGU f g).1 :=
  ArrowQuotientRep.comp_spec (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue) f g

-- `CaseHom.ofRep_eq_ofRep_iff`
example {f g : CaseArrowRep A B} :
    CaseHom.ofRep f = CaseHom.ofRep g ↔ EquivC (arrowLocation (arrowTyping A B) 0 1) f.1 g.1 :=
  ArrowQuotientHom.ofRep_eq_ofRep_iff

-- `CaseHom.comp_ofRep`
example (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    CaseHom.comp hMGU (CaseHom.ofRep f) (CaseHom.ofRep g) =
      CaseHom.ofRep ⟨E, (composite_arrowTyping f.2 g.2 hE).1⟩ :=
  ArrowQuotientHom.comp_ofRep (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue) f g hE

-- `CaseHom.id_comp`
example (hMGU : HMGU) (p : CaseHom A B) : CaseHom.comp hMGU (CaseHom.id A) p = p :=
  ArrowQuotientHom.id_comp (arrowQuotientIdentity_at isValue_genValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue) p

-- `CaseHom.comp_id`
example (hMGU : HMGU) (p : CaseHom A B) : CaseHom.comp hMGU p (CaseHom.id B) = p :=
  ArrowQuotientHom.comp_id (arrowQuotientIdentity_at isValue_genValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue) p

-- `CaseHom.comp_assoc`
example (hMGU : HMGU) (p : CaseHom A B) (q : CaseHom B C) (r : CaseHom C D) :
    CaseHom.comp hMGU (CaseHom.comp hMGU p q) r = CaseHom.comp hMGU p (CaseHom.comp hMGU q r) :=
  ArrowQuotientHom.comp_assoc (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue) p q r

end SwitchOver

end TranscendentalSyntax.MLL.CaseTyped
