import Experiments.CaseTyped.ArrowQuotient
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.Naturals.Category

/-!
# R_c⁺ with N: the embedding of the generated types' category of case-defined arrows, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the
embedding that the reviews of #525 and #531 ask (6164060826, item 7: "explicit finite-signature
embedding follows only once defined"; 6165264900, item 8: "P1 fully faithful embedding of the
finite generated subcategory (transport typed terms, arrows, EquivC and actual composition; no
new value enumeration at N)"): the category of case-defined arrows between generated types up to
`≃_c` (#498's `caseArrowCategory`) is embedded, fully and faithfully, in the category at N (#531's
`natCaseArrowCategory`), by reading a generated type in N's signature (`liftGenSort`). It is the
bundle, on the classes, of the conservativity that `CaseTyped.Naturals.Conservativity` proves on
constellations (`conservativeVerdicts_at`, `conservativeEquivC_at`, `conservativeArrows_at`), and
it is stated first at the quotient owner over a sort signature (`CaseTyped.ArrowQuotient`): from
the owner's instance at `genSignature` to its instance at any sort signature. Statement first:
this module holds the definitions and every target as a `def … : Prop`, **with no proof but those
a definition needs**, and nothing here is a hypothesis of a definition of an existing module. The
statements were committed before any proof; the three targets are now proved, each in full, in
`CaseTyped.Naturals.GeneratedEmbedding`.

**What it defines**, over a sort signature `S`.
- *The two statements that the map reads* (`arrowQuotientLiftArrowsAt`,
  `arrowQuotientLiftEquivCAt`): at the fixed typing, a constellation is a case-defined arrow
  between the lifted sorts `liftGenSort S A` and `liftGenSort S B` exactly when it is one between
  the generated types `A` and `B`; and two constellations are `≃_c` at the one location exactly
  when they are at the other.
- *The map* (`arrowQuotientLiftRep`, `arrowQuotientLift`): a representative of an arrow `A → B`
  between generated types is read as a representative between the lifted sorts, the same
  constellation; and a class goes to the class of its representatives, the same for all of them.
  From the owner's hom-types at `genSignature`, which are `CaseHom`, to its hom-types at `S`,
  which at `natSignature` are `NatHom`.

**What it states.** Each is a target, proved in `CaseTyped.Naturals.GeneratedEmbedding` as
`X_holds`.
1. `arrowQuotientLiftConservative`, on terms and representatives, over every sort signature: the
   closed values of a lifted sort are those of the generated type, the same terms; the case-defined
   arrows are kept and reflected; `≃_c` is kept and reflected; a constellation has one relation
   on both sides; and the lift is injective on the generated types.
2. `arrowQuotientLiftClasses`, on classes, over every sort signature: the map is injective and
   surjective on each hom-type; an actual composite of two representatives is one of their images,
   and conversely; the map keeps the identity classes, the composition of classes, and the
   relation of a class.
3. `arrowQuotientGeneratedEmbedding`, at N, for the two existing categories: the map
   `CaseHom A B → NatHom (liftGenSort natSignature A) (liftGenSort natSignature B)` is injective
   and surjective, it sends the class of a constellation to the class of the same constellation,
   it keeps identities and, under `HMGU`, composition. These are the fields of a
   `LocalisedStellar.FullyFaithfulTransfer` from `caseArrowCategory hMGU` to
   `natCaseArrowCategory hMGU`, indexed by the generated types; the proofs bundle the record
   (`arrowQuotientGeneratedTransfer`), and, between the owner's instances,
   `arrowQuotientLiftTransfer`.

**Which equality each clause states.** The values: equality of terms. Arrows and `≃_c`: the same
constellations satisfy the same predicate, an iff. Relations: equality of relations between closed
terms. Actual composites: the same proposition, `CompositeExecution` mentioning no signature. The
hom-types: **a bijection of classes** that is the identity on the underlying constellations, not
an equality of types: a class at `genSignature` and a class at `S` are quotients of two subtypes
of the constellations, at two signatures. Identities and composition: equalities of classes.

**Source contract.**
- IK's report, §1.9, ll. 443–445: "At {i: A, o: B} with A and B finite, typing and sorted
  constructors exclude N-sorted variables, 0 and s. So the constellations, tests and verdicts are
  those of R_c⁺, unchanged"; "M_c^gen is the full subcategory of M_c^N on the finite types, with
  the same hom-sets, ≃_c and composition. So M_c^gen ≃ FinSet_{≠∅} is unchanged"; and ll. 112–113:
  "On finite types, verdicts and ≃_c are unchanged"; "M_c^gen ≃ FinSet_{≠∅} is unchanged, as the
  full subcategory of M_c^N on finite types".
- VIK's report, l. 40 (its claim 8, conservativity on finite types, confirmed: "Definitional
  (sorted constructors); IK's k6 reproduced") and §1.8, ll. 230–231. Read-only in the Gate 0 notes
  (reports/IK-final-report.md, reports/VIK-final-report.md).
- The review of #525 (6164060826), item 7, and the review of #531 (6165264900), item 8, quoted
  above. `CaseTyped.Naturals.Conservativity`, whose theorems this bundles, and its header on how
  the Lean proof of conservativity departs from the sources' argument.

**Reading choices, where the sources leave room.**
- *"The same hom-sets" is a bijection.* The sources identify the two hom-sets; in Lean they are
  two types, and the statement is the map between them, a bijection that is the identity on
  constellations.
- *"The finite types" are the lifted generated types.* A sort of `S` is `liftGenSort S A` for a
  generated type `A` exactly when no base sort occurs in it (`unliftGenSort`); at N these are the
  types with no `N`. This reads "finite" syntactically. That every sort with finitely many closed
  values has that form is another assertion: no statement here needs it, and none makes it. At N
  it is `CaseTyped.Naturals.GeneratedEmbeddingImage`'s (`generatedEmbeddingFiniteSorts_holds`).
  The embedding is indexed by the generated types.
- *Stated at the owner, then at N.* Targets 1 and 2 are over every sort signature, between the
  owner's instances; target 3 is their instance at `natSignature`, read at `CaseHom` and `NatHom`,
  which are the owner's hom-types by definition (`CaseTyped.ArrowQuotientGenerated`,
  `CaseTyped.Naturals.ArrowQuotient`).
- *The map takes its two statements as hypotheses*, as the owner's operations do, so that it is
  written before the proofs; it depends on them through proofs only.
- *Composition is kept at every proof of the statements that the owner's composition reads.* The
  existence of composites is one of them; `HMGU` gives it on both sides, and target 3 states the
  clause under `HMGU`, as `CaseHom.comp` and `NatHom.comp` take it.

**What is not claimed.**
- *Anything about arrows from or to `N`*, or between sorts in which a base sort occurs: the
  embedding is full and faithful on the generated types, and says nothing else of the category at
  N.
- *An equivalence of categories*: no inverse functor is stated. That the embedding is not
  essentially surjective is stated in `CaseTyped.Naturals.GeneratedEmbeddingImageTargets` and
  proved in `CaseTyped.Naturals.GeneratedEmbeddingImage`: the relations of two classes that
  would be inverse would give an injection of the numerals into the finitely many closed values
  of a lifted sort. No target of this module states it.
- *A new enumeration of the values at N*: the values of a lifted sort are those of the generated
  type, by `isValue_liftGenSort_iff`, and no carrier is listed.
- *Products, a terminal object or coproducts at N or at the owner*, or that the embedding keeps
  them: the next step, on the owner. Full faithfulness does not give it: a product of generated
  types has to be shown a product against every object of the target, the sorts in which a base
  sort occurs included.
- *Anything about PM beyond #531 and #538*, a natural-number object, recursion, or anything about
  dependent or higher types or univalence.
- *That composites exist with no `HMGU`.*

**Choice.** `arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`, `arrowQuotientLiftRep`,
`arrowQuotientLift` and `arrowQuotientLiftConservative` use no `Classical.choice`.
`arrowQuotientLiftClasses` and `arrowQuotientGeneratedEmbedding` mention `CompositeExecution` and
the chosen composite of the owner's and the two categories' compositions, which use it.

**Ledger** (plan §4). Scope: naturals. Targets (kind generated, lean proved: each is proved in
`CaseTyped.Naturals.GeneratedEmbedding`):
`arrowQuotientLiftConservative` (G3.PM, given S0.*), `arrowQuotientLiftClasses` (G3.PM, given
S0.*, S1.wire and L.hMGU) and `arrowQuotientGeneratedEmbedding` (G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N). Support: `arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`,
`arrowQuotientLiftRep` and `arrowQuotientLift` (G3.PM). Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.ArrowQuotient`, for the owner's hom-types and operations;
`CaseTyped.ArrowCategory`, for #498's (`CaseHom`, `CaseArrowRep`, `CaseHom.ofRep`, `CaseHom.id`,
`CaseHom.comp`); `CaseTyped.Naturals.Category`, for #531's (`NatHom`, `NatHom.ofRep`, `NatHom.id`,
`NatHom.comp`), and through it `CaseTyped.Naturals.Targets` (`liftGenSort`, N's signature). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The two statements that the map reads -/

/-- **The case-defined arrows between two lifted sorts are those between the generated types, at
the fixed typing, over `S`** (support, a statement's shape; ledger G3.PM; IK report l. 445, "the
same hom-sets"): a constellation is a case-defined arrow `liftGenSort S A → liftGenSort S B`
exactly when it is a case-defined arrow `A → B`. `arrowQuotientLiftConservative` says that it
holds over every sort signature. No choice. -/
def arrowQuotientLiftArrowsAt (S : SortSignature) : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (f : RawConstellation signature),
    CaseArrow (arrowQuotientTyping (liftGenSort S A) (liftGenSort S B)) 0 1 f ↔
      CaseArrow (arrowQuotientTyping A B) 0 1 f

/-- **`≃_c` between two lifted sorts is `≃_c` between the generated types, at the fixed typing,
over `S`** (support, a statement's shape; ledger G3.PM; IK report l. 445, "the same … ≃_c"): two
constellations are `≃_c` at the location of `⊢ (liftGenSort S A)^⊥, liftGenSort S B` exactly when
they are at the location of `⊢ A^⊥, B`. `arrowQuotientLiftConservative` says that it holds over
every sort signature. No choice. -/
def arrowQuotientLiftEquivCAt (S : SortSignature) : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (f g : RawConstellation signature),
    EquivC (arrowLocation (arrowQuotientTyping (liftGenSort S A) (liftGenSort S B)) 0 1) f g ↔
      EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f g

/-! ## The map -/

section Map

variable {S : SortSignature} {A B : CaseSort genSignature.Base}

/-- **A representative between generated types, read between the lifted sorts** (support; ledger
G3.PM): the same constellation, a case-defined arrow `liftGenSort S A → liftGenSort S B` by
`arrowQuotientLiftArrowsAt S`, its hypothesis. No choice. -/
def arrowQuotientLiftRep (ha : arrowQuotientLiftArrowsAt S) (f : ArrowQuotientRep A B) :
    ArrowQuotientRep (liftGenSort S A) (liftGenSort S B) :=
  ⟨f.1, (ha A B f.1).mpr f.2⟩

/-- **The embedding on the classes** (support; ledger G3.PM; IK report l. 445, "M_c^gen is the
full subcategory of M_c^N on the finite types"): a `≃_c`-class of case-defined arrows `A → B`
between generated types goes to the class of its representatives read between the lifted sorts,
the same for all of them by `arrowQuotientLiftEquivCAt S`. From the owner's hom-type at
`genSignature` to its hom-type at `S`. No choice. -/
def arrowQuotientLift (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S) :
    ArrowQuotientHom A B → ArrowQuotientHom (liftGenSort S A) (liftGenSort S B) :=
  Quotient.lift (fun f => ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha f)) fun f g h =>
    Quotient.sound ((he A B f.1 g.1).mpr h)

end Map

/-! ## The targets -/

/-- **The statement: the generated types' terms, arrows, `≃_c` and relations are those of their
lifts** (target, proved in `CaseTyped.Naturals.GeneratedEmbedding`:
`arrowQuotientLiftConservative_holds`; ledger G3.PM, given S0.*; IK report §1.9, ll. 443–445; the
review of #531, 6165264900, item 8: "transport typed terms, arrows, EquivC and actual composition;
no new value enumeration at N"), over every sort signature `S`:
1. *values*: the closed values of `liftGenSort S A` are those of `A`, the same terms;
2. *arrows*: a constellation is a case-defined arrow between two lifted sorts exactly when it is
   one between the generated types (`arrowQuotientLiftArrowsAt S`);
3. *`≃_c`*: it is kept and reflected (`arrowQuotientLiftEquivCAt S`);
4. *relations*: a constellation has the same relation `R_f` at the two locations;
5. *objects*: `liftGenSort S` is injective.

Clauses 2 and 3 are the hypotheses of the map `arrowQuotientLift`. No value is enumerated: the
statement is about every term. -/
def arrowQuotientLiftConservative : Prop :=
  ∀ S : SortSignature,
    (∀ (A : CaseSort genSignature.Base) (v : Term signature),
      IsValue S (liftGenSort S A) v ↔ IsValue genSignature A v) ∧
    arrowQuotientLiftArrowsAt S ∧ arrowQuotientLiftEquivCAt S ∧
    (∀ (A B : CaseSort genSignature.Base) (f : RawConstellation signature)
        (x y : Term signature),
      arrowQuotientRel (liftGenSort S A) (liftGenSort S B) f x y ↔ arrowQuotientRel A B f x y) ∧
    ∀ A B : CaseSort genSignature.Base, liftGenSort S A = liftGenSort S B → A = B

/-- **The statement: the embedding on the classes, between the owner's instances** (target, proved
in `CaseTyped.Naturals.GeneratedEmbedding`: `arrowQuotientLiftClasses_holds`; ledger G3.PM, given
S0.*, S1.wire and L.hMGU; IK report l. 445, "M_c^gen is the full subcategory of M_c^N on the
finite types, with the same hom-sets, ≃_c and composition"), over every sort signature `S` and
every proof of the two statements that the map reads:
1. *the map on representatives*: the class of a representative goes to the class of the same
   constellation;
2. *faithful and full on the generated types*: on each hom-type the map is injective, and
   surjective onto the classes between the lifted sorts;
3. *actual composites*: an execution of the wired cut of two representatives is one of the cut of
   their images, and conversely: `CompositeExecution` mentions no signature;
4. *identities*: the identity class at `A` goes to the identity class at `liftGenSort S A`;
5. *composition*: the composite of two classes goes to the composite of their images, for every
   proof of the statements that the two compositions read; the existence of composites is among
   them, and `HMGU` gives it on both sides;
6. *relations*: a class and its image have one relation.

A bijection of classes on each hom-type, the identity on constellations; clauses 4 and 5 are
equalities of classes, and clause 6 an equality of relations. Nothing is said of the classes
between sorts in which a base sort occurs, and no equivalence of categories is stated. -/
def arrowQuotientLiftClasses : Prop :=
  ∀ (S : SortSignature) (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S),
    (∀ (A B : CaseSort genSignature.Base) (f : ArrowQuotientRep A B),
      arrowQuotientLift ha he (ArrowQuotientHom.ofRep f) =
        ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha f)) ∧
    (∀ A B : CaseSort genSignature.Base,
      Function.Injective (arrowQuotientLift ha he : ArrowQuotientHom A B → _) ∧
        Function.Surjective (arrowQuotientLift ha he : ArrowQuotientHom A B → _)) ∧
    (∀ (A B C : CaseSort genSignature.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
        (E : RawConstellation signature),
      CompositeExecution 1 (arrowQuotientLiftRep ha f).1 (arrowQuotientLiftRep ha g).1 E ↔
        CompositeExecution 1 f.1 g.1 E) ∧
    (∀ (hι : arrowQuotientIdentityAt genSignature) (hι' : arrowQuotientIdentityAt S)
        (A : CaseSort genSignature.Base),
      arrowQuotientLift ha he (ArrowQuotientHom.id hι A) =
        ArrowQuotientHom.id hι' (liftGenSort S A)) ∧
    (∀ (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
        (hc : arrowQuotientCongrAt genSignature) (hex' : arrowQuotientExecutionsAt S)
        (hA' : arrowQuotientLemmaAAt S) (hc' : arrowQuotientCongrAt S)
        (A B C : CaseSort genSignature.Base) (p : ArrowQuotientHom A B)
        (q : ArrowQuotientHom B C),
      arrowQuotientLift ha he (ArrowQuotientHom.comp hex hA hc p q) =
        ArrowQuotientHom.comp hex' hA' hc' (arrowQuotientLift ha he p)
          (arrowQuotientLift ha he q)) ∧
    ∀ (hs : arrowQuotientSeparationAt genSignature) (hs' : arrowQuotientSeparationAt S)
      (A B : CaseSort genSignature.Base) (p : ArrowQuotientHom A B),
      ArrowQuotientHom.rel hs' (arrowQuotientLift ha he p) = ArrowQuotientHom.rel hs p

/-- **The statement: #498's category of case-defined arrows between generated types is embedded,
fully and faithfully, in #531's category at N** (target, proved in
`CaseTyped.Naturals.GeneratedEmbedding`: `arrowQuotientGeneratedEmbedding_holds`, with the record
`arrowQuotientGeneratedTransfer`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; IK report
§1.9, l. 445: "M_c^gen is the full subcategory of M_c^N on the finite types, with the same
hom-sets, ≃_c and composition"; the review of #531, 6165264900, item 8: "P1 fully faithful
embedding of the finite generated subcategory"), for the map `arrowQuotientLift` at
`natSignature`, read from `CaseHom A B` to `NatHom (liftGenSort natSignature A)
(liftGenSort natSignature B)`, which are the owner's hom-types by definition, at every proof of
the two statements that it reads:
1. *faithful and full on the generated types*: on each hom-type the map is injective, and
   surjective onto the classes of `M_c^N` between the two lifted types;
2. *the same constellations*: the class of a representative `f` goes to the class of every
   representative at N with `f`'s constellation;
3. *identities*: the identity class at `A` goes to the identity class at the lifted type;
4. *composition*: with principal unifiers, which both compositions take, the composite of two
   classes by execution goes to the composite of their images.

With the generated types as indices, the identity as the object map of `caseArrowCategory hMGU`
and `liftGenSort natSignature` as that of `natCaseArrowCategory hMGU`, these are the fields of a
`LocalisedStellar.FullyFaithfulTransfer` between the two. Full and faithful on the generated
types: nothing is said of the arrows from or to `N`, and no equivalence of categories is stated. -/
def arrowQuotientGeneratedEmbedding : Prop :=
  ∀ (ha : arrowQuotientLiftArrowsAt natSignature) (he : arrowQuotientLiftEquivCAt natSignature),
    (∀ A B : CaseSort genSignature.Base,
      Function.Injective (arrowQuotientLift ha he :
        CaseHom A B → NatHom (liftGenSort natSignature A) (liftGenSort natSignature B)) ∧
      Function.Surjective (arrowQuotientLift ha he :
        CaseHom A B → NatHom (liftGenSort natSignature A) (liftGenSort natSignature B))) ∧
    (∀ (A B : CaseSort genSignature.Base) (f : CaseArrowRep A B)
        (f' : NatArrowRep (liftGenSort natSignature A) (liftGenSort natSignature B)),
      f'.1 = f.1 → arrowQuotientLift ha he (CaseHom.ofRep f) = NatHom.ofRep f') ∧
    (∀ A : CaseSort genSignature.Base,
      arrowQuotientLift ha he (CaseHom.id A) = NatHom.id (liftGenSort natSignature A)) ∧
    ∀ (hMGU : HMGU) (A B C : CaseSort genSignature.Base) (p : CaseHom A B) (q : CaseHom B C),
      arrowQuotientLift ha he (CaseHom.comp hMGU p q) =
        NatHom.comp hMGU (arrowQuotientLift ha he p) (arrowQuotientLift ha he q)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
