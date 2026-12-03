import Experiments.CaseTyped.ArrowQuotient
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.GeneratedEmbeddingTargets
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
bundle, on the classes, of the conservativity on constellations (`conservativeVerdicts_at`,
`conservativeEquivC_at`, `conservativeArrows_at`), and it is stated first at the quotient owner
over a sort signature: from the owner's instance at `genSignature` to its instance at any sort
signature. Statement first: this module holds the definitions and every target as a
`def … : Prop`, **with no proof but those a definition needs**, and nothing here is a hypothesis of
a definition of an existing module. The statements were committed before any proof; the three
targets are now proved, each in full.

**The generic embedding, and its old names here.** The map and the two statements over every sort
signature are the base's since the helpers' consolidation (the review of #548, 6173764333, item 6;
the review of #542, 6171532939, item 7: "then the generic embedding spec/proofs can live below
both instances"): `CaseTyped.GeneratedEmbeddingTargets` states them, with the same text and the
same names in the base namespace, and `CaseTyped.GeneratedEmbedding` proves them. This module keeps
each old name at its type, as a thin wrapper of the base declaration of the same name:
- *the two statements that the map reads* (`arrowQuotientLiftArrowsAt`,
  `arrowQuotientLiftEquivCAt`): at the fixed typing, a constellation is a case-defined arrow
  between the lifted sorts `liftGenSort S A` and `liftGenSort S B` exactly when it is one between
  the generated types `A` and `B`; and two constellations are `≃_c` at the one location exactly
  when they are at the other;
- *the map* (`arrowQuotientLiftRep`, `arrowQuotientLift`): a representative of an arrow `A → B`
  between generated types is read as a representative between the lifted sorts, the same
  constellation; and a class goes to the class of its representatives;
- *the two targets over every sort signature* (`arrowQuotientLiftConservative`,
  `arrowQuotientLiftClasses`), the base's statements, proved there.

**What it states at N.** `arrowQuotientGeneratedEmbedding`, at N, for the two existing categories:
the map `CaseHom A B → NatHom (liftGenSort natSignature A) (liftGenSort natSignature B)` is
injective and surjective, it sends the class of a constellation to the class of the same
constellation, it keeps identities and, under `HMGU`, composition. These are the fields of a
`LocalisedStellar.FullyFaithfulTransfer` from `caseArrowCategory hMGU` to
`natCaseArrowCategory hMGU`, indexed by the generated types; the proofs bundle the record
(`arrowQuotientGeneratedTransfer`, in `CaseTyped.Naturals.GeneratedEmbedding`), and, between the
owner's instances, `arrowQuotientLiftTransfer`.

**Which equality each clause states.** The hom-types: **a bijection of classes** that is the
identity on the underlying constellations, not an equality of types: a class at `genSignature` and
a class at N are quotients of two subtypes of the constellations, at two signatures. Identities and
composition: equalities of classes.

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
  above. `CaseTyped.GeneratedLiftProofs`, whose theorems this bundles, and its header on how the
  Lean proof of conservativity departs from the sources' argument.

**Reading choices, where the sources leave room.**
- *"The same hom-sets" is a bijection*, as `CaseTyped.GeneratedEmbeddingTargets` reads it.
- *"The finite types" are the lifted generated types.* A sort of `S` is `liftGenSort S A` for a
  generated type `A` exactly when no base sort occurs in it (`unliftGenSort`); at N these are the
  types with no `N`. This reads "finite" syntactically. That every sort with finitely many closed
  values has that form is another assertion: no statement here needs it, and none makes it. At N
  it is `CaseTyped.Naturals.GeneratedEmbeddingImage`'s (`generatedEmbeddingFiniteSorts_holds`).
  The embedding is indexed by the generated types.
- *Stated at the owner, then at N.* The base's two targets are over every sort signature, between
  the owner's instances; the target here is their instance at `natSignature`, read at `CaseHom` and
  `NatHom`, which are the owner's hom-types by definition (`CaseTyped.ArrowQuotientGenerated`,
  `CaseTyped.Naturals.ArrowQuotient`).
- *Composition is kept at every proof of the statements that the owner's composition reads.* The
  existence of composites is one of them; `HMGU` gives it on both sides, and the target here states
  the clause under `HMGU`, as `CaseHom.comp` and `NatHom.comp` take it.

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
`CaseTyped.Naturals.GeneratedEmbedding`): `arrowQuotientLiftConservative` (G3.PM, given S0.*),
`arrowQuotientLiftClasses` (G3.PM, given S0.*, S1.wire and L.hMGU) and
`arrowQuotientGeneratedEmbedding` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). Support:
`arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`, `arrowQuotientLiftRep` and
`arrowQuotientLift` (G3.PM). Each row is unchanged; the base declarations of the same names have
rows of their own. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.GeneratedEmbeddingTargets`, for the base's statements and map, which the
old names here wrap; `CaseTyped.ArrowQuotient`, for the owner's hom-types and operations;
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
exactly when it is a case-defined arrow `A → B`. The base's `CaseTyped.arrowQuotientLiftArrowsAt`,
under its old name. No choice. -/
def arrowQuotientLiftArrowsAt (S : SortSignature) : Prop :=
  CaseTyped.arrowQuotientLiftArrowsAt S

/-- **`≃_c` between two lifted sorts is `≃_c` between the generated types, at the fixed typing,
over `S`** (support, a statement's shape; ledger G3.PM; IK report l. 445, "the same … ≃_c"): two
constellations are `≃_c` at the location of `⊢ (liftGenSort S A)^⊥, liftGenSort S B` exactly when
they are at the location of `⊢ A^⊥, B`. The base's `CaseTyped.arrowQuotientLiftEquivCAt`, under its
old name. No choice. -/
def arrowQuotientLiftEquivCAt (S : SortSignature) : Prop :=
  CaseTyped.arrowQuotientLiftEquivCAt S

/-! ## The map -/

section Map

variable {S : SortSignature} {A B : CaseSort genSignature.Base}

/-- **A representative between generated types, read between the lifted sorts** (support; ledger
G3.PM): the same constellation, a case-defined arrow `liftGenSort S A → liftGenSort S B` by
`arrowQuotientLiftArrowsAt S`, its hypothesis. The base's `CaseTyped.arrowQuotientLiftRep`, under
its old name. No choice. -/
def arrowQuotientLiftRep (ha : arrowQuotientLiftArrowsAt S) (f : ArrowQuotientRep A B) :
    ArrowQuotientRep (liftGenSort S A) (liftGenSort S B) :=
  CaseTyped.arrowQuotientLiftRep ha f

/-- **The embedding on the classes** (support; ledger G3.PM; IK report l. 445, "M_c^gen is the
full subcategory of M_c^N on the finite types"): a `≃_c`-class of case-defined arrows `A → B`
between generated types goes to the class of its representatives read between the lifted sorts.
From the owner's hom-type at `genSignature` to its hom-type at `S`. The base's
`CaseTyped.arrowQuotientLift`, under its old name. No choice. -/
def arrowQuotientLift (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S) :
    ArrowQuotientHom A B → ArrowQuotientHom (liftGenSort S A) (liftGenSort S B) :=
  CaseTyped.arrowQuotientLift ha he

end Map

/-! ## The targets -/

/-- **The statement: the generated types' terms, arrows, `≃_c` and relations are those of their
lifts** (target, proved in `CaseTyped.Naturals.GeneratedEmbedding`:
`arrowQuotientLiftConservative_holds`; ledger G3.PM, given S0.*; IK report §1.9, ll. 443–445; the
review of #531, 6165264900, item 8): over every sort signature, the values, the arrows, `≃_c` and
the relations are kept and reflected, and the lift is injective. The base's
`CaseTyped.arrowQuotientLiftConservative`, under its old name, which states it clause by clause. -/
def arrowQuotientLiftConservative : Prop :=
  CaseTyped.arrowQuotientLiftConservative

/-- **The statement: the embedding on the classes, between the owner's instances** (target, proved
in `CaseTyped.Naturals.GeneratedEmbedding`: `arrowQuotientLiftClasses_holds`; ledger G3.PM, given
S0.*, S1.wire and L.hMGU; IK report l. 445, "M_c^gen is the full subcategory of M_c^N on the
finite types, with the same hom-sets, ≃_c and composition"): over every sort signature and every
proof of the two statements that the map reads, the map is a bijection of classes on each
hom-type, the identity on constellations, with the same actual composites, keeping identities,
composition and the relation of a class. The base's `CaseTyped.arrowQuotientLiftClasses`, under its
old name, which states it clause by clause. -/
def arrowQuotientLiftClasses : Prop :=
  CaseTyped.arrowQuotientLiftClasses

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
