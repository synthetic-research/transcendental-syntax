import Experiments.CaseTyped.ArrowQuotient
import Experiments.CaseTyped.GeneratedLift

/-!
# R_c⁺: the embedding of the generated types' classes in the classes over any signature, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, at the quotient owner and over every sort
signature `S`, the embedding of the classes of case-defined arrows between generated types in the
classes between their lifts (`liftGenSort S`): the map, the two statements that it reads, and the
two targets on representatives and on classes. Their proofs are `CaseTyped.GeneratedEmbedding`'s.
It is the generic embedding that the review of #542 asks to live below both instances
(6171532939, item 7: "then the generic embedding spec/proofs can live below both instances"), and
the review of #548 sets next (6173764333, item 6). Its instance at N, for the two existing
categories, stays `CaseTyped.Naturals.GeneratedEmbeddingTargets`'
(`arrowQuotientGeneratedEmbedding`).

**What `S` ranges over.** A sort signature, as for the quotient owner (`CaseTyped.ArrowQuotient`):
the raw signature of terms, R00's `signature`, is the same for every `S`, and nothing here
abstracts over the syntax of terms.

**What it defines**, over a sort signature `S`.
- *The two statements that the map reads* (`arrowQuotientLiftArrowsAt`,
  `arrowQuotientLiftEquivCAt`): at the fixed typing, a constellation is a case-defined arrow
  between the lifted sorts `liftGenSort S A` and `liftGenSort S B` exactly when it is one between
  the generated types `A` and `B`; and two constellations are `≃_c` at the one location exactly
  when they are at the other.
- *The map* (`arrowQuotientLiftRep`, `arrowQuotientLift`): a representative of an arrow `A → B`
  between generated types is read as a representative between the lifted sorts, the same
  constellation; and a class goes to the class of its representatives, the same for all of them.
  From the owner's hom-types at `genSignature` to its hom-types at `S`.

**What it states.** Each is a target, proved in `CaseTyped.GeneratedEmbedding` as `X_holds`.
1. `arrowQuotientLiftConservative`, on terms and representatives, over every sort signature: the
   closed values of a lifted sort are those of the generated type, the same terms; the case-defined
   arrows are kept and reflected; `≃_c` is kept and reflected; a constellation has one relation
   on both sides; and the lift is injective on the generated types.
2. `arrowQuotientLiftClasses`, on classes, over every sort signature: the map is injective and
   surjective on each hom-type; an actual composite of two representatives is one of their images,
   and conversely; the map keeps the identity classes, the composition of classes, and the
   relation of a class.

**Which equality each clause states.** The values: equality of terms. Arrows and `≃_c`: the same
constellations satisfy the same predicate, an iff. Relations: equality of relations between closed
terms. Actual composites: the same proposition, `CompositeExecution` mentioning no signature. The
hom-types: **a bijection of classes** that is the identity on the underlying constellations, not
an equality of types. Identities and composition: equalities of classes.

**Where they were, and their old names.** Until the helpers' consolidation these declarations were
`CaseTyped.Naturals.GeneratedEmbeddingTargets`', in the namespace `Naturals`, with the same text.
They are stated here under the same names in the base namespace, and that module keeps each old
name as a thin wrapper at its type, with the statement at N,
`Naturals.arrowQuotientGeneratedEmbedding`.

**Source contract.**
- IK's report, §1.9, ll. 443–445: "At {i: A, o: B} with A and B finite, typing and sorted
  constructors exclude N-sorted variables, 0 and s. So the constellations, tests and verdicts are
  those of R_c⁺, unchanged"; "M_c^gen is the full subcategory of M_c^N on the finite types, with
  the same hom-sets, ≃_c and composition"; read-only in the Gate 0 notes
  (reports/IK-final-report.md).
- The review of #525 (6164060826), item 7: "explicit finite-signature embedding follows only once
  defined"; the review of #531 (6165264900), item 8: "P1 fully faithful embedding of the finite
  generated subcategory (transport typed terms, arrows, EquivC and actual composition; no new value
  enumeration at N)".
- The reviews of #542 (6171532939, item 7) and of #548 (6173764333, item 6), for the placement.

**Reading choices, where the sources leave room.**
- *"The same hom-sets" is a bijection.* The sources identify the two hom-sets; in Lean they are
  two types, and the statement is the map between them, a bijection that is the identity on
  constellations.
- *"The finite types" are the lifted generated types*, read syntactically; that every sort with
  finitely many closed values has that form is another assertion, made at N only
  (`CaseTyped.Naturals.GeneratedEmbeddingImage`).
- *The map takes its two statements as hypotheses*, as the owner's operations do; it depends on
  them through proofs only.
- *Composition is kept at every proof of the statements that the owner's composition reads.* The
  existence of composites is one of them; `HMGU` gives it.

**What is not claimed.**
- *Anything about arrows between sorts in which a base sort occurs*: the embedding is full and
  faithful on the generated types, and says nothing else of the category over `S`.
- *An equivalence of categories*: no inverse functor is stated.
- *A new enumeration of values*: the values of a lifted sort are those of the generated type, by
  `isValue_liftGenSort_iff`, and no carrier is listed.
- *Products, a terminal object or coproducts*, or that the embedding keeps them: full faithfulness
  does not give it against every object of the target.
- *That composites exist with no `HMGU`*, a natural-number object, recursion, or anything about
  dependent or higher types or univalence.

**Choice.** `arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`, `arrowQuotientLiftRep`,
`arrowQuotientLift` and `arrowQuotientLiftConservative` use no `Classical.choice`.
`arrowQuotientLiftClasses` mentions `CompositeExecution` and the chosen composite of the owner's
composition, which use it.

**Ledger** (plan §4). Scope: base. Targets (kind generated, lean proved: each is proved in
`CaseTyped.GeneratedEmbedding`): `arrowQuotientLiftConservative` (G3.PM, given S0.*) and
`arrowQuotientLiftClasses` (G3.PM, given S0.*, S1.wire and L.hMGU). Support:
`arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`, `arrowQuotientLiftRep` and
`arrowQuotientLift` (G3.PM). Each row is the old name's, with this module and the base scope.
Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ArrowQuotient`, for the owner's hom-types and operations;
`CaseTyped.GeneratedLift`, for `liftGenSort`. No module of an extension, no proof module and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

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
lifts** (target, proved in `CaseTyped.GeneratedEmbedding`:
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
in `CaseTyped.GeneratedEmbedding`: `arrowQuotientLiftClasses_holds`; ledger G3.PM, given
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

end TranscendentalSyntax.MLL.CaseTyped
