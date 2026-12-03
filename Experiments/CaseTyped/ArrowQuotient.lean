import Experiments.CaseTyped.ChainExecutions
import Experiments.CaseTyped.Grounding
import Experiments.CaseTyped.Targets
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺: one quotient of case-defined arrows up to `≃_c`, over any sort signature, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the owner
that the review of #531 asks (6165264900, item 7: "The next categorical consolidation should
extract one signature-general fixed-typing quotient owner, parameterized by SortOracle, typed
filler and the hypotheses used by generic composition/separation, not by an enumeration of values.
Keep finite realization and FinSet comparison separate. Instantiate both old CaseHom and NatHom;
preserve existing public types/definitions where possible and test any proposed definitional
compatibility, not merely matching statement types"; item 8: "P0 signature-general quotient
consolidation before porting products/terminal/coprod from #527/#529"). Two categories of
case-defined arrows up to `≃_c` were built in parallel, declaration for declaration: #498's at the
generated types (`CaseTyped.ArrowCategory`: `CaseHom`, `caseArrowCategory`) and #531's at N
(`CaseTyped.Naturals.Category`: `NatHom`, `natCaseArrowCategory`). This is the one construction,
over a sort signature `S`, that both repeated. Statement first: this module holds the definitions
and every target as a `def … : Prop`, **with no proof but those a definition needs**. The
statements were committed before any proof; the six targets are now proved, each in full, five in
`CaseTyped.ArrowQuotientProofs` and `arrowQuotientNoInitial` in
`CaseTyped.ArrowQuotientNoInitial`.

**It is the owner in fact, since the switch-over** (the review of #542, 6171532939, item 3: "Now
make ArrowQuotient/Proofs the actual canonical owner, keeping old public names as thin
instances/wrappers and their exact types"). `CaseTyped.ArrowCategory` and
`CaseTyped.Naturals.Category` define their setoids, their identities, their compositions, their
categories and their laws from this module and its proofs, at `genSignature` and at
`natSignature`, each under the name and at the statement it had. No target of this module is
assumed there: the operations take the seven statements at their proofs for the signature
(`CaseTyped.ArrowQuotientProofs`). The typing lemmas, which existed three times, have one proof,
in `CaseTyped.ArrowPlacement`. What keeps its own text in the two instances, and is this module's by
definition: the fixed typings `arrowTyping` and `natArrowTyping`, the types of representatives
`CaseArrowRep` and `NatArrowRep`, `natArrowRel`, and the generated types' hom-type `CaseHom` with
its class map `CaseHom.ofRep`, the quotient by the owner's setoid and its quotient map
(`CaseTyped.ArrowCategory`'s header says why); `NatHom` and `NatHom.ofRep` are written as
`ArrowQuotientHom` and its class map. `CaseTyped.ArrowQuotientGenerated` and
`CaseTyped.Naturals.ArrowQuotient` check by `rfl` that every type, operation and category of the
two is this construction's.

**What `S` ranges over.** A sort signature: base sorts, and base constructors with their sorts and
the codes of their symbols. The raw signature of terms, R00's `signature`, is the same for every
`S`: a constructor is one of its symbols. Each statement holds under the premises that it names,
a sort oracle, a code of the sorts or a closed value of each sort. Nothing here abstracts over
the syntax of terms, or is claimed of an extension of it.

**What it defines**, over a sort signature `S`.
- *The hom-types*: the typing of `⊢ A^⊥, B` fixed for the arrows `A → B` (`arrowQuotientTyping`),
  the case-defined representatives (`ArrowQuotientRep`), their relation `R_f`
  (`arrowQuotientRel`), `≃_c` as a setoid on them (`arrowQuotientSetoid`), and the quotient
  hom-type with the class of a representative (`ArrowQuotientHom`, `ArrowQuotientHom.ofRep`).
  They read nothing of `S` but its sorts: no sort oracle, no value, no `HMGU`.
- *The seven statements that the construction reads*, each at the fixed typing, over `S`: the
  identity star is a representative (`arrowQuotientIdentityAt`); the wired cut of two
  representatives has an execution (`arrowQuotientExecutionsAt`); every such execution is a
  representative with the relation `R_g ∘ R_f` (`arrowQuotientLemmaAAt`, Lemma A); `≃_c` is a
  congruence for it (`arrowQuotientCongrAt`); the identity star is a unit
  (`arrowQuotientUnitsAt`); composition is associative (`arrowQuotientAssocAt`); and two
  representatives are `≃_c` exactly when they have one relation (`arrowQuotientSeparationAt`,
  Result S). They are the base's composition statements, the identity's membership and D1-b, read
  at the fixed typing, which is the form in which the classes need them.
- *The operations, each from the statements it reads*: the identity representative and class
  (`ArrowQuotientRep.id`, `ArrowQuotientHom.id`), from the first; a chosen composite of two
  representatives (`ArrowQuotientRep.comp`), from the second and the third; composition on the
  classes (`ArrowQuotientHom.comp`), from the second, the third and the fourth; and the relation
  of a class (`ArrowQuotientHom.rel`), from the seventh.
- *The category, from the classes' laws* (`arrowQuotientClassLawsAt`, `arrowQuotientCategoryOf`):
  as `LocalisedStellar.CategoryData`, with the sorts of `S` as objects and `ArrowQuotientHom` as
  hom-types; its hypothesis is the unit and associativity equations of the classes.

**What it states.** Each is a target, proved as `X_holds`: the first five in
`CaseTyped.ArrowQuotientProofs`, the sixth in `CaseTyped.ArrowQuotientNoInitial`.
1. `arrowQuotientTypingImmaterial`: at every assignment of `A` and `B` to two atoms, the location
   of `⊢ A^⊥, B` and its case-defined arrows are the fixed typing's; and the atom of a cut is
   immaterial to its composites.
2. `arrowQuotientStatements`: the seven statements hold, each from exactly what it reads. The
   identity star is a representative over a signature with a closed value of each sort. A cut of
   two representatives has an execution with principal unifiers (`HMGU`), and nothing else. Lemma
   A, congruence, the unit laws and associativity hold over a signature with a sort oracle, a code
   of its sorts and a closed value of each sort, with no global `HMGU` premise: they are about
   supplied executions. Result S holds over a signature with a sort oracle.
3. `arrowQuotientClasses`: two representatives have one class exactly when they are `≃_c`; every
   class has a representative; every actual cut of two representatives computes the composite of
   their classes, whichever execution the composition chose; and the unit and associativity
   equations of the classes follow from the unit and associativity statements.
4. `arrowQuotientCategoryExists`: over a signature with a sort oracle, a code of its sorts and a
   closed value of each sort, and with `HMGU`, the hypotheses of `arrowQuotientCategoryOf` hold: the
   category of case-defined arrows up to `≃_c` over `S` exists, as
   `LocalisedStellar.CategoryData`.
5. `arrowQuotientRelation`: the relation of a class is that of each of its representatives, and it
   is injective on each hom-type; it sends the identity class to the diagonal of the closed
   values, and a composite to the relational composite.
6. `arrowQuotientNoInitial`: over a signature with a sort oracle and a closed value of each sort,
   every sort has two distinct classes into `2 = 1 + 1`, and no sort has exactly one class into
   every sort.

**The hypotheses, said exactly.** The base proves the five composition statements over any sort
signature (`compositionExecutions_at`, `compositionLemmaA_at`, `compositionCongr_at`,
`compositionUnits_at`, `compositionAssoc_at`, in `CaseTyped.Composition`), from a sort oracle
`O : SortOracle S`, a code of the sorts `K : SortCode S` and a closed value `d s` of each sort;
they are named `…At S` in `CaseTyped.Naturals.Targets`, a module of an extension, which this one
may not import. So the construction takes what it reads as statements at the fixed typing,
written here, and target 2 says where each comes from.
- *The hom-types and `ofRep`* read nothing.
- *The identity class* reads `arrowQuotientIdentityAt`: a closed value of each sort
  (`caseArrow_idArrow_at`).
- *The chosen composite of two representatives* reads `arrowQuotientExecutionsAt`, the one place
  where `HMGU` enters (`composite_exists_execution_at`, the lemma behind the existence clause of
  `compositionExecutions_at`: it takes neither a sort oracle, nor a code, nor a value), and
  `arrowQuotientLemmaAAt` (`compositionLemmaA_at`).
- *Composition on the classes*, and that every actual cut computes it, read those two and
  `arrowQuotientCongrAt` (`compositionCongr_at`).
- *The unit equations* read `arrowQuotientUnitsAt` besides (`compositionUnits_at`), and
  *associativity* reads `arrowQuotientAssocAt` (`compositionAssoc_at`).
- *The relation of a class* reads `arrowQuotientSeparationAt`: a sort oracle, D1-b's
  (`equivC_iff_arrowRel`). Its half `≃_c ⟹ one relation` makes the relation well defined, and
  its other half makes it injective. `SortOracle.classical` gives an oracle for every signature,
  by choice, which D1-b's proof uses in any case.
- *No initial object* reads the hom-types only, with a sort oracle and a closed value of each
  sort (`CoproductContexts.constArrowsApart_at`, `CoproductContexts.noInitialType_at`).

No enumeration of the values of a sort is a hypothesis, and no finiteness of a sort.

**Source contract.** The review of #531 (6165264900), items 7 and 8, quoted above, and its item 5
on the wording: "Keep wording 'no global HMGU premise' rather than 'no principal unifiers' for
laws on supplied executions, since these already include principal-solution witnesses." The reply
to it (its item 2: "One quotient owner over any signature: the fixed-typing quotient, instantiated
at the generated types and at N, before products, the terminal object and coproducts go to N").
For the two constructions that this one generalises: TFa's brief, l. 99 ("M_c^gen: single-leaf
generated types, with case-defined arrows up to ≃_c"), and the reviews of #496 and #498 that
`CaseTyped.ArrowCategory` follows ("Keep HMGU explicit; do not replace operational composition
with relational composition … account for the fixed typing assignment/indexing"; "construct the
thin quotient interface under explicit HMGU, with comp chosen from exists_composite_arrowTyping and
well-defined by composite_congr_arrowTyping"); IK's report, l. 76 ("K1: theorem. M_c^N is a
category"), §1.4, ll. 265–272 (A4), and §1.5, l. 286 ("M_c^N is a category, by A4. M_c^N(A, B) =
{exhaustive admissible arrows}/≃_c"); and, for the absence of an initial object, IK's report,
l. 335 ("No initial object. Every type has a closed value, and const a ≄_c const b : I → 2").
Read-only in the Gate 0 notes (src/TFa-brief.md, reports/IK-final-report.md). The sources state the
two categories, at the generated types and at N; that one construction over a sort signature gives
both is this consolidation's, and no source's.

**Reading choices, where the sources leave room.**
- *The typing is fixed at the atoms `0` and `1`*, as `arrowTyping` and `natArrowTyping` fix it,
  so that a hom-type depends on its two sorts alone; target 1 says that nothing depends on it.
- *The definitions are those that the two categories had, letter for letter*, with `S` for
  `genSignature` or `natSignature`, so that each of their declarations could be compared with its
  instance by `rfl`, and not only through a bijection, and then be defined as that instance with
  no change of its type.
- *The construction takes statements, not data.* The operations depend on the sort oracle, the
  code and the values only through proofs, so they take the statements those prove. A composite
  is chosen by `Classical.choose` from the existence statement itself, so two proofs of that
  statement give one composition, by `rfl`, whether or not they use `HMGU`. The statement is
  about the cuts of all the case-defined representatives: existence for some of them, or on the
  classes only, does not prove it. And nothing is said of two supplied executions of one cut but
  what congruence gives, that they are `≃_c`.
- *Composition is `ArrowQuotientHom.comp … f g`, `f` first*, as `CompositeExecution` reads its
  factors and as `CaseHom.comp` and `NatHom.comp` do; `arrowQuotientCategoryOf`'s `comp g f` is
  `g ∘ f`.
- *The relation of a class goes to relations between closed terms*, as `NatHom.rel` does. The
  comparison with functions between value types (`CaseHom.toFun`) is the generated types' own,
  and stays there: no value type is built over `S`.
- *`2` is written `1 + 1`*, `.sum .one .one`, a sort of every signature.

**What is not claimed.**
- *Products, a terminal object or coproducts* over `S` or at N: they are the next step, on this
  owner.
- *The comparison with finite sets or with PM*: `CaseHom.toFun` and `NatHom.toPMHom` are the two
  instances' own, and neither is generalised here.
- *That composition needs no principal unifiers*: the existence of composites is a hypothesis of
  composition, which `HMGU` gives. Nothing here derives it otherwise.
- *That the statements hold at every signature*: Lemma A and the laws are claimed where the base
  proves them, with a sort oracle, a code of the sorts and a closed value of each sort; nothing is
  said at a signature with an uninhabited sort.
- *An `IsInitial` in `LocalisedStellar.CategoryData`*, a natural-number object, recursion, an
  equivalence of categories, or anything about dependent or higher types or univalence.
- *That the arrows are the classes of all the members of `⊢ A^⊥, B`*: they are those of the
  case-defined arrows.

**Choice.** No `Classical.choice`: `arrowQuotientTyping`, `ArrowQuotientRep`, `arrowQuotientRel`,
`arrowQuotientSetoid`, `ArrowQuotientHom`, `ArrowQuotientHom.ofRep`, `arrowQuotientIdentityAt`,
`arrowQuotientSeparationAt`, `ArrowQuotientRep.id`, `ArrowQuotientHom.id`, `ArrowQuotientHom.rel`
and the statement `arrowQuotientNoInitial`. The five statements `arrowQuotientExecutionsAt` to
`arrowQuotientAssocAt` mention `CompositeExecution`, and through it `WiredCutExecution` and
`SiteRelocation.relocate`, which use it, as the base's composition targets do; so do the targets
`arrowQuotientTypingImmaterial`, `arrowQuotientStatements`, `arrowQuotientClasses`,
`arrowQuotientCategoryExists` and `arrowQuotientRelation`. `ArrowQuotientRep.comp` chooses a
composite by `Classical.choose`, and `ArrowQuotientHom.comp`, `arrowQuotientClassLawsAt` and
`arrowQuotientCategoryOf` inherit it.

**Ledger** (plan §4). Scope: base. Targets (kind generated, lean proved: each is proved in
`CaseTyped.ArrowQuotientProofs`, but the last, in `CaseTyped.ArrowQuotientNoInitial`):
`arrowQuotientTypingImmaterial` (G1.comp, given S0.*); `arrowQuotientStatements`,
`arrowQuotientClasses` and `arrowQuotientCategoryExists` (G1.comp, given S0.*, S1.wire and
L.hMGU); `arrowQuotientRelation` (G1.eqc, given S0.*, S1.wire and L.hMGU, its clause on composites
taking the existence that `HMGU` gives); and `arrowQuotientNoInitial` (G1.comp, given S0.*).
Support: `arrowQuotientTyping` (S0.sequent); `ArrowQuotientRep`, `arrowQuotientSetoid`,
`ArrowQuotientHom`, `ArrowQuotientHom.ofRep`, the statements `arrowQuotientIdentityAt` to
`arrowQuotientAssocAt`, `ArrowQuotientRep.id`, `ArrowQuotientRep.comp`, `ArrowQuotientHom.id`,
`ArrowQuotientHom.comp`, `arrowQuotientClassLawsAt` and `arrowQuotientCategoryOf` (G1.comp);
`arrowQuotientRel`, `arrowQuotientSeparationAt` and `ArrowQuotientHom.rel` (G1.eqc). Supplied
here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for `CompositeExecution`, `rootSite` and `Fixtures.idArrow`, and
through it `CaseTyped.Behaviours` (`CaseArrow`, `EquivC`, `arrowLocation`),
`CaseTyped.Constellations` (`ArrowRel`) and `CaseTyped.Execution` (`HMGU`);
`CaseTyped.Grounding`, for `SortOracle`; `CaseTyped.ChainExecutions`, for `SortCode`;
`LocalisedStellar.CategoryData`, for the record `CategoryData`, which is model-free. No module of
an extension and no calibration module. It imports neither `CaseTyped.Composition`, which its
proofs use, nor `CaseTyped.ArrowCategory`, which rests on it since the switch-over, through
`CaseTyped.ArrowQuotientProofs`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The hom-types -/

section HomTypes

variable {S : SortSignature}

/-- **The typing of `⊢ A^⊥, B` fixed for the arrows `A → B`, over a sort signature** (support;
ledger S0.sequent; the review of #496, for the generated types: "account for the fixed typing
assignment/indexing"): the atom `0` of sort `A`, the atom `1` of sort `B`, and no other atom typed.
It makes a hom-type depend on `A` and `B` alone, and it is immaterial
(`arrowQuotientTypingImmaterial`). `arrowTyping` and `natArrowTyping` are its instances at the
generated types and at N. No choice. -/
def arrowQuotientTyping (A B : CaseSort S.Base) : Nat → Option (CaseSort S.Base)
  | 0 => some A
  | 1 => some B
  | _ => none

/-- **The case-defined representatives of the arrows `A → B`, over a sort signature** (support;
ledger G1.comp; TFa brief l. 99, "case-defined arrows up to ≃_c"; IK report l. 286): the
constellations that are case-defined arrows at the fixed typing `arrowQuotientTyping A B`.
`CaseArrowRep` and `NatArrowRep` are its instances. No choice. -/
abbrev ArrowQuotientRep (A B : CaseSort S.Base) : Type :=
  {f : RawConstellation signature // CaseArrow (arrowQuotientTyping A B) 0 1 f}

/-- **`R_f`, at the fixed typing, over a sort signature** (support; ledger G1.eqc): the relation
of a constellation at the location of `⊢ A^⊥, B`, from the input `(0, [])` to the output
`(1, [])`. `natArrowRel` is its instance at N. No choice. -/
abbrev arrowQuotientRel (A B : CaseSort S.Base) (f : RawConstellation signature) :
    Term signature → Term signature → Prop :=
  ArrowRel S (arrowLocation (arrowQuotientTyping A B) 0 1) (rootSite 0) (rootSite 1) f

/-- **`≃_c` on the representatives, over a sort signature** (support; ledger G1.comp): `EquivC` at
the location of `⊢ A^⊥, B`, an equivalence relation (`Iff.rfl`, `EquivC.symm`, `EquivC.trans`).
`caseArrowSetoid` and `natArrowSetoid` are its instances. No choice. -/
def arrowQuotientSetoid (A B : CaseSort S.Base) : Setoid (ArrowQuotientRep A B) where
  r f g := EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 g.1
  iseqv := ⟨fun _ _ _ => Iff.rfl, EquivC.symm, EquivC.trans⟩

/-- **The hom-type of the case-defined arrows `A → B` up to `≃_c`, over a sort signature**
(support; ledger G1.comp; TFa brief l. 99, for `M_c^gen`; IK report l. 286, for `M_c^N`): the
`≃_c`-classes of the case-defined arrows `A → B`. It depends on the two sorts alone: on no sort
oracle, no value and no `HMGU`. `CaseHom` and `NatHom` are its instances. No choice. -/
def ArrowQuotientHom (A B : CaseSort S.Base) : Type :=
  Quotient (arrowQuotientSetoid A B)

/-- **The class of a representative** (support; ledger G1.comp). No choice. -/
def ArrowQuotientHom.ofRep {A B : CaseSort S.Base} (f : ArrowQuotientRep A B) :
    ArrowQuotientHom A B :=
  Quotient.mk (arrowQuotientSetoid A B) f

end HomTypes

/-! ## The seven statements that the construction reads

Each is a statement over a sort signature `S`, at the fixed typing: the form in which the classes
need the base's composition statements, the identity's membership and D1-b. None is assumed of a
signature here: `arrowQuotientStatements` says from what each holds. -/

/-- **The identity star is a representative at every sort of `S`** (support, a statement's shape;
ledger G1.comp): `[+i(x), −o(x)]` (`Fixtures.idArrow`) is a case-defined arrow `A → A` at the fixed
typing. It holds over a signature with a closed value of each sort (`arrowQuotientStatements`).
The identity class reads it. No choice. -/
def arrowQuotientIdentityAt (S : SortSignature) : Prop :=
  ∀ A : CaseSort S.Base, CaseArrow (arrowQuotientTyping A A) 0 1 Fixtures.idArrow

/-- **Composites exist at `S`** (support, a statement's shape; ledger G1.comp): the wired cut of
representatives `f : A → B` and `g : B → C` has an execution. It is the one statement that
principal unifiers give (`HMGU`; `arrowQuotientStatements`), and what composition on the classes
takes in place of `HMGU`: an existence, said as such. -/
def arrowQuotientExecutionsAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C),
    ∃ E, CompositeExecution 1 f.1 g.1 E

/-- **Lemma A at the fixed typing, over `S`** (support, a statement's shape; ledger G1.comp): every
execution `E` of the wired cut of representatives `f : A → B` and `g : B → C` is a case-defined
arrow `A → C`, and its relation is the relational composite `R_g ∘ R_f`. About supplied
executions: no global `HMGU` premise. -/
def arrowQuotientLemmaAAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
    (E : RawConstellation signature), CompositeExecution 1 f.1 g.1 E →
      CaseArrow (arrowQuotientTyping A C) 0 1 E ∧ ∀ x z, arrowQuotientRel A C E x z ↔
        ∃ y, arrowQuotientRel A B f.1 x y ∧ arrowQuotientRel B C g.1 y z

/-- **`≃_c` is a congruence for composition, at the fixed typing, over `S`** (support, a
statement's shape; ledger G1.comp): executions of the wired cuts of `≃_c` representatives are
`≃_c`. It makes composition on the classes well defined, and every actual cut compute it. About
supplied executions: no global `HMGU` premise. -/
def arrowQuotientCongrAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f f' : ArrowQuotientRep A B) (g g' : ArrowQuotientRep B C),
    EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 f'.1 →
    EquivC (arrowLocation (arrowQuotientTyping B C) 0 1) g.1 g'.1 →
    ∀ E E', CompositeExecution 1 f.1 g.1 E → CompositeExecution 1 f'.1 g'.1 E' →
      EquivC (arrowLocation (arrowQuotientTyping A C) 0 1) E E'

/-- **The identity star is a unit up to `≃_c`, at the fixed typing, over `S`** (support, a
statement's shape; ledger G1.comp): every execution of the cut of the identity star against a
representative `f`, on either side, is `≃_c` to `f`. About supplied executions: no global `HMGU`
premise. -/
def arrowQuotientUnitsAt (S : SortSignature) : Prop :=
  ∀ (A B : CaseSort S.Base) (f : ArrowQuotientRep A B),
    (∀ E, CompositeExecution 1 Fixtures.idArrow f.1 E →
      EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) E f.1) ∧
    ∀ E, CompositeExecution 1 f.1 Fixtures.idArrow E →
      EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) E f.1

/-- **Composition is associative up to `≃_c`, at the fixed typing, over `S`** (support, a
statement's shape; ledger G1.comp): for representatives `f`, `g` and `h`, an execution of
`(f ; g) ; h` and one of `f ; (g ; h)`, through any executions of the inner cuts, are `≃_c`. About
supplied executions: no global `HMGU` premise. -/
def arrowQuotientAssocAt (S : SortSignature) : Prop :=
  ∀ (A B C D : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
    (h : ArrowQuotientRep C D) (E₁ E₂ E₃ E₄ : RawConstellation signature),
    CompositeExecution 1 f.1 g.1 E₁ → CompositeExecution 1 E₁ h.1 E₂ →
    CompositeExecution 1 g.1 h.1 E₃ → CompositeExecution 1 f.1 E₃ E₄ →
      EquivC (arrowLocation (arrowQuotientTyping A D) 0 1) E₂ E₄

/-- **Result S at the fixed typing, over `S`** (support, a statement's shape; ledger G1.eqc; IK
report §1.2, ll. 179–190; DT report §1.5, D1-b): two representatives of the arrows `A → B` are
`≃_c` exactly when their relations are equal. It holds over a signature with a sort oracle
(`arrowQuotientStatements`). Its first half makes the relation of a class well defined, and its
second half makes it injective. No choice in the statement. -/
def arrowQuotientSeparationAt (S : SortSignature) : Prop :=
  ∀ (A B : CaseSort S.Base) (f g : ArrowQuotientRep A B),
    EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 g.1 ↔
      ∀ x y, arrowQuotientRel A B f.1 x y ↔ arrowQuotientRel A B g.1 x y

/-! ## The operations, each from the statements it reads -/

section Operations

variable {S : SortSignature}

namespace ArrowQuotientRep

variable {A B C : CaseSort S.Base}

/-- **The identity `[+i(x), −o(x)]` at `A`, as a representative, given that it is one** (support;
ledger G1.comp): `Fixtures.idArrow`. Its hypothesis is `arrowQuotientIdentityAt S`, and nothing
else. `CaseArrowRep.id` and `NatArrowRep.id` are its instances. No choice. -/
def id (hι : arrowQuotientIdentityAt S) (A : CaseSort S.Base) : ArrowQuotientRep A A :=
  ⟨Fixtures.idArrow, hι A⟩

/-- **A composite by execution, chosen, given that composites exist and Lemma A** (support; ledger
G1.comp, given L.hMGU): an execution of the wired cut of `f` and `g`, which exists by
`arrowQuotientExecutionsAt S`, chosen by `Classical.choose`; it is a case-defined arrow `A → C` by
`arrowQuotientLemmaAAt S`. `HMGU` is not an argument: the existence that it gives is.
`CaseArrowRep.comp` and `NatArrowRep.comp` are its instances. -/
noncomputable def comp (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C) : ArrowQuotientRep A C :=
  ⟨Classical.choose (hex A B C f g),
    (hA A B C f g _ (Classical.choose_spec (hex A B C f g))).1⟩

end ArrowQuotientRep

namespace ArrowQuotientHom

variable {A B C : CaseSort S.Base}

/-- **The identity class at `A`**, that of `[+i(x), −o(x)]`, given that it is a representative
(support; ledger G1.comp). `CaseHom.id` and `NatHom.id` are its instances. No choice. -/
def id (hι : arrowQuotientIdentityAt S) (A : CaseSort S.Base) : ArrowQuotientHom A A :=
  ofRep (ArrowQuotientRep.id hι A)

/-- **Composition on the classes, by execution, given that composites exist, Lemma A and
congruence** (support; ledger G1.comp, given S0.*, S1.wire and L.hMGU): the class of the chosen
execution of the wired cut of two representatives (`ArrowQuotientRep.comp`), the same for all
representatives by `arrowQuotientCongrAt S`. `f` comes first, as in `CompositeExecution`: this is
`g ∘ f`. Composition is execution; relational composition is only what the relation of the
composite class is (`arrowQuotientRelation`). `CaseHom.comp` and `NatHom.comp` are its instances,
at the existence that `HMGU` gives. -/
noncomputable def comp (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) :
    ArrowQuotientHom A B → ArrowQuotientHom B C → ArrowQuotientHom A C :=
  Quotient.lift₂ (fun f g => ofRep (ArrowQuotientRep.comp hex hA f g)) fun f g f' g' hf hg =>
    Quotient.sound (hc A B C f f' g g' hf hg _ _ (Classical.choose_spec (hex A B C f g))
      (Classical.choose_spec (hex A B C f' g')))

/-- **The relation of a class, given Result S** (support; ledger G1.eqc; IK report l. 299,
`[f] ↦ f̄`): the relation of any representative, the same for `≃_c` representatives by the first
half of `arrowQuotientSeparationAt S`. `NatHom.rel` is its instance at N. No choice. -/
def rel (hs : arrowQuotientSeparationAt S) :
    ArrowQuotientHom A B → Term signature → Term signature → Prop :=
  Quotient.lift (fun f : ArrowQuotientRep A B => arrowQuotientRel A B f.1) fun f g hfg =>
    funext fun x => funext fun y => propext ((hs A B f g).mp hfg x y)

end ArrowQuotientHom

/-- **The unit and associativity equations of the classes** (support, a statement's shape; ledger
G1.comp): the identity class is a unit for composition on both sides, and composition is
associative, as equations in the quotient hom-types. `arrowQuotientClasses` says that they follow
from `arrowQuotientUnitsAt S` and `arrowQuotientAssocAt S`. -/
def arrowQuotientClassLawsAt (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) : Prop :=
  (∀ (A B : CaseSort S.Base) (p : ArrowQuotientHom A B),
    ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.id hι A) p = p ∧
      ArrowQuotientHom.comp hex hA hc p (ArrowQuotientHom.id hι B) = p) ∧
  ∀ (A B C D : CaseSort S.Base) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C)
    (r : ArrowQuotientHom C D),
    ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.comp hex hA hc p q) r =
      ArrowQuotientHom.comp hex hA hc p (ArrowQuotientHom.comp hex hA hc q r)

/-- **The category of case-defined arrows up to `≃_c` over a sort signature, as category data,
given the classes' laws** (support; ledger G1.comp, given S0.*, S1.wire and L.hMGU; IK report
l. 76, "K1: theorem. M_c^N is a category"; the review of #498, for the generated types: "construct
the thin quotient interface under explicit HMGU"): the sorts of `S` as objects, `ArrowQuotientHom`
as hom-types, `ArrowQuotientHom.id` and `ArrowQuotientHom.comp`, read as
`LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so `ArrowQuotientHom.comp … f g`.
Its hypotheses are the statements that its identities and its composition read, and the unit and
associativity equations of the classes. `caseArrowCategory hMGU` and `natCaseArrowCategory hMGU`
are its instances. -/
noncomputable def arrowQuotientCategoryOf (hι : arrowQuotientIdentityAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc) :
    LocalisedStellar.CategoryData where
  Obj := CaseSort S.Base
  Hom := ArrowQuotientHom
  comp g f := ArrowQuotientHom.comp hex hA hc f g
  id := ArrowQuotientHom.id hι
  id_comp f := (hl.1 _ _ f).2
  comp_id f := (hl.1 _ _ f).1
  assoc h g f := (hl.2 _ _ _ _ f g h).symm

end Operations

/-! ## The targets -/

/-- **The statement: the fixed typing is immaterial, and so is the atom of a cut** (target, proved
in `CaseTyped.ArrowQuotientProofs`: `arrowQuotientTypingImmaterial_holds`; ledger
G1.comp, given S0.*; the review of #496, for the generated types: "account for the fixed typing
assignment/indexing"; the base's `arrowCategoryEquivFinSet`, its clauses 1 and 2, and
`Naturals.natArrowTypingImmaterial`, of which this is the form over a sort signature): over every
sort signature, at every assignment `κ` and atoms `a`, `b` with `κ a = some A` and
`κ b = some B`, the location of `⊢ A^⊥, B` and its case-defined arrows are those of
`arrowQuotientTyping A B`, so `≃_c` and `R_f`, which read the location only, are too; and the
composites `CompositeExecution b` are the same for every atom `b`. -/
def arrowQuotientTypingImmaterial : Prop :=
  (∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
      (A B : CaseSort S.Base), κ a = some A → κ b = some B →
      arrowLocation κ a b = arrowLocation (arrowQuotientTyping A B) 0 1 ∧
        ∀ f, CaseArrow κ a b f ↔ CaseArrow (arrowQuotientTyping A B) 0 1 f) ∧
    ∀ (b b' : Nat) (f g E : RawConstellation signature),
      CompositeExecution b f g E ↔ CompositeExecution b' f g E

/-- **The statement: the seven statements hold, each from exactly what it reads** (target, proved
in `CaseTyped.ArrowQuotientProofs`: `arrowQuotientStatements_holds`; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the review of #531, 6165264900, item 7: "parameterized by
SortOracle, typed filler and the hypotheses used by generic composition/separation, not by an
enumeration of values"), over every sort signature `S`:
1. with a closed value `d s` of each sort, the identity star is a representative at every sort;
2. with principal unifiers (`HMGU`), and nothing else, the wired cut of two representatives has an
   execution: `HMGU` enters here only;
3. with a sort oracle, a code of the sorts and a closed value of each sort, Lemma A, congruence,
   the unit laws and associativity hold at the fixed typing, with no global `HMGU` premise: they
   are about supplied executions;
4. with a sort oracle, Result S holds at the fixed typing.

These are the hypotheses that the base's `caseArrow_idArrow_at`, `composite_exists_execution_at`,
`compositionLemmaA_at`, `compositionCongr_at`, `compositionUnits_at`, `compositionAssoc_at` and
`equivC_iff_arrowRel` take. No value of a sort is enumerated, and no sort is asked to be finite. -/
def arrowQuotientStatements : Prop :=
  ∀ S : SortSignature,
    (∀ d : CaseSort S.Base → Term signature, (∀ s, IsValue S s (d s)) →
      arrowQuotientIdentityAt S) ∧
    (HMGU → arrowQuotientExecutionsAt S) ∧
    (SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) →
        arrowQuotientLemmaAAt S ∧ arrowQuotientCongrAt S ∧ arrowQuotientUnitsAt S ∧
          arrowQuotientAssocAt S) ∧
    (SortOracle S → arrowQuotientSeparationAt S)

/-- **The statement: the classes, and their laws** (target, proved in
`CaseTyped.ArrowQuotientProofs`: `arrowQuotientClasses_holds`; ledger G1.comp, given S0.*, S1.wire
and L.hMGU; the review of #498, for the generated types: "with comp chosen from
exists_composite_arrowTyping and well-defined by composite_congr_arrowTyping"), over every sort
signature `S`:
1. two representatives have one class exactly when they are `≃_c` at the location of `⊢ A^⊥, B`;
2. every class has a representative;
3. *every actual cut computes the composite class*: for representatives `f : A → B` and
   `g : B → C`, every representative `E` that is an execution of their wired cut lies in the class
   `comp [f] [g]`, whichever execution the composition chose, so the choice of a composite is
   invisible on the classes;
4. *the unit and associativity equations of the classes* (`arrowQuotientClassLawsAt`) follow from
   the unit and associativity statements at the fixed typing.

Clauses 3 and 4 are for every proof of the statements that the operations read; where those come
from is `arrowQuotientStatements`. Composition's existence is the hypothesis
`arrowQuotientExecutionsAt S`, which `HMGU` gives; the laws themselves take no `HMGU`. -/
def arrowQuotientClasses : Prop :=
  ∀ S : SortSignature,
    (∀ (A B : CaseSort S.Base) (f g : ArrowQuotientRep A B),
      ArrowQuotientHom.ofRep f = ArrowQuotientHom.ofRep g ↔
        EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 g.1) ∧
    (∀ (A B : CaseSort S.Base) (p : ArrowQuotientHom A B),
      ∃ f : ArrowQuotientRep A B, ArrowQuotientHom.ofRep f = p) ∧
    ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S),
      (∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
          (E : ArrowQuotientRep A C), CompositeExecution 1 f.1 g.1 E.1 →
        ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g) =
          ArrowQuotientHom.ofRep E) ∧
      (arrowQuotientUnitsAt S → arrowQuotientAssocAt S → arrowQuotientClassLawsAt hι hex hA hc)

/-- **The statement: the category exists, with principal unifiers** (target, proved in
`CaseTyped.ArrowQuotientProofs`: `arrowQuotientCategoryExists_holds`; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; IK report l. 76 and l. 286, K1, for `M_c^N`; the review of #498, for the
generated types: "construct the thin quotient interface under explicit HMGU"): over every sort
signature with a sort oracle, a code of the sorts and a closed value of each sort, and with
principal unifiers (`HMGU`), the hypotheses of `arrowQuotientCategoryOf` hold: the identity star
is a representative, composites exist, Lemma A and congruence hold, and the classes satisfy the
unit and associativity equations. So `arrowQuotientCategoryOf` at such proofs is a category, as
`LocalisedStellar.CategoryData`, whose objects are the sorts, whose arrows are the `≃_c`-classes
of the case-defined arrows, whose identities are the classes of the identity star and whose
composition is by execution; `CaseTyped.ArrowQuotientProofs` names it `arrowQuotientCategory`.
`HMGU` is the existence of composites, and nothing else of it is used. It follows from
`arrowQuotientStatements` and `arrowQuotientClasses`. No uniqueness of such a category is
claimed. -/
def arrowQuotientCategoryExists : Prop :=
  ∀ S : SortSignature, SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) → HMGU →
      ∃ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
        (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S),
        arrowQuotientClassLawsAt hι hex hA hc

/-- **The statement: the relation of a class** (target, proved in
`CaseTyped.ArrowQuotientProofs`: `arrowQuotientRelation_holds`; ledger G1.eqc, given S0.*, S1.wire
and L.hMGU; IK report §1.5, ll. 299–301, "[f] ↦ f̄ … a functor, by A4; faithful, by S"; #531's
`NatHom.rel`, of which this is the form over a sort signature), over every sort signature `S` at
which Result S holds at the fixed typing (`arrowQuotientSeparationAt S`, the hypothesis of the
relation's definition; a sort oracle gives it):
1. *well defined*: the relation of the class of a representative `f` is `R_f`, whichever
   representative is taken, by the first half of Result S;
2. *injective*: two classes with one relation are one, by the second half of Result S;
3. *identities*: the relation of the identity class at `A` is the diagonal of the closed values of
   `A`;
4. *composition*: the relation of the composite of two classes is the relational composite of
   their relations (Lemma A, on the chosen execution).

Equalities of relations between closed terms. Composition itself stays execution: clause 4 is a
statement about its classes, for every proof of the statements that it reads. No comparison with a
category of relations or of functions is bundled here. -/
def arrowQuotientRelation : Prop :=
  ∀ (S : SortSignature) (hs : arrowQuotientSeparationAt S),
    (∀ (A B : CaseSort S.Base) (f : ArrowQuotientRep A B),
      ArrowQuotientHom.rel hs (ArrowQuotientHom.ofRep f) = arrowQuotientRel A B f.1) ∧
    (∀ A B : CaseSort S.Base, Function.Injective
      (ArrowQuotientHom.rel hs : ArrowQuotientHom A B → Term signature → Term signature → Prop)) ∧
    (∀ (hι : arrowQuotientIdentityAt S) (A : CaseSort S.Base) (x y : Term signature),
      ArrowQuotientHom.rel hs (ArrowQuotientHom.id hι A) x y ↔ x = y ∧ IsValue S A x) ∧
    ∀ (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base) (p : ArrowQuotientHom A B)
      (q : ArrowQuotientHom B C) (x z : Term signature),
      ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc p q) x z ↔
        ∃ y, ArrowQuotientHom.rel hs p x y ∧ ArrowQuotientHom.rel hs q y z

/-- **The statement: no sort is initial among the classes** (target, proved in
`CaseTyped.ArrowQuotientNoInitial`: `arrowQuotientNoInitial_holds`; ledger G1.comp, given S0.*;
IK report l. 335, "No initial object. Every type has a closed value, and const a ≄_c const b :
I → 2"; the review of #531, 6165264900, item 8: "no-initial-object theorem via two distinct
constants to 2 from any inhabited source"; the base's `CoproductContexts.noInitialCaseHom` and
`Naturals.NatHom.no_initial`, of which this is the form over a sort signature): over every sort
signature with a sort oracle and a closed value of each sort,
- every sort `A` has two distinct classes of case-defined arrows into `2 = 1 + 1`;
- so no sort `I` has exactly one class into every sort: the dual of
  `LocalisedStellar.CategoryData`'s `IsTerminal`, relative to every object, written out on the
  hom-types.

The hom-types depend on no `HMGU`, and no composite enters. The initial *object* only: nothing
about an initial algebra, and no `IsInitial` is added to `LocalisedStellar.CategoryData`. -/
def arrowQuotientNoInitial : Prop :=
  ∀ S : SortSignature, SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
      (∀ A : CaseSort S.Base, ∃ f g : ArrowQuotientHom A (.sum .one .one), f ≠ g) ∧
      ∀ I : CaseSort S.Base,
        ¬ ∀ Z : CaseSort S.Base, ∃ f : ArrowQuotientHom I Z, ∀ f' : ArrowQuotientHom I Z, f' = f

end TranscendentalSyntax.MLL.CaseTyped
