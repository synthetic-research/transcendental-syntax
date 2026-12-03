import Experiments.CaseTyped.Naturals.Category

/-!
# R_c⁺ with N: PM as its own homs, and `NatHom` against it, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the first step
of P3's fifth proof wave, which the review of #531 asks (6165264900, item 6: "Next define PMHom A B
as the subtype of relations satisfying IsPMFunction, give identity and relational composition with
closure (under HMGU via actual cuts, or separately via finite pattern composition), and bundle
NatHom ≃ PMHom with identity/composition. Prefer proving direct PM closure separately if feasible
so the comparison does not define PM by transport from NatHom"; item 8, "P0 bundle PM comparison
and explicitly prove closure"). PM, which `CaseTyped.Naturals.Targets` has as a predicate on
relations (`IsPMFunction`), gets its own hom-types, identities and composition, and the comparison
of #531 (`NatHom.rel`, clause by clause) becomes a map between hom-types. Statement first: this
module holds the definitions and every target as a `def … : Prop`, **with no proof but those a
definition needs**, and nothing here is a hypothesis of a definition of the base. The statements
were committed before any proof; the five targets are now proved, each in full, in
`CaseTyped.Naturals.PMCategory`.

**What it defines.**
- *The two relations* (`pmIdRel`, `pmCompRel`): equality on the closed values of a type, and the
  relational composite of two relations between closed terms, the first relation first.
- *The hom-types of PM* (`PMHom`): the relations between closed terms that are functions of
  `PM(A, B)`, a subtype of the relations.
- *Identities and composition, from their targets* (`PMHom.id`, `PMHom.comp`): the identity of
  `A` is `pmIdRel A`, given that it is a function of PM (`pmIdentity`); the composite of two homs
  is the relational composite, given that PM is closed under it (`pmComposition`). Each takes
  the statement it rests on as a hypothesis, so that it can be written before the proof.
- *The category of PM, from its three targets* (`pmCategoryOf`): as
  `LocalisedStellar.CategoryData`, with the types of N's signature as objects and `PMHom` as
  hom-types; its laws are `pmLaws`, read on the subtype.
- *The comparison's map* (`NatHom.toPMHom`): a `≃_c`-class of case-defined arrows goes to its
  relation (`NatHom.rel`), a function of PM by #531's `NatHom.isPMFunction_rel`.

**What it states.** Each is a target, proved in `CaseTyped.Naturals.PMCategory` as `X_holds`.
1. `pmIdentity`: equality on the values of `A` is a function of `PM(A, A)`.
2. `pmComposition`, the direct closure: the relational composite of a function of `PM(A, B)` and
   one of `PM(B, C)` is a function of `PM(A, C)`. No `HMGU`: the proof is to compose the two
   presentations, each cell of the composite coming from a cell of the first function and a cell
   of the second whose guard meets the first's output. It needs a principal unifier of a typed
   term with a linear typed pattern, proved by recursion on the pattern
   (`CaseTyped.Naturals.PMUnification`), and nothing else: no split lemma, no Lemma L, no
   linearisation and no choice.
3. `pmCompositionByCuts`, the closure through actual cuts: with principal unifiers (`HMGU`), two
   functions of PM are the relations of two classes of case-defined arrows whose composite, by
   execution, has the relational composite as its relation; so that composite is a function of PM.
4. `pmLaws`: the identity is a unit on both sides, on the functions of PM, and relational
   composition is associative; they are equalities of relations.
5. `natHomPMComparison`: `NatHom.toPMHom` is injective and surjective on every hom-type; some
   class has the relation `R` exactly when `R` is a function of PM; the identity class goes to the
   identity relation; and with `HMGU`, which the composition of classes takes, the composite of
   two classes goes to the relational composite. These are what a
   `LocalisedStellar.FullyFaithfulTransfer` from #531's `natCaseArrowCategory hMGU` to the
   category of PM needs, the identity on objects; the proofs bundle the record
   (`natPMTransfer`, to `pmCategory`, which is `pmCategoryOf` at the three proofs).

**Source contract.** The review of #531 (6165264900), items 6 and 8, quoted above, with its
caution in item 6: "Do not call the comparison full into Set: the addition obstruction proves
precisely the contrary." IK report l. 1 ("M_c^N is isomorphic to PM, the category of maps
definable by finite pattern matching"), ll. 78–79 (K2; "PM(A, B) is the set of functions V_A → V_B
given by a finite partition of V_A into instance sets of linear patterns, with output terms over
each pattern's variables"), §1.5, ll. 299–304 (Theorem K2: "Φ : M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is:
a functor, by A4; faithful, by S; injective on objects … Its image is PM"), l. 307 ("Not full in
Set: parity, 2n, ⌊n/2⌋ and m + n are missing") and l. 312 ("PM is generated under composition,
pairing and copairing by …"); VIK report l. 18. Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md). The sources call PM a category, and get
its closure under composition from K2, the image of a functor: no source composes two
presentations. #531's comparison, `CaseTyped.Naturals.Category` (`NatHom.rel`,
`NatHom.isPMFunction_rel`, `NatHom.rel_injective`, `NatHom.exists_rel_of_isPMFunction`,
`NatHom.rel_id`, `NatHom.rel_comp`), and `LocalisedStellar.CategoryData`'s
`FullyFaithfulTransfer`.

**Reading choices, where the sources leave room.**
- *A hom of PM is a relation*, between closed terms, with `IsPMFunction` as its property, the form
  in which PM is stated: IK's "functions V_A → V_B" are read as their graphs. No value type of N
  is built, and equality of homs is equality of relations.
- *Composition is `PMHom.comp hc f g`, `f` first*, as `NatHom.comp` and `CompositeExecution` read
  their factors; `pmCategoryOf`'s `comp g f` is `g ∘ f`.
- *The closure is stated twice.* `pmComposition` has no hypothesis, and is what the category of
  PM rests on, so PM is not defined by transport from `NatHom`; `pmCompositionByCuts` says, with
  `HMGU`, that the composite is also computed by an actual cut. The two give one composition: a
  hom is a relation with a proof, and two proofs of one proposition are equal.
- *The laws are equalities of relations*, by function and proposition extensionality. The unit
  laws are stated on the functions of PM, which relate closed values of their types only;
  associativity holds of all relations.
- *The comparison is stated on the hom-types*, with the types of N's signature as the objects on
  both sides: on objects it is the identity. Its clauses on identities and composites are
  equalities of relations, so they need neither `pmIdentity` nor `pmComposition`.
- *The objects of PM are the types*, not the sets `V_τ`: two types with the same values are equal
  (#525's `sort_eq_of_values_eq`), which #531's comparison states on objects.

**What is not claimed.**
- *That the comparison is full into sets.* It is onto PM, the hom-types of which are the relations
  that satisfy `IsPMFunction`, not all the functions between the sets of values: addition is a
  function `V_{N×N} → V_N` that is no function of PM
  (`CaseTyped.Naturals.PMCalibration`'s `not_isPMFunction_additionGraph`), so no hom of PM and no
  class of case-defined arrows has it as its relation; nor parity, doubling or halving
  (`Fixtures.fixtureNotPM_holds`).
- *An equivalence of categories as one bundled statement*: the base has no such notion. The
  comparison is a fully faithful functor that is the identity on objects, so an isomorphism of
  categories, IK's `M_c^N ≅ PM`, in the sense of `FullyFaithfulTransfer` only; no inverse functor
  is stated.
- *That composition of classes needs no principal unifiers*: `NatHom.comp` takes `HMGU`, and so
  does the comparison's clause on composites. The composition of PM takes none.
- *Products, coproducts, a terminal object, exponentials, a natural-number object, formation or
  recursion in PM*: `pmExponentials` and `pmEvaluationMisses` stay stated, and nothing here is
  about universal properties. That PM has no initial object is `noInitialObject`'s, on
  representatives.
- *An embedding of the generated types' category*, or one quotient owner over a sort signature:
  later steps, not this one (`CaseTyped.Naturals.GeneratedEmbedding`, `CaseTyped.ArrowQuotient`).
- *Anything unconditional about `M_c^N` as a category, or univalent.*

**Choice.** `pmIdRel`, `pmCompRel`, `PMHom`, `pmIdentity`, `pmComposition`, `pmLaws`, `PMHom.id`,
`PMHom.comp` and `pmCategoryOf` use no choice: they mention `IsPMFunction` and relations only.
`pmCompositionByCuts`, `NatHom.toPMHom` and `natHomPMComparison` depend on `Classical.choice`
through #531's `NatHom.comp` (a chosen composite, `CompositeExecution`) and
`NatHom.isPMFunction_rel` (Lemma L's Ramsey step, IC6).

**Ledger** (plan §4). Scope: naturals. Targets (kind target, lean proved: each is proved in
`CaseTyped.Naturals.PMCategory`): `pmIdentity`, `pmComposition` and
`pmLaws` (G3.PM, given S0.* and S3.N); `pmCompositionByCuts` and `natHomPMComparison` (G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N). Support: `pmIdRel`, `pmCompRel`, `PMHom`, `PMHom.id`,
`PMHom.comp`, `pmCategoryOf` and `NatHom.toPMHom` (G3.PM). Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.Naturals.Category`, for #531's bundled hom-types and their comparison
(`NatHom`, `NatHom.id`, `NatHom.comp`, `NatHom.rel`, `NatHom.isPMFunction_rel`); through it
`CaseTyped.Naturals.Targets` (`IsPMFunction`, N's signature), `CaseTyped.Execution` (`HMGU`) and
`LocalisedStellar.CategoryData` (the record `CategoryData`). `CaseTyped.Naturals.PMCategory`
imports this module; no foundation module does, and no calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The two relations -/

/-- **Equality on the closed values of `A`** (support; ledger G3.PM): the diagonal of `V_A`, the
relation of the identity `[+i(x), −o(x)]` at `A` (#531's `natArrowRel_idArrow`), and PM's identity
at `A`. No choice. -/
def pmIdRel (A : CaseSort natSignature.Base) (x y : Term signature) : Prop :=
  x = y ∧ IsValue natSignature A x

/-- **The relational composite of two relations between closed terms** (support; ledger G3.PM):
`x` is related to `z` when the first relation takes `x` to some `y` that the second takes to `z`.
The first relation comes first, as the factors of `CompositeExecution` do. No choice. -/
def pmCompRel (R R' : Term signature → Term signature → Prop) (x z : Term signature) : Prop :=
  ∃ y, R x y ∧ R' y z

/-! ## The hom-types of PM -/

/-- **The hom-type `PM(A, B)`** (support; ledger G3.PM; IK report l. 79: "PM(A, B) is the set of
functions V_A → V_B given by a finite partition of V_A into instance sets of linear patterns, with
output terms over each pattern's variables"; the review of #531, 6165264900, item 6: "define PMHom
A B as the subtype of relations satisfying IsPMFunction"): the relations between closed terms that
are functions of `PM(A, B)`. Two homs are equal exactly when their relations are. Not every
function `V_A → V_B`: addition's graph is no element of `PMHom (N × N) N`
(`not_isPMFunction_additionGraph`). No choice. -/
abbrev PMHom (A B : CaseSort natSignature.Base) : Type :=
  {R : Term signature → Term signature → Prop // IsPMFunction A B R}

/-! ## The targets on PM -/

/-- **The identity of PM** (target, proved in `CaseTyped.Naturals.PMCategory`: `pmIdentity_holds`;
ledger G3.PM, given S0.* and S3.N; the review of #531, 6165264900, item 6: "give identity and
relational composition with closure"): equality on the closed values of `A` is a function of
`PM(A, A)`, at every type of N's signature. -/
def pmIdentity : Prop :=
  ∀ A : CaseSort natSignature.Base, IsPMFunction A A (pmIdRel A)

/-- **PM is closed under relational composition, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.PMCategory`: `pmComposition_holds`, with no choice; ledger G3.PM, given
S0.* and S3.N; the review of #531, 6165264900, item 6: "closure (under HMGU via actual cuts, or
separately via finite pattern composition) … Prefer proving direct PM closure separately if
feasible so the comparison does not define PM by transport from NatHom"; IK report l. 312, "PM is
generated under composition"): the relational composite of a function of `PM(A, B)` and a function
of `PM(B, C)` is a function of `PM(A, C)`. The direct closure: no cut, no execution and no
principal unifier is in the statement, and its proof is to compose the two presentations, each
cell of the composite coming from a cell of the first function and a cell of the second whose
guard meets the first's output. -/
def pmComposition : Prop :=
  ∀ (A B C : CaseSort natSignature.Base) (R R' : Term signature → Term signature → Prop),
    IsPMFunction A B R → IsPMFunction B C R' → IsPMFunction A C (pmCompRel R R')

/-- **PM is closed under relational composition, through actual cuts** (target, proved in
`CaseTyped.Naturals.PMCategory`: `pmCompositionByCuts_holds`; ledger G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N; the review of #531, 6165264900, item 6: "closure (under HMGU
via actual cuts …)"; IK report §1.5, ll. 299–304, K2, "a functor, by A4 … Its image is PM"): with
principal unifiers, a function `R` of `PM(A, B)` and a function `R'` of `PM(B, C)` are the
relations of two classes of case-defined arrows whose composite by execution (`NatHom.comp hMGU`)
has the relational composite of `R` and `R'` as its relation; so that composite is a function of
`PM(A, C)`. This is the closure that K2 gives, the image of a functor being closed under
composition; `HMGU` is the existence of the cut's execution. -/
def pmCompositionByCuts : Prop :=
  ∀ (hMGU : HMGU) (A B C : CaseSort natSignature.Base)
    (R R' : Term signature → Term signature → Prop),
    IsPMFunction A B R → IsPMFunction B C R' →
      (∃ (p : NatHom A B) (q : NatHom B C), NatHom.rel p = R ∧ NatHom.rel q = R' ∧
        NatHom.rel (NatHom.comp hMGU p q) = pmCompRel R R') ∧
      IsPMFunction A C (pmCompRel R R')

/-- **The laws of PM: units and associativity, as equalities of relations** (target, proved in
`CaseTyped.Naturals.PMCategory`: `pmLaws_holds`; ledger G3.PM,
given S0.* and S3.N; the review of #531, 6165264900, item 6):
- on a function `R` of `PM(A, B)`, the identity of `A` is a unit before `R`, and the identity of
  `B` after it, a function of PM relating closed values of `A` to closed values of `B` only;
- relational composition is associative, for all relations.

Equalities of relations, not statements up to `≃_c`: a hom of PM is its relation. -/
def pmLaws : Prop :=
  (∀ (A B : CaseSort natSignature.Base) (R : Term signature → Term signature → Prop),
    IsPMFunction A B R → pmCompRel (pmIdRel A) R = R ∧ pmCompRel R (pmIdRel B) = R) ∧
  ∀ R R' R'' : Term signature → Term signature → Prop,
    pmCompRel (pmCompRel R R') R'' = pmCompRel R (pmCompRel R' R'')

/-! ## Identities, composition and the category of PM, from the targets -/

namespace PMHom

variable {A B C : CaseSort natSignature.Base}

/-- **The identity of `A` in PM, given `pmIdentity`** (support; ledger G3.PM): the relation
`pmIdRel A`, equality on the closed values of `A`. The hypothesis is the statement that it is a
function of PM. No choice. -/
def id (hi : pmIdentity) (A : CaseSort natSignature.Base) : PMHom A A :=
  ⟨pmIdRel A, hi A⟩

/-- **Composition in PM, given `pmComposition`** (support; ledger G3.PM): the relational composite
of the two homs' relations, `f` first. The hypothesis is the closure of PM under relational
composition, which has no `HMGU`; no execution and no cut is in this definition. No choice. -/
def comp (hc : pmComposition) (f : PMHom A B) (g : PMHom B C) : PMHom A C :=
  ⟨pmCompRel f.1 g.1, hc A B C f.1 g.1 f.2 g.2⟩

end PMHom

/-- **The category of PM, as category data, given its three targets** (support; ledger G3.PM; IK
report l. 1, "PM, the category of maps definable by finite pattern matching"; the review of #531,
6165264900, item 8, "P0 bundle PM comparison and explicitly prove closure"): the types of N's
signature as objects, `PMHom` as hom-types, `pmIdRel` as identities and relational composition,
read as `LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so `PMHom.comp hc f g`. Its
hypotheses are the three statements `pmIdentity`, `pmComposition` and `pmLaws`; its composition
takes the closure `pmComposition`, which has no `HMGU`. Not the category of sets on the sets of
values: its hom-types are the functions of PM only. No choice. -/
def pmCategoryOf (hi : pmIdentity) (hc : pmComposition) (hl : pmLaws) :
    LocalisedStellar.CategoryData where
  Obj := CaseSort natSignature.Base
  Hom := PMHom
  comp g f := PMHom.comp hc f g
  id := PMHom.id hi
  id_comp f := Subtype.ext (hl.1 _ _ f.1 f.2).2
  comp_id f := Subtype.ext (hl.1 _ _ f.1 f.2).1
  assoc h g f := Subtype.ext (hl.2 f.1 g.1 h.1).symm

/-! ## `NatHom` against `PMHom` -/

/-- **The comparison's map on the hom-types: a class of case-defined arrows goes to its relation,
a hom of PM** (support; ledger G3.PM; IK report l. 299, `[f] ↦ f̄`; the review of #531,
6165264900, item 6: "bundle NatHom ≃ PMHom"): the relation of the class (`NatHom.rel`), which is
a function of `PM(A, B)` by K2's image clause on the classes (`NatHom.isPMFunction_rel`). -/
def NatHom.toPMHom {A B : CaseSort natSignature.Base} (p : NatHom A B) : PMHom A B :=
  ⟨NatHom.rel p, NatHom.isPMFunction_rel p⟩

/-- **`NatHom` against `PMHom`: the comparison of `M_c^N` with PM, on the hom-types** (target,
proved in `CaseTyped.Naturals.PMCategory`: `natHomPMComparison_holds`, with the record
`natPMTransfer`;
ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; the review of #531, 6165264900, item 6: "bundle
NatHom ≃ PMHom with identity/composition … Do not call the comparison full into Set: the addition
obstruction proves precisely the contrary"; IK report l. 78, "K2 … M_c^N ≅ PM, an isomorphism of
categories", and §1.5, ll. 299–304):
1. *faithful and full onto PM*: on every hom-type, `NatHom.toPMHom` is injective and surjective;
2. *the image, as an iff*: some class of case-defined arrows `A → B` has the relation `R` exactly
   when `R` is a function of `PM(A, B)`;
3. *identities*: the identity class goes to the identity of PM, equality on the values of `A`;
4. *composition*: with principal unifiers, which the composition of classes takes, the composite
   of two classes by execution goes to the relational composite of their images.

With the types as objects on both sides, these are the fields of a
`LocalisedStellar.FullyFaithfulTransfer` from `natCaseArrowCategory hMGU` to the category of PM,
the identity on objects. Full onto PM is not full into sets: the hom-types of PM are the functions
of PM, and addition `V_{N×N} → V_N` is none (`not_isPMFunction_additionGraph`), so it is the
relation of no class. -/
def natHomPMComparison : Prop :=
  (∀ A B : CaseSort natSignature.Base,
    Function.Injective (NatHom.toPMHom : NatHom A B → PMHom A B) ∧
      Function.Surjective (NatHom.toPMHom : NatHom A B → PMHom A B)) ∧
  (∀ (A B : CaseSort natSignature.Base) (R : Term signature → Term signature → Prop),
    (∃ p : NatHom A B, ∀ x y, NatHom.rel p x y ↔ R x y) ↔ IsPMFunction A B R) ∧
  (∀ A : CaseSort natSignature.Base, (NatHom.toPMHom (NatHom.id A)).1 = pmIdRel A) ∧
  ∀ (hMGU : HMGU) (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom B C),
    (NatHom.toPMHom (NatHom.comp hMGU p q)).1 =
      pmCompRel (NatHom.toPMHom p).1 (NatHom.toPMHom q).1

end TranscendentalSyntax.MLL.CaseTyped.Naturals
