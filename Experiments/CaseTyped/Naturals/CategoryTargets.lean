import Experiments.CaseTyped.Naturals.Targets
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺ with N: the category of case-defined arrows `M_c^N`, and its comparison with PM, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the last step
of P3's fourth proof wave, which the reviews of #524 and #525 ask (6157092229, item 7: "PM adequacy
and quotient/category comparison"; 6164060826, item 7: "Bundle the quotient category and prove the
comparison on objects/homs, identity and composition with conditional execution existence;
explicit finite-signature embedding follows only once defined"): IK's K1, `M_c^N` as a category,
and the comparison of IK's K2 with PM, on the category. Every target is a `def … : Prop`:
**nothing is proved here**, and nothing here is a hypothesis of any definition. The statements
were committed before any proof; the three targets are now proved, each in full, in
`CaseTyped.Naturals.Category`.

**The targets.**
1. `natArrowTypingImmaterial`: the typing fixed for the arrows `A → B` is immaterial, and so is the
   atom of a cut, as the base's `arrowCategoryEquivFinSet` states at the generated types (its
   clauses 1 and 2).
2. `natArrowCategory`, IK's K1: the identity star is a case-defined arrow at every type; every
   execution of the wired cut of two case-defined arrows is one; with principal unifiers (`HMGU`)
   such executions exist; and with principal unifiers there is a category, as
   `LocalisedStellar.CategoryData`, that is the category of the case-defined arrows of `M_c^N` up
   to `≃_c`, composed by execution (`IsNatArrowCategory`): its objects are the types, its arrows
   the `≃_c`-classes of the case-defined arrows, its identities the classes of the identity star,
   and its composite of two classes the class of every execution of the wired cut of their
   representatives.
3. `natArrowCategoryComparison`, IK's K2 on that category: for every such category,
   - *objects*: two objects are equal exactly when their types have the same closed values;
   - *homs*: the relation of every representative is a function of PM; two representatives have
     one class exactly when they have one relation; and every function of PM is the relation of
     a representative, so of a class;
   - *identities*: a representative of the identity's class has the diagonal of `V_A` as its
     relation;
   - *composition*: when the wired cut of two representatives has an execution, a representative
     of the composite of their classes has the composite of their relations as its relation.

**Source contract.** IK report l. 76 ("K1: theorem. M_c^N is a category") and §1.5, l. 286, K1
("M_c^N is a category, by A4. M_c^N(A, B) = {exhaustive admissible arrows}/≃_c, which by A1 is
{determinate admissible members}/≃_c"); l. 78 ("K2, the adequacy target: theorem. M_c^N ≅ PM, an
isomorphism of categories") and §1.5, ll. 299–304 ("Φ : M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is: a
functor, by A4; faithful, by S; injective on objects: V_τ determines τ. Its image is PM"); §1.4,
ll. 265–272 (A4, composition by execution, the laws and congruence); VIK report l. 18 ("Φ is a
functor (A4), faithful (S) and injective on objects. Its image ⊆ PM by Lemma L, and PM ⊆ image by
A1") and ll. 89–95. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/VIK-final-report.md). The reviews of #524 (6157092229, items 5 and 7) and of #525
(6164060826, items 5 and 7), quoted above; for the shape of the statements, the base's
`arrowCategoryEquivFinSet` (`CaseTyped.Targets`) and the reviews of #496 and #498 that it follows
("Keep HMGU explicit; do not replace operational composition with relational composition …
account for the fixed typing assignment/indexing"; "construct the thin quotient interface under
explicit HMGU").

**Reading choices, where the sources leave room.**
- *The typing.* A case-defined arrow `A → B` lives at `arrowPlacement a b` under some assignment
  `κ` with `κ a = some A` and `κ b = some B`. As the base's `arrowTyping` does, `natArrowTyping A B`
  fixes the atoms `0` and `1`, so that a hom-set depends on `A` and `B` alone; target 1 says that
  nothing depends on the choice.
- *The category is stated through a characterisation*, not by naming a construction: a category
  `𝒞` with a map `o` from the types to its objects and maps `cls` from the representatives to its
  arrows is *the* category of case-defined arrows when `o` is a bijection, each `cls A B` is onto
  the arrows `o A → o B` with the `≃_c`-classes as its fibres, the identities are the classes of
  the identity star, and the composite of two classes is the class of every execution of the wired
  cut of their representatives (`IsNatArrowCategory`). The quotient hom-types that
  `CaseTyped.Naturals.Category` builds give one (`natCaseArrowCategory`). With principal unifiers
  the identities and the composites of such a category are determined on the classes, executions
  existing, so two such categories are then isomorphic, by a unique isomorphism over `o` and
  `cls`: a remark by hand, which is not stated in Lean. Where a wired cut has no execution the
  composition clause says nothing of that composite. This keeps the statements free of the
  construction, and lets the comparison be stated for every such category.
- *Composition is execution.* The predicate mentions `CompositeExecution` only: relational
  composition appears in the comparison's last clause, as what the composite's relation is, never
  as the definition of composition.
- *Where `HMGU` enters.* In target 2, for the existence of executions and of the category, whose
  composition must be total. In target 3 it does not: the composition clause takes the existence
  of an execution of the two representatives as its hypothesis, which target 2 gives under `HMGU`.
- *The comparison is stated on representatives*, through `cls`: the relation of a class is the
  relation of any of its representatives, which the second clause on homs makes well defined. PM
  is a predicate on relations (`IsPMFunction`), not a category here.
- *The objects of PM* are the sets `V_τ`; the comparison's clause on objects says that the object
  of `τ` determines `V_τ` and is determined by it.

**What is not claimed.**
- *An embedding of the generated types' category `M_c^gen`*, a functor to or from it, or that
  `M_c^gen` is the full subcategory of `M_c^N` on the finite types: `conservativeArrows` and
  `conservativeEquivC` are about arrows and `≃_c`, and no functor is stated. The review of #525:
  "explicit finite-signature embedding follows only once defined". The embedding is defined in
  `CaseTyped.Naturals.GeneratedEmbeddingTargets` and proved full and faithful in
  `CaseTyped.Naturals.GeneratedEmbedding`; no target of this module states it.
- *PM as a category*, or an isomorphism of categories `M_c^N ≅ PM` as one statement: the
  comparison's clauses are the functor's action on objects and on homs, its faithfulness, its image
  and the two functor laws, on relations. That PM is closed under composition follows from them
  only where executions exist. PM's own hom-types and category, with the closure under
  composition proved directly, are `CaseTyped.Naturals.PMCategoryTargets`' and
  `CaseTyped.Naturals.PMCategory`'s (P3's fifth proof wave).
- *Exponentials, formation, a natural-number object, recursion, an initial object or its
  absence*: `pmExponentials`, `pmEvaluationMisses` and the Kleene targets stay stated, and
  `noInitialObject` is not proved here (`CaseTyped.Naturals.NoInitialObject` proves it).
  Products, coproducts, the terminal object and distributivity of `M_c^N` (`productsNat`,
  `coproductsNat`, `terminalNat`, `distributiveNat`) stay stated too, on representatives; nothing
  here restates them in the category.
- *That the arrows are the classes of all the members of `⊢ A^⊥, B`*: they are those of the
  case-defined arrows; the functional members are `≃_c` to them (`semanticDeterminacyNat`), and
  their relations are the functions of PM (`CaseTyped.Naturals.PMMembers`).
- *Anything unconditional or univalent*: the category exists under `HMGU`, and nothing here is a
  HoTT or univalence result.

**Choice.** `natArrowCategory` and `natArrowCategoryComparison` mention `CompositeExecution`, and
through it `WiredCutExecution` and `SiteRelocation.relocate`, which use `Classical.choice`, as the
base's composition targets do; `natArrowTypingImmaterial` mentions it too. `natArrowTyping`,
`NatArrowRep` and `natArrowRel` use none; `IsNatArrowCategory` mentions `CompositeExecution`.

**Ledger** (plan §4). Scope: naturals. Targets (kind target, lean proved: each is proved in
`CaseTyped.Naturals.Category`): `natArrowTypingImmaterial` (G3.PM, given S0.* and
S3.N), `natArrowCategory` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N) and
`natArrowCategoryComparison` (G3.PM, given S0.*, S1.wire and S3.N). Support: `natArrowTyping`,
`NatArrowRep`, `natArrowRel` and `IsNatArrowCategory` (G3.PM). Supplied here: nothing. Generated
here: nothing.

**Imports.** `CaseTyped.Naturals.Targets`, for N's signature, `IsPMFunction`, and through it the
base's `CaseArrow`, `EquivC`, `ArrowRel`, `CompositeExecution`, `HMGU` and `Fixtures.idArrow`;
`LocalisedStellar.CategoryData`, for the record `CategoryData`, which is model-free. No proof or
calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The representatives -/

/-- **The typing of `⊢ A^⊥, B` fixed for the arrows `A → B` of `M_c^N`** (support; ledger G3.PM;
the review of #496, for the base: "account for the fixed typing assignment/indexing"): the atom `0`
of sort `A`, the atom `1` of sort `B`, and no other atom typed, as the base's `arrowTyping` at the
generated types. It makes a hom-set depend on `A` and `B` alone, and it is immaterial
(`natArrowTypingImmaterial`). -/
def natArrowTyping (A B : CaseSort natSignature.Base) :
    Nat → Option (CaseSort natSignature.Base)
  | 0 => some A
  | 1 => some B
  | _ => none

/-- **The case-defined representatives of the arrows `A → B` of `M_c^N`** (support; ledger G3.PM;
IK report l. 286, "M_c^N(A, B) = {exhaustive admissible arrows}/≃_c"): the constellations that are
case-defined arrows at the fixed typing `natArrowTyping A B`. -/
abbrev NatArrowRep (A B : CaseSort natSignature.Base) : Type :=
  {f : RawConstellation signature // CaseArrow (natArrowTyping A B) 0 1 f}

/-- **`R_f`, at the fixed typing** (support; ledger G3.PM; IK report l. 299, `[f] ↦ f̄`): the
relation of a constellation at the location of `⊢ A^⊥, B`, from the input `(0, [])` to the output
`(1, [])`. -/
abbrev natArrowRel (A B : CaseSort natSignature.Base) (f : RawConstellation signature) :
    Term signature → Term signature → Prop :=
  ArrowRel natSignature (arrowLocation (natArrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f

/-! ## The category, characterised -/

/-- **`𝒞`, with the objects `o A` and the classes `cls`, is the category of the case-defined arrows
of `M_c^N` up to `≃_c`, composed by execution** (support, the statements' shape; ledger G3.PM; IK
report l. 76 and l. 286, K1; TFa brief l. 99, for `M_c^gen`: "single-leaf generated types, with
case-defined arrows up to ≃_c"):
- *objects*: `o` is a bijection from the types of `M_c^N` to the objects of `𝒞`;
- *arrows*: each `cls A B` maps the representatives of the arrows `A → B` onto the arrows
  `o A → o B`, and two representatives have one class exactly when they are `≃_c` at the location
  of `⊢ A^⊥, B`;
- *identities*: the identity of `o A` is the class of the identity star `[+i(x), −o(x)]`
  (`CaseTyped.Fixtures.idArrow`), whenever that star is a representative;
- *composition, by execution*: for representatives `f : A → B` and `g : B → C`, every execution
  `E` of their wired cut (`CompositeExecution`) that is a representative lies in the composite
  class `[g] ∘ [f]`.
The identity star is a representative, every execution of two representatives is one, and with
principal unifiers executions exist: that is `natArrowCategory`, which makes the last two clauses
bind. Where a wired cut has no execution, the last clause says nothing of that composite. -/
def IsNatArrowCategory (𝒞 : LocalisedStellar.CategoryData)
    (o : CaseSort natSignature.Base → 𝒞.Obj)
    (cls : (A B : CaseSort natSignature.Base) → NatArrowRep A B → 𝒞.Hom (o A) (o B)) : Prop :=
  (Function.Injective o ∧ Function.Surjective o) ∧
    (∀ A B, Function.Surjective (cls A B)) ∧
    (∀ A B (f g : NatArrowRep A B),
      cls A B f = cls A B g ↔ EquivC (arrowLocation (natArrowTyping A B) 0 1) f.1 g.1) ∧
    (∀ A (ι : NatArrowRep A A), ι.1 = CaseTyped.Fixtures.idArrow → 𝒞.id (o A) = cls A A ι) ∧
    ∀ A B C (f : NatArrowRep A B) (g : NatArrowRep B C) (E : NatArrowRep A C),
      CompositeExecution 1 f.1 g.1 E.1 → 𝒞.comp (cls B C g) (cls A B f) = cls A C E

/-! ## The targets -/

/-- **The typing of the arrows of `M_c^N` is immaterial, and so is the atom of a cut** (target,
proved in `CaseTyped.Naturals.Category`: `natArrowTypingImmaterial_holds`; ledger G3.PM; the review
of #496, for the base: "account for the fixed typing
assignment/indexing"; the base's `arrowCategoryEquivFinSet`, its clauses 1 and 2, at the generated
types): at every assignment `κ` and atoms `a`, `b` with `κ a = some A` and `κ b = some B`, the
location of `⊢ A^⊥, B` and its case-defined arrows are those of `natArrowTyping A B`, so `≃_c` and
`R_f`, which read the location only, are too; and the composites `CompositeExecution b` are the
same for every atom `b`. -/
def natArrowTypingImmaterial : Prop :=
  (∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat)
      (A B : CaseSort natSignature.Base), κ a = some A → κ b = some B →
      arrowLocation κ a b = arrowLocation (natArrowTyping A B) 0 1 ∧
        ∀ f, CaseArrow κ a b f ↔ CaseArrow (natArrowTyping A B) 0 1 f) ∧
    ∀ (b b' : Nat) (f g E : RawConstellation signature),
      CompositeExecution b f g E ↔ CompositeExecution b' f g E

/-- **K1: `M_c^N` is a category, as category data, with principal unifiers** (target, proved in
`CaseTyped.Naturals.Category`: `natArrowCategory_holds`, with the category `natCaseArrowCategory`;
ledger G3.PM;
IK report l. 76, "K1: theorem. M_c^N is a category", and §1.5, l. 286, "by A4"; VIK report l. 18;
the review of #525, 6164060826, item 7: "Bundle the quotient category … with conditional execution
existence"; the review of #498, for the base: "construct the thin quotient interface under explicit
HMGU"):
1. the identity star `[+i(x), −o(x)]` is a case-defined arrow `A → A` at every type of `M_c^N`;
2. every execution of the wired cut of representatives `f : A → B` and `g : B → C` is a
   case-defined arrow `A → C` (Lemma A);
3. with principal unifiers, such an execution exists: `HMGU`, explicit, enters here;
4. with principal unifiers there is a category, as `LocalisedStellar.CategoryData`, that is the
   category of the case-defined arrows of `M_c^N` up to `≃_c`, composed by execution
   (`IsNatArrowCategory`), its unit and associativity laws being equations of classes.
Clauses 1 to 3 make the identity and composition clauses of `IsNatArrowCategory` bind: the
category's identities are the classes of the identity star, and its composites the classes of
actual executions. Composition is execution, never relational composition. No embedding of
`M_c^gen`, no functor and no universal property is claimed. -/
def natArrowCategory : Prop :=
  (∀ A : CaseSort natSignature.Base,
      CaseArrow (natArrowTyping A A) 0 1 CaseTyped.Fixtures.idArrow) ∧
    (∀ (A B C : CaseSort natSignature.Base) (f : NatArrowRep A B) (g : NatArrowRep B C)
        (E : RawConstellation signature),
      CompositeExecution 1 f.1 g.1 E → CaseArrow (natArrowTyping A C) 0 1 E) ∧
    (HMGU → ∀ (A B C : CaseSort natSignature.Base) (f : NatArrowRep A B) (g : NatArrowRep B C),
      ∃ E, CompositeExecution 1 f.1 g.1 E) ∧
    (HMGU → ∃ (𝒞 : LocalisedStellar.CategoryData) (o : CaseSort natSignature.Base → 𝒞.Obj)
        (cls : (A B : CaseSort natSignature.Base) → NatArrowRep A B → 𝒞.Hom (o A) (o B)),
      IsNatArrowCategory 𝒞 o cls)

/-- **K2 on the category: the comparison of `M_c^N` with PM** (target, proved in
`CaseTyped.Naturals.Category`: `natArrowCategoryComparison_holds`; ledger G3.PM; IK report
l. 78, "K2 … M_c^N ≅ PM, an isomorphism of categories", and §1.5, ll. 299–304: "Φ : M_c^N → Set,
τ ↦ V_τ, [f] ↦ f̄, is: a functor, by A4; faithful, by S; injective on objects: V_τ determines τ.
Its image is PM"; VIK report l. 18 and ll. 89–95; the review of #525, 6164060826, item 7: "prove the
comparison on objects/homs, identity and composition with conditional execution existence"): for
every category `𝒞` of the case-defined arrows of `M_c^N` (`IsNatArrowCategory`), with its objects
`o A` and its classes `cls`,
1. *objects*: `o A = o B` exactly when `A` and `B` have the same closed values, so `o A ↦ V_A` is
   well defined and injective;
2. *homs, into PM*: the relation of every representative of an arrow `A → B` is a function of
   `PM(A, B)`;
3. *homs, well defined and faithful*: two representatives have one class exactly when they have
   one relation, so `[f] ↦ R_f` is a map on the classes, and it is injective;
4. *homs, onto PM*: every function of `PM(A, B)` is the relation of a representative, so of a
   class;
5. *identities*: a representative of the identity of `o A` has the diagonal of `V_A` as its
   relation;
6. *composition*: for representatives `f : A → B` and `g : B → C` whose wired cut has an
   execution, a representative of the composite `[g] ∘ [f]` has the relational composite of `R_f`
   and `R_g` as its relation.
Clause 6 takes the existence of an execution as its hypothesis; `natArrowCategory` gives it with
principal unifiers. PM is `IsPMFunction`, a predicate on relations: no category of PM is built, and
no isomorphism of categories is stated as one object. -/
def natArrowCategoryComparison : Prop :=
  ∀ (𝒞 : LocalisedStellar.CategoryData) (o : CaseSort natSignature.Base → 𝒞.Obj)
    (cls : (A B : CaseSort natSignature.Base) → NatArrowRep A B → 𝒞.Hom (o A) (o B)),
    IsNatArrowCategory 𝒞 o cls →
    (∀ A B : CaseSort natSignature.Base,
      o A = o B ↔ ∀ v, IsValue natSignature A v ↔ IsValue natSignature B v) ∧
    (∀ A B (f : NatArrowRep A B), IsPMFunction A B (natArrowRel A B f.1)) ∧
    (∀ A B (f g : NatArrowRep A B),
      cls A B f = cls A B g ↔ ∀ x y, natArrowRel A B f.1 x y ↔ natArrowRel A B g.1 x y) ∧
    (∀ A B (R : Term signature → Term signature → Prop), IsPMFunction A B R →
      ∃ f : NatArrowRep A B, ∀ x y, natArrowRel A B f.1 x y ↔ R x y) ∧
    (∀ A (ι : NatArrowRep A A), cls A A ι = 𝒞.id (o A) →
      ∀ x y, natArrowRel A A ι.1 x y ↔ x = y ∧ IsValue natSignature A x) ∧
    ∀ A B C (f : NatArrowRep A B) (g : NatArrowRep B C) (h : NatArrowRep A C),
      cls A C h = 𝒞.comp (cls B C g) (cls A B f) → (∃ E, CompositeExecution 1 f.1 g.1 E) →
      ∀ x z, natArrowRel A C h.1 x z ↔
        ∃ y, natArrowRel A B f.1 x y ∧ natArrowRel B C g.1 y z

end TranscendentalSyntax.MLL.CaseTyped.Naturals
