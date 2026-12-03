import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.Naturals.CategoryTargets
import Experiments.CaseTyped.Naturals.Instances
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Naturals.PM

/-!
# R_c⁺ with N: the category of case-defined arrows `M_c^N`, bundled, and its comparison with PM

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the last step of P3's fourth proof wave, which
the reviews of #524 and #525 ask (6157092229, item 7: "PM adequacy and quotient/category
comparison"; 6164060826, item 7: "Bundle the quotient category and prove the comparison on
objects/homs, identity and composition with conditional execution existence; explicit
finite-signature embedding follows only once defined"). It proves the three targets of
`CaseTyped.Naturals.CategoryTargets`, each in full: `natArrowTypingImmaterial`, `natArrowCategory`
(IK's K1) and `natArrowCategoryComparison` (IK's K2 on the category).

**How it is built, since the switch-over** (the review of #542, 6171532939, item 3: "Now make
ArrowQuotient/Proofs the actual canonical owner, keeping old public names as thin
instances/wrappers and their exact types"). The quotient of the case-defined arrows up to `≃_c`
has one owner over a sort signature, `CaseTyped.ArrowQuotient` with its proofs in
`CaseTyped.ArrowQuotientProofs`, and this module's category is that owner at `natSignature`, with
N's sort oracle, code and values (`natOracle`, `SortCode.nat`, `isValue_natValue`). Of its 42
declarations:
- *37 are the owner's or the typing transport's, under this module's names and at its
  statements, each in a line or two*: the six typing lemmas over a signature
  (`CaseTyped.ArrowPlacement`'s), the two at the fixed typing and
  `natArrowTypingImmaterial_holds`; the laws at the fixed typing
  (`exists_composite_natTyping` to `assoc_natTyping`, with `caseArrow_idArrow_natTyping`,
  `equivC_iff_natArrowRel` and `natArrowRel_idArrow`); the setoid, the hom-type, the identity and
  the chosen composite of representatives, the class map, the identity class, composition on the
  classes, the relation of a class and the category (`natArrowSetoid`, `NatHom`,
  `NatArrowRep.id`, `NatArrowRep.comp`, `NatHom.ofRep`, `NatHom.id`, `NatHom.comp`, `NatHom.rel`,
  `natCaseArrowCategory`); and the eleven lemmas on representatives and classes
  (`NatArrowRep.comp_spec`, `NatHom.ofRep_eq_ofRep_iff` to `NatHom.rel_comp`).
- *5 are this module's own*: the specification at the bundled category
  (`isNatArrowCategory_natCaseArrowCategory`), the two targets `natArrowCategory_holds` and
  `natArrowCategoryComparison_holds`, and the two lemmas on PM (`NatHom.isPMFunction_rel`,
  `NatHom.exists_rel_of_isPMFunction`). They are proved here, as before, on the names above.

No statement changed: every declaration has the type it had, and `HMGU` is an argument of exactly
the declarations that took it. `natArrowTyping`, `NatArrowRep` and `natArrowRel` stay in
`CaseTyped.Naturals.CategoryTargets`, the specification, and are the owner's by definition.

**What it proves.**
- *The typing is immaterial, over any sort signature* (`arrowLocation_congr_at`,
  `rcShaped_arrow_congr_at`, `determinate_arrow_congr_at`, `rcAdmissible_arrow_congr_at`,
  `arrowSequent_congr_at`, `caseArrow_congr_at`): the location of `⊢ A^⊥, B` and its case-defined
  arrows read the assignment `κ` at the two atoms only, through their sorts. These are the general
  forms of `CaseTyped.ArrowCategory`'s six lemmas, which are stated at the generated types. Their
  one proof is `CaseTyped.ArrowPlacement`'s typing transport (`arrowLocation_transport` to
  `caseArrow_transport`), of which each is this module's name, in a line. At N:
  `arrowLocation_natArrowTyping`, `caseArrow_natArrowTyping_iff`, and the target
  `natArrowTypingImmaterial_holds`, which are the owner's at `natSignature`.
- *The laws at the fixed typing*, each the owner's statement at N, which reads the base's
  composition theorem over a sort signature at a typing of three or four atoms: composites exist
  with principal unifiers (`exists_composite_natTyping`), each is a case-defined arrow with
  relation `R_g ∘ R_f` (`composite_natTyping`, Lemma A), `≃_c` is a congruence
  (`composite_congr_natTyping`), the identity star is a case-defined arrow and a unit
  (`caseArrow_idArrow_natTyping`, `units_natTyping`), and composition is associative
  (`assoc_natTyping`). Existence takes `HMGU`; the laws are about supplied executions, and take
  no global `HMGU` premise. With them, Result S at the fixed typing (`equivC_iff_natArrowRel`) and
  the identity's relation, the diagonal of `V_A` (`natArrowRel_idArrow`).
- *The bundled category, under `HMGU`*: `≃_c` as a setoid on the representatives
  (`natArrowSetoid`), the quotient hom-types (`NatHom`, with `NatHom.ofRep`,
  `NatHom.ofRep_eq_ofRep_iff` and `NatHom.exists_rep`), the identity class (`NatArrowRep.id`,
  `NatHom.id`), composition on the classes (`NatHom.comp`), which takes `HMGU` and composes by a
  chosen execution of the wired cut (`NatArrowRep.comp`, `NatArrowRep.comp_spec`), every actual cut
  computing the same class (`NatHom.comp_ofRep`), the unit and associativity equations
  (`NatHom.id_comp`, `NatHom.comp_id`, `NatHom.comp_assoc`), and the category as
  `LocalisedStellar.CategoryData` (`natCaseArrowCategory`). It is a category of the case-defined
  arrows of `M_c^N` in the sense of the specification (`isNatArrowCategory_natCaseArrowCategory`),
  which gives the target `natArrowCategory_holds`.
- *The comparison with PM, for every such category* (`natArrowCategoryComparison_holds`): on
  objects (`sort_eq_of_values_eq`), on homs (K2's two clauses, `isPMFunction_of_caseArrow` and
  `exists_caseArrow_of_isPMFunction`, and Result S), on identities and on composition (Lemma A),
  the last given an execution.
- *The comparison on the bundled hom-types*: a class goes to its relation (`NatHom.rel`,
  `NatHom.rel_ofRep`), a function of PM (`NatHom.isPMFunction_rel`); the map is injective
  (`NatHom.rel_injective`), faithful, and onto PM (`NatHom.exists_rel_of_isPMFunction`); it sends
  the identity to the diagonal (`NatHom.rel_id`) and a composite to the relational composite
  (`NatHom.rel_comp`).

**Source contract.** IK report l. 76 and §1.5, l. 286 (K1: "M_c^N is a category, by A4.
M_c^N(A, B) = {exhaustive admissible arrows}/≃_c"); l. 78 and §1.5, ll. 299–304 (Theorem K2: "Φ :
M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is: a functor, by A4; faithful, by S; injective on objects: V_τ
determines τ. Its image is PM"); §1.4, ll. 265–272 (A4). VIK report l. 18 and ll. 89–95. Read-only
in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md). The reviews of #524
(6157092229, items 5 and 7) and of #525 (6164060826, items 5 and 7); for the bundle's shape, the
reviews of #496 and #498 that `CaseTyped.ArrowCategory` follows at the generated types.

**What is not claimed.**
- *An embedding of the generated types' category*, a functor to or from it, or a comparison of
  `natCaseArrowCategory` with `CaseTyped.ArrowCategory`'s `caseArrowCategory`: none is stated
  here. The embedding is `CaseTyped.Naturals.GeneratedEmbedding`'s, a fully faithful transfer
  from that category to this one.
- *PM as a category*, or an isomorphism of categories as one object: here PM stays a predicate on
  relations, and the comparison is the map `NatHom.rel` with its properties. PM's own hom-types
  and category, and the comparison bundled as a fully faithful transfer, are P3's fifth proof
  wave's (`CaseTyped.Naturals.PMCategoryTargets`, `CaseTyped.Naturals.PMCategory`).
- *Universal properties in the category*: products, coproducts, the terminal object,
  distributivity, the isomorphism `[z, s]`, the absence of an initial object, exponentials. Their
  targets stay stated on representatives (`CaseTyped.Naturals.Targets`), but `noInitialObject`,
  which `CaseTyped.Naturals.NoInitialObject` proves, with its form on the hom-types `NatHom`.
- *A natural-number object, formation or recursion*, and anything unconditional or univalent: the
  category exists under `HMGU`.
- *That a category with the specification's data is unique*: with principal unifiers its
  identities and composites are determined on the classes, so it is, up to a unique isomorphism
  over the objects and the classes, by hand; no such statement is in Lean.

**Choices made here.**
- *The bundle is the owner's at N.* It was built here first, as the brief of that wave asked,
  beside `CaseTyped.ArrowCategory`'s at the generated types; a bundle over a sort signature, with
  a sort oracle, a code of its sorts and a value of each sort, came after both
  (`CaseTyped.ArrowQuotient`), and since the switch-over both modules are defined from it: this
  one at `natSignature`, `CaseTyped.ArrowCategory` at `genSignature`. Only the two comparisons,
  with FinSet there and with PM here, and this module's specification are particular. The typing
  lemmas over a signature keep their names here, and are `CaseTyped.ArrowPlacement`'s.
- *`NatHom` is written as the owner's hom-type*, `ArrowQuotientHom A B` at `natSignature`, and
  `NatHom.ofRep` as its class map, where `CaseTyped.ArrowCategory`'s `CaseHom` and `CaseHom.ofRep`
  keep their own text, the quotient by the owner's setoid and its quotient map. The difference is
  in the modules above: a proof by induction on a class of `NatHom` gets its representatives at
  the owner's type `ArrowQuotientRep A B`, which is `NatArrowRep A B` by definition, and no proof
  above this module reads them through a lemma found by `NatArrowRep`'s name, as proofs above
  `CaseTyped.ArrowCategory` read theirs through `CaseArrowRep`'s. So no module above needed a
  change at the switch-over. `NatArrowRep` itself stays in `CaseTyped.Naturals.CategoryTargets`,
  as `natArrowTyping` does.
- *Composition is written `NatHom.comp hMGU f g`, `f` first*, as `CompositeExecution` reads its
  factors and as `CaseHom.comp` does; `natCaseArrowCategory`'s `comp g f` is `g ∘ f`.
- *The comparison's map goes to relations*, `Term → Term → Prop`, with `IsPMFunction` as a
  property, the form in which PM is stated; at the generated types `CaseHom.toFun` goes to
  functions between value types, which is not followed here: no value type of N is built.
- *A chosen composite*: `NatArrowRep.comp` chooses an execution by `Classical.choose`, its
  existence being a proposition; two proofs of that existence give one chosen composite, and
  `HMGU`, which is sufficient for it, is no part of the quotient's definition. Every actual cut
  stays apart from that choice (`NatHom.comp_ofRep`); of two supplied executions of one cut
  nothing is said but that they are `≃_c`.

**Choice.** The typing lemmas over a signature, `arrowLocation_natArrowTyping`,
`caseArrow_natArrowTyping_iff`, `natArrowRel_idArrow`, `natArrowSetoid`, `NatHom`, `NatHom.ofRep`,
`NatHom.ofRep_eq_ofRep_iff` and `NatHom.exists_rep` use no choice. Every other declaration here
uses `Classical.choice`: through `CompositeExecution` (`SiteRelocation.relocate`, `freezeRay`),
through the base's composition theorems over a signature, the identity's membership, Result S and
K2's clauses (IC6, D1-b, Lemma L's Ramsey step), and, in `NatArrowRep.comp`, through the choice of
a composite.

**Ledger** (plan §4). Scope: naturals. Generated here: `natArrowTypingImmaterial_holds` (G3.PM,
given S0.* and S3.N); `exists_composite_natTyping`, `natArrowCategory_holds`,
`isNatArrowCategory_natCaseArrowCategory`, `NatHom.comp_ofRep`, `NatHom.id_comp`,
`NatHom.comp_id`, `NatHom.comp_assoc` and `NatHom.rel_comp` (G3.PM, given S0.*, S1.wire, L.hMGU
and S3.N); `composite_natTyping`, `composite_congr_natTyping`, `units_natTyping`,
`assoc_natTyping` and `natArrowCategoryComparison_holds` (G3.PM, given S0.*, S1.wire and S3.N);
`caseArrow_idArrow_natTyping`, `equivC_iff_natArrowRel`, `NatHom.isPMFunction_rel`,
`NatHom.rel_injective`, `NatHom.exists_rel_of_isPMFunction` and `NatHom.rel_id` (G3.PM, given S0.*
and S3.N).
Support, proved: the six typing lemmas over a signature, `arrowLocation_natArrowTyping`,
`caseArrow_natArrowTyping_iff` and `natArrowRel_idArrow` (S0.sequent), `NatHom.ofRep_eq_ofRep_iff`,
`NatHom.exists_rep`, `NatArrowRep.comp_spec` and `NatHom.rel_ofRep` (G3.PM). Support, data:
`natArrowSetoid`, `NatHom`, `NatHom.ofRep`, `NatArrowRep.id`, `NatHom.id`, `NatArrowRep.comp`,
`NatHom.comp`, `natCaseArrowCategory` and `NatHom.rel` (G3.PM). The three targets of
`CaseTyped.Naturals.CategoryTargets` (G3.PM) are proved here.

**Imports.** `CaseTyped.Naturals.CategoryTargets`, for the statements and the representatives;
`CaseTyped.Naturals.PM`, for K2's clauses (`sort_eq_of_values_eq`, `isPMFunction_of_caseArrow`,
`exists_caseArrow_of_isPMFunction`, `IsPMFunction.congr`); `CaseTyped.ArrowQuotientProofs`, for
the owner's theorems (the seven statements at a sort signature, the typing at the fixed typing,
the classes' lemmas, the relation of a class, `arrowQuotientCategory`), and through it
`CaseTyped.ArrowQuotient` (the owner's definitions) and `CaseTyped.ArrowPlacement` (the typing
transport, `arrowLocation_transport` to `caseArrow_transport`); `CaseTyped.Naturals.Instances`,
for N's sort oracle and code (`natOracle`, `SortCode.nat`); and
`CaseTyped.Naturals.InternalCompletenessAt`, for its values (`isValue_natValue`). It no longer
imports `CaseTyped.Naturals.Composition`, whose five composition targets at N it read until the
switch-over, nor `CaseTyped.ArrowCategory`: the owner reads the base's theorems over a signature
itself. Core's `Quotient` and `Function.Injective`. No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The typing is immaterial, over a sort signature

The general forms of `CaseTyped.ArrowCategory`'s typing lemmas, which are stated at the generated
types: the location of `⊢ A^⊥, B` and its case-defined arrows read the assignment `κ` at the two
atoms only, through their sorts. Each is a lemma of `CaseTyped.ArrowPlacement`'s typing transport,
which proves it over any sort signature, under the name that this module gave its own copy. -/

section Typing

variable {S : SortSignature} {κ κ' : Nat → Option (CaseSort S.Base)} {a b a' b' : Nat}

/-- **The location of `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the general form of `CaseTyped.arrowLocation_congr`. This module's name for
`CaseTyped.arrowLocation_transport`, which proves it in `CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowLocation_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b') :
    arrowLocation κ a b = arrowLocation κ' a' b' :=
  arrowLocation_transport ha hb

/-- **R_c-shape at `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the general form of `CaseTyped.rcShaped_arrow_congr`; its location, and its
placement through the sites, the input site and R00's admissible shape, which mention no
signature. This module's name for `CaseTyped.rcShaped_arrow_transport`, which proves it in
`CaseTyped.ArrowPlacement`. No choice. -/
theorem rcShaped_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f :=
  rcShaped_arrow_transport ha hb

/-- **So does determinacy** (support; ledger S0.sequent): the general form of
`CaseTyped.determinate_arrow_congr`. This module's name for
`CaseTyped.determinate_arrow_transport`, which proves it in `CaseTyped.ArrowPlacement`. No
choice. -/
theorem determinate_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f :=
  determinate_arrow_transport ha hb

/-- **And R_c-admissibility** (support; ledger S0.sequent): the general form of
`CaseTyped.rcAdmissible_arrow_congr`. This module's name for
`CaseTyped.rcAdmissible_arrow_transport`, which proves it in `CaseTyped.ArrowPlacement`. No
choice. -/
theorem rcAdmissible_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  rcAdmissible_arrow_transport ha hb

/-- **The members of `⊢ A^⊥, B` read `κ` at its two atoms only, through their sorts, over a sort
signature** (support; ledger S0.sequent): the general form of `CaseTyped.arrowSequent_congr`. At a
case-typed atom the two literals read the sort, not the atom's index. This module's name for
`CaseTyped.arrowSequent_transport`, which proves it in `CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowSequent_congr_at {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' :=
  arrowSequent_transport ha ha' hb hb'

/-- **The case-defined arrows `A → B` do not depend on the typing, over a sort signature**
(support; ledger S0.sequent): the general form of `CaseTyped.caseArrow_congr`. At every `κ`, `a`
and `b` with `κ a = some A` and `κ b = some B` they are the same constellations. This module's
name for `CaseTyped.caseArrow_transport`, which proves it in `CaseTyped.ArrowPlacement`. No
choice. -/
theorem caseArrow_congr_at {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B)
    {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f :=
  caseArrow_transport ha ha' hb hb'

end Typing

/-! ## The laws at the fixed typing

The owner's seven statements at N, under this module's names and at its statements: the base's
composition theorems over a sort signature, stated at one assignment with the factors at distinct
atoms, which `CaseTyped.ArrowQuotientProofs` reads at the typing of three or four atoms
`fun n => [A, B, C][n]?` and carries to the fixed typing. `CaseTyped.ArrowCategory` instantiates
the same statements at the generated types. -/

section NatTyping

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B C D : CaseSort natSignature.Base} {f g h E : RawConstellation signature}

/-- **The location of `⊢ A^⊥, B` is the fixed typing's** (support; ledger S0.sequent): the
owner's `arrowQuotientLocation_typing` at N, `natArrowTyping` being its fixed typing there. No
choice. -/
theorem arrowLocation_natArrowTyping (ha : κ a = some A) (hb : κ b = some B) :
    arrowLocation κ a b = arrowLocation (natArrowTyping A B) 0 1 :=
  arrowQuotientLocation_typing ha hb

/-- **So are its case-defined arrows** (support; ledger S0.sequent): the owner's
`arrowQuotientCaseArrow_typing_iff` at N. No choice. -/
theorem caseArrow_natArrowTyping_iff (ha : κ a = some A) (hb : κ b = some B) :
    CaseArrow κ a b f ↔ CaseArrow (natArrowTyping A B) 0 1 f :=
  arrowQuotientCaseArrow_typing_iff ha hb

/-- **`natArrowTypingImmaterial`, proved** (generated; ledger G3.PM, given S0.* and S3.N; the
review of #496, for the base: "account for the fixed typing assignment/indexing"): the location and
the case-defined arrows are the fixed typing's, and the atom of a cut is immaterial by definition.
The owner's `arrowQuotientTypingImmaterial_holds`, its first clause at `natSignature`. -/
theorem natArrowTypingImmaterial_holds : natArrowTypingImmaterial :=
  ⟨arrowQuotientTypingImmaterial_holds.1 natSignature, arrowQuotientTypingImmaterial_holds.2⟩

/-- **Composites exist, with principal unifiers** (generated; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; IK report §1.4, ll. 266–270): the owner's `arrowQuotientExecutions_at hMGU` at N,
which is the base's `composite_exists_execution_at` at the typing `[A, B, C]`. `HMGU` is
sufficient for the existence; it is the one hypothesis. -/
theorem exists_composite_natTyping (hMGU : HMGU) (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) : ∃ E, CompositeExecution 1 f g E :=
  arrowQuotientExecutions_at hMGU A B C ⟨f, hf⟩ ⟨g, hg⟩

/-- **Lemma A at the fixed typing** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report §1.4, ll. 266–270, A4: "the executed wired cut g∘f is an arrow … and it computes ḡ∘f̄"):
every composite of `f : A → B` and `g : B → C` is a case-defined arrow `A → C` with relation
`R_g ∘ R_f`. The owner's `arrowQuotientLemmaA_at` at N's sort oracle, code and values, which is
the base's `compositionLemmaA_at` at the typing `[A, B, C]`. No global `HMGU` premise: a supplied
execution still contains its own principal solution. -/
theorem composite_natTyping (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) (hE : CompositeExecution 1 f g E) :
    CaseArrow (natArrowTyping A C) 0 1 E ∧ ∀ x z,
      natArrowRel A C E x z ↔ ∃ y, natArrowRel A B f x y ∧ natArrowRel B C g y z :=
  arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue A B C ⟨f, hf⟩ ⟨g, hg⟩ E hE

/-- **`≃_c` is a congruence for composition, at the fixed typing** (generated; ledger G3.PM, given
S0.*, S1.wire and S3.N; IK report l. 272): the owner's `arrowQuotientCongr_at` at N's sort oracle,
code and values, which is the base's `compositionCongr_at` at the typing `[A, B, C]`. About
supplied executions: no global `HMGU` premise. -/
theorem composite_congr_natTyping {f' g' E' : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hf' : CaseArrow (natArrowTyping A B) 0 1 f')
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) (hg' : CaseArrow (natArrowTyping B C) 0 1 g')
    (hff : EquivC (arrowLocation (natArrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (natArrowTyping B C) 0 1) g g')
    (hE : CompositeExecution 1 f g E) (hE' : CompositeExecution 1 f' g' E') :
    EquivC (arrowLocation (natArrowTyping A C) 0 1) E E' :=
  arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue A B C ⟨f, hf⟩ ⟨f', hf'⟩
    ⟨g, hg⟩ ⟨g', hg'⟩ hff hgg E E' hE hE'

/-- **The identity star is a case-defined arrow `A → A`, at the fixed typing** (generated; ledger
G3.PM, given S0.* and S3.N; IK report l. 271, "the single-star identity"): the owner's
`arrowQuotientIdentity_at` at N's values, which is the base's `caseArrow_idArrow_at` at the atoms
`(0, 0)`, moved to the atoms `(0, 1)`. -/
theorem caseArrow_idArrow_natTyping (A : CaseSort natSignature.Base) :
    CaseArrow (natArrowTyping A A) 0 1 CaseTyped.Fixtures.idArrow :=
  arrowQuotientIdentity_at isValue_natValue A

/-- **The identity is a unit, at the fixed typing** (generated; ledger G3.PM, given S0.*, S1.wire
and S3.N; IK report l. 271): the owner's `arrowQuotientUnits_at` at N's sort oracle, code and
values, which is the base's `compositionUnits_at` at the fixed typing. About supplied executions:
no global `HMGU` premise. -/
theorem units_natTyping (hf : CaseArrow (natArrowTyping A B) 0 1 f) :
    (∀ E, CompositeExecution 1 CaseTyped.Fixtures.idArrow f E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 f CaseTyped.Fixtures.idArrow E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f :=
  arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue A B ⟨f, hf⟩

/-- **Composition is associative, at the fixed typing** (generated; ledger G3.PM, given S0.*,
S1.wire and S3.N; IK report l. 271): the owner's `arrowQuotientAssoc_at` at N's sort oracle, code
and values, which is the base's `compositionAssoc_at` at the typing `[A, B, C, D]`. About supplied
executions: no global `HMGU` premise. -/
theorem assoc_natTyping {E₁ E₂ E₃ E₄ : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hg : CaseArrow (natArrowTyping B C) 0 1 g)
    (hh : CaseArrow (natArrowTyping C D) 0 1 h) (h₁ : CompositeExecution 1 f g E₁)
    (h₂ : CompositeExecution 1 E₁ h E₂) (h₃ : CompositeExecution 1 g h E₃)
    (h₄ : CompositeExecution 1 f E₃ E₄) :
    EquivC (arrowLocation (natArrowTyping A D) 0 1) E₂ E₄ :=
  arrowQuotientAssoc_at natOracle SortCode.nat isValue_natValue A B C D ⟨f, hf⟩ ⟨g, hg⟩
    ⟨h, hh⟩ E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄

/-- **Result S at the fixed typing** (generated; ledger G3.PM, given S0.* and S3.N; IK report
§1.2, ll. 179–190): two case-defined arrows `A → B` are `≃_c` exactly when their relations are
equal. The owner's `arrowQuotientSeparation_at` at N's sort oracle, which is D1-b
(`equivC_iff_arrowRel`) on two representatives. -/
theorem equivC_iff_natArrowRel (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping A B) 0 1 g) :
    EquivC (arrowLocation (natArrowTyping A B) 0 1) f g ↔
      ∀ x y, natArrowRel A B f x y ↔ natArrowRel A B g x y :=
  arrowQuotientSeparation_at natOracle A B ⟨f, hf⟩ ⟨g, hg⟩

/-- **The identity's relation is the diagonal of `V_A`, at the fixed typing** (support; ledger
S0.sequent): the owner's `arrowQuotientRel_idArrow` at N, which is the base's
`arrowRel_idArrow_at` at the typing `natArrowTyping A A`, whose two atoms have one sort. -/
theorem natArrowRel_idArrow (A : CaseSort natSignature.Base) (x y : Term signature) :
    natArrowRel A A CaseTyped.Fixtures.idArrow x y ↔ x = y ∧ IsValue natSignature A x :=
  arrowQuotientRel_idArrow A x y

end NatTyping

/-! ## The bundled category, under `HMGU`

The quotient interface at N: `≃_c` on the representatives (`natArrowSetoid`), the hom-type of
their classes (`NatHom`), the identity class and composition on the classes. It is the owner's
quotient (`CaseTyped.ArrowQuotient`) at `natSignature`, as `CaseTyped.ArrowCategory`'s is at
`genSignature`: the setoid, the operations and the laws are the owner's declarations, at the
proofs of its hypotheses at N. Composition takes `HMGU` as an explicit argument and composes by
execution: it chooses an execution of the wired cut of two representatives, and it is well
defined because every execution of every pair of `≃_c` representatives lies in one class. The
chosen composite is the only choice made: every actual cut of any representatives computes the same
class (`NatHom.comp_ofRep`). -/

section Bundled

/-- **`≃_c` on the representatives** (support; ledger G3.PM): `EquivC` at the location of
`⊢ A^⊥, B`, an equivalence relation. The owner's `arrowQuotientSetoid` at `natSignature`. No
choice. -/
def natArrowSetoid (A B : CaseSort natSignature.Base) : Setoid (NatArrowRep A B) :=
  arrowQuotientSetoid A B

/-- **The hom-type `M_c^N(A, B)`** (support; ledger G3.PM; IK report l. 286, "M_c^N(A, B) =
{exhaustive admissible arrows}/≃_c"): the `≃_c`-classes of the case-defined arrows `A → B`. The
owner's `ArrowQuotientHom` at `natSignature`. No choice. -/
def NatHom (A B : CaseSort natSignature.Base) : Type :=
  ArrowQuotientHom A B

namespace NatArrowRep

variable {A B C : CaseSort natSignature.Base}

/-- **The identity `[+i(x), −o(x)]` at `A`, as a representative** (support; ledger G3.PM):
`Fixtures.idArrow`, a case-defined arrow `A → A`. The owner's `ArrowQuotientRep.id` at the proof
`arrowQuotientIdentity_at isValue_natValue` that the identity star is one. -/
def id (A : CaseSort natSignature.Base) : NatArrowRep A A :=
  ArrowQuotientRep.id (arrowQuotientIdentity_at isValue_natValue) A

/-- **A composite by execution, chosen** (support; ledger G3.PM, given L.hMGU): with principal
unifiers the wired cut of `f` and `g` has an execution; one is chosen, by `Classical.choose`, and
it is a case-defined arrow `A → C` (Lemma A). The owner's `ArrowQuotientRep.comp` at the existence
that `HMGU` gives (`arrowQuotientExecutions_at hMGU`) and at Lemma A at N
(`arrowQuotientLemmaA_at`). `HMGU` is sufficient for that existence, and no part of the quotient's
definition: two proofs of the existence statement give one chosen composite. -/
noncomputable def comp (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C) :
    NatArrowRep A C :=
  ArrowQuotientRep.comp (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) f g

/-- **The chosen composite is an execution of the cut** (support; ledger G3.PM): the owner's
`ArrowQuotientRep.comp_spec`. -/
theorem comp_spec (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C) :
    CompositeExecution 1 f.1 g.1 (comp hMGU f g).1 :=
  ArrowQuotientRep.comp_spec (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) f g

end NatArrowRep

namespace NatHom

variable {A B C D : CaseSort natSignature.Base}

/-- **The class of a representative** (support; ledger G3.PM): the owner's
`ArrowQuotientHom.ofRep`. No choice. -/
def ofRep (f : NatArrowRep A B) : NatHom A B :=
  ArrowQuotientHom.ofRep f

/-- **Two representatives have one class exactly when they are `≃_c`** (support; ledger G3.PM):
the owner's `ArrowQuotientHom.ofRep_eq_ofRep_iff`. No choice. -/
theorem ofRep_eq_ofRep_iff {f g : NatArrowRep A B} :
    ofRep f = ofRep g ↔ EquivC (arrowLocation (natArrowTyping A B) 0 1) f.1 g.1 :=
  ArrowQuotientHom.ofRep_eq_ofRep_iff

/-- **Every class has a representative** (support; ledger G3.PM): the owner's
`ArrowQuotientHom.exists_rep`. No choice. -/
theorem exists_rep (p : NatHom A B) : ∃ f : NatArrowRep A B, ofRep f = p :=
  ArrowQuotientHom.exists_rep p

/-- **The identity class at `A`**, that of `[+i(x), −o(x)]` (support; ledger G3.PM): the owner's
`ArrowQuotientHom.id`, the class of `NatArrowRep.id A`. -/
def id (A : CaseSort natSignature.Base) : NatHom A A :=
  ArrowQuotientHom.id (arrowQuotientIdentity_at isValue_natValue) A

/-- **Composition on the classes, by execution, with principal unifiers** (support; ledger G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N): the class of the chosen execution of the wired cut of two
representatives (`NatArrowRep.comp`), the same for all representatives by congruence. `f` comes
first, as in `CompositeExecution`: this is `g ∘ f`. The owner's `ArrowQuotientHom.comp` at the
existence that `HMGU` gives (`arrowQuotientExecutions_at hMGU`) and at Lemma A and congruence at N
(`arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`). `HMGU` stays an explicit argument here, the
one hypothesis of that existence. -/
noncomputable def comp (hMGU : HMGU) : NatHom A B → NatHom B C → NatHom A C :=
  ArrowQuotientHom.comp (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)

/-- **Every actual cut computes the composite class** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N): for representatives `f` and `g`, every execution `E` of their wired cut
lies in the class `comp hMGU [f] [g]`, whichever execution `comp` chose, by congruence. So
composition on the classes is composition by execution, and the choice of a representative
composite is invisible. The owner's `ArrowQuotientHom.comp_ofRep`. -/
theorem comp_ofRep (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    comp hMGU (ofRep f) (ofRep g) = ofRep ⟨E, (composite_natTyping f.2 g.2 hE).1⟩ :=
  ArrowQuotientHom.comp_ofRep (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) f g hE

/-- **The identity is a left unit, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): the owner's `ArrowQuotientHom.id_comp`, by the unit statement at
N (`arrowQuotientUnits_at`). -/
theorem id_comp (hMGU : HMGU) (f : NatHom A B) : comp hMGU (id A) f = f :=
  ArrowQuotientHom.id_comp (arrowQuotientIdentity_at isValue_natValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue) f

/-- **The identity is a right unit, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): the owner's `ArrowQuotientHom.comp_id`, by the unit statement at
N (`arrowQuotientUnits_at`). -/
theorem comp_id (hMGU : HMGU) (f : NatHom A B) : comp hMGU f (id B) = f :=
  ArrowQuotientHom.comp_id (arrowQuotientIdentity_at isValue_natValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue) f

/-- **Composition is associative, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): the owner's `ArrowQuotientHom.comp_assoc`, by the associativity
statement at N (`arrowQuotientAssoc_at`), on the four chosen composites. -/
theorem comp_assoc (hMGU : HMGU) (f : NatHom A B) (g : NatHom B C) (h : NatHom C D) :
    comp hMGU (comp hMGU f g) h = comp hMGU f (comp hMGU g h) :=
  ArrowQuotientHom.comp_assoc (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientAssoc_at natOracle SortCode.nat isValue_natValue) f g h

end NatHom

/-- **The bundled category of case-defined arrows of `M_c^N`, as category data** (support; ledger
G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; IK report l. 76, "K1: theorem. M_c^N is a category"):
the quotient interface (`NatHom`, `NatHom.id`, `NatHom.comp`, with its unit and associativity
equations) read as `LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so
`NatHom.comp hMGU f g`. Its objects are the types of `M_c^N`, its arrows the `≃_c`-classes of
case-defined arrows at the fixed typing. `HMGU` is its parameter, the existence of composites. The
analogue at N of `CaseTyped.ArrowCategory`'s `caseArrowCategory`: both are the owner's
`arrowQuotientCategory`, this one at N's sort oracle, code and values. No functor between the
two is defined here; `CaseTyped.Naturals.GeneratedEmbedding`'s `arrowQuotientGeneratedTransfer` is
a fully faithful transfer from that category to this one. -/
noncomputable def natCaseArrowCategory (hMGU : HMGU) : LocalisedStellar.CategoryData :=
  arrowQuotientCategory natOracle SortCode.nat isValue_natValue hMGU

/-- **The bundled category is a category of the case-defined arrows of `M_c^N`, in the
specification's sense** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N): with the
types as its objects and `NatHom.ofRep` as its classes. Each class has a representative
(`NatHom.exists_rep`); two representatives have one class exactly when they are `≃_c`
(`NatHom.ofRep_eq_ofRep_iff`); the identity is the class of the identity star; and the composite of
two classes is the class of every execution of the wired cut of their representatives
(`NatHom.comp_ofRep`). -/
theorem isNatArrowCategory_natCaseArrowCategory (hMGU : HMGU) :
    IsNatArrowCategory (natCaseArrowCategory hMGU) (fun A => A) fun _ _ f => NatHom.ofRep f :=
  ⟨⟨fun _ _ h => h, fun A => ⟨A, rfl⟩⟩, fun _ _ p => NatHom.exists_rep p,
    fun _ _ _ _ => NatHom.ofRep_eq_ofRep_iff,
    fun _ _ hι => congrArg NatHom.ofRep (Subtype.ext hι.symm),
    fun _ _ _ f g _ hE => NatHom.comp_ofRep hMGU f g hE⟩

end Bundled

/-! ## The targets -/

/-- **`natArrowCategory`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
IK report l. 76 and §1.5, l. 286, K1; the review of #525, 6164060826, item 7): the identity star is
a case-defined arrow (`caseArrow_idArrow_natTyping`); every execution of two representatives is one
(`composite_natTyping`); with principal unifiers executions exist (`exists_composite_natTyping`),
and the bundled category `natCaseArrowCategory` is a category of the case-defined arrows of `M_c^N`
(`isNatArrowCategory_natCaseArrowCategory`). `HMGU` enters the last two clauses only. -/
theorem natArrowCategory_holds : natArrowCategory :=
  ⟨caseArrow_idArrow_natTyping, fun _ _ _ f g _ hE => (composite_natTyping f.2 g.2 hE).1,
    fun hMGU _ _ _ f g => exists_composite_natTyping hMGU f.2 g.2,
    fun hMGU => ⟨natCaseArrowCategory hMGU, fun A => A, fun _ _ f => NatHom.ofRep f,
      isNatArrowCategory_natCaseArrowCategory hMGU⟩⟩

/-- **`natArrowCategoryComparison`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and
S3.N; IK report l. 78 and §1.5, ll. 299–304, Theorem K2; VIK report l. 18; the review of #525,
6164060826, item 7), for every category of the case-defined arrows of `M_c^N`:
- *objects*: the object map is injective, and two types with the same values are equal
  (`sort_eq_of_values_eq`);
- *homs, into PM*: K2's `image ⊆ PM` (`isPMFunction_of_caseArrow`);
- *homs, well defined and faithful*: the classes are the `≃_c`-classes, and `≃_c` is equality of
  the relations (Result S, `equivC_iff_natArrowRel`);
- *homs, onto PM*: K2's `PM ⊆ image` (`exists_caseArrow_of_isPMFunction`);
- *identities*: a representative of the identity's class is `≃_c` to the identity star, whose
  relation is the diagonal (`natArrowRel_idArrow`);
- *composition*: given an execution `E` of the two representatives, the composite class is `E`'s,
  so a representative of it is `≃_c` to `E`, whose relation is the relational composite (Lemma A,
  `composite_natTyping`).
No global `HMGU` premise: the last clause takes the execution as its hypothesis. -/
theorem natArrowCategoryComparison_holds : natArrowCategoryComparison := by
  rintro 𝒞 o cls ⟨⟨hinj, -⟩, -, hcls, hid, hcomp⟩
  have hrel : ∀ A B (f g : NatArrowRep A B),
      cls A B f = cls A B g ↔ ∀ x y, natArrowRel A B f.1 x y ↔ natArrowRel A B g.1 x y :=
    fun A B f g => (hcls A B f g).trans (equivC_iff_natArrowRel f.2 g.2)
  refine ⟨fun A B => ⟨fun h v => by rw [hinj h], fun h => by rw [sort_eq_of_values_eq A B h]⟩,
    fun A B f => isPMFunction_of_caseArrow rfl rfl f.2, hrel, fun A B R hR => ?_,
    fun A ι hι x y => ?_, fun A B C f g h hh ⟨E, hE⟩ x z => ?_⟩
  · obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_isPMFunction (κ := natArrowTyping A B) (a := 0)
      (b := 1) rfl rfl hR
    exact ⟨⟨f, hf⟩, hfR⟩
  · rw [(hrel A A ι (NatArrowRep.id A)).mp (hι.trans (hid A (NatArrowRep.id A) rfl)) x y]
    exact natArrowRel_idArrow A x y
  · obtain ⟨hEc, hErel⟩ := composite_natTyping f.2 g.2 hE
    rw [(hrel A C h ⟨E, hEc⟩).mp (hh.trans (hcomp A B C f g ⟨E, hEc⟩ hE)) x z]
    exact hErel x z

/-! ## The comparison on the bundled hom-types

`[f] ↦ R_f`, as a map on the classes of the bundled category, into the relations: its values are
the functions of PM, it is injective, it sends the identity to the diagonal and a composite to the
relational composite. Relational composition enters as a theorem about the map
(`NatHom.rel_comp`, through Lemma A), never as the definition of composition. -/

namespace NatHom

variable {A B C : CaseSort natSignature.Base}

/-- **The comparison on the hom-types: a class goes to its relation** (support; ledger G3.PM; IK
report l. 299, `[f] ↦ f̄`): the relation of any representative, the same for `≃_c` representatives
by Result S. The owner's `ArrowQuotientHom.rel` at Result S at N
(`arrowQuotientSeparation_at natOracle`). -/
def rel : NatHom A B → Term signature → Term signature → Prop :=
  ArrowQuotientHom.rel (arrowQuotientSeparation_at natOracle)

/-- **The relation of a representative's class is the representative's** (support; ledger
G3.PM): the owner's `ArrowQuotientHom.rel_ofRep`. -/
theorem rel_ofRep (f : NatArrowRep A B) : rel (ofRep f) = natArrowRel A B f.1 :=
  ArrowQuotientHom.rel_ofRep (arrowQuotientSeparation_at natOracle) f

/-- **The relation of a class is a function of PM** (generated; ledger G3.PM, given S0.* and S3.N;
IK report l. 304, "Image ⊆ PM is Lemma L"): K2's `image ⊆ PM` on the classes. -/
theorem isPMFunction_rel (p : NatHom A B) : IsPMFunction A B (rel p) :=
  Quotient.inductionOn p fun f => isPMFunction_of_caseArrow rfl rfl f.2

/-- **The comparison is faithful: injective on the hom-types** (generated; ledger G3.PM, given
S0.* and S3.N; IK report l. 301, "faithful, by S"): two classes with one relation are one, by
Result S. The owner's `ArrowQuotientHom.rel_injective`. -/
theorem rel_injective : Function.Injective (rel : NatHom A B → _) :=
  ArrowQuotientHom.rel_injective (arrowQuotientSeparation_at natOracle)

/-- **The comparison is onto PM** (generated; ledger G3.PM, given S0.* and S3.N; IK report l. 304,
"PM ⊆ image"): every function of `PM(A, B)` is the relation of a class, that of the split of a
presentation (`exists_caseArrow_of_isPMFunction`). -/
theorem exists_rel_of_isPMFunction {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction A B R) : ∃ p : NatHom A B, ∀ x y, rel p x y ↔ R x y := by
  obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_isPMFunction (κ := natArrowTyping A B) (a := 0)
    (b := 1) rfl rfl hR
  exact ⟨ofRep ⟨f, hf⟩, hfR⟩

/-- **The comparison keeps identities** (generated; ledger G3.PM, given S0.* and S3.N): the
identity class's relation is the diagonal of `V_A`. The owner's `ArrowQuotientHom.rel_id`. -/
theorem rel_id (A : CaseSort natSignature.Base) (x y : Term signature) :
    rel (id A) x y ↔ x = y ∧ IsValue natSignature A x :=
  ArrowQuotientHom.rel_id (arrowQuotientSeparation_at natOracle)
    (arrowQuotientIdentity_at isValue_natValue) A x y

/-- **The comparison keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; IK report l. 300, "a functor, by A4"): the relation of `comp hMGU p q` is the relational
composite of the relations of `p` and `q`, by Lemma A on the chosen execution. Composition itself
stays execution; this is a theorem about its classes. The owner's `ArrowQuotientHom.rel_comp`. -/
theorem rel_comp (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) (x z : Term signature) :
    rel (comp hMGU p q) x z ↔ ∃ y, rel p x y ∧ rel q y z :=
  ArrowQuotientHom.rel_comp (arrowQuotientSeparation_at natOracle)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) p q x z

end NatHom

end TranscendentalSyntax.MLL.CaseTyped.Naturals
