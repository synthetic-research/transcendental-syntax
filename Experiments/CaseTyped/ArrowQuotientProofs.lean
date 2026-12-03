import Experiments.CaseTyped.ArrowQuotient
import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.ConstantArrowsAt

/-!
# R_c⁺: one quotient of case-defined arrows up to `≃_c`, over any sort signature, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the six targets of
`CaseTyped.ArrowQuotient`, each in full: the owner that the review of #531 asks (6165264900,
item 7: "extract one signature-general fixed-typing quotient owner, parameterized by SortOracle,
typed filler and the hypotheses used by generic composition/separation, not by an enumeration of
values"). The sixth, `arrowQuotientNoInitial`, was proved apart, in
`CaseTyped.ArrowQuotientNoInitial`, until the helpers' consolidation (the review of #548,
6173764333, item 6: "fold ArrowQuotientNoInitial into the appropriate quotient proof layer"): the
constant arrows that it reads are now `CaseTyped.ConstantArrowsAt`'s, below this module, which
imports them.

**What it proves.**
- *The typing is immaterial, over a sort signature*: the location of `⊢ A^⊥, B` and its
  case-defined arrows read the assignment `κ` at the two atoms only, through their sorts
  (`arrowQuotientLocation_congr`, `arrowQuotientRcShaped_congr`,
  `arrowQuotientDeterminate_congr`, `arrowQuotientRcAdmissible_congr`,
  `arrowQuotientSequent_congr`, `arrowQuotientCaseArrow_congr`: the owner's names for the six
  lemmas of the typing transport that `CaseTyped.ArrowPlacement` proves); so they are the fixed
  typing's (`arrowQuotientLocation_typing`, `arrowQuotientCaseArrow_typing_iff`), which is the
  target `arrowQuotientTypingImmaterial_holds`.
- *The seven statements, each from what it reads*:
  - `arrowQuotientIdentity_at`, from a closed value of each sort: the base's
    `caseArrow_idArrow_at`, moved from the atoms `(0, 0)` to the atoms `(0, 1)`; with it the
    identity star's relation, the diagonal of the values (`arrowQuotientRel_idArrow`), from
    nothing;
  - `arrowQuotientExecutions_at`, from `HMGU` alone: the base's `composite_exists_execution_at`
    at the typing `[A, B, C]` and R00's root relocations;
  - `arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`, `arrowQuotientUnits_at` and
    `arrowQuotientAssoc_at`, from a sort oracle, a code of the sorts and a closed value of each
    sort: the base's `compositionLemmaA_at`, `compositionCongr_at`, `compositionUnits_at` and
    `compositionAssoc_at` at a typing of two, three or four atoms, carried to the fixed typing.
    No global `HMGU` premise: they are about supplied executions;
  - `arrowQuotientSeparation_at`, from a sort oracle: D1-b (`equivC_iff_arrowRel`) on two
    representatives, each R_c-shaped with a star.

  Together, the target `arrowQuotientStatements_holds`.
- *The classes*: two representatives have one class exactly when they are `≃_c`
  (`ArrowQuotientHom.ofRep_eq_ofRep_iff`), and every class has a representative
  (`ArrowQuotientHom.exists_rep`); the chosen composite is an execution of the cut
  (`ArrowQuotientRep.comp_spec`), and every actual cut computes the composite class
  (`ArrowQuotientHom.comp_ofRep`); the unit and associativity equations of the classes
  (`ArrowQuotientHom.id_comp`, `ArrowQuotientHom.comp_id`, `ArrowQuotientHom.comp_assoc`,
  `arrowQuotientClassLaws_at`). Together, the target `arrowQuotientClasses_holds`.
- *The relation of a class*: it is each representative's (`ArrowQuotientHom.rel_ofRep`), it is
  injective (`ArrowQuotientHom.rel_injective`), and it sends the identity class to the diagonal of
  the values (`ArrowQuotientHom.rel_id`) and a composite to the relational composite
  (`ArrowQuotientHom.rel_comp`). Together, the target `arrowQuotientRelation_holds`.
- *The category* (`arrowQuotientCategory O K hd hMGU`): `arrowQuotientCategoryOf` at the proofs
  above, a `LocalisedStellar.CategoryData` on the sorts of `S`, for a sort oracle `O`, a code of
  the sorts `K`, closed values `hd` and `HMGU`; it is the same category for every such choice
  (`arrowQuotientCategory_eq`, by `rfl`); and the target `arrowQuotientCategoryExists_holds`.
- *No initial object*, over a signature with a sort oracle and a closed value of each sort: every
  sort has two distinct classes into `2 = 1 + 1`, those of the two constant arrows, which are not
  `≃_c` (`ArrowQuotientHom.exists_ne_two`, from `CoproductContexts.constArrowsApart_at`); and no
  sort has exactly one class into every sort (`ArrowQuotientHom.no_initial`): such a sort would be
  initial on representatives at every typing, which `CoproductContexts.noInitialType_at` refutes.
  Together, the target `arrowQuotientNoInitial_holds`. The instances at the generated types and at
  N, `CoproductContexts.noInitialCaseHom_holds`, `Naturals.NatHom.exists_ne_two` and
  `Naturals.NatHom.no_initial`, are these theorems at their signatures.

**Which hypothesis each law reads**, as its arguments say. An operation or a law takes the
statements at the fixed typing that it reads, and nothing else: the identity class
`arrowQuotientIdentityAt`; the composite of two classes `arrowQuotientExecutionsAt`,
`arrowQuotientLemmaAAt` and `arrowQuotientCongrAt`; the unit equations `arrowQuotientUnitsAt`
besides, and associativity `arrowQuotientAssocAt`; the relation of a class
`arrowQuotientSeparationAt`. The statements come from a sort signature's data as listed above:
values for the identity; `HMGU` for existence; an oracle, a code and values for Lemma A and the
laws; an oracle for Result S. `arrowQuotientCategory` takes them all. The absence of an initial
object reads the hom-types only, with an oracle and values: no `HMGU`, and no composite.

**Source contract.** `CaseTyped.ArrowQuotient`'s, whose statements these are the proofs of: the
review of #531 (6165264900), items 5, 7 and 8; TFa's brief, l. 99; IK's report, l. 76, §1.4,
ll. 265–272, and §1.5, l. 286; for the absence of an initial object, IK's report, l. 90
("Obstruction: there is no initial object") and l. 335 ("No initial object. Every type has a
closed value, and const a ≄_c const b : I → 2"), and VIK's report, l. 185 ("No initial object:
const a ≠ const b out of any inhabited I"), read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md). The placement of that proof here is
the review of #542's (6171532939, item 4: "then initiality can depend only on that and the
quotient") and of #548's (6173764333, item 6). The proofs are those that
`CaseTyped.ArrowCategory` had at the generated types (the reviews of #496 and #498) and
`CaseTyped.Naturals.Category` at N (the review of #525), with the sort signature as a parameter.
Since the switch-over (the review of #542, 6171532939, item 3) both modules take theirs from here:
each of their laws and of their lemmas on classes is a theorem of this module at its signature,
in a line.

**What is not claimed.**
- *Anything that `CaseTyped.ArrowQuotient` does not state*: no product, terminal object or
  coproduct over `S`, no comparison with finite sets or with PM, no natural-number object, no
  recursion, no equivalence of categories, nothing about dependent or higher types or univalence.
- *That composites exist with no `HMGU`*: `arrowQuotientExecutions_at` takes it, and
  `arrowQuotientCategory` with it.
- *That the laws hold at a signature with an uninhabited sort, or with no code of its sorts.* Nor
  the absence of an initial object at a signature with an uninhabited sort: an empty sort would be
  a source with no closed value, at which the two constant arrows have one relation, the empty
  one.
- *An initial algebra, recursion, or an `IsInitial` in `LocalisedStellar.CategoryData`*: the
  absence of an initial *object* is written out on the hom-types. That `[z, s] : 1 + N → N` is no
  initial algebra is `Naturals.parityNoMember`'s, another result.
- *Anything of the two instances' own*: the comparison with finite sets and "objects are syntax"
  at the generated types, the specification `IsNatArrowCategory` and the comparison with PM at N.
  This module imports neither `CaseTyped.ArrowCategory` nor `CaseTyped.Naturals.Category`; both
  import it, and define their categories from it. That every type, operation and category of
  theirs is this construction's by definition is checked by `rfl` in
  `CaseTyped.ArrowQuotientGenerated` and `CaseTyped.Naturals.ArrowQuotient`.

**Choices made here.**
- *The six typing lemmas are stated here under the owner's names, and proved below.* Their one
  proof is `CaseTyped.ArrowPlacement`'s (`arrowLocation_transport` to `caseArrow_transport`), with
  the five lemmas on the placement alone that it rests on; each of the six here is that lemma, in
  a line. `CaseTyped.ArrowCategory`'s six at the generated types and
  `CaseTyped.Naturals.Category`'s `arrowLocation_congr_at` to `caseArrow_congr_at` are the same
  lemmas under their own names. Until the switch-over each of the three modules proved its own
  copy: this one could import neither a naturals module nor `CaseTyped.ArrowCategory`, which is
  above it.
- *Existence is read through the lemma that proves it.* `compositionExecutions_at` takes a sort
  oracle, a code and values for its clause on the members' universe; its existence clause is
  `composite_exists_execution_at`, which takes `HMGU` alone, and is what is instantiated here.
- *The laws are instances.* Each of Lemma A, congruence, units and associativity is the base's
  theorem over the signature, at the typing `fun n => [A, B, C][n]?` where it puts its factors at
  distinct atoms, carried to the fixed typing by the typing lemmas, as both instances' modules
  did for themselves until the switch-over. No proof of the base is restated.
- *The atom of a cut is immaterial by definition*: `CompositeExecution b` reads the cut formula's
  leaves, not its atom's index, so the units' and associativity's cuts are read at the atom `1`
  with no lemma.
- *The absence of an initial object is proved here, with the other targets*, since the constant
  arrows are below this module (`CaseTyped.ConstantArrowsAt`). `CaseTyped.ArrowQuotientNoInitial`,
  the module of its own that held the proof while they were above `CaseTyped.ArrowCategory`, is
  folded into this one and removed; its three theorems keep their names and statements.
- *`no_initial` is derived from `noInitialType_at`*, the statement on representatives, to show
  that the two forms agree; it also follows from `exists_ne_two` at once.

**Choice.** No `Classical.choice`: the six typing lemmas, `arrowQuotientLocation_typing`,
`arrowQuotientCaseArrow_typing_iff`, `arrowQuotientRel_idArrow`,
`ArrowQuotientHom.ofRep_eq_ofRep_iff`, `ArrowQuotientHom.exists_rep`,
`ArrowQuotientHom.rel_ofRep`, `ArrowQuotientHom.rel_injective` and `ArrowQuotientHom.rel_id`,
which take their statements as hypotheses. Every other declaration here uses it: through
`CompositeExecution` (`SiteRelocation.relocate`, `freezeRay`), through the base's composition
theorems, the identity's membership (IC6) and D1-b, and, in `ArrowQuotientRep.comp`, through the
choice of a composite. The three theorems on the initial object use it through the constant
arrows' IC6 (`arrowSequent_iff_exhaustiveAt_at`) and D1-b (`equivC_iff_arrowRel`).

**Ledger** (plan §4). Scope: base. Generated here: `arrowQuotientTypingImmaterial_holds` and
`arrowQuotientIdentity_at` (G1.comp, given S0.*); `arrowQuotientExecutions_at`,
`arrowQuotientStatements_holds`, `ArrowQuotientHom.comp_ofRep`, `ArrowQuotientHom.id_comp`,
`ArrowQuotientHom.comp_id`, `ArrowQuotientHom.comp_assoc`, `arrowQuotientClassLaws_at`,
`arrowQuotientClasses_holds`, `arrowQuotientCategoryExists_holds` and `ArrowQuotientHom.rel_comp`
(G1.comp, given S0.*, S1.wire and L.hMGU); `arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`,
`arrowQuotientUnits_at` and `arrowQuotientAssoc_at` (G1.comp, given S0.* and S1.wire);
`arrowQuotientSeparation_at` and `ArrowQuotientHom.rel_injective` (G1.eqc, given S0.*);
`arrowQuotientRelation_holds` (G1.eqc, given S0.*, S1.wire and L.hMGU); `ArrowQuotientHom.rel_id`
(G1.rel, given S0.*); `ArrowQuotientHom.exists_ne_two`, `ArrowQuotientHom.no_initial` and
`arrowQuotientNoInitial_holds` (G1.comp, given S0.*), whose rows keep their values, with this
module. Support, proved: the six typing lemmas, `arrowQuotientLocation_typing`,
`arrowQuotientCaseArrow_typing_iff` and `arrowQuotientRel_idArrow` (S0.sequent);
`ArrowQuotientRep.comp_spec`, `ArrowQuotientHom.ofRep_eq_ofRep_iff` and
`ArrowQuotientHom.exists_rep` (G1.comp); `ArrowQuotientHom.rel_ofRep` (G1.eqc);
`arrowQuotientCategory_eq` (G1.comp, given L.hMGU). Support, data: `arrowQuotientCategory`
(G1.comp, given S0.*, S1.wire and L.hMGU). The six targets of `CaseTyped.ArrowQuotient` are
proved here. Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotient`, for the statements and the definitions.
`CaseTyped.Composition`, for the base's theorems over a sort signature
(`composite_exists_execution_at`, `compositeRelocations_root`, `compositionLemmaA_at`,
`compositionCongr_at`, `compositionUnits_at`, `compositionAssoc_at`, `caseArrow_idArrow_at`,
`arrowRel_idArrow_at`, `idArrow_eq_listStar`); through it `CaseTyped.ArrowRelations`
(`equivC_iff_arrowRel`), `CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`) and
`CaseTyped.ArrowPlacement` (the typing transport, `arrowLocation_transport` to
`caseArrow_transport`). `CaseTyped.ConstantArrowsAt`, for the constant arrows over a sort
signature (`CoproductContexts.constArrowsApart_at`, `CoproductContexts.noInitialType_at`). Core's
`Quotient` (with `Quotient.inductionOn₃`) and `Function.Injective`. No module of an extension, no
calibration module, and not `CaseTyped.ArrowCategory`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The typing is immaterial, over a sort signature

The location of `⊢ A^⊥, B` and its case-defined arrows read the assignment `κ` at the two atoms
only, through their sorts, and the placement through its sites and signs only, which are the same
for every pair of atoms. The six lemmas are `CaseTyped.ArrowPlacement`'s typing transport, under
the owner's names; the two after them read it at the owner's fixed typing. -/

section Typing

variable {S : SortSignature} {κ κ' : Nat → Option (CaseSort S.Base)} {a b a' b' : Nat}

/-- **The location of `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the location is the two roots, at the sorts `κ a` and `κ b`. The owner's name
for `arrowLocation_transport`, which proves it in `CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientLocation_congr (ha : κ a = κ' a') (hb : κ b = κ' b') :
    arrowLocation κ a b = arrowLocation κ' a' b' :=
  arrowLocation_transport ha hb

/-- **R_c-shape at `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): its location, and its placement through the sites, the input site and R00's
admissible shape, which do not depend on the atoms' indices. The owner's name for
`rcShaped_arrow_transport`, which proves it in `CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientRcShaped_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f :=
  rcShaped_arrow_transport ha hb

/-- **So does determinacy** (support; ledger S0.sequent): through the location and the input
site. The owner's name for `determinate_arrow_transport`, which proves it in
`CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientDeterminate_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f :=
  determinate_arrow_transport ha hb

/-- **And R_c-admissibility** (support; ledger S0.sequent). The owner's name for
`rcAdmissible_arrow_transport`, which proves it in `CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientRcAdmissible_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  rcAdmissible_arrow_transport ha hb

/-- **The members of `⊢ A^⊥, B` read `κ` at its two atoms only, through their sorts, over a sort
signature** (support; ledger S0.sequent): at a case-typed atom the two literals read the sort, not
the atom's index. The owner's name for `arrowSequent_transport`, which proves it in
`CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientSequent_congr {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' :=
  arrowSequent_transport ha ha' hb hb'

/-- **The case-defined arrows `A → B` do not depend on the typing, over a sort signature**
(support; ledger S0.sequent): at every `κ`, `a` and `b` with `κ a = some A` and `κ b = some B`
they are the same constellations. The owner's name for `caseArrow_transport`, which proves it in
`CaseTyped.ArrowPlacement`. No choice. -/
theorem arrowQuotientCaseArrow_congr {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B)
    {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f :=
  caseArrow_transport ha ha' hb hb'

/-- **The location of `⊢ A^⊥, B` is the fixed typing's** (support; ledger S0.sequent): the form
over a sort signature of `arrowLocation_arrowTyping` and `Naturals.arrowLocation_natArrowTyping`.
No choice. -/
theorem arrowQuotientLocation_typing {A B : CaseSort S.Base} (ha : κ a = some A)
    (hb : κ b = some B) : arrowLocation κ a b = arrowLocation (arrowQuotientTyping A B) 0 1 :=
  arrowQuotientLocation_congr ha hb

/-- **So are its case-defined arrows** (support; ledger S0.sequent): the form over a sort
signature of `caseArrow_arrowTyping_iff` and `Naturals.caseArrow_natArrowTyping_iff`. No
choice. -/
theorem arrowQuotientCaseArrow_typing_iff {A B : CaseSort S.Base} (ha : κ a = some A)
    (hb : κ b = some B) {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow (arrowQuotientTyping A B) 0 1 f :=
  arrowQuotientCaseArrow_congr ha rfl hb rfl

end Typing

/-- **`arrowQuotientTypingImmaterial`, proved** (generated; ledger G1.comp, given S0.*; the review
of #496, for the generated types: "account for the fixed typing assignment/indexing"): over every
sort signature the location and the case-defined arrows are the fixed typing's
(`arrowQuotientLocation_typing`, `arrowQuotientCaseArrow_typing_iff`), and the atom of a cut is
immaterial by definition: R00's wiring and the cut sites read the cut formula's leaves, not its
atom's index. The statement mentions `CompositeExecution`, so it uses `Classical.choice`. -/
theorem arrowQuotientTypingImmaterial_holds : arrowQuotientTypingImmaterial :=
  ⟨fun _ _ _ _ _ _ ha hb =>
      ⟨arrowQuotientLocation_typing ha hb, fun _ => arrowQuotientCaseArrow_typing_iff ha hb⟩,
    fun _ _ _ _ _ => Iff.rfl⟩

/-! ## The seven statements, each from what it reads

The base's theorems over a sort signature, stated at one assignment with the factors at distinct
atoms, read at the typing of three or four atoms `fun n => [A, B, C][n]?` and carried to the fixed
typing `arrowQuotientTyping`. Each theorem here takes what its base theorem takes, and no more. -/

section Statements

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The identity star is a representative at every sort, over a sort signature with a closed
value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 271, "the single-star
identity"): the base's `caseArrow_idArrow_at` at the atoms `(0, 0)`, moved to the atoms `(0, 1)`.
It reads the values only: no sort oracle, no code and no `HMGU`. -/
theorem arrowQuotientIdentity_at (hd : ∀ s, IsValue S s (d s)) : arrowQuotientIdentityAt S :=
  fun A => (arrowQuotientCaseArrow_congr (κ := arrowQuotientTyping A A) (a := 0) (b := 0)
    rfl rfl rfl rfl).mp (caseArrow_idArrow_at hd rfl)

/-- **The identity star's relation is the diagonal of `V_A`, at the fixed typing, over a sort
signature** (support; ledger S0.sequent): the base's `arrowRel_idArrow_at` at the typing
`arrowQuotientTyping A A`, whose two atoms have one sort. An equality of relations between closed
terms, with no hypothesis on the signature. No choice. -/
theorem arrowQuotientRel_idArrow (A : CaseSort S.Base) (x y : Term signature) :
    arrowQuotientRel A A Fixtures.idArrow x y ↔ x = y ∧ IsValue S A x := by
  unfold arrowQuotientRel
  rw [arrowQuotientLocation_congr (κ := arrowQuotientTyping A A) (a := 0) (b := 1)
    (κ' := arrowQuotientTyping A A) (a' := 0) (b' := 0) rfl rfl]
  exact arrowRel_idArrow_at rfl

/-- **Composites exist, with principal unifiers, over every sort signature** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; IK report §1.4, ll. 266–270): the wired cut of two
representatives has an execution, at R00's root relocations (`compositeRelocations_root`). The
base's `composite_exists_execution_at`, the lemma behind the existence clause of
`compositionExecutions_at`, at the typing `[A, B, C]`. It reads `HMGU` and nothing else of the
signature: no sort oracle, no code and no value. `HMGU` enters the owner here only. -/
theorem arrowQuotientExecutions_at (hMGU : HMGU) : arrowQuotientExecutionsAt S := by
  intro A B C f g
  let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  have hf := ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2).1.toRcShaped
  have hg := ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2).1.toRcShaped
  obtain ⟨E, hE⟩ := composite_exists_execution_at hMGU compositeRelocations_root h0 hf
    (exists_occurs_of_rcShaped hf) h1 hg (exists_occurs_of_rcShaped hg)
  exact ⟨E, _, _, compositeRelocations_root, hE⟩

variable (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
include O K hd

/-- **Lemma A at the fixed typing, over a sort signature with a sort oracle, a code of the sorts
and a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.wire; IK report
§1.4, ll. 266–270, A4: "the executed wired cut g∘f is an arrow … and it computes ḡ∘f̄"): the
base's `compositionLemmaA_at` at the typing `[A, B, C]`. No global `HMGU` premise: a supplied
execution contains its own principal solution. -/
theorem arrowQuotientLemmaA_at : arrowQuotientLemmaAAt S := by
  intro A B C f g E hE
  let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  obtain ⟨hE', hrel⟩ := (compositionLemmaA_at O K hd κ 0 1 2 A B C h0 h1 h2 f.1 g.1
    ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2)
    ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2)).2 E hE
  refine ⟨(arrowQuotientCaseArrow_typing_iff h0 h2).mp hE', ?_⟩
  unfold arrowQuotientRel
  rw [← arrowQuotientLocation_typing h0 h2, ← arrowQuotientLocation_typing h0 h1,
    ← arrowQuotientLocation_typing h1 h2]
  exact hrel

/-- **`≃_c` is a congruence for composition, at the fixed typing, over such a signature**
(generated; ledger G1.comp, given S0.* and S1.wire; IK report l. 272): the base's
`compositionCongr_at` at the typing `[A, B, C]`. No global `HMGU` premise. -/
theorem arrowQuotientCongr_at : arrowQuotientCongrAt S := by
  intro A B C f f' g g' hff hgg E E' hE hE'
  let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  rw [← arrowQuotientLocation_typing h0 h2]
  rw [← arrowQuotientLocation_typing h0 h1] at hff
  rw [← arrowQuotientLocation_typing h1 h2] at hgg
  exact compositionCongr_at O K hd κ 0 1 2 A B C h0 h1 h2 f.1 f'.1 g.1 g'.1
    ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2)
    ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f'.2)
    ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2)
    ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g'.2) hff hgg E E' hE hE'

/-- **The identity star is a unit, at the fixed typing, over such a signature** (generated; ledger
G1.comp, given S0.* and S1.wire; IK report l. 271): the base's `compositionUnits_at` at the fixed
typing itself, the cut of the identity against `f` read at the atom `1` for the atom `0`, which
is the same cut by definition. No global `HMGU` premise. -/
theorem arrowQuotientUnits_at : arrowQuotientUnitsAt S := by
  intro A B f
  obtain ⟨hl, hr⟩ := (compositionUnits_at O K hd (arrowQuotientTyping A B) 0 1 A B rfl rfl _
    idArrow_eq_listStar).2 f.1 f.2
  exact ⟨fun E hE => hl E hE, hr⟩

/-- **Composition is associative, at the fixed typing, over such a signature** (generated; ledger
G1.comp, given S0.* and S1.wire; IK report l. 271): the base's `compositionAssoc_at` at the typing
`[A, B, C, D]`, two cuts read at the atom `1` for the atom `2`, the same cuts by definition. No
global `HMGU` premise. -/
theorem arrowQuotientAssoc_at : arrowQuotientAssocAt S := by
  intro A B C D f g h E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄
  let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C, D][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  have h3 : κ 3 = some D := rfl
  rw [← arrowQuotientLocation_typing h0 h3]
  exact compositionAssoc_at O K hd κ 0 1 2 3 A B C D h0 h1 h2 h3 f.1 g.1 h.1
    ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2)
    ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2)
    ((arrowQuotientCaseArrow_typing_iff h2 h3).mpr h.2) E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄

omit K hd in
/-- **Result S at the fixed typing, over a sort signature with a sort oracle** (generated; ledger
G1.eqc, given S0.*; IK report §1.2, ll. 179–190; DT report §1.5, D1-b): two representatives are
`≃_c` exactly when their relations are equal, by D1-b (`equivC_iff_arrowRel`), each being
R_c-shaped with a star (`exists_occurs_of_rcShaped`). It reads the oracle only. -/
theorem arrowQuotientSeparation_at : arrowQuotientSeparationAt S :=
  fun _ _ f g => equivC_iff_arrowRel O rfl rfl f.2.1.toRcShaped g.2.1.toRcShaped
    (exists_occurs_of_rcShaped f.2.1.toRcShaped) (exists_occurs_of_rcShaped g.2.1.toRcShaped)

end Statements

/-- **`arrowQuotientStatements`, proved** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the review of #531, 6165264900, item 7): over every sort signature, the identity star is a
representative with a closed value of each sort (`arrowQuotientIdentity_at`); composites exist
with `HMGU`, and nothing else (`arrowQuotientExecutions_at`); Lemma A, congruence, units and
associativity hold with a sort oracle, a code of the sorts and a closed value of each sort
(`arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`, `arrowQuotientUnits_at`,
`arrowQuotientAssoc_at`), with no global `HMGU` premise; and Result S holds with a sort oracle
(`arrowQuotientSeparation_at`). -/
theorem arrowQuotientStatements_holds : arrowQuotientStatements :=
  fun _ => ⟨fun _ hd => arrowQuotientIdentity_at hd, arrowQuotientExecutions_at,
    fun O K _ hd => ⟨arrowQuotientLemmaA_at O K hd, arrowQuotientCongr_at O K hd,
      arrowQuotientUnits_at O K hd, arrowQuotientAssoc_at O K hd⟩,
    fun O => arrowQuotientSeparation_at O⟩

/-! ## The classes

The quotient interface over a sort signature, which `CaseTyped.ArrowCategory` instantiates at the
generated types and `CaseTyped.Naturals.Category` at N. Each law takes the statements at the fixed
typing that it reads, as hypotheses. The chosen composite is the only choice made: every actual cut
of any representatives computes the same class (`ArrowQuotientHom.comp_ofRep`). -/

section Classes

variable {S : SortSignature} {A B C D : CaseSort S.Base}

/-- **The chosen composite is an execution of the cut** (support; ledger G1.comp). The form over a
sort signature of `CaseArrowRep.comp_spec` and `NatArrowRep.comp_spec`. -/
theorem ArrowQuotientRep.comp_spec (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C) :
    CompositeExecution 1 f.1 g.1 (ArrowQuotientRep.comp hex hA f g).1 :=
  Classical.choose_spec (hex A B C f g)

namespace ArrowQuotientHom

/-- **Two representatives have one class exactly when they are `≃_c`** (support; ledger G1.comp):
the quotient's exactness and soundness. It reads nothing of the signature. No choice. -/
theorem ofRep_eq_ofRep_iff {f g : ArrowQuotientRep A B} :
    ofRep f = ofRep g ↔ EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 g.1 :=
  ⟨fun h => Quotient.exact (s := arrowQuotientSetoid A B) h,
    fun h => Quotient.sound (s := arrowQuotientSetoid A B) h⟩

/-- **Every class has a representative** (support; ledger G1.comp). No choice. -/
theorem exists_rep (p : ArrowQuotientHom A B) : ∃ f : ArrowQuotientRep A B, ofRep f = p :=
  Quotient.inductionOn p fun f => ⟨f, rfl⟩

/-- **Every actual cut computes the composite class** (generated; ledger G1.comp, given S0.*,
S1.wire and L.hMGU): for representatives `f` and `g`, every execution `E` of their wired cut lies
in the class `comp [f] [g]`, whichever execution `comp` chose, by congruence
(`arrowQuotientCongrAt S`). So composition on the classes is composition by execution, and the
choice of a representative composite is invisible. It reads the three statements that composition
reads; the execution `E` is supplied. -/
theorem comp_ofRep (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    comp hex hA hc (ofRep f) (ofRep g) = ofRep ⟨E, (hA A B C f g E hE).1⟩ :=
  Quotient.sound (hc A B C f f g g (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _
    (ArrowQuotientRep.comp_spec hex hA f g) hE)

/-- **The identity is a left unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): by the unit statement (`arrowQuotientUnitsAt S`), on the chosen
composite. -/
theorem id_comp (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) (hu : arrowQuotientUnitsAt S)
    (p : ArrowQuotientHom A B) : comp hex hA hc (id hι A) p = p :=
  Quotient.inductionOn p fun f => Quotient.sound
    ((hu A B f).1 _ (ArrowQuotientRep.comp_spec hex hA (ArrowQuotientRep.id hι A) f))

/-- **The identity is a right unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): by the unit statement, on the chosen composite. -/
theorem comp_id (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) (hu : arrowQuotientUnitsAt S)
    (p : ArrowQuotientHom A B) : comp hex hA hc p (id hι B) = p :=
  Quotient.inductionOn p fun f => Quotient.sound
    ((hu A B f).2 _ (ArrowQuotientRep.comp_spec hex hA f (ArrowQuotientRep.id hι B)))

/-- **Composition is associative, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): by the associativity statement (`arrowQuotientAssocAt S`), on the four
chosen composites. -/
theorem comp_assoc (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (has : arrowQuotientAssocAt S) (p : ArrowQuotientHom A B)
    (q : ArrowQuotientHom B C) (r : ArrowQuotientHom C D) :
    comp hex hA hc (comp hex hA hc p q) r = comp hex hA hc p (comp hex hA hc q r) :=
  Quotient.inductionOn₃ p q r fun f g h => Quotient.sound
    (has A B C D f g h _ _ _ _ (ArrowQuotientRep.comp_spec hex hA f g)
      (ArrowQuotientRep.comp_spec hex hA (ArrowQuotientRep.comp hex hA f g) h)
      (ArrowQuotientRep.comp_spec hex hA g h)
      (ArrowQuotientRep.comp_spec hex hA f (ArrowQuotientRep.comp hex hA g h)))

end ArrowQuotientHom

/-- **The unit and associativity equations of the classes, from the unit and associativity
statements** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU): the hypothesis of
`arrowQuotientCategoryOf` (`ArrowQuotientHom.id_comp`, `ArrowQuotientHom.comp_id`,
`ArrowQuotientHom.comp_assoc`). -/
theorem arrowQuotientClassLaws_at (hι : arrowQuotientIdentityAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hu : arrowQuotientUnitsAt S) (has : arrowQuotientAssocAt S) :
    arrowQuotientClassLawsAt hι hex hA hc :=
  ⟨fun _ _ p => ⟨ArrowQuotientHom.id_comp hι hex hA hc hu p,
      ArrowQuotientHom.comp_id hι hex hA hc hu p⟩,
    fun _ _ _ _ p q r => ArrowQuotientHom.comp_assoc hex hA hc has p q r⟩

end Classes

/-- **`arrowQuotientClasses`, proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU;
the review of #498, for the generated types): over every sort signature, two representatives have
one class exactly when they are `≃_c` (`ArrowQuotientHom.ofRep_eq_ofRep_iff`); every class has a
representative (`ArrowQuotientHom.exists_rep`); every actual cut computes the composite class
(`ArrowQuotientHom.comp_ofRep`); and the classes' laws follow from the unit and associativity
statements (`arrowQuotientClassLaws_at`). No `HMGU` is an argument: the existence of composites
is. -/
theorem arrowQuotientClasses_holds : arrowQuotientClasses :=
  fun _ => ⟨fun _ _ _ _ => ArrowQuotientHom.ofRep_eq_ofRep_iff,
    fun _ _ p => ArrowQuotientHom.exists_rep p,
    fun hι hex hA hc => ⟨fun _ _ _ f g _ hE => ArrowQuotientHom.comp_ofRep hex hA hc f g hE,
      fun hu has => arrowQuotientClassLaws_at hι hex hA hc hu has⟩⟩

/-! ## The relation of a class

`[f] ↦ R_f`, as a map on the classes, into the relations between closed terms. Relational
composition enters as a theorem about the map (`ArrowQuotientHom.rel_comp`, through Lemma A),
never as the definition of composition. -/

namespace ArrowQuotientHom

variable {S : SortSignature} {A B C : CaseSort S.Base} (hs : arrowQuotientSeparationAt S)

/-- **The relation of a representative's class is the representative's** (support; ledger
G1.eqc): by definition. An equality of relations. No choice. -/
theorem rel_ofRep (f : ArrowQuotientRep A B) : rel hs (ofRep f) = arrowQuotientRel A B f.1 :=
  rfl

/-- **The relation of a class is injective on each hom-type, where Result S holds** (generated;
ledger G1.eqc, given S0.*; IK report l. 301, "faithful, by S"): two classes with one relation are
one, by the second half of `arrowQuotientSeparationAt S`, the hypothesis; a sort oracle gives it
(`arrowQuotientSeparation_at`). No choice. -/
theorem rel_injective : Function.Injective
    (rel hs : ArrowQuotientHom A B → Term signature → Term signature → Prop) := by
  intro p q
  refine Quotient.inductionOn₂ p q fun f g h => Quotient.sound ?_
  refine (hs A B f g).mpr fun x y => ?_
  have h' : arrowQuotientRel A B f.1 = arrowQuotientRel A B g.1 := h
  rw [h']

/-- **The relation of the identity class is the diagonal of the closed values** (generated; ledger
G1.rel, given S0.*): `arrowQuotientRel_idArrow`. An equality of relations. No choice. -/
theorem rel_id (hι : arrowQuotientIdentityAt S) (A : CaseSort S.Base) (x y : Term signature) :
    rel hs (id hι A) x y ↔ x = y ∧ IsValue S A x :=
  arrowQuotientRel_idArrow A x y

/-- **The relation of a composite of classes is the relational composite** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; IK report l. 300, "a functor, by A4"): by Lemma A
(`arrowQuotientLemmaAAt S`) on the chosen execution. Composition itself stays execution; this is a
theorem about its classes. -/
theorem rel_comp (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C)
    (x z : Term signature) :
    rel hs (comp hex hA hc p q) x z ↔ ∃ y, rel hs p x y ∧ rel hs q y z :=
  Quotient.inductionOn₂ p q fun f g =>
    (hA A B C f g _ (ArrowQuotientRep.comp_spec hex hA f g)).2 x z

end ArrowQuotientHom

/-- **`arrowQuotientRelation`, proved** (generated; ledger G1.eqc, given S0.*, S1.wire and L.hMGU;
IK report §1.5, ll. 299–301): where Result S holds at the fixed typing, the relation of a class is
each representative's (`ArrowQuotientHom.rel_ofRep`) and is injective
(`ArrowQuotientHom.rel_injective`); it sends the identity class to the diagonal of the values
(`ArrowQuotientHom.rel_id`) and a composite to the relational composite
(`ArrowQuotientHom.rel_comp`). -/
theorem arrowQuotientRelation_holds : arrowQuotientRelation :=
  fun _ hs => ⟨fun _ _ f => ArrowQuotientHom.rel_ofRep hs f,
    fun _ _ => ArrowQuotientHom.rel_injective hs,
    fun hι A x y => ArrowQuotientHom.rel_id hs hι A x y,
    fun hex hA hc _ _ _ p q x z => ArrowQuotientHom.rel_comp hs hex hA hc p q x z⟩

/-! ## The category -/

/-- **The category of case-defined arrows up to `≃_c` over a sort signature, as category data**
(support; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of #531, 6165264900, item 7:
"parameterized by SortOracle, typed filler and the hypotheses used by generic
composition/separation"): `arrowQuotientCategoryOf` at the proofs of its hypotheses, for a sort
oracle `O`, a code of the sorts `K`, a closed value of each sort `hd`, and `HMGU`, the hypotheses
that the base's `compositionExecutions_at` to `compositionAssoc_at` take. Its objects are the sorts
of `S`, its arrows the `≃_c`-classes of case-defined arrows at the fixed typing, its identities the
classes of the identity star, and its composition is by execution. `HMGU` is the existence of
composites; the oracle, the code and the values enter through proofs only, so two choices of them
give one category. `caseArrowCategory hMGU` is defined as it at `SortOracle.gen`, `SortCode.gen`
and `isValue_genValue`, and `natCaseArrowCategory hMGU` at `natOracle`, `SortCode.nat` and
`isValue_natValue` (`CaseTyped.ArrowCategory`, `CaseTyped.Naturals.Category`). -/
noncomputable def arrowQuotientCategory {S : SortSignature} (O : SortOracle S) (K : SortCode S)
    {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s)) (hMGU : HMGU) :
    LocalisedStellar.CategoryData :=
  arrowQuotientCategoryOf (arrowQuotientIdentity_at hd) (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at O K hd) (arrowQuotientCongr_at O K hd)
    (arrowQuotientClassLaws_at _ _ _ _ (arrowQuotientUnits_at O K hd)
      (arrowQuotientAssoc_at O K hd))

/-- **The category does not depend on the sort oracle, the code or the values** (support; ledger
G1.comp, given L.hMGU): two choices of them, and two proofs of `HMGU`, give one category: an
equality of the two `LocalisedStellar.CategoryData`, by `rfl`. They enter the identities and the
composition through proofs only, the chosen composite being `Classical.choose` of one existence
statement. So the oracle, the code and the values are hypotheses under which the category
exists, not data of it. -/
theorem arrowQuotientCategory_eq {S : SortSignature} (O O' : SortOracle S) (K K' : SortCode S)
    {d d' : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s))
    (hd' : ∀ s, IsValue S s (d' s)) (hMGU hMGU' : HMGU) :
    arrowQuotientCategory O K hd hMGU = arrowQuotientCategory O' K' hd' hMGU' :=
  rfl

/-- **`arrowQuotientCategoryExists`, proved** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; IK report l. 76 and l. 286, K1, for `M_c^N`): with a sort oracle, a code of the sorts, a
closed value of each sort and `HMGU`, the hypotheses of `arrowQuotientCategoryOf` hold, by the
seven statements' proofs and `arrowQuotientClassLaws_at`. They are the proofs at which
`arrowQuotientCategory` is taken. -/
theorem arrowQuotientCategoryExists_holds : arrowQuotientCategoryExists :=
  fun _ O K _ hd hMGU => ⟨arrowQuotientIdentity_at hd, arrowQuotientExecutions_at hMGU,
    arrowQuotientLemmaA_at O K hd, arrowQuotientCongr_at O K hd,
    arrowQuotientClassLaws_at _ _ _ _ (arrowQuotientUnits_at O K hd)
      (arrowQuotientAssoc_at O K hd)⟩

/-! ## No initial object

The sixth target, from the hom-types and the constant arrows over a sort signature
(`CaseTyped.ConstantArrowsAt`), and nothing of composition. The three theorems were
`CaseTyped.ArrowQuotientNoInitial`'s until the helpers' consolidation, and are unchanged. -/

namespace ArrowQuotientHom

variable {S : SortSignature} (O : SortOracle S) {d : CaseSort S.Base → Term signature}
  (hd : ∀ s, IsValue S s (d s))
include O hd

/-- **Every sort has two distinct classes into `2`, over a sort signature with a sort oracle and a
closed value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 335: "Every type
has a closed value, and const a ≄_c const b : I → 2"): the classes of the two constant arrows
`A → 1 + 1`, which are case-defined and not `≃_c` at the fixed typing
(`CoproductContexts.constArrowsApart_at`, `ArrowQuotientHom.ofRep_eq_ofRep_iff`). An inequality of
classes. No `HMGU`: the hom-types do not depend on it. `Naturals.NatHom.exists_ne_two` is its
instance at N. -/
theorem exists_ne_two (A : CaseSort S.Base) :
    ∃ f g : ArrowQuotientHom A (.sum .one .one), f ≠ g :=
  let ⟨hl, hr, hne⟩ := CoproductContexts.constArrowsApart_at O hd
    (κ := arrowQuotientTyping A (.sum .one .one)) (a := 0) (b := 1) rfl rfl
  ⟨ofRep ⟨_, hl⟩, ofRep ⟨_, hr⟩, fun e => hne (ofRep_eq_ofRep_iff.mp e)⟩

/-- **No sort is initial among the classes, over such a signature** (generated; ledger G1.comp,
given S0.*; IK report l. 90, "there is no initial object"): no sort `I` has exactly one class of
case-defined arrows into every sort. If it had, then at every assignment of `I` and `B` to two
atoms a representative of the one class `I → B` would be a case-defined arrow to which every
case-defined arrow is `≃_c`, the typing being immaterial (`arrowQuotientCaseArrow_typing_iff`,
`arrowQuotientLocation_typing`): `I` would be initial on representatives, against
`CoproductContexts.noInitialType_at`. The dual of `LocalisedStellar.CategoryData`'s `IsTerminal`,
relative to every object, written out on the hom-types. No `HMGU`, and no composite.
`Naturals.NatHom.no_initial` is its instance at N. -/
theorem no_initial (I : CaseSort S.Base) :
    ¬ ∀ Z : CaseSort S.Base, ∃ f : ArrowQuotientHom I Z, ∀ f' : ArrowQuotientHom I Z, f' = f := by
  intro h
  refine CoproductContexts.noInitialType_at O hd I fun κ i b B hi hb => ?_
  obtain ⟨p, hp⟩ := h B
  obtain ⟨f, rfl⟩ := exists_rep p
  refine ⟨f.1, (arrowQuotientCaseArrow_typing_iff hi hb).mpr f.2, fun g hg => ?_⟩
  rw [arrowQuotientLocation_typing hi hb]
  exact ofRep_eq_ofRep_iff.mp (hp (ofRep ⟨g, (arrowQuotientCaseArrow_typing_iff hi hb).mp hg⟩))

end ArrowQuotientHom

/-- **`arrowQuotientNoInitial`, proved** (generated; ledger G1.comp, given S0.*; IK report l. 90
and l. 335; VIK report l. 185; the review of #531, 6165264900, item 8): over every sort signature
with a sort oracle and a closed value of each sort, every sort has two distinct classes into `2`
(`ArrowQuotientHom.exists_ne_two`), and no sort has exactly one class into every sort
(`ArrowQuotientHom.no_initial`). The initial *object* only.
`CoproductContexts.noInitialCaseHom_holds` is its instance at the generated types. -/
theorem arrowQuotientNoInitial_holds : arrowQuotientNoInitial :=
  fun _ O _ hd => ⟨ArrowQuotientHom.exists_ne_two O hd, ArrowQuotientHom.no_initial O hd⟩

end TranscendentalSyntax.MLL.CaseTyped
