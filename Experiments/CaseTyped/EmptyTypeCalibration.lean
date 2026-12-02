import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.Examples

/-!
# R_c⁺: the empty type, calibrated (the H-track's negative results)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean the H-track's negative results about
an uninhabited sort, H3b §§1–3 (record 7327009857), as H3c's first exit target asks ("Formalize H3b
negative results first: bottom/vacuity, empty/blank observational distinction, missing initial hom,
ordinary incomplete-cut fixtures", record 7327471280) and HD7, item 1, repeats (record 7328195411).
Each result is a statement (`def … : Prop`, in `Fixtures`) before its proof (`…_holds`). No Gate 0
definition changes, and no target is added: these are negative results and fixtures.

**What it proves.**
- *`T_Z` is empty at an uninhabited `Z`* (`Fixtures.inTSortInhabited_holds`, H3b's
  `inT_sortInhabited`): a term of `T_τ` under any sort context makes `τ` inhabited. It is F1's
  `sortInhabited_of_inTWith` at Z2's condition on variables, which asks an inhabited sort: no global
  `BasesInhabited`, and no use of `ClosedSorted Γ`. At `emptyBaseSignature`, moved to
  `CaseTyped.Sorts` for this module, the base sort has no term under any context.
- *Bottom and vacuity* (H3b §1), at every location `L`, with the actual occurrence labels:
  - no member passes both the empty test `∅` and the singleton blank test `[]`, and no test is
    passed by both `∅` and `[]` as members (`Fixtures.noCommonTestEmptyBlank_holds`). If `Φ ⊎ ∅` has
    one shadow class, its representative, read in `Φ ⊎ []` (`LinkDiagram.widen`), stays correct and
    saturated beside the blank alone, whose label `star 1` labels no star of `Φ ⊎ ∅`. The dual by
    the symmetry of `P_sh` (`pshSymm_holds`);
  - so the polar of the whole test universe, and of the whole members' universe, is empty
    (`Fixtures.topPolarEmpty_holds`), and the empty predicate is closed, its polar being the whole
    opposite universe (`Fixtures.bottomClosed_holds`);
  - at an uninhabited sort `Z`, `Bas_Z` and `⟦Z⟧` are the empty predicate, at every site
    (`Fixtures.caseTypeUninhabitedEmpty_holds`): a pole-derived bottom, not an initial object.
- *Vacuous arrow membership* (H3b §2), with `κ a = some Z`, `Z` uninhabited:
  - the positive literal at the input is the whole members' universe, its tests are none, the
    sequent's tests are none, and `⊢ Z^⊥, B` is the members' universe at its location
    (`Fixtures.arrowSequentEmptyInputEqUniverse_holds`), from the definitions;
  - `∅` and `[]` are both members, and not `≃_c`: against the empty test `∅ ⊎ ∅` has no shadow class
    and `[] ⊎ ∅` one (`Fixtures.emptyBlankArrowMembersDistinct_holds`);
  - every constellation is exhaustive at the input, vacuously, and none is R_c-shaped, so no
    `CaseArrow` has an empty source; nor is any constellation R_c-shaped with an empty target
    (`Fixtures.noCaseArrowEmptySource_holds`). An R_c-shaped arrow does not lack stars
    (`not_forall_not_occurs_of_rcShaped`), each star has a typed input guard and a typed output, and
    `T_Z` is empty.
- *The incomplete cuts* (H3b §3), for the actual wired cut (`cutUnion`, `WiredCutExecution`) and
  every execution that `IsExecution` admits, with existence under `HMGU` stated apart:
  - the empty table `0 → 1`, admitted provisionally, cut against the closed table of `id_1`
    (`Fixtures.idOneTable`), with any relocations of a composite: a correct saturated diagram
    exists, every one is the wire and `id_1`'s star joined by one edge, and every execution has a
    star (`Fixtures.emptySourceIdentityCutNonempty_holds`); exactly one star, whose two rays are the
    frozen cut ray and `−(1, [])(⋆)`; so no execution is `~E` to `∅`, typed at any location, or
    `≃_c` to `∅` at any (`Fixtures.emptySourceIdentityCutOutput_holds`). The frozen cut ray is the
    colour-erased `+(2, [])(⋆)`, plain but carrying `⋆`, so no R00 payload and no typed ray
    (`Fixtures.frozenUnitPad_holds`). An execution exists under `HMGU`
    (`Fixtures.emptySourceIdentityCutExists_holds`);
  - the bare wire, the cut of `∅` against `∅`: every correct saturated diagram is the wire alone,
    and every execution has exactly one star, with two rays, both plain, its free rays frozen
    (`Fixtures.bareWireExecutionNonempty_holds`); it is typed at no location where the cut site has
    an uninhabited sort (`Fixtures.bareWireUntypedAtEmptySort_holds`); an execution exists under
    `HMGU` (`Fixtures.bareWireExecutionExists_holds`).
- *The review of #500's follow-ups* (issuecomment-7338860782, item 5), each a new statement beside
  the unchanged ones:
  - *the explicit existence conjuncts* (`Fixtures.emptySourceIdentityCutOutputExists_holds`), the
    strengthened companion of `Fixtures.emptySourceIdentityCutOutput`: for the cut of `∅` against
    `id_1`, an execution exists under `HMGU`, apart from the universal clauses, and every execution
    has a star, besides at most one and that statement's other clauses;
  - *the bare wire up to erasure* (`Fixtures.bareWireErasesToBlank_holds`): every execution of the
    bare wire is not `~E` to `∅`, since erasure keeps its one star, and is `~E` to the singleton
    blank `[]`, both its rays being plain;
  - *the two small cuts without `HMGU`*, through explicit principal families
    (`Fixtures.emptySourceIdentityCutExistsExplicit_holds`,
    `Fixtures.bareWireExecutionExistsExplicit_holds`): every saturated diagram of the cut of `∅`
    against `id_1` has the principal solution sending the wire's `X` to `⋆`
    (`exists_principal_emptyIdCut`), and every diagram of the bare wire has no edge, so the
    identity is the principal solution of its empty family (`exists_principal_bareWire`); with one
    class each, a representative's frozen output is an execution (`isExecution_singleStar`).

**Source contract.** The H-track's records on #58: H3b, record 7327009857, §1 ("Empty behaviour is
already expressible; a general bottom lemma"), §2 ("The arrow-level failure is stronger than lack of
shape"), §3 ("Actual wired-cut counterexample to the naive empty-arrow patch") and §6's list of
statement-first targets (`inT_sortInhabited`, `no_common_test_empty_blank`, `bottom_closed`,
`top_polar_empty`, `caseType_uninhabited_empty`, `arrowSequent_empty_input_eq_universe`,
`empty_blank_arrow_members_distinct`, `no_caseArrow_empty_source`,
`empty_source_identity_cut_nonempty`, the ill-typed frozen-unit pad, `bare_wire_execution_nonempty`),
each statement's docstring quoting its paragraph; H3c, record 7327471280, "Exit targets", item 1;
HD7, record 7328195411, §D, item 1; the review of #497, its "Next" paragraph ("H3c/HD3–HD4
operational context and empty-fibre counterexamples"); and the review of #500
(issuecomment-7338860782), item 5, for its three non-blocking follow-ups, with H3b §3's "The
empty-equation family admits a principal solution (identity)" and "with X=⋆". The regime's
definitions, unchanged:
`InTWith`, `Z2Var` and `InT` (`CaseTyped.Sorts`, ll. 337, 377, 382), `PSh`, `testsOf` and
`membersOf` (`CaseTyped.Shadows`, ll. 325, 334, 340), `caseType`, `posLiteral`, `testsC`,
`placedTestsC`, `arrowSequent` and `CaseArrow` (`CaseTyped.Behaviours`, ll. 90, 135, 175, 181, 200,
211), `RcShaped` and `ExhaustiveAt` (`CaseTyped.Constellations`, ll. 396, 433), `cutUnion`,
`IsExecution`, `WiredCutExecution` and `HMGU` (`CaseTyped.Execution`, ll. 148, 247, 258, 265), and
`CompositeRelocations` (`CaseTyped.Targets`, l. 804).

**What is not claimed.** No new execution definition, and no change to `RcShaped`, `PSh` or
`IsExecution`; no empty-arrow clause, no initial object, and nothing about HoTT. H3b §4's
complete-table execution, §5's contexts, and H3c's `CutDischarged` and selected execution are not
here. The exact count `2` of `M ⊎ []`'s shadow classes in H3b §1 ("if the count lemma is desired")
is not proved; that `[]` adds a class is. The empty table is admitted only provisionally: by
`Fixtures.noCaseArrowEmptySource` it is no arrow, and it is a member of `⊢ Z^⊥, B` only because that
sequent is vacuous. `IsExecution` is untyped, and nothing here types an execution. The results that
need inhabited sorts (`arrowSequentTests`, `b18TestFamilies`, IC6) are not extended to `Z`. The
principal solutions without `HMGU` are for these two cuts only: no general unification theorem,
and no claim that every principal solution of their diagrams is the explicit one.

**Choices made here, where the sources leave them open.**
- *The uninhabited sort is any*: the statements quantify over every signature and every sort with no
  closed value. `emptyBaseSignature`'s base sort is one (`not_sortInhabited_base_of_noCtor`, the
  general form of `CaseTyped.EmptySortCalibration`'s `emptyBase_not_inhabited`), so the hypothesis
  is met; `Fixtures.inTSortInhabited` and `Fixtures.caseTypeUninhabitedEmpty` state that instance.
- *The blank test is `blanks 1`*, the blank star alone, at index `1` of `Φ ⊎ []`.
- *`id_1` is H3b's closed table `[+i(⋆), −o(⋆)]`*, not `Fixtures.idArrow`'s `[+i(x), −o(x)]`; with
  it the output is ground, so a variant keeps it on the nose.
- *The cuts are read as site chains of the slots that hold stars*: the cut of `∅` against `id_1` as
  two slots, the wire and `id_1`'s star, across `(3, [])` (`emptyIdChain`); the bare wire as one
  (`bareWireChain`). Every slot holds a star, as `SiteChain` asks; no three-slot chain with an empty
  first slot is built, which H3b §3 forbids ("No SiteChain theorem requiring each original slot to
  be nonempty may be applied unchanged").
- *The relocations*: the cut against `id_1` takes any relocations of a composite
  (`CompositeRelocations`), as `CompositeExecution` does; the bare wire any relocations at all, since
  both its factors are empty.
- *H3b's "plain pad ⋆"* is read as `freezeRay` computes it: the cut ray `+(2, [])(⋆)` with its colour
  erased, the site's symbol kept as a plain unary head around `⋆`, not `⋆` alone.
- *"Cannot be the empty table"* is stated both up to `~E`, as H3b says, and up to `≃_c`, at every
  location.
- *The review of #500's "existence conjunct"* is read both ways it allows, in one companion
  statement: the existence of an execution, under `HMGU` and apart from the universal clauses, and
  a star in every execution, which the review notes `Fixtures.emptySourceIdentityCutNonempty`
  already proves.
- *"Singleton blank"* is `blanks 1`, the blank star at index `0`.
- *The explicit principal families* are stated on scoped variables, as
  `ScopedEquation.PrincipalFamilySolution` takes them: for the cut of `∅` against `id_1`, the
  wire's `X` is the variable `0` of the vertex whose star is the wire (`2`), sent to
  `ScopedTerm.fromTerm v ⋆`; for the bare wire, the identity `fun v y => .var v y`. The executions
  built from them are the one-star constellation (`LocalisedStellar.singleStar`) of a
  representative's frozen output.

**What is supplied.** The closed table of `id_1` and the provisional admission of `∅` as the empty
table (fixture data); the relocations of the composite; R00's wiring of the cut (S1.wire); principal
unifiers, for existence only (`HMGU`, L.hMGU), except in the review of #500's two explicit
statements, whose principal solutions are given; the location at which the bare wire is untyped.

**Choice.** Items 1–3 use none: their statements, proofs and support rest on `propext` and
`Quot.sound` at most (`Fixtures.inTSortInhabited_holds` and `not_sortInhabited_base_of_noCtor` on
`propext` alone). `not_forall_not_occurs_of_rcShaped` is the choice-free core of
`CaseTyped.InternalCompleteness`' `exists_occurs_of_rcShaped`. Every declaration about the cuts
uses `Classical.choice`, as the cut lemmas of `CaseTyped.Composition` do: through
`SiteRelocation.relocate`'s renaming of colours, in every statement with a relocated constellation,
and through `freezeRay`, in every statement about an execution. They are the seven item-4 statements
and their proofs, `bareWireChain`, `emptyIdChain`, `emptyIdChain_chainSolves`,
`emptyIdChain_choice`, `emptyIdChain_lPort`, `emptyIdChain_rPort`, `emptyIdCut_saturated`,
`emptyIdSlot_iff`, `exists_rayRef_of_relocate`, `freezeRay_cutSite`, `occurs_bareWire`,
`occurs_emptyIdCut`, `rayRef_bareWire`, `rayRef_emptyIdCut` and `rayRef_emptyIdCut_one_zero`. The
review of #500's follow-ups use it the same way: the four statements and their proofs,
`bareWire_noLink`, `emptyIdChain_sameSlots`, `exists_principal_bareWire` and
`exists_principal_emptyIdCut`, through the relocated cut union, and `isExecution_singleStar`,
through `freezeRay` in `outputStar`. `liftTerm_toSource` and `LinkDiagram.satisfied_equation_iff`
are choice-free.

**Ledger** (plan §4). Scope: base. Calibration: the nineteen statements and their proofs (S0.sorts,
S0.psh, S0.sequent, S0.exec, S0.universe, each from its docstring's tag; records 7327009857,
7327471280, 7328195411), and `Fixtures.idOneTable` (S0.exec); the review of #500's four use the
wired cut (given S1.wire), and only `Fixtures.emptySourceIdentityCutOutputExists` asks `HMGU`
(L.hMGU). Support: the rest, given their items. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Composition`, for the composite's cut union (`compositeUnion_isSome`,
`compositeUnion_isSome_wire`, `compositeUnion_isSome_second`, `compositeUnion_rayRef_wire_zero`,
`compositeUnion_rayRef_wire_one`, `compositeUnion_rayRef_second`, `not_cutSites_composite`); through
it `CaseTyped.ChainExecutions` (`SiteChain` and its lemmas, `SiteChain.Joins.edgeHolds_iff`,
`liftTerm`), `CaseTyped.CopyLawExecutions` (`cutUnion_rayRef`, `wire_negAtom_rayRef`,
`relocate_rayRef_siteRay`), `CaseTyped.CopyLaw` (`freezeRay_siteRay`, `starAt_eq_of_eq_some`),
`CaseTyped.InternalCompleteness` (`testUniverse_empty`, `not_pSh_empty_empty`,
`occurs_pairUnion_cases`, `h3c_of_noPartner`), `CaseTyped.ArrowPlacement`, `CaseTyped.Roles`,
`CaseTyped.Symmetry` (`pshSymm_holds`, `relabelRay`), `CaseTyped.PointTests` (`shadowIsoSingle`,
`Typed.rayTyped`, `hasSiteRay_of_erasedEquivalent`, `LinkDiagram.edgeCount_eq_zero`,
`LinkDiagram.noEdge`), `CaseTyped.ConsumerTests` (`eraseStar_of_plain`, `eStar_of_eraseStar_eq`),
`CaseTyped.Grounding` (`sortInhabited_of_inTWith`, `subst_unitTerm`, `ground_branchTerm`,
`LinkDiagram.EdgeHolds`) and `CaseTyped.TreeComponents` (`rayRef_pairUnion`), with the diagram and
execution layers (`LinkDiagram.single`, `LinkDiagram.outputRay_eq`, `LinkDiagram.outputStar_apply`,
`LinkDiagram.nodup_freePorts`, `LinkDiagram.solves_solutionAt`), R00's erasure
(`LocalisedStellar.erasedEquivalent_iff_stars`, `LocalisedStellar.singleStar`) and the library's
scoped terms (`ScopeCode.forFinDecode_encode`, `ScopedTerm.toSource_fromTerm`,
`SourceDualDescent.toSource_subst_fromTerm`, `ScopedEquation.PrincipalFamilySolution`).
`CaseTyped.Examples`, for `not_indexedRay_of_blank` and `not_altIn_of_blank`. No calibration module
is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Fixtures

/-! ## The statements (H3b §§1–2) -/

/-- **`T_τ` is empty at an uninhabited sort: H3b's `inT_sortInhabited`** (calibration statement,
proved below: `inTSortInhabited_holds`; ledger S0.sorts; H3b §1, record 7327009857: "By induction
on InTWith, InT S Γ τ t implies SortInhabited S τ … This proof does not use ClosedSorted Γ (which may
contain unused uninhabited assignments). Thus Z has no well-sorted payload or closed value"): a term
of `T_τ` under any sort context makes `τ` inhabited, with no global `BasesInhabited`; and the empty
base sort of `emptyBaseSignature` has no term of its sort under any context. -/
def inTSortInhabited : Prop :=
  (∀ (S : SortSignature) (Γ : SortCtx S) (τ : CaseSort S.Base) (t : Term signature),
    InT S Γ τ t → SortInhabited S τ) ∧
  ∀ (Γ : SortCtx emptyBaseSignature) (t : Term signature), ¬ InT emptyBaseSignature Γ (.base ()) t

/-- **No member passes both `∅` and `[]`, and no test is passed by both: H3b's
`no_common_test_empty_blank`** (calibration statement, proved below: `noCommonTestEmptyBlank_holds`;
ledger S0.psh; H3b §1: "If PSh L M ∅, take its one correct saturated representative. In
pairUnion M (blanks 1), the original even occurrence indices … remain unchanged … The new odd blank
gives another correct saturated singleton diagram. No ShadowIso can match it to the old
representative because its ordinary .star label is absent from the even occurrences … For the dual
assertion … use the proved pshSymm"): at every location `L`, against every constellation `Φ`, the
empty test `∅` and the singleton blank test `[]` (`blanks 1`) are never both passed, and `∅` and
`[]` as members never both pass `Φ`. -/
def noCommonTestEmptyBlank : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    ¬ (PSh L Φ (emptyConstellation signature) ∧ PSh L Φ (blanks 1)) ∧
      ¬ (PSh L (emptyConstellation signature) Φ ∧ PSh L (blanks 1) Φ)

/-- **The polar of the whole test universe is empty, and dually: H3b's `top_polar_empty`**
(calibration statement, proved below: `topPolarEmpty_holds`; ledger S0.psh; H3b §1, "membersOf L
(TestUniverse L) = empty predicate, and dually testsOf L (MemberUniverse L) = empty predicate"): at
every location, no member passes every interface test, and no interface test is passed by every
member, since `∅` and `[]` are in both universes. -/
def topPolarEmpty : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    ¬ membersOf L (TestUniverse L) Φ ∧ ¬ testsOf L (MemberUniverse L) Φ

/-- **The empty predicate is closed, and its polar is the whole opposite universe: H3b's
`bottom_closed`** (calibration statement, proved below: `bottomClosed_holds`; ledger S0.psh; H3b §1:
"Thus the empty predicate is biorthogonally closed and its polar is the entire opposite universe"):
at every location, the tests of no member are the interface tests, the members of no test are the
members' universe, and both biorthogonals of the empty predicate are empty. -/
def bottomClosed : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Φ : RawConstellation signature),
    (testsOf L (fun _ => False) Φ ↔ TestUniverse L Φ) ∧
      (membersOf L (fun _ => False) Φ ↔ MemberUniverse L Φ) ∧
      ¬ membersOf L (testsOf L (fun _ => False)) Φ ∧ ¬ testsOf L (membersOf L (fun _ => False)) Φ

/-- **At an uninhabited sort, the basis and the type are the empty predicate: H3b's
`caseType_uninhabited_empty`** (calibration statement, proved below: `caseTypeUninhabitedEmpty_holds`;
ledger S0.psh; H3b §1: "Its basisPoints is the empty predicate … The zero behaviour caseType Z =
empty predicate follows. This is an actual pole-derived bottom, not merely an externally defined empty
set. It is not a theorem about an initial object"): for every sort `Z` with no closed value and every
site `ℓ`, `Bas_Z` at `ℓ` and `⟦Z⟧` at `ℓ` have no member; and so at the base sort of
`emptyBaseSignature`. -/
def caseTypeUninhabitedEmpty : Prop :=
  (∀ (S : SortSignature) (Z : CaseSort S.Base) (ℓ : StableSite), ¬ SortInhabited S Z →
    ∀ Φ, ¬ basisPoints S Z ℓ Φ ∧ ¬ caseType Z ℓ Φ) ∧
  ∀ (ℓ : StableSite) (Φ : RawConstellation signature),
    ¬ caseType (S := emptyBaseSignature) (.base ()) ℓ Φ

/-- **At an uninhabited input sort, the arrows' sequent is the members' universe: H3b's
`arrowSequent_empty_input_eq_universe`** (calibration statement, proved below:
`arrowSequentEmptyInputEqUniverse_holds`; ledger S0.sequent; H3b §2: "with κ a = some Z, the
existing posLiteral at the input is membersOf L (caseType Z) = MemberUniverse L. Its testsC is empty
by the bottom/top lemma above. Hence placedTestsC of the arrow placement is empty (pretensor with an
empty predicate), and arrowSequent κ a b = MemberUniverse (arrowLocation κ a b). This follows
directly from the definitions"): with `κ a = some Z`, `Z` uninhabited, and any `b`, the positive
literal at the input is the members' universe at `{(0, []) : Z}`, its tests are none, the sequent's
tests are none, and the members of `⊢ Z^⊥, B` are the members' universe at its location. -/
def arrowSequentEmptyInputEqUniverse : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    κ a = some Z → ¬ SortInhabited S Z →
      (∀ Φ, posLiteral κ a (rootSite 0) Φ ↔ MemberUniverse (Location.single (rootSite 0) Z) Φ) ∧
      (∀ T, ¬ testsC κ (.atom a) (0, []) T) ∧
      (∀ T, ¬ placedTestsC κ (arrowPlacement a b) T) ∧
      ∀ Φ, arrowSequent κ a b Φ ↔ MemberUniverse (arrowLocation κ a b) Φ

/-- **`∅` and `[]` are both members of `⊢ Z^⊥, B`, and not `≃_c`: H3b's
`empty_blank_arrow_members_distinct`** (calibration statement, proved below:
`emptyBlankArrowMembersDistinct_holds`; ledger S0.sequent; H3b §2: "both the empty constellation and
a singleton blank are arrow-sequent members at Z→B. They are observationally distinct: the empty
interface test gives counts 0 and 1 respectively. So raw sequent membership at empty input is
vacuous, not an initial-hom characterization"): with `κ a = some Z`, `Z` uninhabited, both are
members; against the empty test, `∅` has no shadow class and `[]` one; so they are not `≃_c` at the
arrows' location. -/
def emptyBlankArrowMembersDistinct : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    κ a = some Z → ¬ SortInhabited S Z →
      arrowSequent κ a b (emptyConstellation signature) ∧ arrowSequent κ a b (blanks 1) ∧
      ShadowClassCount (arrowLocation κ a b) (emptyConstellation signature)
        (emptyConstellation signature) 0 ∧
      ShadowClassCount (arrowLocation κ a b) (blanks 1) (emptyConstellation signature) 1 ∧
      ¬ EquivC (arrowLocation κ a b) (emptyConstellation signature) (blanks 1)

/-- **No R_c-shaped arrow has an empty source, and none an empty target: H3b's
`no_caseArrow_empty_source`** (calibration statement, proved below: `noCaseArrowEmptySource_holds`;
ledger S0.sequent; H3b §2: "RcShaped at a single-leaf arrow placement forces a nonempty occurrence
(the empty constellation is its own branch and fails leaf coverage); oneInput and typed shape would
give a well-sorted input guard at Z, impossible by §1. Thus there is no CaseArrow with empty source
in the present regime. Do not interpret vacuous ExhaustiveAt as a way around the shape requirement …
A zero target and nonempty source likewise have no shaped arrow because each arrow star needs a
typed output"): with `Z` uninhabited, at `⊢ Z^⊥, B` every constellation is exhaustive at the input,
vacuously, and none is R_c-shaped, so none is a case-defined arrow; and at `⊢ A^⊥, Z`, `A` any sort,
none is R_c-shaped. -/
def noCaseArrowEmptySource : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (Z : CaseSort S.Base),
    ¬ SortInhabited S Z →
      (κ a = some Z → ∀ f, ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) Z f ∧
        ¬ RcShaped κ (arrowPlacement a b) f ∧ ¬ CaseArrow κ a b f) ∧
      ∀ A, κ a = some A → κ b = some Z → ∀ f, ¬ RcShaped κ (arrowPlacement a b) f

/-! ## The statements (H3b §3: the incomplete cuts)

Both fixtures are about the actual wired cut of B21 (`cutUnion`, `WiredCutExecution`), for every
execution that `IsExecution` admits; existence, under `HMGU`, is stated apart. They admit the empty
table as an arrow only provisionally, as H3b §3 does: by `noCaseArrowEmptySource` no constellation is
a case-defined arrow out of an uninhabited sort, and `∅` is only a member of the vacuous sequent
(`arrowSequentEmptyInputEqUniverse`). The execution is untyped (it does not read `κ`); B21's sorted
wire is the reason the bare wire is untyped at an uninhabited sort. -/

/-- **The closed table of `id_1`, `[+i(⋆), −o(⋆)]`** (calibration; ledger S0.exec; H3b §3: "id_1 :
1→1 represented by the one closed star [+j(⋆),−o(⋆)]"): one star, at index `0`, at the arrows' sites
`(0, [])` and `(1, [])`. -/
def idOneTable : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) unitTerm,
    LocalisedStellar.siteRay false (rootSite 1) unitTerm]]

/-- **The empty table `0 → 1` cut against `id_1`: one two-vertex class, and a star in every
execution: H3b's `empty_source_identity_cut_nonempty`** (calibration statement, proved below:
`emptySourceIdentityCutNonempty_holds`; ledger S0.exec; H3b §3: "The supplied single-leaf cutUnion
still includes its wire [+c(X),−j(X)] … The wire's j-port and the identity's j-port link under DualD
and are unifiable. There is no partner at c. The external o-port has no partner. Thus a correct
saturated two-vertex, one-edge diagram exists: the wire and identity, with X=⋆ … The supplied
IsExecution must cover that class, regardless of the chosen representatives … every admitted
execution has a star"; "saturation forces the j-edge, both vertices have no other linkable ports,
connectedness gives exactly that two-vertex graph"): for every choice of the composite's relocations,
the wired cut of `∅` (relocated) against `id_1` (relocated), cut at `(2, [])` against `(3, [])`, has
a correct saturated `D`-diagram; every one has two vertices, the wire (star `2`) and `id_1`'s star
(star `1`), and one edge; and every execution has a star. So the composite of the empty table with
`id_1` is never the empty table. -/
def emptySourceIdentityCutNonempty : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (∃ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable)) DualD,
      δ.CorrectSaturated) ∧
    (∀ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable)) DualD,
      δ.CorrectSaturated → δ.graph.vertexCount = 2 ∧ δ.graph.edgeCount = 1 ∧
        (∃ v, δ.map.vertex v = 2) ∧ ∃ v, δ.map.vertex v = 1) ∧
    ∀ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E →
      ∃ k, Occurs E k

/-- **The frozen cut ray of that cut is an ill-typed pad** (calibration statement, proved below:
`frozenUnitPad_holds`; ledger S0.exec; H3b §3: "freezeRay erases the cut colour at c … The generated
unit-constructor pad also violates NoGenCtor, as in the existing ill-sorted-pad calibration"):
freezing `+(2, [])(⋆)` at the cut sites gives its colour-erased term, the plain unary symbol of the
site `(2, [])` applied to `⋆`; it is plain, but it carries `⋆`, a generated constructor, so it is no
R00 payload and no typed ray at any location. -/
def frozenUnitPad : Prop :=
  (∀ b : Nat, LocalisedStellar.freezeRay (cutSites (.negAtom b) (2, []) (3, []))
      (LocalisedStellar.siteRay true (rootSite 2) unitTerm) =
    Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
  PlainTerm (Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
  ¬ NoGenCtor (Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
  ∀ (S : SortSignature) (L : Location S) (Γ : SortCtx S),
    ¬ RayTyped S L Γ (Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm))

/-- **Every execution of that cut is one star: the frozen cut ray and `−o(⋆)`** (calibration
statement, proved below: `emptySourceIdentityCutOutput_holds`; ledger S0.exec; H3b §3: "outputStar
actualises both free rays and freezeRay erases the cut colour at c, leaving the plain pad ⋆ and the
external negative site ray −o(⋆). Any output variant retains the ray count and these ground payloads.
In particular every admitted execution has a star and cannot be the empty table even up to
ErasedEquivalent (erasing pads does not remove stars, and the external output survives) … Prove the
exact freeze/Variant facts at the actual relocation in the fixture"): for every execution `E`, every
representative and principal solution that `IsExecution` admits, `E` has one star; it has two rays,
the frozen cut ray `ĉ(⋆)` (`frozenUnitPad`) and `−(1, [])(⋆)`, each at one position; `E` is not
`~E` to `∅`; and `E` is typed at no location, so it is `≃_c` to `∅` at none. -/
def emptySourceIdentityCutOutput : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∀ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E →
      (∀ k k', Occurs E k → Occurs E k' → k = k') ∧
      (∀ k s, E k = some s → s.1 = 2 ∧
        (∀ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm) ∨
          s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
        (∃ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
        ∃ j, s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
      ¬ LocalisedStellar.ErasedEquivalent E (emptyConstellation signature) ∧
      ∀ (S : SortSignature) (L : Location S), ¬ Typed S L E ∧
        ¬ EquivC L E (emptyConstellation signature)

/-- **That cut has an execution, with principal unifiers** (calibration statement, proved below:
`emptySourceIdentityCutExists_holds`; ledger S0.exec; H3b §3: "Under HMGU one can construct an
execution of the single class"): the universal statements above are not vacuous. -/
def emptySourceIdentityCutExists : Prop :=
  HMGU → ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E

/-- **The bare wire executes to one star with two frozen rays: H3b's `bare_wire_execution_nonempty`**
(calibration statement, proved below: `bareWireExecutionNonempty_holds`; ledger S0.exec; H3b §3:
"composing empty tables through Z produces a bare wire with no partners; DualD (untyped) admits the
correct saturated singleton wire, whose two free rays freeze to pads, leaving a star rather than the
empty table. The empty-equation family admits a principal solution (identity); the output has two
free rays under any variant"): for any relocations, the wired cut of `∅` against `∅` is the wire
alone; it has a correct saturated diagram, and every one is the wire alone, with no edge; and every
execution has exactly one star, with two rays, both plain. -/
def bareWireExecutionNonempty : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation),
    (∃ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
        DualD, δ.CorrectSaturated) ∧
    (∀ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
        DualD, δ.CorrectSaturated →
      δ.graph.vertexCount = 1 ∧ δ.graph.edgeCount = 0 ∧ ∀ v, δ.map.vertex v = 2) ∧
    ∀ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)) E →
      (∃ k, Occurs E k) ∧ (∀ k k', Occurs E k → Occurs E k' → k = k') ∧
      ∀ k s, E k = some s → s.1 = 2 ∧ ∀ j, PlainTerm (s.2 j)

/-- **The bare wire is not typed at an uninhabited sort** (calibration statement, proved below:
`bareWireUntypedAtEmptySort_holds`; ledger S0.universe; H3b §3: "The wire is not typable at Z under
Z2; this is an additional reason not to infer typed adequacy. IsExecution itself does not impose cut
typing"): at a location where the cut site `(2, [])` has an uninhabited sort, the wire's ray
`+(2, [])(X)` would need `X` in `T_Z`, so the cut union is not typed there. -/
def bareWireUntypedAtEmptySort : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Z : CaseSort S.Base), ¬ SortInhabited S Z →
    L.sortAt (rootSite 2) = some Z → ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation),
      ¬ Typed S L (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))

/-- **The bare wire has an execution, with principal unifiers** (calibration statement, proved
below: `bareWireExecutionExists_holds`; ledger S0.exec): the universal statement above is not
vacuous. -/
def bareWireExecutionExists : Prop :=
  HMGU → ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation),
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)) E

/-! ## The statements (the review of #500's follow-ups)

The review of #500 (issuecomment-7338860782), item 5, asks for three non-blocking additions:
"include explicit existence conjunct in emptySourceIdentityCutOutput (already proved by
emptySourceIdentityCutNonempty); for bare wire expose not ErasedEquivalent to empty (erasure retains
blank occurrences) and optionally equivalence to singleton blank up to erasure. Prove the two small
executions exist without global HMGU via explicit principal families (empty equation and X=⋆)".
Each is a new statement beside the ones above, which stay as they are. -/

/-- **Every execution of the empty table cut against `id_1` is exactly one star, and one exists with
principal unifiers** (calibration statement, proved below:
`emptySourceIdentityCutOutputExists_holds`; ledger S0.exec; the review of #500,
issuecomment-7338860782, item 5: "include explicit existence conjunct in
emptySourceIdentityCutOutput (already proved by emptySourceIdentityCutNonempty)"): the strengthened
companion of `emptySourceIdentityCutOutput`, which is unchanged. For every choice of the
composite's relocations,
- under `HMGU` an execution exists (`emptySourceIdentityCutExists`), a conjunct apart from the
  universal clauses;
- every execution `E` has a star, which `emptySourceIdentityCutOutput` leaves to
  `emptySourceIdentityCutNonempty`, and, with that statement's clauses, at most one; its two rays
  are the frozen cut ray and `−(1, [])(⋆)`, each at one position; `E` is not `~E` to `∅`; and `E` is
  typed at no location, so it is `≃_c` to `∅` at none.

The existence needs no `HMGU` either (`emptySourceIdentityCutExistsExplicit`). -/
def emptySourceIdentityCutOutputExists : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (HMGU → ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E) ∧
    ∀ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E →
      (∃ k, Occurs E k) ∧ (∀ k k', Occurs E k → Occurs E k' → k = k') ∧
      (∀ k s, E k = some s → s.1 = 2 ∧
        (∀ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm) ∨
          s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
        (∃ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
        ∃ j, s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
      ¬ LocalisedStellar.ErasedEquivalent E (emptyConstellation signature) ∧
      ∀ (S : SortSignature) (L : Location S), ¬ Typed S L E ∧
        ¬ EquivC L E (emptyConstellation signature)

/-- **The bare wire's execution is not `~E` to `∅`, and is `~E` to one blank star** (calibration
statement, proved below: `bareWireErasesToBlank_holds`; ledger S0.exec; the review of #500, item 5:
"for bare wire expose not ErasedEquivalent to empty (erasure retains blank occurrences) and
optionally equivalence to singleton blank up to erasure"; H3b §3: "whose two free rays freeze to
pads, leaving a star rather than the empty table"): for any relocations and every execution `E` of
the bare wire, `E` is not `~E` to the empty constellation, and it is `~E` to the singleton blank
`[]` (`blanks 1`): its one star's two rays are plain, so R00's erasure keeps the star, with no ray.
-/
def bareWireErasesToBlank : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature),
    WiredCutExecution (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature))
        E →
      ¬ LocalisedStellar.ErasedEquivalent E (emptyConstellation signature) ∧
        LocalisedStellar.ErasedEquivalent E (blanks 1)

/-- **The empty table cut against `id_1` has an execution with no `HMGU`, through the principal
family `X = ⋆`** (calibration statement, proved below: `emptySourceIdentityCutExistsExplicit_holds`;
ledger S0.exec; the review of #500, item 5: "Prove the two small executions exist without global
HMGU via explicit principal families (empty equation and X=⋆)"; H3b §3: "a correct saturated
two-vertex, one-edge diagram exists: the wire and identity, with X=⋆"): for every choice of the
composite's relocations,
- the equations of every saturated diagram have an explicit principal solution: the substitution
  that sends the wire's `X`, the variable `0` of the vertex at the wire (the star `2`), to `⋆`, and
  fixes every other variable;
- so an execution exists, with no `HMGU`: `emptySourceIdentityCutExists` without its hypothesis. -/
def emptySourceIdentityCutExistsExplicit : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (∀ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable)) DualD,
      δ.Saturated → ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        ∀ v y, u.substitution v y =
          if δ.map.vertex v = 2 ∧ y = 0 then ScopedTerm.fromTerm v unitTerm else .var v y) ∧
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate idOneTable) E

/-- **The bare wire has an execution with no `HMGU`, through the empty family of equations**
(calibration statement, proved below: `bareWireExecutionExistsExplicit_holds`; ledger S0.exec; the
review of #500, item 5; H3b §3: "The empty-equation family admits a principal solution
(identity)"): for any relocations,
- every diagram has no edge, so its family of equations is empty, and the identity substitution is
  a principal solution of it;
- so an execution exists, with no `HMGU`: `bareWireExecutionExists` without its hypothesis. -/
def bareWireExecutionExistsExplicit : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation),
    (∀ δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
        (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
        DualD, δ.graph.edgeCount = 0 ∧ ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation,
          ∀ v y, u.substitution v y = .var v y) ∧
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)) E

end Fixtures

/-! ## Support: an uninhabited base sort, blank tests, and diagrams in a larger union -/

section Support

variable {S : SortSignature}

/-- **A base sort that no constructor builds has no value** (support; ledger S0.sorts): a closed
term of `T_b` is a base constructor of result `b`. The general form of
`CaseTyped.EmptySortCalibration`'s `emptyBase_not_inhabited`, which no module may import. -/
theorem not_sortInhabited_base_of_noCtor {b : S.Base} (h : ∀ c : S.Ctor, S.result c ≠ b) :
    ¬ SortInhabited S (.base b) := by
  rintro ⟨v, hv⟩
  generalize hs : (CaseSort.base b : CaseSort S.Base) = s at hv
  cases hv with
  | var h' => exact h'
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c _ _ =>
      injection hs with hb
      exact h c hb.symm

/-- **Blank stars are interface tests, at every location** (support; ledger S0.interface): typed,
with finite support, and with no ray to link. -/
theorem testUniverse_blanks (L : Location S) (k : Nat) : TestUniverse L (blanks k) := by
  refine ⟨⟨typed_blanks k, k, fun j hj => occurs_blanks.mp hj⟩, fun j p _ _ x _ hx _ => ?_⟩
  rw [rayRef_blanks] at hx
  cases hx

end Support

/-! ### Diagrams in a union with more blank stars -/

section Widen

variable {X Y : RawConstellation signature} {R : LinkRelation}

/-- **A link of `X`, read in a constellation `Y` with the stars of `X`** (support; ledger S0.psh):
the same stars and rays, each read in `Y` (`relabelRay`). -/
def LinkEdge.widen (hXY : ∀ k s, X k = some s → Y k = some s) (d : LinkEdge X R) : LinkEdge Y R where
  source := d.source
  target := d.target
  left := relabelRay ((hXY _ _ d.left.found).trans d.left.found.symm) d.left
  right := relabelRay ((hXY _ _ d.right.found).trans d.right.found.symm) d.right
  link := d.link

/-- **A diagram of `X`, read in a constellation `Y` with the stars of `X`** (support; ledger
S0.psh): the same graph, stars and links. Its ports, their positions and its equations are the
diagram's. -/
def LinkDiagram.widen (hXY : ∀ k s, X k = some s → Y k = some s) (δ : LinkDiagram X R) :
    LinkDiagram Y R where
  graph := δ.graph
  map :=
    { vertex := δ.map.vertex
      vertexDefined := fun v => by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (δ.map.vertexDefined v)
        show (Y (δ.map.vertex v)).isSome = true
        rw [hXY _ _ hs]
        rfl
      edge := fun e => (δ.map.edge e).widen hXY
      preservesSource := δ.map.preservesSource
      preservesTarget := δ.map.preservesTarget }
  connected := δ.connected
  rayInjective := δ.rayInjective

/-- **Read in a union with more stars with no ray, a correct saturated diagram stays so** (support;
ledger S0.psh): its equations are unchanged, and a link of `Y` joins two rays, so two stars with a
ray, which are stars of `X`: a port linkable in `Y` is linkable in `X`. -/
theorem LinkDiagram.widen_correctSaturated (hXY : ∀ k s, X k = some s → Y k = some s)
    (hYX : ∀ k s, Y k = some s → 0 < s.1 → X k = some s) {δ : LinkDiagram X R}
    (h : δ.CorrectSaturated) : (δ.widen hXY).CorrectSaturated := by
  refine ⟨h.1, ?_⟩
  rintro p ⟨out, d, hv, hpos⟩
  have hs : X d.source = Y d.source :=
    (hYX _ _ d.left.found (Fin.pos d.left.index)).trans d.left.found.symm
  have ht : X d.target = Y d.target :=
    (hYX _ _ d.right.found (Fin.pos d.right.index)).trans d.right.found.symm
  exact h.2 p ⟨out, ⟨d.source, d.target, relabelRay hs d.left, relabelRay ht d.right, d.link⟩, hv,
    hpos⟩

end Widen

/-! ### `[]` against `∅` -/

section BlankEmpty

variable {S : SortSignature} {L : Location S}

/-- **`[] ⊎ ∅` has no ray** (support; ledger S0.pres). -/
theorem rayRef_blankOne_empty (k p : Nat) :
    (pairUnion (blanks 1) (emptyConstellation signature)).rayRef k p = none := by
  rw [rayRef_pairUnion]
  split
  · exact rayRef_blanks 1 _ p
  · rfl

/-- **`[] ⊎ ∅` has one star, the blank, at index `0`** (support; ledger S0.pres). -/
theorem occurs_blankOne_empty {k : Nat}
    (h : Occurs (pairUnion (blanks 1) (emptyConstellation signature)) k) : k = 0 := by
  rcases occurs_pairUnion_cases h with ⟨h2, h0⟩ | ⟨-, h1⟩
  · have := occurs_blanks.mp h0
    omega
  · cases h1

/-- **`[]` passes `∅`, with one shadow class** (support; ledger S0.psh): `[] ⊎ ∅` is the blank star
alone, with no ray to link, so its one-star diagram is correct and saturated and every diagram is
it. The same as `CaseTyped.ErasureCalibration`'s `psh_blank_empty`, which no module may import. -/
theorem shadowClassCount_blankOne_empty :
    ShadowClassCount L (blanks 1) (emptyConstellation signature) 1 ∧
      PSh L (blanks 1) (emptyConstellation signature) := by
  have hR : LinkEdge (pairUnion (blanks 1) (emptyConstellation signature)) (DualC L) → False :=
    fun d => by
      have h := d.left.rayRef_eq
      rw [rayRef_blankOne_empty] at h
      cases h
  have h0 : Occurs (pairUnion (blanks 1) (emptyConstellation signature)) 0 := rfl
  have hone : ShadowClassCount L (blanks 1) (emptyConstellation signature) 1 :=
    ⟨fun _ => LinkDiagram.single _ _ 0 h0, fun _ => LinkDiagram.single_correctSaturated hR 0 h0,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ 0 h0
        (occurs_blankOne_empty (δ.map.vertexDefined _))⟩⟩⟩
  have hnoAlt : ∀ (Φ : RawConstellation signature), (∀ k p, Φ.rayRef k p = none) →
      ∀ k d, ¬ IsAlternative L Φ k d := fun Φ hΦ k d ⟨_, ⟨p, t, hp⟩, _⟩ => by
    rw [hΦ] at hp
    cases hp
  have hnp : ∀ k p j q, ¬ PartnerC L (pairUnion (blanks 1) (emptyConstellation signature)) k p j q :=
    fun k p _ _ ⟨_, _, hx, _, _⟩ => by
      rw [rayRef_blankOne_empty] at hx
      cases hx
  refine ⟨hone, ⟨⟨(testUniverse_blanks L 1).1, testUniverse_empty.1, h3c_of_noPartner
    (splitsWellShaped_of_noAlt (hnoAlt _ (rayRef_blanks 1)))
    (splitsWellShaped_of_noAlt (hnoAlt _ fun _ _ => rfl)) hnp⟩, 1, hone⟩, hone⟩

/-- **`∅ ⊎ ∅` has no shadow class** (support; ledger S0.psh): it has no star, so no diagram. -/
theorem shadowClassCount_empty_empty :
    ShadowClassCount L (emptyConstellation signature) (emptyConstellation signature) 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun δ _ => ?_⟩
  have h := δ.map.vertexDefined ⟨0, δ.connected.1⟩
  unfold Occurs pairUnion RawConstellation.disjointUnion emptyConstellation at h
  split at h <;> cases h

end BlankEmpty

/-! ### Every R_c-shaped arrow has a star, without choice -/

section ArrowStar

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow does not lack stars** (support; ledger S0.sequent): with no star it would
be its own branch, admissible-shaped, and its input leaf would be held by none of its stars
(`AdmissibleShaped.cover`). The choice-free core of `CaseTyped.InternalCompleteness`'
`exists_occurs_of_rcShaped`, which concludes a star by contradiction. -/
theorem not_forall_not_occurs_of_rcShaped (hf : RcShaped κ (arrowPlacement a b) f) :
    ¬ ∀ k, ¬ Occurs f k := by
  intro hno
  have hnoAlt : ∀ k d, ¬ IsAlternative (arrowLocation κ a b) f k d := fun k _ h => by
    obtain ⟨-, ⟨_, _, hp⟩, -⟩ := h
    exact hno k (RawConstellation.isSome_of_rayRef hp)
  have hB : IsBranch (arrowLocation κ a b) f f :=
    ⟨fun _ => .inl rfl, fun _ _ => rfl, fun k d h => (hnoAlt k d h).elim,
      fun k _ d h => (hnoAlt k d h).elim⟩
  obtain ⟨k, hk⟩ := (hf.branches f hB).cover (rootSite 0) (placedSites_arrow.mpr (.inl rfl))
  exact hno k (LocalisedStellar.holds_isSome hk)

end ArrowStar

/-! ### A list with two members -/

/-- **A list without repetition whose members are two distinct values has length two** (support;
no ledger item). -/
private theorem length_eq_two_of_nodup {α : Type} {l : List α} {a b : α} (hl : l.Nodup) (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (h : ∀ x ∈ l, x = a ∨ x = b) : l.length = 2 := by
  match l, hl, ha, hb, h with
  | [], _, ha, _, _ => cases ha
  | [_], _, ha, hb, _ =>
      rw [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | [_, _], _, _, _, _ => rfl
  | x :: y :: z :: _, hl, _, _, h =>
      exfalso
      have hx := h x (by simp)
      have hy := h y (by simp)
      have hz := h z (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hl
      obtain ⟨⟨hxy, hxz, -⟩, ⟨hyz, -⟩, -⟩ := hl
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp_all

/-! ### The cuts of the fixtures, star by star -/

section Cuts

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation}

/-- **A ray of a relocated constellation is a relocated ray** (support; ledger S1.syntax). -/
theorem exists_rayRef_of_relocate (ρ : SiteRelocation) {Φ : RawConstellation signature}
    {j p : Nat} {x : Term signature} (h : (ρ.relocate Φ).rayRef j p = some x) :
    ∃ y, Φ.rayRef j p = some y ∧ x = ρ.ray y := by
  change (Φ.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

/-- **`⋆` is plain** (support; ledger S0.sorts). -/
private theorem plainTerm_unitTerm : PlainTerm unitTerm :=
  plainTerm_ctorTerm (plainTerm_branchTerm _)

/-- **The rays of `id_1`'s table** (support; ledger S0.exec): `+(0, [])(⋆)` and `−(1, [])(⋆)`, at
the star `0`. -/
theorem rayRef_idOneTable {j p : Nat} {x : Term signature}
    (h : Fixtures.idOneTable.rayRef j p = some x) :
    j = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm)) := by
  unfold Fixtures.idOneTable at h
  rw [rayRef_ofList_listStar] at h
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h
    refine ⟨hj, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h => simp at h
  · rw [ite_eq_right hj] at h
    cases h

/-- **The rays of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec): the wire `[+(2)(X), −(3)(X)]` at the
star `2`, and `id_1`'s star, its input moved to `(3, [])`, at the star `1`. -/
theorem rayRef_emptyIdCut (hρ : CompositeRelocations ρ₀ ρ₁) {k p : Nat} {x : Term signature}
    (h : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate Fixtures.idOneTable)).rayRef k p = some x) :
    (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (k = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 3) unitTerm) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm))) := by
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    obtain ⟨y, hy, rfl⟩ := exists_rayRef_of_relocate ρ₁ h
    obtain ⟨hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_idOneTable hy
    · refine .inr ⟨by omega, .inl ⟨rfl, ?_⟩⟩
      rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
    · refine .inr ⟨by omega, .inr ⟨rfl, ?_⟩⟩
      rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      obtain ⟨y, hy, -⟩ := exists_rayRef_of_relocate ρ₀ h
      cases hy
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inl ⟨by omega, hp⟩

/-- **The rays of `∅ ⊎ K ⊎ ∅`, the bare wire** (support; ledger S0.exec): `+(2, [])(X)` and
`−(3, [])(X)`, at the star `2`. -/
theorem rayRef_bareWire {k p : Nat} {x : Term signature}
    (h : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))).rayRef k p = some x) :
    k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X)) := by
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    obtain ⟨y, hy, -⟩ := exists_rayRef_of_relocate ρ₁ h
    cases hy
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      obtain ⟨y, hy, -⟩ := exists_rayRef_of_relocate ρ₀ h
      cases hy
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact ⟨by omega, hp⟩

/-- **The stars of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec): the wire, at `2`, and `id_1`'s star,
at `1`. -/
theorem occurs_emptyIdCut {k : Nat}
    (h : Occurs (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate Fixtures.idOneTable)) k) : k = 2 ∨ k = 1 := by
  rcases compositeUnion_isSome (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) h with ⟨-, h0⟩ | h2 | ⟨h1, hg⟩
  · cases h0
  · exact .inl h2
  · have h' := RawConstellation.ofList_isSome_iff.mp hg
    simp only [List.length_singleton] at h'
    exact .inr (by omega)

/-- **The star of `∅ ⊎ K ⊎ ∅`** (support; ledger S0.exec): the wire, at `2`. -/
theorem occurs_bareWire {k : Nat}
    (h : Occurs (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))) k) : k = 2 := by
  rcases compositeUnion_isSome (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) h with ⟨-, h0⟩ | h2 | ⟨-, h1⟩
  · cases h0
  · exact h2
  · cases h1

/-- **`id_1`'s input, at the cut site `(3, [])`** (support; ledger S0.exec). -/
theorem rayRef_emptyIdCut_one_zero (hρ : CompositeRelocations ρ₀ ρ₁) :
    (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate Fixtures.idOneTable)).rayRef 1 0 =
      some (LocalisedStellar.siteRay true (rootSite 3) unitTerm) := by
  have h : (ρ₁.relocate Fixtures.idOneTable).rayRef 0 0 =
      some (LocalisedStellar.siteRay true (ρ₁.map (rootSite 0)) unitTerm) :=
    relocate_rayRef_siteRay ρ₁ (show Fixtures.idOneTable.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) from rfl)
  rw [hρ.2.2.1] at h
  exact (compositeUnion_rayRef_second (b := b) (ρ₀ := ρ₀) (f := emptyConstellation signature)
    0 0).trans h

/-- **The slots of `∅ ⊎ K ⊎ id_1`'s stars** (support; ledger S0.exec): `id_1`'s star, at `1`, in the
second slot; every other index in the first. -/
def emptyIdSlot (k : Nat) : Nat := if k = 1 then 1 else 0

theorem emptyIdSlot_le_one (k : Nat) : emptyIdSlot k ≤ 1 := by
  unfold emptyIdSlot
  split <;> omega

/-- **`∅ ⊎ K ⊎ id_1` is a site chain of two slots** (support; ledger S0.exec): the wire, then
`id_1`'s star, across the cut site `(3, [])`, where the wire has `−` and `id_1`'s star `+`. Both
slots hold a star; the empty first factor adds none. No three-slot chain with an empty first slot is
built (H3b §3: "No SiteChain theorem requiring each original slot to be nonempty may be applied
unchanged"). -/
def emptyIdChain (hρ : CompositeRelocations ρ₀ ρ₁) :
    SiteChain (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate Fixtures.idOneTable)) where
  n := 2
  slot := emptyIdSlot
  site _ := rootSite 3
  sgn _ := false
  slot_lt k _ := Nat.lt_succ_of_le (emptyIdSlot_le_one k)
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨2, compositeUnion_isSome_wire, rfl⟩
    · exact ⟨1, compositeUnion_isSome_second (j := 0) rfl, rfl⟩
  site_inj _ _ hi hj _ := by omega
  shape _ _ _ h := by
    rcases rayRef_emptyIdCut hρ h with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact .inr ⟨_, _, _, rfl, plainTerm_X⟩
    · exact .inr ⟨_, _, _, rfl, plainTerm_X⟩
    · exact .inr ⟨_, _, _, rfl, plainTerm_unitTerm⟩
    · exact .inr ⟨_, _, _, rfl, plainTerm_unitTerm⟩
  boundary _ _ _ i _ hi h := by
    obtain rfl : i = 0 := by omega
    rcases rayRef_emptyIdCut hρ h with ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
    · exact absurd (hℓ : rootSite 3 = rootSite 2) (by decide)
    · exact .inl ⟨rfl, hb⟩
    · exact .inr ⟨rfl, hb⟩
    · exact absurd (hℓ : rootSite 3 = rootSite 1) (by decide)
  opposite _ _ _ _ _ _ _ _ h h' := by
    refine ⟨0, by omega, ?_⟩
    rcases rayRef_emptyIdCut hρ h with ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
      rcases rayRef_emptyIdCut hρ h' with ⟨-, ⟨-, he'⟩ | ⟨-, he'⟩⟩ | ⟨-, ⟨-, he'⟩ | ⟨-, he'⟩⟩ <;>
      obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
      obtain ⟨hb', hℓ', -⟩ := LocalisedStellar.siteRay_inj he' <;>
      first | rfl | exact absurd hℓ' (by decide) | (subst hb; cases hb')
  unique _ _ _ _ i _ _ hi h h' := by
    obtain rfl : i = 0 := by omega
    rcases rayRef_emptyIdCut hρ h with ⟨hk, ⟨hp, he⟩ | ⟨hp, he⟩⟩ | ⟨hk, ⟨hp, he⟩ | ⟨hp, he⟩⟩ <;>
      rcases rayRef_emptyIdCut hρ h' with
        ⟨hk', ⟨hp', he'⟩ | ⟨hp', he'⟩⟩ | ⟨hk', ⟨hp', he'⟩ | ⟨hp', he'⟩⟩ <;>
      obtain ⟨-, hℓ, -⟩ := LocalisedStellar.siteRay_inj he <;>
      obtain ⟨-, hℓ', -⟩ := LocalisedStellar.siteRay_inj he' <;>
      first | omega | exact absurd (hℓ : rootSite 3 = rootSite 2) (by decide) |
        exact absurd (hℓ' : rootSite 3 = rootSite 2) (by decide) |
        exact absurd (hℓ : rootSite 3 = rootSite 1) (by decide) |
        exact absurd (hℓ' : rootSite 3 = rootSite 1) (by decide)
  right k hk hs := by
    rcases occurs_emptyIdCut hk with rfl | rfl
    · exact ⟨1, X, compositeUnion_rayRef_wire_one⟩
    · exact absurd (hs : emptyIdSlot 1 + 1 < 2) (by decide)
  left k hk hs := by
    rcases occurs_emptyIdCut hk with rfl | rfl
    · exact absurd (hs : 0 < emptyIdSlot 2) (by decide)
    · exact ⟨0, unitTerm, rayRef_emptyIdCut_one_zero hρ⟩
  unify _ _ _ _ _ u _ _ h _ := by
    rcases rayRef_emptyIdCut hρ h with ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
      obtain ⟨hb, hℓ, ht⟩ := LocalisedStellar.siteRay_inj he
    · exact absurd (hb : false = true) Bool.false_ne_true
    · rw [ht]
      exact LocalisedStellar.unifiable_X u
    · exact absurd (hb : false = true) Bool.false_ne_true
    · exact absurd (hℓ : rootSite 3 = rootSite 1) (by decide)

/-- **`∅ ⊎ K ⊎ ∅` is a site chain of one slot** (support; ledger S0.exec): the wire alone, with no
boundary, since its two rays are at two sites. -/
def bareWireChain :
    SiteChain (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))) where
  n := 1
  slot _ := 0
  site _ := rootSite 3
  sgn _ := false
  slot_lt _ _ := Nat.one_pos
  nonempty _ hi := ⟨2, compositeUnion_isSome_wire, by show 0 = _; omega⟩
  site_inj _ _ hi _ _ := absurd hi (by omega)
  shape _ _ _ h := by
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_bareWire h
    · exact .inr ⟨_, _, _, rfl, plainTerm_X⟩
    · exact .inr ⟨_, _, _, rfl, plainTerm_X⟩
  boundary _ _ _ _ _ hi _ := absurd hi (by omega)
  opposite _ _ _ _ _ _ _ _ h h' := by
    exfalso
    obtain ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_bareWire h <;>
      obtain ⟨-, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_bareWire h' <;>
      obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
      obtain ⟨hb', hℓ', -⟩ := LocalisedStellar.siteRay_inj he' <;>
      first | exact absurd hℓ' (by decide) | (subst hb; cases hb')
  unique _ _ _ _ _ _ _ hi _ _ := absurd hi (by omega)
  right _ _ hs := absurd hs (by omega)
  left _ _ hs := absurd hs (Nat.lt_irrefl 0)
  unify _ _ _ _ _ _ hj hlt _ _ := absurd hlt (by omega)

/-- **The right port of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec): the wire's `−(3, [])(X)`. -/
theorem emptyIdChain_rPort (hρ : CompositeRelocations ρ₀ ρ₁) {k p : Nat} {t : Term signature}
    (h : (emptyIdChain (b := b) hρ).RPort k p t) : k = 2 ∧ p = 1 ∧ t = X := by
  rcases rayRef_emptyIdCut hρ h.2 with ⟨rfl, ⟨-, he⟩ | ⟨rfl, he⟩⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
    obtain ⟨hb, -, ht⟩ := LocalisedStellar.siteRay_inj he
  · exact absurd (hb : false = true) Bool.false_ne_true
  · exact ⟨rfl, rfl, ht⟩
  · exact absurd (show emptyIdSlot 1 + 1 < 2 from h.1) (by decide)
  · exact absurd (show emptyIdSlot 1 + 1 < 2 from h.1) (by decide)

/-- **The left port of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec): `id_1`'s `+(3, [])(⋆)`. -/
theorem emptyIdChain_lPort (hρ : CompositeRelocations ρ₀ ρ₁) {k p : Nat} {t : Term signature}
    (h : (emptyIdChain (b := b) hρ).LPort k p t) : k = 1 ∧ p = 0 ∧ t = unitTerm := by
  rcases rayRef_emptyIdCut hρ h.2 with ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨-, he⟩⟩ <;>
    obtain ⟨hb, -, ht⟩ := LocalisedStellar.siteRay_inj he
  · exact absurd (show 0 < emptyIdSlot 2 from h.1) (by decide)
  · exact absurd (show 0 < emptyIdSlot 2 from h.1) (by decide)
  · exact ⟨rfl, rfl, ht⟩
  · exact absurd (show true = false from hb) (by decide)

/-- **The slots of the stars of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec): the wire in the first,
`id_1`'s star in the second. -/
theorem emptyIdSlot_iff {k : Nat}
    (hk : Occurs (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate Fixtures.idOneTable)) k) :
    (emptyIdSlot k = 0 ↔ k = 2) ∧ (emptyIdSlot k = 1 ↔ k = 1) := by
  rcases occurs_emptyIdCut hk with rfl | rfl <;> decide

/-- **`∅ ⊎ K ⊎ id_1`'s one choice of stars** (support; ledger S0.exec): the wire, then `id_1`'s
star. -/
theorem emptyIdChain_choice (hρ : CompositeRelocations ρ₀ ρ₁) :
    (emptyIdChain (b := b) hρ).Choice (fun i => if i = 0 then 2 else 1) := fun i hi => by
  have hi' : i < 2 := hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨compositeUnion_isSome_wire, rfl⟩
  · exact ⟨compositeUnion_isSome_second (j := 0) rfl, rfl⟩

/-- **Its chain solution: the wire's variable sent to `⋆`** (support; ledger S0.exec). -/
theorem emptyIdChain_chainSolves (hρ : CompositeRelocations ρ₀ ρ₁) :
    (emptyIdChain (b := b) hρ).ChainSolves (fun _ _ => unitTerm)
      (fun i => if i = 0 then 2 else 1) := by
  intro i hi _ _ _ _ hR hL
  have hi' : i + 1 < 2 := hi
  obtain rfl : i = 0 := by omega
  obtain ⟨-, -, rfl⟩ := emptyIdChain_rPort hρ hR
  obtain ⟨-, -, rfl⟩ := emptyIdChain_lPort hρ hL
  exact (subst_unitTerm _).symm

/-- **Every saturated diagram of `∅ ⊎ K ⊎ id_1` is the wire and `id_1`'s star, joined by one edge**
(support; ledger S0.exec; H3b §3: "saturation forces the j-edge, both vertices have no other
linkable ports, connectedness gives exactly that two-vertex graph"): its line meets each slot once
(`SiteChain.exists_line`, `SiteChain.eq_line`), so its vertices are the two slots' (`line 0` and
`line 1`), and every edge joins the first to the second, so is the one edge `e₀`
(`SiteChain.joins_right_unique`). -/
theorem emptyIdCut_saturated (hρ : CompositeRelocations ρ₀ ρ₁)
    {δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate Fixtures.idOneTable)) DualD}
    (hsat : δ.Saturated) :
    ∃ (line : Nat → Fin δ.graph.vertexCount) (e₀ : Fin δ.graph.edgeCount),
      δ.map.vertex (line 0) = 2 ∧ δ.map.vertex (line 1) = 1 ∧ (∀ v, v = line 0 ∨ v = line 1) ∧
      (emptyIdChain (b := b) hρ).Joins δ e₀ (line 0) (line 1) ∧ ∀ e, e = e₀ := by
  let C := emptyIdChain (b := b) hρ
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  have hon := C.eq_line h₁ h₂
  have hv0 := (emptyIdSlot_iff (δ.map.vertexDefined (line 0))).1.mp (h₁ 0 Nat.zero_lt_two)
  have hv1 := (emptyIdSlot_iff (δ.map.vertexDefined (line 1))).2.mp (h₁ 1 Nat.one_lt_two)
  have hall : ∀ v, v = line 0 ∨ v = line 1 := fun v => by
    rw [hon v]
    rcases occurs_emptyIdCut (δ.map.vertexDefined v) with h | h
    · exact .inl (congrArg line ((emptyIdSlot_iff (δ.map.vertexDefined v)).1.mpr h))
    · exact .inr (congrArg line ((emptyIdSlot_iff (δ.map.vertexDefined v)).2.mpr h))
  obtain ⟨e₀, he₀⟩ := h₂ 0 Nat.one_lt_two
  refine ⟨line, e₀, hv0, hv1, hall, he₀, fun e => ?_⟩
  obtain ⟨u, w, hJ⟩ := C.exists_joins δ e
  have hw := emptyIdSlot_le_one (δ.map.vertex w)
  have hsl : emptyIdSlot (δ.map.vertex w) = emptyIdSlot (δ.map.vertex u) + 1 := hJ.1
  rcases hall u with rfl | rfl
  · exact ((C.joins_right_unique he₀ hJ).1).symm
  · rw [hv1, show emptyIdSlot 1 = 1 from rfl] at hsl
    omega

/-- **A position with a ray at a vertex's star is a position of that star** (support; ledger
S0.psh). -/
theorem lt_of_rayRef_starAt {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (v : Fin δ.graph.vertexCount) {p : Nat} {x : Term signature}
    (h : X.rayRef (δ.map.vertex v) p = some x) : p < (δ.starAt v).1 := by
  rw [LocalisedStellar.rayRef_of_some (Option.some_get (δ.map.vertexDefined v)).symm] at h
  split at h
  · assumption
  · cases h

/-- **`⋆` is ground** (support; ledger S0.sorts). -/
private theorem ground_unitTerm : Term.Ground unitTerm := fun _ => ground_branchTerm .left

/-- **A site ray at a cut site of the composite is frozen to its colour-erased term** (support;
ledger S0.exec): its colour is a cut site's (`LocalisedStellar.freezeRay_of_selected`). The cut
sites are `(2, [])` and `(3, [])`. -/
theorem freezeRay_cutSite {ℓ : StableSite} (hℓ : ℓ = rootSite 2 ∨ ℓ = rootSite 3) (bb : Bool)
    (t : Term signature) :
    LocalisedStellar.freezeRay (cutSites (.negAtom b) (2, []) (3, []))
        (LocalisedStellar.siteRay bb ℓ t) =
      Term.underlying (LocalisedStellar.siteRay bb ℓ t) :=
  LocalisedStellar.freezeRay_of_selected (Or.inl ⟨ℓ, hℓ, rfl⟩)

/-! ### Principal families without `HMGU`, and executions with one class

The two small cuts' principal solutions, given explicitly (the review of #500, item 5): for the bare
wire the identity, its diagrams having no edge; for the cut of `∅` against `id_1` the substitution
sending the wire's `X` to `⋆`, read through the coding of scoped variables (`ScopeCode.forFin`),
which `liftTerm` inverts. With one class of correct saturated diagrams, a principal solution of a
representative gives an execution. -/

/-- **Decoding a reified scoped term gives it back** (support; ledger S0.exec): `liftTerm` is a left
inverse of the reification `ScopedTerm.toSource (ScopeCode.forFin n)`, which is therefore injective.
-/
theorem liftTerm_toSource {n : Nat} (hn : 0 < n) :
    ∀ s : ScopedTerm signature (Fin n), liftTerm hn (s.toSource (ScopeCode.forFin n)) = s
  | .var v y => by
      show ScopedTerm.var (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v y)).1
        (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v y)).2 = .var v y
      rw [ScopeCode.forFinDecode_encode]
  | .app h args => congrArg (ScopedTerm.app h) (funext fun i => liftTerm_toSource hn (args i))

/-- **A scoped substitution solves an edge's equation iff the edge holds under its reified reading**
(support; ledger S0.psh): reified, the two sides are the edge's rays under the reified substitution
(`SourceDualDescent.toSource_subst_fromTerm`), and the reification is injective
(`liftTerm_toSource`). -/
theorem LinkDiagram.satisfied_equation_iff {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R)
    (θ : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount))
    (e : Fin δ.graph.edgeCount) :
    ScopedEquation.Satisfied θ (δ.equation e) ↔
      δ.EdgeHolds (fun v y => (θ v y).toSource (ScopeCode.forFin δ.graph.vertexCount)) e := by
  have key : ∀ (v : Fin δ.graph.vertexCount) (t : Term signature),
      (ScopedTerm.subst θ (ScopedTerm.fromTerm v t)).toSource
          (ScopeCode.forFin δ.graph.vertexCount) =
        Term.subst (fun y => (θ v y).toSource (ScopeCode.forFin δ.graph.vertexCount)) t :=
    fun v t => SourceDualDescent.toSource_subst_fromTerm _ θ v t
  constructor
  · intro h
    have h' := congrArg (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)) h
    change ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) =
      ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) at h'
    rw [key, key] at h'
    exact h'
  · intro h
    have h' : (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.source e)
          (Term.underlying (δ.map.edge e).left.value))).toSource
            (ScopeCode.forFin δ.graph.vertexCount) =
        (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.target e)
          (Term.underlying (δ.map.edge e).right.value))).toSource
            (ScopeCode.forFin δ.graph.vertexCount) := by
      rw [key, key]
      exact h
    have h'' := congrArg (liftTerm δ.connected.1) h'
    rw [liftTerm_toSource, liftTerm_toSource] at h''
    exact h''

/-- **An execution with one class** (support; ledger S0.exec): when every correct saturated diagram
is in the class of one, `δ₀`, the one star of `δ₀`'s frozen output under a principal solution `u₀`
is an execution. No `HMGU`: the principal solution is given. -/
theorem isExecution_singleStar {X : RawConstellation signature} {R : LinkRelation}
    {Lcut : StableSite → Prop} {δ₀ : LinkDiagram X R} (h₀ : δ₀.CorrectSaturated)
    (u₀ : ScopedEquation.PrincipalFamilySolution δ₀.equation)
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.IsoRel δ₀) :
    IsExecution R Lcut X (LocalisedStellar.singleStar (δ₀.outputStar u₀ Lcut)) :=
  ⟨fun _ => δ₀, fun _ => h₀, fun o o' _ => Subtype.ext ((LocalisedStellar.single_val o).trans
      (LocalisedStellar.single_val o').symm),
    fun δ hδ => ⟨⟨0, rfl⟩, hcov δ hδ⟩,
    fun o => ⟨u₀, by rw [LocalisedStellar.single_starAt]; exact RawStar.Variant.refl _⟩⟩

/-- **The bare wire has no link** (support; ledger S0.exec): its two rays, `+(2, [])(X)` and
`−(3, [])(X)`, are at two sites. -/
theorem bareWire_noLink :
    LinkEdge (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))) DualD → False := fun d => by
  have hd := d.link
  obtain ⟨-, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := rayRef_bareWire d.left.rayRef_eq <;>
    obtain ⟨-, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := rayRef_bareWire d.right.rayRef_eq <;>
    rw [hl, hr] at hd <;>
    obtain ⟨hb, hℓ, -⟩ := (LocalisedStellar.dual_siteRay_iff plainTerm_X plainTerm_X).mp hd <;>
    first | exact absurd hb (by decide) | exact absurd hℓ (by decide)

/-- **The bare wire's principal family: the identity** (support; ledger S0.exec; H3b §3: "The
empty-equation family admits a principal solution (identity)"): every diagram of the bare wire has
no edge, so its family of equations is empty; the identity solves it, and every substitution
factors through the identity, by itself. -/
theorem exists_principal_bareWire
    (δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
      DualD) :
    δ.graph.edgeCount = 0 ∧ ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation,
      ∀ v y, u.substitution v y = .var v y :=
  ⟨LinkDiagram.edgeCount_eq_zero bareWire_noLink δ,
    ⟨fun v y => .var v y, fun e => (LinkDiagram.noEdge bareWire_noLink δ e).elim,
      fun η _ => ⟨η, fun _ _ => rfl⟩⟩, fun _ _ => rfl⟩

/-- **Two diagrams of `∅ ⊎ K ⊎ id_1` have the same stars slot by slot** (support; ledger S0.exec):
each slot of `emptyIdChain` holds one star, the wire or `id_1`'s. -/
theorem emptyIdChain_sameSlots (hρ : CompositeRelocations ρ₀ ρ₁)
    (δ δ' : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate Fixtures.idOneTable)) DualD) :
    (emptyIdChain (b := b) hρ).SameSlots δ δ' := fun v v' hvv' => by
  have hs : emptyIdSlot (δ.map.vertex v) = emptyIdSlot (δ'.map.vertex v') := hvv'
  rcases occurs_emptyIdCut (δ.map.vertexDefined v) with h | h <;>
    rcases occurs_emptyIdCut (δ'.map.vertexDefined v') with h' | h'
  · rw [h, h']
  · rw [h, h'] at hs
    exact absurd hs (by decide)
  · rw [h, h'] at hs
    exact absurd hs (by decide)
  · rw [h, h']

/-- **The principal family `X = ⋆` of `∅ ⊎ K ⊎ id_1`** (support; ledger S0.exec; H3b §3: "the wire
and identity, with X=⋆"): for every saturated diagram, the substitution that sends the variable `0`
of the vertex at the wire (the star `2`), the wire's `X`, to `⋆`, and fixes every other variable,
is a principal solution of its equations. Its one edge holds iff the wire's `X` goes to `⋆`
(`SiteChain.Joins.edgeHolds_iff`), read through the coding of scoped variables
(`LinkDiagram.satisfied_equation_iff`); so every solution sends that variable to `⋆`, and factors
through this one by itself. -/
theorem exists_principal_emptyIdCut (hρ : CompositeRelocations ρ₀ ρ₁)
    {δ : LinkDiagram (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate Fixtures.idOneTable)) DualD}
    (hsat : δ.Saturated) :
    ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y, u.substitution v y =
      if δ.map.vertex v = 2 ∧ y = 0 then ScopedTerm.fromTerm v unitTerm else .var v y := by
  let C := emptyIdChain (b := b) hρ
  obtain ⟨line, e₀, hv0, hv1, hall, hJ, hedge⟩ := emptyIdCut_saturated hρ hsat
  have hR : C.RPort (δ.map.vertex (line 0)) 1 X :=
    ⟨by rw [hv0]; exact Nat.one_lt_two, by rw [hv0]; exact compositeUnion_rayRef_wire_one⟩
  have hL : C.LPort (δ.map.vertex (line 1)) 0 unitTerm :=
    ⟨by rw [hv1]; exact Nat.zero_lt_one, by rw [hv1]; exact rayRef_emptyIdCut_one_zero hρ⟩
  -- an equation holds iff the wire's `X` goes to `⋆`
  have hsat_iff : ∀ (θ : Fin δ.graph.vertexCount → Nat →
      ScopedTerm signature (Fin δ.graph.vertexCount)) (e : Fin δ.graph.edgeCount),
      ScopedEquation.Satisfied θ (δ.equation e) ↔
        (θ (line 0) 0).toSource (ScopeCode.forFin δ.graph.vertexCount) = unitTerm := by
    intro θ e
    rw [hedge e, LinkDiagram.satisfied_equation_iff, hJ.edgeHolds_iff hR hL, subst_unitTerm]
    exact Iff.rfl
  have hstar : ∀ v : Fin δ.graph.vertexCount,
      (ScopedTerm.fromTerm v unitTerm).toSource (ScopeCode.forFin δ.graph.vertexCount) =
        unitTerm := fun v => by
    rw [ScopedTerm.toSource_fromTerm]
    exact LocalisedStellar.rename_eq_self_of_ground ground_unitTerm
  let θ : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount) :=
    fun v y => if δ.map.vertex v = 2 ∧ y = 0 then ScopedTerm.fromTerm v unitTerm else .var v y
  have hθ0 : θ (line 0) 0 = ScopedTerm.fromTerm (line 0) unitTerm := ite_eq_left ⟨hv0, rfl⟩
  refine ⟨⟨θ, fun e => (hsat_iff θ e).mpr (by rw [hθ0]; exact hstar _), fun η hη =>
    ⟨η, fun v y => ?_⟩⟩, fun _ _ => rfl⟩
  by_cases h : δ.map.vertex v = 2 ∧ y = 0
  · obtain ⟨hv, rfl⟩ := h
    obtain rfl : v = line 0 := (hall v).resolve_right fun h' => by
      rw [h', hv1] at hv
      exact absurd hv (by decide)
    -- `⋆` is ground, so every substitution keeps it
    have hfix : ScopedTerm.subst η (ScopedTerm.fromTerm (line 0) unitTerm) =
        ScopedTerm.fromTerm (line 0) unitTerm := by
      have h₂ := congrArg (liftTerm δ.connected.1)
        ((SourceDualDescent.toSource_subst_fromTerm (ScopeCode.forFin δ.graph.vertexCount) η
          (line 0) unitTerm).trans ((subst_unitTerm _).trans (hstar (line 0)).symm))
      rwa [liftTerm_toSource, liftTerm_toSource] at h₂
    rw [hθ0, hfix]
    have h₁ := congrArg (liftTerm δ.connected.1) (((hsat_iff η e₀).mp (hη e₀)).trans
      (hstar (line 0)).symm)
    rwa [liftTerm_toSource, liftTerm_toSource] at h₁
  · show η v y = ScopedTerm.subst η (if δ.map.vertex v = 2 ∧ y = 0 then _ else _)
    rw [ite_eq_right h]
    rfl

end Cuts

/-! ## The proofs (H3b §§1–2) -/

namespace Fixtures

/-- **H3b's `inT_sortInhabited`, proved** (calibration; ledger S0.sorts): F1's
`sortInhabited_of_inTWith`, whose condition on variables Z2 gives (`Z2Var` asks an inhabited sort);
and at `emptyBaseSignature`, whose base sort no constructor builds. -/
theorem inTSortInhabited_holds : inTSortInhabited :=
  ⟨fun _ _ _ _ h => sortInhabited_of_inTWith (fun _ _ hx => hx.2) h,
    fun _ _ h => not_sortInhabited_base_of_noCtor (S := emptyBaseSignature) (fun c => nomatch c)
      (sortInhabited_of_inTWith (fun _ _ hx => hx.2) h)⟩

/-- **No member passes `∅` and `[]`, proved** (calibration; ledger S0.psh): the one representative
of `Φ ⊎ ∅`, read in `Φ ⊎ []` (`LinkDiagram.widen`), stays correct and saturated, beside the blank
alone at index `1`; a shadow isomorphism would give the blank's label `star 1` to a star of `Φ ⊎ ∅`,
which has no star at `1`. The dual by the symmetry of `P_sh` (`pshSymm_holds`). -/
theorem noCommonTestEmptyBlank_holds : noCommonTestEmptyBlank := by
  have key : ∀ (S : SortSignature) (L : Location S) (M : RawConstellation signature),
      ¬ (PSh L M (emptyConstellation signature) ∧ PSh L M (blanks 1)) := by
    rintro S L M ⟨⟨-, rep₀, hrep₀, -, -⟩, ⟨-, rep₁, -, -, hcov₁⟩⟩
    have hXY : ∀ k s, pairUnion M (emptyConstellation signature) k = some s →
        pairUnion M (blanks 1) k = some s := by
      intro k s h
      by_cases hk : k % 2 = 0
      · have h' : M (k / 2) = some s := by
          have e : pairUnion M (emptyConstellation signature) k = M (k / 2) := ite_eq_left hk
          rw [← e]
          exact h
        show (if k % 2 = 0 then M (k / 2) else blanks 1 (k / 2)) = some s
        rw [ite_eq_left hk]
        exact h'
      · have e : pairUnion M (emptyConstellation signature) k = none := ite_eq_right hk
        rw [e] at h
        cases h
    have hYX : ∀ k s, pairUnion M (blanks 1) k = some s → 0 < s.1 →
        pairUnion M (emptyConstellation signature) k = some s := by
      intro k s h hs
      by_cases hk : k % 2 = 0
      · have e : pairUnion M (blanks 1) k = M (k / 2) := ite_eq_left hk
        rw [e] at h
        show (if k % 2 = 0 then M (k / 2) else (emptyConstellation signature) (k / 2)) = some s
        rw [ite_eq_left hk]
        exact h
      · have e : pairUnion M (blanks 1) k = blanks 1 (k / 2) := ite_eq_right hk
        rw [e, blanks_apply] at h
        split at h
        · cases h
          exact absurd hs (Nat.lt_irrefl 0)
        · cases h
    let δ₀ := rep₀ ⟨0, Nat.one_pos⟩
    have hδ := LinkDiagram.widen_correctSaturated hXY hYX (hrep₀ ⟨0, Nat.one_pos⟩)
    have h1 : pairUnion M (blanks 1) 1 = some blankStar := rfl
    have hocc : Occurs (pairUnion M (blanks 1)) 1 := by
      show (pairUnion M (blanks 1) 1).isSome = true
      rw [h1]
      rfl
    have hβ : (LinkDiagram.single (pairUnion M (blanks 1)) (DualC L) 1 hocc).CorrectSaturated :=
      ⟨LinkDiagram.single_correct 1 hocc, LinkDiagram.single_saturated hocc fun d =>
        ⟨fun hs => not_indexedRay_of_blank
            (show pairUnion M (blanks 1) d.source = some blankStar by rw [hs]; exact h1) d.left,
          fun ht => not_indexedRay_of_blank
            (show pairUnion M (blanks 1) d.target = some blankStar by rw [ht]; exact h1) d.right⟩⟩
    obtain ⟨i, hi⟩ := hcov₁ _ hδ
    obtain ⟨j, hj⟩ := hcov₁ _ hβ
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hij
    obtain ⟨iso⟩ := hi.trans hj.symm
    let v₀ : Fin (δ₀.widen hXY).graph.vertexCount := ⟨0, δ₀.connected.1⟩
    have hlab : VertexLabelOf L M (blanks 1) ((δ₀.widen hXY).map.vertex v₀) (.star 1) :=
      (iso.vertexLabel v₀ (.star 1)).mpr (.inr ⟨fun ⟨d, hd⟩ => not_altIn_of_blank h1 d hd, rfl⟩)
    rcases hlab with ⟨d, -, hd⟩ | ⟨-, hd⟩
    · cases hd
    · injection hd with hk
      have hv : Occurs (pairUnion M (emptyConstellation signature)) (δ₀.map.vertex v₀) :=
        δ₀.map.vertexDefined v₀
      have hv' : (δ₀.widen hXY).map.vertex v₀ = δ₀.map.vertex v₀ := rfl
      rw [← hv', ← hk] at hv
      exact absurd hv (by
        show ¬ (pairUnion M (emptyConstellation signature) 1).isSome = true
        rw [show pairUnion M (emptyConstellation signature) 1 = none from rfl]
        decide)
  intro S L Φ
  exact ⟨key S L Φ, fun ⟨h₁, h₂⟩ =>
    key S L Φ ⟨(pshSymm_holds S L _ _).mp h₁, (pshSymm_holds S L _ _).mp h₂⟩⟩

/-- **The polar of the whole test universe is empty, proved** (calibration; ledger S0.psh): a member
of it passes `∅` and `[]`, which are interface tests (`testUniverse_empty`, `testUniverse_blanks`);
a test of the whole members' universe is passed by `∅` and `[]`, which are members. -/
theorem topPolarEmpty_holds : topPolarEmpty := fun S L Φ =>
  ⟨fun h => (noCommonTestEmptyBlank_holds S L Φ).1
      ⟨h.2 _ testUniverse_empty, h.2 _ (testUniverse_blanks L 1)⟩,
    fun h => (noCommonTestEmptyBlank_holds S L Φ).2
      ⟨h.2 _ testUniverse_empty.1, h.2 _ (testUniverse_blanks L 1).1⟩⟩

/-- **The empty predicate is closed, proved** (calibration; ledger S0.psh): every interface test is
a test of the empty predicate, and every member a member of it; so its biorthogonals are the polars
of whole universes, empty by `topPolarEmpty_holds`. -/
theorem bottomClosed_holds : bottomClosed := by
  intro S L Φ
  have hT : ∀ T, testsOf L (fun _ => False) T ↔ TestUniverse L T :=
    fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.elim⟩⟩
  have hM : ∀ M, membersOf L (fun _ => False) M ↔ MemberUniverse L M :=
    fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.elim⟩⟩
  refine ⟨hT Φ, hM Φ, fun h => (topPolarEmpty_holds S L Φ).1 ⟨h.1, fun T hT' => h.2 T
    ((hT T).mpr hT')⟩, fun h => (topPolarEmpty_holds S L Φ).2 ⟨h.1, fun M hM' => h.2 M
    ((hM M).mpr hM')⟩⟩

/-- **At an uninhabited sort, the basis and the type are empty, proved** (calibration; ledger
S0.psh): a closed point needs a closed value; so every interface test, `∅` and `[]` among them, is a
test of the basis, and a member of the type would pass both (`noCommonTestEmptyBlank_holds`). At
`emptyBaseSignature`, its base sort has no value (`not_sortInhabited_base_of_noCtor`). -/
theorem caseTypeUninhabitedEmpty_holds : caseTypeUninhabitedEmpty := by
  have gen : ∀ (S : SortSignature) (Z : CaseSort S.Base) (ℓ : StableSite), ¬ SortInhabited S Z →
      ∀ Φ, ¬ basisPoints S Z ℓ Φ ∧ ¬ caseType Z ℓ Φ := by
    intro S Z ℓ hZ Φ
    have hbas : ∀ Ψ, ¬ basisPoints S Z ℓ Ψ := fun _ ⟨v, hv, _⟩ => hZ ⟨v, hv⟩
    refine ⟨hbas Φ, fun h => (noCommonTestEmptyBlank_holds S _ Φ).1 ⟨h.2 _ ?_, h.2 _ ?_⟩⟩
    · exact ⟨testUniverse_empty, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩
    · exact ⟨testUniverse_blanks _ 1, fun Ψ hΨ => (hbas Ψ hΨ).elim⟩
  exact ⟨gen, fun ℓ Φ => (gen emptyBaseSignature (.base ()) ℓ
    (not_sortInhabited_base_of_noCtor fun c => nomatch c) Φ).2⟩

/-- **At an uninhabited input sort, the arrows' sequent is the members' universe, proved**
(calibration; ledger S0.sequent): by the definitions. The positive literal at the input is the
members orthogonal to the empty type (`caseTypeUninhabitedEmpty_holds`), the whole members' universe
at `{(0, []) : Z}`; its tests are then none (`topPolarEmpty_holds`); the sequent's tests are a
pre-tensor with them, so none; and members orthogonal to no test are the members' universe. -/
theorem arrowSequentEmptyInputEqUniverse_holds : arrowSequentEmptyInputEqUniverse := by
  intro S κ a b Z ha hZ
  have hpos : ∀ Φ, posLiteral κ a (rootSite 0) Φ ↔
      MemberUniverse (Location.single (rootSite 0) Z) Φ := by
    intro Φ
    have e : posLiteral κ a (rootSite 0) =
        membersOf (Location.single (rootSite 0) Z) (caseType Z (rootSite 0)) := by
      unfold posLiteral
      rw [ha, literalLocation_eq ha]
    rw [e]
    exact ⟨fun h => h.1, fun h => ⟨h, fun T hT =>
      ((caseTypeUninhabitedEmpty_holds.1 S Z (rootSite 0) hZ T).2 hT).elim⟩⟩
  have htests : ∀ T, ¬ testsC κ (.atom a) (0, []) T := by
    intro T h
    have h' : testsOf (Location.single (rootSite 0) Z) (posLiteral κ a (rootSite 0)) T := by
      have e := (formulaLocation_literal ha (0, [])).1
      unfold testsC at h
      rw [e] at h
      exact h
    exact (topPolarEmpty_holds S _ T).2 ⟨h'.1, fun M hM => h'.2 M ((hpos M).mpr hM)⟩
  have hplaced : ∀ T, ¬ placedTestsC κ (arrowPlacement a b) T := by
    rintro T ⟨Φ₁, -, h₁, -, -⟩
    exact htests Φ₁ h₁
  refine ⟨hpos, htests, hplaced, fun Φ => ?_⟩
  show membersOf (arrowLocation κ a b) (placedTestsC κ (arrowPlacement a b)) Φ ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, fun T hT => (hplaced T hT).elim⟩⟩

/-- **`∅` and `[]` are members of `⊢ Z^⊥, B`, not `≃_c`, proved** (calibration; ledger
S0.sequent): both are in the members' universe, which is the sequent
(`arrowSequentEmptyInputEqUniverse_holds`); `∅ ⊎ ∅` has no star and `[] ⊎ ∅` one blank star
(`shadowClassCount_empty_empty`, `shadowClassCount_blankOne_empty`), and `∅` is an interface test, so
it separates them. -/
theorem emptyBlankArrowMembersDistinct_holds : emptyBlankArrowMembersDistinct := by
  intro S κ a b Z ha hZ
  have hseq := (arrowSequentEmptyInputEqUniverse_holds S κ a b Z ha hZ).2.2.2
  exact ⟨(hseq _).mpr testUniverse_empty.1, (hseq _).mpr (testUniverse_blanks _ 1).1,
    shadowClassCount_empty_empty, shadowClassCount_blankOne_empty.1,
    fun h => not_pSh_empty_empty ((h _ testUniverse_empty).mpr shadowClassCount_blankOne_empty.2)⟩

/-- **No R_c-shaped arrow with an empty source or target, proved** (calibration; ledger
S0.sequent): a star of an R_c-shaped arrow holds a `+` ray at the input (`holdsPlusAt_input`) and a
`−` ray at the output (`arrow_output_exists`), typed at the location, whose sorts are `κ a` and
`κ b` (`arrowLocation_sortAt_input`, `arrowLocation_sortAt_output`): a payload in `T_Z`, which is
empty (`inTSortInhabited_holds`). So the arrow has no star, which an R_c-shaped arrow cannot lack
(`not_forall_not_occurs_of_rcShaped`). Exhaustiveness at the input asks a guard for each closed value
of `Z`, of which there is none. No choice. -/
theorem noCaseArrowEmptySource_holds : noCaseArrowEmptySource := by
  intro S κ a b Z hZ
  have hpay : ∀ {f : RawConstellation signature} {k p : Nat} {c : Bool} {ℓ : StableSite}
      {t : Term signature}, RcShaped κ (arrowPlacement a b) f →
      (arrowLocation κ a b).sortAt ℓ = some Z →
      f.rayRef k p = some (LocalisedStellar.siteRay c ℓ t) → False := by
    intro f k p c ℓ t hf hℓ hp
    obtain ⟨Γ, hΓ⟩ := hf.typed.rayTyped hp
    exact hZ (inTSortInhabited_holds.1 S Γ Z t (inT_of_rayTyped hℓ hΓ))
  refine ⟨fun ha f => ?_, fun A ha hb f hf => ?_⟩
  · have hno : ¬ RcShaped κ (arrowPlacement a b) f := fun hf =>
      not_forall_not_occurs_of_rcShaped hf fun k hk => by
        obtain ⟨p, t, hp⟩ := holdsPlusAt_input hf hk
        exact hpay hf (arrowLocation_sortAt_input.trans ha) hp
    exact ⟨fun v hv => (hZ ⟨v, hv⟩).elim, hno, fun h => hno h.1.toRcShaped⟩
  · exact not_forall_not_occurs_of_rcShaped hf fun k hk => by
      obtain ⟨p, t, hp⟩ := arrow_output_exists ha hf hk
      exact hpay hf (arrowLocation_sortAt_output.trans hb) hp

/-! ## The proofs (H3b §3: the incomplete cuts) -/

/-- **The frozen cut ray, proved** (calibration; ledger S0.exec): the ray's colour is a cut site's,
so `freezeRay` erases it (`LocalisedStellar.freezeRay_of_selected`); the erased term is plain; its
argument is `⋆`, whose head is a generated constructor's symbol, so `NoGenCtor` fails; and a typed
ray is a site ray, which a plain term is not, or an R00 payload, which asks `NoGenCtor`. -/
theorem frozenUnitPad_holds : frozenUnitPad := by
  have hu : Term.underlying unitTerm = unitTerm := plainTerm_unitTerm.underlying_eq
  have hng : ¬ NoGenCtor (Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) := by
    intro h
    have h' : NoGenCtor (Term.underlying unitTerm) := h.2 ⟨0, LocalisedStellar.arity_site _⟩
    rw [hu] at h'
    exact h'.1 ⟨.unit, rfl⟩
  refine ⟨fun b => freezeRay_cutSite (b := b) (.inl rfl) true unitTerm,
    PlainTerm.underlying_is_plain _, hng, fun S L Γ h => ?_⟩
  rcases h with ⟨_, _, _, he, -⟩ | hpad
  · have hp := PlainTerm.underlying_is_plain (LocalisedStellar.siteRay true (rootSite 2) unitTerm)
    rw [he] at hp
    exact LocalisedStellar.siteRay_not_plain hp
  · exact hng hpad.2.2

/-- **The empty table cut against `id_1`, proved** (calibration; ledger S0.exec): the cut union is a
site chain of two slots, the wire and `id_1`'s star (`emptyIdChain`); the choice of both, with the
wire's variable sent to `⋆`, is the class of a correct saturated diagram
(`SiteChain.exists_chainDiagram`); every saturated diagram is the two stars and one edge
(`emptyIdCut_saturated`), counted by bijections with `Fin 2` and `Fin 1`; and every execution covers
the diagram's class, so has a star. -/
theorem emptySourceIdentityCutNonempty_holds : emptySourceIdentityCutNonempty := by
  intro b ρ₀ ρ₁ hρ
  obtain ⟨δ₀, hδ₀, -⟩ := (emptyIdChain (b := b) hρ).exists_chainDiagram Nat.zero_lt_two
    (emptyIdChain_choice hρ) (emptyIdChain_chainSolves hρ)
  refine ⟨⟨δ₀, hδ₀⟩, fun δ hδ => ?_, fun E hE => ?_⟩
  · obtain ⟨line, e₀, hv0, hv1, hall, -, hedge⟩ := emptyIdCut_saturated hρ hδ.2
    have hne : line 1 ≠ line 0 := fun h => by
      have h' := hv1
      rw [h, hv0] at h'
      exact absurd h' (by decide)
    refine ⟨IndexBijection.eq_of_fin
      { forward := fun v => if v = line 0 then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩
        backward := fun i => line i.val
        leftInv := fun v => ?_
        rightInv := fun i => ?_ },
      IndexBijection.eq_of_fin
      { forward := fun _ => ⟨0, Nat.one_pos⟩
        backward := fun _ => e₀
        leftInv := fun e => (hedge e).symm
        rightInv := fun i => Fin.ext (by have := i.isLt; omega) },
      ⟨line 0, hv0⟩, ⟨line 1, hv1⟩⟩
    · show line (if v = line 0 then (⟨0, Nat.zero_lt_two⟩ : Fin 2) else ⟨1, Nat.one_lt_two⟩).val
        = v
      split
      · next h => exact h.symm
      · next h => exact ((hall v).resolve_left h).symm
    · show (if line i.val = line 0 then (⟨0, Nat.zero_lt_two⟩ : Fin 2) else ⟨1, Nat.one_lt_two⟩)
        = i
      rcases fin_two_eq_zero_or_one i with rfl | rfl
      · exact ite_eq_left rfl
      · exact ite_eq_right hne
  · obtain ⟨_, -, -, hcov, -⟩ := hE
    obtain ⟨o, -⟩ := hcov δ₀ hδ₀
    exact ⟨o.val, o.property⟩

/-- **Every execution of the empty table cut against `id_1` is one star, proved** (calibration;
ledger S0.exec): its representatives are correct and saturated, so isomorphic, each being the wire
and `id_1`'s star (`SiteChain.isoRel_of_sameSlots`); a representative's free ports are the wire's
`+(2, [])(X)` and `id_1`'s `−(1, [])(⋆)` (`SiteChain.mem_freePorts_iff`), and every principal
solution sends the wire's `X` to `⋆` (`SiteChain.eq_of_solves`), so its output star is the frozen
`+(2, [])(⋆)` (`frozenUnitPad_holds`) and `−(1, [])(⋆)`, unfrozen off the cut
(`freezeRay_siteRay`); both are ground, so a variant keeps them. The external ray survives erasure
(`hasSiteRay_of_erasedEquivalent`), and the frozen pad types at no location. -/
theorem emptySourceIdentityCutOutput_holds : emptySourceIdentityCutOutput := by
  intro b ρ₀ ρ₁ hρ E hE
  obtain ⟨k₀, hk₀⟩ := (emptySourceIdentityCutNonempty_holds b ρ₀ ρ₁ hρ).2.2 E hE
  let C := emptyIdChain (b := b) hρ
  have hpad := frozenUnitPad_holds
  have hu : Term.underlying unitTerm = unitTerm := plainTerm_unitTerm.underlying_eq
  have gpad : Term.Ground (Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) :=
    fun _ => by
      show Term.Ground (Term.underlying unitTerm)
      rw [hu]
      exact ground_unitTerm
  have gout : Term.Ground (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    fun _ => ground_unitTerm
  obtain ⟨rep, hcs, hdist, -, hvar⟩ := hE
  have hsame : ∀ o o' : E.Occurrence, C.SameSlots (rep o) (rep o') := fun o o' v v' hvv' => by
    have hs : emptyIdSlot ((rep o).map.vertex v) = emptyIdSlot ((rep o').map.vertex v') := hvv'
    rcases occurs_emptyIdCut ((rep o).map.vertexDefined v) with h | h <;>
      rcases occurs_emptyIdCut ((rep o').map.vertexDefined v') with h' | h'
    · rw [h, h']
    · rw [h, h'] at hs
      exact absurd hs (by decide)
    · rw [h, h'] at hs
      exact absurd hs (by decide)
    · rw [h, h']
  have huniq : ∀ k k', Occurs E k → Occurs E k' → k = k' := fun k k' hk hk' =>
    congrArg Subtype.val (hdist ⟨k, hk⟩ ⟨k', hk'⟩
      (C.isoRel_of_sameSlots (hcs _).2 (hcs _).2 (hsame _ _)))
  have hstar : ∀ k s, E k = some s → s.1 = 2 ∧
      (∀ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm) ∨
        s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∧
      (∃ j, s.2 j = Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm)) ∧
      ∃ j, s.2 j = LocalisedStellar.siteRay false (rootSite 1) unitTerm := by
    intro k s hks
    let o : E.Occurrence := ⟨k, by rw [hks]; rfl⟩
    have hso : E.starAt o = s := starAt_eq_of_eq_some hks
    rw [← hso]
    obtain ⟨u, π, ρ, hρπ⟩ := hvar o
    have hsat : (rep o).Saturated := (hcs o).2
    obtain ⟨line, e₀, hv0, hv1, hall, he₀, -⟩ := emptyIdCut_saturated hρ hsat
    have hne : line 1 ≠ line 0 := fun h => by
      have h' := hv1
      rw [h, hv0] at h'
      exact absurd h' (by decide)
    have hr00 : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
        (ρ₁.relocate idOneTable)).rayRef ((rep o).map.vertex (line 0)) 0 =
        some (LocalisedStellar.siteRay true (rootSite 2) X) := by
      rw [hv0]
      exact compositeUnion_rayRef_wire_zero
    have hr11 : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
        (ρ₁.relocate idOneTable)).rayRef ((rep o).map.vertex (line 1)) 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := by
      rw [hv1]
      have h := relocate_rayRef_siteRay ρ₁ (show idOneTable.rayRef 0 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) from rfl)
      rw [hρ.2.2.2] at h
      exact (compositeUnion_rayRef_second (b := b) (ρ₀ := ρ₀) (f := emptyConstellation signature)
        0 1).trans h
    let q₀ : (rep o).Port := ⟨line 0, ⟨0, lt_of_rayRef_starAt (rep o) (line 0) hr00⟩⟩
    let q₁ : (rep o).Port := ⟨line 1, ⟨1, lt_of_rayRef_starAt (rep o) (line 1) hr11⟩⟩
    have hq₀ : q₀ ∈ (rep o).freePorts := (C.mem_freePorts_iff hsat).mpr
      ⟨fun _ hR => Nat.zero_ne_one (emptyIdChain_rPort hρ hR).2.1,
        fun _ hL => absurd ((emptyIdChain_lPort hρ hL).1.symm.trans hv0) (by decide)⟩
    have hq₁ : q₁ ∈ (rep o).freePorts := (C.mem_freePorts_iff hsat).mpr
      ⟨fun _ hR => absurd ((emptyIdChain_rPort hρ hR).1.symm.trans hv1) (by decide),
        fun _ hL => Nat.one_ne_zero (emptyIdChain_lPort hρ hL).2.1⟩
    have hfree : ∀ q ∈ (rep o).freePorts, q = q₀ ∨ q = q₁ := by
      intro q hq
      obtain ⟨hnR, hnL⟩ := (C.mem_freePorts_iff hsat).mp hq
      have hray := LinkDiagram.rayRef_starAt (rep o) q.1 q.2
      rcases hall q.1 with h | h
      · have hvq : (rep o).map.vertex q.1 = 2 := by rw [h]; exact hv0
        rw [hvq] at hray
        rcases rayRef_emptyIdCut hρ hray with ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h1, -⟩
        · exact .inl ((rep o).port_ext h hp)
        · refine absurd ⟨?_, ?_⟩ (hnR X)
          · rw [hvq]
            exact Nat.one_lt_two
          · rw [hvq, hp]
            exact compositeUnion_rayRef_wire_one
        · exact absurd h1 (by decide)
      · have hvq : (rep o).map.vertex q.1 = 1 := by rw [h]; exact hv1
        rw [hvq] at hray
        rcases rayRef_emptyIdCut hρ hray with ⟨h2, -⟩ | ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩
        · exact absurd h2 (by decide)
        · refine absurd ⟨?_, ?_⟩ (hnL unitTerm)
          · rw [hvq]
            exact Nat.zero_lt_one
          · rw [hvq, hp]
            exact rayRef_emptyIdCut_one_zero hρ
        · exact .inr ((rep o).port_ext h hp)
    have hlen : (rep o).freePorts.length = 2 :=
      length_eq_two_of_nodup (rep o).nodup_freePorts
        (fun h => hne (congrArg Sigma.fst h).symm) hq₀ hq₁ hfree
    have hsol : (rep o).solutionAt u (line 0) 0 = unitTerm := by
      have hR : C.RPort ((rep o).map.vertex (line 0)) 1 X :=
        ⟨by rw [hv0]; exact Nat.one_lt_two, by rw [hv0]; exact compositeUnion_rayRef_wire_one⟩
      have hL : C.LPort ((rep o).map.vertex (line 1)) 0 unitTerm :=
        ⟨by rw [hv1]; exact Nat.zero_lt_one, by rw [hv1]; exact rayRef_emptyIdCut_one_zero hρ⟩
      exact (C.eq_of_solves ((rep o).solves_solutionAt u) he₀ hR hL).trans (subst_unitTerm _)
    have hstarAt : ∀ (q : (rep o).Port) {x : Term signature},
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
          (ρ₁.relocate idOneTable)).rayRef ((rep o).map.vertex q.1) q.2.val = some x →
        ((rep o).starAt q.1).2 q.2 = x := fun q _ h =>
      Option.some.inj ((LinkDiagram.rayRef_starAt (rep o) q.1 q.2).symm.trans h)
    have hout₀ : (rep o).outputRay u (cutSites (.negAtom b) (2, []) (3, [])) q₀ =
        Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm) := by
      rw [LinkDiagram.outputRay_eq, hstarAt q₀ hr00, LocalisedStellar.subst_siteRay]
      show LocalisedStellar.freezeRay _ (LocalisedStellar.siteRay true (rootSite 2)
        ((rep o).solutionAt u (line 0) 0)) = _
      rw [hsol]
      exact hpad.1 b
    have hout₁ : (rep o).outputRay u (cutSites (.negAtom b) (2, []) (3, [])) q₁ =
        LocalisedStellar.siteRay false (rootSite 1) unitTerm := by
      rw [LinkDiagram.outputRay_eq, hstarAt q₁ hr11, LocalisedStellar.subst_siteRay,
        subst_unitTerm]
      exact freezeRay_siteRay (not_cutSites_composite (by decide) (by decide)) plainTerm_unitTerm
    have hrays : ∀ j, ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 j =
          Term.underlying (LocalisedStellar.siteRay true (rootSite 2) unitTerm) ∨
        ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 j =
          LocalisedStellar.siteRay false (rootSite 1) unitTerm := fun j => by
      rw [LinkDiagram.outputStar_apply]
      rcases hfree _ ((rep o).freePortAt_mem u _ j) with h | h <;> rw [h]
      · exact .inl hout₀
      · exact .inr hout₁
    have hcount : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).1 = 2 := by
      show ((rep o).freePorts.map _).length = 2
      rw [List.length_map, hlen]
    have hback : ∀ i, (E.starAt o).2 i =
        ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 (π.forward i) :=
      fun i => by
        have h := congrArg (Term.rename ρ.backward) (hρπ i)
        rw [Term.rename_comp] at h
        have hid : (ρ.backward ∘ ρ.forward) = id := funext ρ.leftInv
        rw [hid, Term.rename_id] at h
        rw [h]
        rcases hrays (π.forward i) with h' | h' <;> rw [h']
        · exact LocalisedStellar.rename_eq_self_of_ground gpad
        · exact LocalisedStellar.rename_eq_self_of_ground gout
    refine ⟨(IndexBijection.eq_of_fin π).trans hcount, fun j => ?_, ?_, ?_⟩
    · rw [hback j]
      exact hrays _
    · obtain ⟨j, hj⟩ := (rep o).exists_freePortAt u (cutSites (.negAtom b) (2, []) (3, [])) hq₀
      refine ⟨π.backward j, ?_⟩
      rw [hback, π.rightInv, LinkDiagram.outputStar_apply, hj]
      exact hout₀
    · obtain ⟨j, hj⟩ := (rep o).exists_freePortAt u (cutSites (.negAtom b) (2, []) (3, [])) hq₁
      refine ⟨π.backward j, ?_⟩
      rw [hback, π.rightInv, LinkDiagram.outputStar_apply, hj]
      exact hout₁
  obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hk₀
  obtain ⟨-, -, ⟨jp, hjp⟩, ⟨jo, hjo⟩⟩ := hstar k₀ s₀ hs₀
  have hray : ∀ j, E.rayRef k₀ j.val = some (s₀.2 j) := fun j => by
    rw [LocalisedStellar.rayRef_of_some hs₀, dite_eq_left j.isLt]
  refine ⟨huniq, hstar, fun h => ?_, fun S L => ⟨fun hT => ?_, fun h => ?_⟩⟩
  · obtain ⟨_, _, _, hr⟩ := hasSiteRay_of_erasedEquivalent h ⟨k₀, jo.val, unitTerm,
      (hray jo).trans (congrArg some hjo)⟩
    cases hr
  · obtain ⟨Γ, hΓ⟩ := hT k₀ s₀ hs₀
    exact hpad.2.2.2 S L Γ (hjp ▸ hΓ jp)
  · have hb : PSh L (emptyConstellation signature) (blanks 1) :=
      (pshSymm_holds S L (blanks 1) _).mp shadowClassCount_blankOne_empty.2
    obtain ⟨Γ, hΓ⟩ := ((h (blanks 1) (testUniverse_blanks L 1)).mpr hb).1.core.member.1 k₀ s₀ hs₀
    exact hpad.2.2.2 S L Γ (hjp ▸ hΓ jp)

/-- **The empty table cut against `id_1` has an execution, proved** (calibration; ledger S0.exec,
L.hMGU): the chain's classes are keyed by its first slot, the wire, with its one choice
(`SiteChain.exists_execution`). -/
theorem emptySourceIdentityCutExists_holds : emptySourceIdentityCutExists := by
  intro hMGU b ρ₀ ρ₁ hρ
  exact (emptyIdChain (b := b) hρ).exists_execution hMGU _ (M := 3)
    (fun k hk => by rcases occurs_emptyIdCut hk with rfl | rfl <;> decide) Nat.zero_lt_two
    (key := fun _ i => if i = 0 then 2 else 1)
    (fun k hk hs => by
      obtain rfl := (emptyIdSlot_iff hk).1.mp hs
      exact ⟨emptyIdChain_choice hρ, rfl, _, emptyIdChain_chainSolves hρ⟩)
    (fun δ _ _ w _ => by
      rcases occurs_emptyIdCut (δ.map.vertexDefined w) with h | h <;> rw [h] <;> rfl)

/-- **The bare wire executes to one star with two frozen rays, proved** (calibration; ledger
S0.exec): its two rays are at two sites, so it has no link; its one-star diagram is correct and
saturated, and every diagram is it; every execution covers it, its representatives are isomorphic
(`SiteChain.isoRel_of_sameSlots`), and each output star has the wire's two rays as free ports, both
frozen at the cut sites, so plain; variants keep the count and plainness. -/
theorem bareWireExecutionNonempty_holds : bareWireExecutionNonempty := by
  intro b ρ₀ ρ₁
  let C := bareWireChain (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
  have hR : LinkEdge (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
      DualD → False := fun d => by
    have hd := d.link
    obtain ⟨-, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := rayRef_bareWire d.left.rayRef_eq <;>
      obtain ⟨-, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := rayRef_bareWire d.right.rayRef_eq <;>
      rw [hl, hr] at hd <;>
      obtain ⟨hb, hℓ, -⟩ := (LocalisedStellar.dual_siteRay_iff plainTerm_X plainTerm_X).mp hd <;>
      first | exact absurd hb (by decide) | exact absurd hℓ (by decide)
  have h2 : Occurs (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
      2 := compositeUnion_isSome_wire
  have hsingle := LinkDiagram.single_correctSaturated hR 2 h2
  refine ⟨⟨_, hsingle⟩, fun δ _ => ⟨IndexBijection.eq_of_fin
    { forward := fun _ => ⟨0, Nat.one_pos⟩
      backward := fun _ => ⟨0, δ.connected.1⟩
      leftInv := fun v => LinkDiagram.vertex_eq_of_noLink hR δ _ v
      rightInv := fun i => Fin.ext (by have := i.isLt; omega) },
    LinkDiagram.edgeCount_eq_zero hR δ, fun v => occurs_bareWire (δ.map.vertexDefined v)⟩,
    fun E hE => ?_⟩
  obtain ⟨rep, hcs, hdist, hcov, hvar⟩ := hE
  refine ⟨?_, fun k k' hk hk' => congrArg Subtype.val (hdist ⟨k, hk⟩ ⟨k', hk'⟩
    (C.isoRel_of_sameSlots (hcs _).2 (hcs _).2 fun v v' _ =>
      (occurs_bareWire ((rep ⟨k, hk⟩).map.vertexDefined v)).trans
        (occurs_bareWire ((rep ⟨k', hk'⟩).map.vertexDefined v')).symm)), fun k s hks => ?_⟩
  · obtain ⟨o, -⟩ := hcov _ hsingle
    exact ⟨o.val, o.property⟩
  let o : E.Occurrence := ⟨k, by rw [hks]; rfl⟩
  have hso : E.starAt o = s := starAt_eq_of_eq_some hks
  rw [← hso]
  obtain ⟨u, π, ρ, hρπ⟩ := hvar o
  let v₀ : Fin (rep o).graph.vertexCount := ⟨0, (rep o).connected.1⟩
  have hv₀ : (rep o).map.vertex v₀ = 2 := occurs_bareWire ((rep o).map.vertexDefined v₀)
  have hr0 : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))).rayRef ((rep o).map.vertex v₀) 0 =
      some (LocalisedStellar.siteRay true (rootSite 2) X) := by
    rw [hv₀]
    exact compositeUnion_rayRef_wire_zero
  have hr1 : (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate (emptyConstellation signature))
      (ρ₁.relocate (emptyConstellation signature))).rayRef ((rep o).map.vertex v₀) 1 =
      some (LocalisedStellar.siteRay false (rootSite 3) X) := by
    rw [hv₀]
    exact compositeUnion_rayRef_wire_one
  let q₀ : (rep o).Port := ⟨v₀, ⟨0, lt_of_rayRef_starAt (rep o) v₀ hr0⟩⟩
  let q₁ : (rep o).Port := ⟨v₀, ⟨1, lt_of_rayRef_starAt (rep o) v₀ hr1⟩⟩
  have hfreeAll : ∀ q : (rep o).Port, q ∈ (rep o).freePorts := fun _ =>
    (rep o).mem_freePorts.mpr fun ⟨e, _, _⟩ => LinkDiagram.noEdge hR (rep o) e
  have hfree : ∀ q ∈ (rep o).freePorts, q = q₀ ∨ q = q₁ := by
    intro q _
    have hv : q.1 = v₀ := LinkDiagram.vertex_eq_of_noLink hR (rep o) _ _
    have hvq : (rep o).map.vertex q.1 = 2 := by rw [hv]; exact hv₀
    have hray := LinkDiagram.rayRef_starAt (rep o) q.1 q.2
    rw [hvq] at hray
    obtain ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_bareWire hray
    · exact .inl ((rep o).port_ext hv hp)
    · exact .inr ((rep o).port_ext hv hp)
  have hlen : (rep o).freePorts.length = 2 :=
    length_eq_two_of_nodup (rep o).nodup_freePorts
      (fun h => Nat.zero_ne_one (congrArg (fun q : (rep o).Port => q.2.val) h))
      (hfreeAll q₀) (hfreeAll q₁) hfree
  have hplain : ∀ q : (rep o).Port,
      PlainTerm ((rep o).outputRay u (cutSites (.negAtom b) (2, []) (3, [])) q) := fun q => by
    rw [LinkDiagram.outputRay_eq]
    obtain ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_bareWire (LinkDiagram.rayRef_starAt (rep o) q.1 q.2) <;>
      rw [he, LocalisedStellar.subst_siteRay]
    · rw [freezeRay_cutSite (.inl rfl)]
      exact PlainTerm.underlying_is_plain _
    · rw [freezeRay_cutSite (.inr rfl)]
      exact PlainTerm.underlying_is_plain _
  have hcount : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).1 = 2 := by
    show ((rep o).freePorts.map _).length = 2
    rw [List.length_map, hlen]
  refine ⟨(IndexBijection.eq_of_fin π).trans hcount, fun j => ?_⟩
  have h := hρπ j
  rw [LinkDiagram.outputStar_apply] at h
  refine (LocalisedStellar.plainTerm_rename_iff ρ.forward _).mp ?_
  rw [h]
  exact hplain _

/-- **The bare wire is not typed at an uninhabited sort, proved** (calibration; ledger
S0.universe): its ray `+(2, [])(X)` would be typed at a site of sort `Z`, so `X ∈ T_Z`, which makes
`Z` inhabited (`inTSortInhabited_holds`). -/
theorem bareWireUntypedAtEmptySort_holds : bareWireUntypedAtEmptySort := by
  intro S L Z hZ hL b ρ₀ ρ₁ hT
  obtain ⟨Γ, hΓ⟩ := hT.rayTyped (compositeUnion_rayRef_wire_zero (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (f := emptyConstellation signature) (g := emptyConstellation signature))
  exact hZ (inTSortInhabited_holds.1 S Γ Z X (inT_of_rayTyped hL hΓ))

/-- **The bare wire has an execution, proved** (calibration; ledger S0.exec, L.hMGU): a chain of
one slot, keyed by the wire (`SiteChain.exists_execution`). -/
theorem bareWireExecutionExists_holds : bareWireExecutionExists := by
  intro hMGU b ρ₀ ρ₁
  exact (bareWireChain (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)).exists_execution hMGU _ (M := 3)
    (fun k hk => by rw [occurs_bareWire hk]; decide) Nat.one_pos (key := fun _ _ => 2)
    (fun k hk _ => by
      rw [occurs_bareWire hk]
      exact ⟨fun i hi => ⟨compositeUnion_isSome_wire, by
          have hi' : i < 1 := hi
          show 0 = i
          omega⟩, rfl,
        fun _ _ => X, fun i hi => absurd (show i + 1 < 1 from hi) (by omega)⟩)
    (fun δ _ _ w _ => occurs_bareWire (δ.map.vertexDefined w))

/-! ## The proofs (the review of #500's follow-ups) -/

/-- **Every execution of the empty table cut against `id_1` is exactly one star, and one exists
with principal unifiers, proved** (calibration; ledger S0.exec, L.hMGU): existence is
`emptySourceIdentityCutExists_holds`; a star is `emptySourceIdentityCutNonempty_holds`'s last
clause; the other clauses are `emptySourceIdentityCutOutput_holds`'s. -/
theorem emptySourceIdentityCutOutputExists_holds : emptySourceIdentityCutOutputExists := by
  intro b ρ₀ ρ₁ hρ
  refine ⟨fun hMGU => emptySourceIdentityCutExists_holds hMGU b ρ₀ ρ₁ hρ, fun E hE => ?_⟩
  obtain ⟨huniq, hstar, hne, htyped⟩ := emptySourceIdentityCutOutput_holds b ρ₀ ρ₁ hρ E hE
  exact ⟨(emptySourceIdentityCutNonempty_holds b ρ₀ ρ₁ hρ).2.2 E hE, huniq, hstar, hne, htyped⟩

/-- **The bare wire's execution is not `~E` to `∅`, and is `~E` to one blank star, proved**
(calibration; ledger S0.exec): every execution has exactly one star, all of whose rays are plain
(`bareWireExecutionNonempty_holds`). `~E` is a bijection of the occurrences under which the stars
are `~E` (`LocalisedStellar.erasedEquivalent_iff_stars`): there is none onto the empty
constellation, which has no occurrence; onto `blanks 1`, whose one star is blank, the one star of
`E` goes to it, and both erase to the star with no ray (`eraseStar_of_plain`,
`eStar_of_eraseStar_eq`). -/
theorem bareWireErasesToBlank_holds : bareWireErasesToBlank := by
  intro b ρ₀ ρ₁ E hE
  obtain ⟨⟨k₀, hk₀⟩, huniq, hstars⟩ := (bareWireExecutionNonempty_holds b ρ₀ ρ₁).2.2 E hE
  have hb0 : Occurs (blanks 1 : RawConstellation signature) 0 := occurs_blanks.mpr Nat.one_pos
  refine ⟨fun h => ?_, LocalisedStellar.erasedEquivalent_iff_stars.mpr
    ⟨⟨fun _ => ⟨0, hb0⟩, fun _ => ⟨k₀, hk₀⟩, fun o => Subtype.ext (huniq _ _ hk₀ o.property),
      fun o => Subtype.ext (by have := occurs_blanks.mp o.property; show 0 = o.val; omega)⟩,
      fun o => ?_⟩⟩
  · obtain ⟨bij, -⟩ := LocalisedStellar.erasedEquivalent_iff_stars.mp h
    exact not_occurs_empty signature _ (bij.forward ⟨k₀, hk₀⟩).property
  · have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
    have hblank : (blanks 1 : RawConstellation signature).starAt ⟨0, hb0⟩ = blankStar :=
      starAt_of_eq_some (by rw [blanks_apply]; rfl)
    show LocalisedStellar.EStar (E.starAt o)
      ((blanks 1 : RawConstellation signature).starAt ⟨0, hb0⟩)
    rw [hblank]
    exact eStar_of_eraseStar_eq (by
      rw [eraseStar_of_plain (hstars o.val _ hs).2, eraseStar_of_plain fun j => j.elim0])

/-- **The empty table cut against `id_1` has an execution with no `HMGU`, proved** (calibration;
ledger S0.exec): the principal family `X = ⋆` of each saturated diagram
(`exists_principal_emptyIdCut`); the chain's one class (`SiteChain.exists_chainDiagram`, with every
correct saturated diagram in it by `SiteChain.isoRel_of_sameSlots`), whose representative's frozen
output under that solution is an execution (`isExecution_singleStar`). -/
theorem emptySourceIdentityCutExistsExplicit_holds : emptySourceIdentityCutExistsExplicit := by
  intro b ρ₀ ρ₁ hρ
  refine ⟨fun δ hsat => exists_principal_emptyIdCut hρ hsat, ?_⟩
  obtain ⟨δ₀, hδ₀, -⟩ := (emptyIdChain (b := b) hρ).exists_chainDiagram Nat.zero_lt_two
    (emptyIdChain_choice hρ) (emptyIdChain_chainSolves hρ)
  obtain ⟨u₀, -⟩ := exists_principal_emptyIdCut hρ hδ₀.2
  exact ⟨_, isExecution_singleStar hδ₀ u₀ fun δ hδ =>
    (emptyIdChain (b := b) hρ).isoRel_of_sameSlots hδ.2 hδ₀.2 (emptyIdChain_sameSlots hρ δ δ₀)⟩

/-- **The bare wire has an execution with no `HMGU`, proved** (calibration; ledger S0.exec): every
diagram has no edge, so the identity is its principal solution (`exists_principal_bareWire`); the
wire alone is correct and saturated, and every correct saturated diagram is in its class
(`SiteChain.isoRel_of_sameSlots`), so its frozen output under the identity is an execution
(`isExecution_singleStar`). -/
theorem bareWireExecutionExistsExplicit_holds : bareWireExecutionExistsExplicit := by
  intro b ρ₀ ρ₁
  refine ⟨fun δ => exists_principal_bareWire δ, ?_⟩
  have h2 : Occurs (cutUnion (.negAtom b) (2, []) (3, [])
      (ρ₀.relocate (emptyConstellation signature)) (ρ₁.relocate (emptyConstellation signature)))
      2 := compositeUnion_isSome_wire
  have hsingle := LinkDiagram.single_correctSaturated bareWire_noLink 2 h2
  obtain ⟨-, u₀, -⟩ := exists_principal_bareWire (LinkDiagram.single _ DualD 2 h2)
  exact ⟨_, isExecution_singleStar hsingle u₀ fun δ hδ =>
    (bareWireChain (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)).isoRel_of_sameSlots hδ.2 hsingle.2
      fun v v' _ => (occurs_bareWire (δ.map.vertexDefined v)).trans
        (occurs_bareWire ((LinkDiagram.single _ DualD 2 h2).map.vertexDefined v')).symm⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
