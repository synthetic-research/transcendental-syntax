import Experiments.CaseTyped.Empty.Category
import Experiments.CaseTyped.GeneratedLift
import Experiments.CaseTyped.FibreComprehension

/-!
# R_c⁰: P2's target statements, the empty type, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the targets of
P2, the empty-type extension E-0 (R_c⁰), in the order of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, ll. 658–665), conservativity first (l. 650: "Each starts with its
conservativity theorem on the overlap with the base"). Every target is a `def … : Prop`: **nothing
is proved here**, and nothing here is a hypothesis of any definition. Its sources are agent ET's
record (issuecomment-7237443079) and report, verified with repairs by VET (issuecomment-7238094827,
and VET's report).

**Supplied and proved.** Every item of R_c⁰ is supplied (ET's record, l. 15: "The extension R_c⁰:
every item is supplied"): the sort `0` with Z2, RA, Ex⁰, the empty wiring and `≃_in`
(`CaseTyped.Empty.Regime`, `CaseTyped.InputEquality`). The targets are what interaction is to
generate from them, given the regime (ET's report, §2, ll. 350–361). The statements were
committed before any proof; some are now proved, elsewhere: conservativity, in
`CaseTyped.Empty.Conservativity` (`conservativity_holds`); P2's item 1, in
`CaseTyped.InputEquality.ProbeInclusion`; the empty-sort convention's two, in
`CaseTyped.Empty.ConventionProofs` (`contextComparison_holds`, `normalisedInstances_holds`); E6 and
strictness, in `CaseTyped.Empty.HomSetProofs` (`zeroTypeEmpty_holds`, `noTestOutOfEmpty_holds`,
`relaxedMemberIffExhaustive_holds`, `homSets_holds`, `strictness_holds`); the trilemma at `∅`,
in `CaseTyped.Empty.TrilemmaProofs` (`trilemmaAtEmpty_holds`); VET's proposition, in
`CaseTyped.Empty.TrilemmaPassingProofs` (`trilemmaPassingArrows_holds`); and the two blank stars, in
`CaseTyped.Empty.BlankPairProofs` (`blankPairMeetsAll_holds`). The others are not proved.

**The targets, in the plan's P2 order.**
0. *Conservativity on the overlap with the base* (`conservativity`; ET's record ll. 85–93; ET's
   report §1.7, ll. 322–341; VET's report §1.6, ll. 265–280, with its wording repair, l. 279): on
   `0`-free types R_c⁰ changes no verdict, no `≃_c`, no member and no case-defined arrow, and M⁰'s
   representatives, `≃_c`, identities and composites there are M_c^gen's; on inhabited types, M⁰'s
   identities and composites are R_c⁺'s at the same types. Proved, in
   `CaseTyped.Empty.Conservativity` (`conservativity_holds`).
   With it, *the empty-sort convention* (the plan, l. 277; below): `contextComparison`, the
   comparison under inhabited contexts, and `normalisedInstances`, what the convention gives. Both
   proved, in `CaseTyped.Empty.ConventionProofs` (`contextComparison_holds`,
   `normalisedInstances_holds`); the regression that the review of #577 keeps, that the
   comparison's premise cannot be dropped, is `contextComparisonNeedsInhabited`, in
   `CaseTyped.Empty.ContextCalibration`, which nothing imports.
1. *The shared `≃_in`*: `≃_c ⇒ ≃_in`, by probe inclusion, is `equivCImpliesEquivIn`, in the shared
   module `CaseTyped.InputEquality` (l. 659), not here; it is proved, in
   `CaseTyped.InputEquality.ProbeInclusion` (`equivCImpliesEquivIn_holds`).
2. *E6, with `T_0 = ∅`* (l. 660): `zeroTypeEmpty` (ET's Lemma 0: `T_τ = ∅` iff `V_τ = ∅`, and
   `Bas_τ^⊥⊥ = ∅` at an uninhabited `τ`); `noTestOutOfEmpty` (at an uninhabited domain the sequent
   has no test, every located constellation is a member, and the only RA arrow is `∅`);
   `relaxedMemberIffExhaustive` (an RA arrow is a member iff it is exhaustive, in all cases); and
   `homSets` (M⁰'s hom-sets). All four are proved, in `CaseTyped.Empty.HomSetProofs`.
3. *E9, strictness* (l. 661): `strictness`, no member of `⊢ A^⊥, B` at an inhabited `A` and an
   uninhabited `B`, so arrows into `0` come only from uninhabited types. Proved, in
   `CaseTyped.Empty.HomSetProofs`.
4. *Ex⁰, absorption on the nose, and `0` as a strict initial object* (l. 662):
   `concealedIsSelected` (at M⁰'s cuts Ex⁰ is H3c's selected execution), `absorption` (on the nose,
   with the empty wiring immaterial under Ex⁰), `zeroCategory` (M⁰ is a category under Ex⁰) and
   `zeroStrictInitial`.
5. *The trilemma and VET's proposition* (l. 663): `trilemmaAtEmpty` (ET's obstruction R7 at `∅`),
   `trilemmaPassingArrows` (VET's proposition, for every located arrow out of `0` that passes some
   test) and `blankPairMeetsAll` (`[] ⊎ []` refutes ET's broader hypothesis). `trilemmaAtEmpty`
   is proved, in `CaseTyped.Empty.TrilemmaProofs`, `trilemmaPassingArrows`, in
   `CaseTyped.Empty.TrilemmaPassingProofs`, and `blankPairMeetsAll`, in
   `CaseTyped.Empty.BlankPairProofs`.
6. *The D1 re-test, from E10* (l. 664's first half), `emptyFibrePullbacks`, **depending on the
   composition chosen**: in M⁰ under Ex⁰, the diagonal of `2` has its pullbacks, with fibre `0` off
   the diagonal, over `(a, b)` and `(b, a)`; and #562's `d1Test` family `ι₁ : 1 → 2` is admitted.
   Pullback existence only.
`M⁰ ≃ FinSet` (l. 664's second half) and the chosen resolution (l. 665) are not stated: the first
is the plan's item 6, and the second is not chosen.

**The empty-sort convention: normalised contexts** (the plan, l. 277: "The user prefers either a
support-relative instance-set construction … or a normalised context convention with a proved
comparison under inhabited contexts"). *Chosen: the normalised context convention*, with the base's
own normalisation, `restrictCtx` (`CaseTyped.Grounding`): a star's sort context cut down to the
star's variables. A context that R_c⁰ fixes for a star is read normalised, so a context's unused
entries, which make `ClosedSorted` and `InstanceSet` empty when their sort is uninhabited
(`CaseTyped.EmptySortCalibration`, `ctxBad`), never arise. *The reason.* The base already normalises
contexts this way, with its two lemmas, typing kept (`RayTyped.restrictCtx`) and, under Z2, every
sort of the normalised context inhabited (`sortInhabited_of_restrictCtx`); `CaseTyped.CopyLaw`,
`CaseTyped.ErasureInvariance` and `CaseTyped.ContextSpecialization` use them. So Gate 0's
`ClosedSorted`, `InstanceSet`, `ArrowRel` and `ExhaustiveAt` stay unchanged and are used as they
are: `ArrowRel` and `ExhaustiveAt` quantify the context, and a typed star's normalised context
types it, so they need nothing; the support-relative construction would add a second instance-set
definition beside the base's, which the same comparison would then have to relate to it. *The
comparison under inhabited contexts* is the target `contextComparison`: when every sort of a
context is inhabited, normalising it changes no instance set of the star's terms, so every base
result stated with inhabited contexts reads the same under the convention. `normalisedInstances`
says what the convention buys at an uninhabited sort: ET's Lemma 0, "Lemma A (i)–(iii) hold", for
Lemma A (i), every term of a typed star has a closed instance under the normalised context, at every
signature, with no `BasesInhabited`.

**The audit** (Review A, shared on 2026-12-04: "adding an empty sort also requires revisiting
assumptions about inhabited sorts, common ground instances, exhaustive guards and joint
unification. HMGU alone does not resolve these issues"). Every base definition and theorem that
these statements use and whose hypotheses or proofs rely on inhabited sorts, with what R_c⁰ does
with it.
- *Inhabited sorts.*
  - `BasesInhabited` (`CaseTyped.Sorts`): false at `emptyBaseSignature`
    (`EmptySortCalibration.emptyBase_not_basesInhabited`). Kept as a definition; no base result
    that assumes it applies to R_c⁰, so R_c⁰ decides inhabitedness per type (`inhabited`), and
    each statement here says which types it covers.
  - `sortInhabited_of_bases`, `sortInhabited_gen` (`CaseTyped.Sorts`): restricted to inhabited
    types; R_c⁰ reads `inhabited`, with `zeroTypeEmpty` relating it to `SortInhabited`.
  - "A closed value of each sort", `d : CaseSort S.Base → Term signature` with
    `∀ s, IsValue S s (d s)`: the hypothesis of the base's composition statements over a signature
    (`compositionLemmaA_at`, `compositionCongr_at`, `compositionUnits_at`, `compositionAssoc_at`,
    `caseArrow_idArrow_at`, in `CaseTyped.Composition`), of the quotient owner's identity statement
    (`arrowQuotientIdentityAt`, false at `0`, whose identity star is untyped under Z2), of
    `arrowQuotientNoInitial` (whose conclusion fails in M⁰, where `0` is initial), of
    `CoproductContexts.constArrowsApart_at` and of #562's `FibreComprehension.noConeDisjoint`,
    `admittedFibres` and `d1Test`. None applies at `emptyBaseSignature`. New statements: M⁰'s own
    statements (`CaseTyped.Empty.Category`, held by `zeroCategory`), `zeroStrictInitial` and
    `emptyFibrePullbacks`.
  - The base's targets at the generated types, all of whose sorts are inhabited: `copoints` (IC2,
    whose proof reads the closed points of every type), `typeMembers` (IC3, `∅` and `ε` against a
    closed point), `memberIffExhaustive` (IC6), `arrowMembersRcShaped` (D1-a: "the tests above need
    a closed value of A, which an empty sort lacks"), `equivCIffRel` (D1-b) and `copyLaw` (D4);
    `b18TestFamilies` and `arrowSequentTests` (`CaseTyped.Roles`), with `BasesInhabited` over a
    signature. Restricted to inhabited types; new statements at uninhabited ones: `zeroTypeEmpty`
    (IC3 at `0`: `⟦0⟧ = ∅`), `noTestOutOfEmpty` (the sequent's tests at an uninhabited input: none),
    `relaxedMemberIffExhaustive` (IC6 for RA arrows, in all cases). D1-a fails at uninhabited
    domains (ET's record, l. 91), and is not restated; nor are D4 and D1-b (what is not
    claimed, below).
- *Common ground instances.*
  - `ClosedSorted` and `InstanceSet` (`CaseTyped.Sorts`): a value for every sorted name, unused
    ones included. Kept, under the convention: `contextComparison`, `normalisedInstances`.
  - `SortOracle.ofData` (`CaseTyped.Grounding`) needs a value of every base sort: not available.
    `SortOracle.classical` exists at every signature, by choice, and a choice-free oracle for
    `emptyBaseSignature` exists, in a calibration module (`SortOracle.emptyBase`,
    `CaseTyped.EmptySortCalibration`), which no module may import. Kept, through those.
  - `SortOracle.closedSorted_sortedGrounding` (`CaseTyped.Grounding`), whose hypothesis is that
    every sort of the context is inhabited: kept, at normalised contexts, where Z2 gives the
    hypothesis.
  - F1's `pairDiagram_correct_iff_groundCorrect` (`CaseTyped.Grounding`): needs only Z2 and a sort
    oracle (`EmptySortCalibration.fixtureEmptyBaseOracle` checks it at `emptyBaseSignature`). Kept.
  - `exists_commonInstance` (`CaseTyped.ContextualSufficiencyFullProofs`), at `genSignature`,
    through `sortInhabited_gen`: no statement here uses it; restricted to inhabited types.
  - `SortOracle.principal_typing` (`CaseTyped.ChainExecutions`): its conclusion is for the variables
    of inhabited sorts, and Z2 keeps every occurring variable at one. Kept.
- *Exhaustive guards.*
  - `ExhaustiveAt` and `ExhaustiveFamily` (`CaseTyped.Constellations`, `CaseTyped.Patterns`):
    vacuous at an uninhabited input sort. Kept: "member iff exhaustive" holds there with both sides
    true (`relaxedMemberIffExhaustive`).
  - `RcShaped`, `RcAdmissible` and `CaseArrow` (`CaseTyped.Constellations`, `CaseTyped.Behaviours`):
    no R_c-shaped arrow out of or into an uninhabited sort (H3b's calibration
    `EmptyTypeCalibration.noCaseArrowEmptySource`), since coverage asks a star
    (`exists_occurs_of_rcShaped`) and Z2 a typed guard. Kept; R_c⁰ adds RA (S2) beside them.
  - `caseType`, `coPoints`, `basisPoints`, `arrowSequent` and `placedTestsC`: kept; at an
    uninhabited type `Bas_τ = ⟦τ⟧ = ∅` and every test is a co-point, new statements
    (`zeroTypeEmpty`, `noTestOutOfEmpty`, `strictness`).
- *Joint unification.* `IsJointRefinement`, `ProdTwice` (`CaseTyped.Execution`) and #562's
  `FibreComprehension.JointRel` and `pieces`, TS's joint split `σ × q`: no statement here uses them.
  The D1 re-test is stated by the universal property in M⁰, not by TS's pullback rule, whose nullary
  sum is supplied (ET's report, l. 369) and needs a new statement with E10 (the plan's item 6).
- *`HMGU`.* Used for existence only: `zeroExecutionsAt`, under `zeroCategory`, as
  `composite_exists_execution_at` gives it, with no sort oracle and no value. Kept. `HMGU` does not
  resolve the points above: an execution that exists need not be typed, exhaustive or a member, and
  under Ex⁰ a composite with an empty factor needs no unifier at all (`absorption`).
- *Execution and conservativity.* `IsSelectedExecution`, `SelectedCompositeExecution`,
  `selectedConservativeNonempty` and `selectedEmptyAbsorbs` (`CaseTyped.CutDischarge`), and
  `ConservativeVerdicts`, `ConservativeEquivC` and `ConservativeArrows`
  (`CaseTyped.GeneratedLift`): over any signature, no inhabitedness. Kept.
Five base statements already settle parts of these targets, in a calibration module that no
module may import: H3b's `EmptyTypeCalibration.caseTypeUninhabitedEmpty`,
`arrowSequentEmptyInputEqUniverse` and `noCaseArrowEmptySource` (for every signature and every
uninhabited sort), and `noCommonTestEmptyBlank` and `topPolarEmpty` (at every location), on which
the proofs of `strictness` and `noTestOutOfEmpty` would rest. Their lemmas are candidates to move to
a foundation owner, so that the proofs here can cite them.

**The D1 re-test, and what an identity type would need beyond it** (a further review the user
shared on 2026-12-04: "an empty type removes the immediate obstruction but does not establish
identity types"). `emptyFibrePullbacks` states pullback existence only: the diagonal
`2 → 2 × 2` has a pullback along every arrow of M⁰, with apex `0` along the points `(a, b)` and
`(b, a)`, and `ι₁ : 1 → 2` has chosen pullbacks along every arrow (`FibreComprehension.Admitted`),
with apex `0` along `ι₂`. It claims no identity type. **[to do], not targets:**
- *Stable formation of the diagonal family under reindexing*: for a display map `p : E → Γ`, its
  relative diagonal `E → E ×_Γ E`, formed in every context and preserved by reindexing along every
  `σ : Δ → Γ`, coherently with the chosen pullbacks. The definitions here can express its parts
  (`FibreComprehension.Admitted` for chosen pullbacks, `LocalisedStellar.CategoryData`'s cones,
  pullbacks and slices for the diagonal as a mediator, and equations of classes for the coherence);
  not stated.
- *Reflexivity*: a section of the reindexed diagonal family along the diagonal, natural in the
  context. Expressible the same way, as arrows and equations of classes in M⁰'s category data; not
  stated.
- *Eventually the eliminator*: for every family over the diagonal family and every section over
  reflexivity, a section of the family, stable under reindexing. Not expressible with these
  definitions: it needs chosen families over arbitrary contexts with their sections (terms) and
  substitution, a structure of families that neither this specification nor the base defines (#568's
  natural model has one family).

**Reading choices, where the sources leave room.**
- *The fragment*: ET's, single-leaf types over `0`, `1`, `+` and `×` (`ZeroSort`), at the fixed
  typing `arrowQuotientTyping A B`, the arrows at `{(0, []) : A, (1, []) : B}`.
- *Z1* is not stated: Z2 is built into `InT`. ET's and VET's results "under Z2 and under Z1" are
  stated under Z2.
- *Composites as parameters in the trilemma.* ET's obstruction holds "for every execution" (VET's
  report, l. 58: "Only the ≃_c-class of id_B∘∅, against the single test ∅, is used"), so the
  composite `E` of the closure principle is any constellation, not one execution's output; VET's
  proposition likewise takes the composites `id_B ∘ e` and `const_c ∘ e` as constellations with the
  stated properties.
- *GC's closure principle (B2)* (`ClosurePrinciple`): ET's report l. 224, "f ⊥ (K ⊎ g ⊎ T) ⟺
  (g∘f) ⊥ T", for every interface test `T` at the composite's location, with `P_sh` unchanged: the
  member `f`, relocated so that its output is the cut site `(2, [])`, against `K ⊎ g ⊎ T`
  (`closureTest`), `g` relocated so that its input is `(3, [])`, at the location of the cut
  (`closureLocation`), as the composite's relocations place them (`CompositeRelocations`).
- *"On the nose"* is the constellation itself for `∅` (`E = emptyConstellation signature`), and
  R00's `PlainSiteEquivalent` (`~ps`) for `[] ⊎ []`, as the base reads `~ps`.
- *The D1 re-test's points* are the constant arrows `[+i(x), −o(v)]`
  (`CoproductContexts.constArrow`), at `v = pair(a, b)` and `pair(b, a)`, `a = inl ⋆` and
  `b = inr ⋆`; `ι₁` and `ι₂` are the base's injections (`injArrow`), as #562's `d1Test` reads them;
  `2` is `1 + 1`.
- *Fibre `0`* is a pullback whose apex is the type `0` itself.

**What is not claimed.**
- No resolution of the closure principle at `0`. The realisations of the trilemma's pairs need
  Resolution B (the concealing pole), A (GC's `Ex_sl` with freezing, frozen pads exempt from
  sorting, vh l. 205, and `≃_in`) or C (GC's dead constellation), none of which is defined: those
  items are left to the user (the plan's A16, l. 157, and Q2, ll. 818–819, whose recommendation is
  to formalise the trilemma and VET's proposition first, as here). ET's E8 (d) (GC's (Q) under
  `Ex⁰_sl`) and E7's `≃_in` results beyond item 1 need `Ex_sl`, P1b's, and are not stated.
- Not `M⁰ ≃ FinSet`, TS's pullback rule with zero pieces, or TS's Theorem 4 at M⁰ (the plan's item
  6); not DT's D4, GC's C3 or D1-b on the overlap (ET's conservativity names them; their statements
  are the base's, about the base's own executions); not ⅋-stages (ET's open problem 3).
- No closure of D1, P2 or C3; nothing about HoTT, identity types or univalence: the D1 re-test is
  pullback existence in M⁰, and what an identity type would need is the [to do] list above.
- Nothing about Z1, or about R00 cut sites, where Ex⁰ freezes as R00 does.

**Choice.** No `Classical.choice` in `zeroLocation`, `closureLocation` and the statements
`contextComparison`, `normalisedInstances`, `zeroTypeEmpty`, `noTestOutOfEmpty`,
`relaxedMemberIffExhaustive`, `homSets` and `strictness`. `closureTest` and `ClosurePrinciple`
relocate (`SiteRelocation.relocate`), and the other statements mention a relocation, an execution
(through `LinkDiagram.outputStar`) or M⁰'s category data (through `ZeroRep.comp`), which use it.

**Ledger** (plan §4). Scope: empty. Targets (generated, lean target until their proofs):
`conservativity` (G2.FinSet: "M_c^gen ≃ FinSet_{≠∅} is unchanged", ET's record l. 88; proved);
`contextComparison`, `normalisedInstances` and `zeroTypeEmpty` (G2.T0; proved);
`noTestOutOfEmpty`, `relaxedMemberIffExhaustive` and `homSets` (G2.notest; proved);
`strictness` (G2.strict; proved) and `zeroStrictInitial` (G2.strict);
`concealedIsSelected`, `absorption` and `zeroCategory` (G2.absorb); `trilemmaAtEmpty`,
`trilemmaPassingArrows` and `blankPairMeetsAll` (G2.trilemma; proved);
`emptyFibrePullbacks` (G2.FinSet, E10). Each row's `given` is the supplied items its statement
reads. Support (lean target): `zeroLocation` (G2.notest), `closureLocation`, `closureTest` and
`ClosurePrinciple` (G2.trilemma). Supplied here: nothing.

**Imports.** `CaseTyped.Empty.Category` (M⁰), and through it `CaseTyped.Empty.Regime`,
`CaseTyped.CutDischarge` and `CaseTyped.ArrowQuotient`; `CaseTyped.GeneratedLift`, for the lift of
the generated types and the base's three shapes of conservativity; `CaseTyped.FibreComprehension`,
for `FibreComprehension.Admitted`, and through it the constant arrows
(`CoproductContexts.constArrow`), the injections (`injArrow`), `CaseTyped.Grounding` (`restrictCtx`,
`starVars`) and `LocalisedStellar.CategoryData`. No calibration module, and not
`CaseTyped.InputEquality`, which no statement here reads.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## Support: the locations, and GC's closure principle -/

/-- **The location of `⊢ A^⊥, B` at the fixed typing**, `{(0, []) : A, (1, []) : B}` (support;
ledger G2.notest). No choice. -/
abbrev zeroLocation (A B : ZeroSort) : Location emptyBaseSignature :=
  arrowLocation (arrowQuotientTyping A B) 0 1

/-- **The location of the cut of `f : A → B` against `g : B → C`** (support; ledger G2.trilemma;
VET report l. 51, "the cut union at {p : 0, c, d : B, q : B}"): the composite's location
`{(0, []) : A, (1, []) : C}`, with the cut sites `(2, [])` and `(3, [])`, both of sort `B`, as the
composite's relocations place them. No choice. -/
def closureLocation (A B C : ZeroSort) : Location emptyBaseSignature :=
  (zeroLocation A C).union ((Location.single (rootSite 2) B).union (Location.single (rootSite 3) B))

/-- **The test `K ⊎ g ⊎ T` of GC's closure principle** (support; ledger G2.trilemma; ET report
§1.4, R7, l. 224; VET report l. 48, "R00's wiring K = [+c(z), −d(z)]"): R00's wire of the cut at
the atom `1`, from `(2, [])` to `(3, [])`, beside `g`, relocated by `ρ₁` so that its input is
`(3, [])`, and the interface test `T`. -/
noncomputable def closureTest (ρ₁ : SiteRelocation) (g T : RawConstellation signature) :
    RawConstellation signature :=
  ((ofPairs (LocalisedStellar.cutWirePairs (.negAtom 1) (2, []) (3, []))).disjointUnion
    (ρ₁.relocate g)).disjointUnion T

/-- **GC's closure principle (B2) at `(f, g)`, for the composite `E`, with the pole unchanged**
(support, a statement's shape; ledger G2.trilemma; ET report §1.4, R7, l. 224: "for members
f : A → B and g : B → C, and every typed test T at the composite's interface,
f ⊥ (K ⊎ g ⊎ T) ⟺ (g∘f) ⊥ T"): for every interface test `T` at `⊢ A^⊥, C`, `f`, relocated by `ρ₀`
so that its output is `(2, [])`, passes `K ⊎ g ⊎ T` (`closureTest`) under `P_sh` at the cut's
location exactly when `E` passes `T` at `⊢ A^⊥, C`. `E` stands for `g ∘ f`, from any execution. -/
def ClosurePrinciple (A B C : ZeroSort) (ρ₀ ρ₁ : SiteRelocation)
    (f g E : RawConstellation signature) : Prop :=
  ∀ T, TestUniverse (zeroLocation A C) T →
    (PSh (closureLocation A B C) (ρ₀.relocate f) (closureTest ρ₁ g T) ↔
      PSh (zeroLocation A C) E T)

/-! ## 0. Conservativity, and the empty-sort convention -/

/-- **The statement: on the overlap with the base, R_c⁰ changes nothing** (target, proved in
`CaseTyped.Empty.Conservativity`: `conservativity_holds`; ledger G2.FinSet,
given S0.*, S1.wire, S2.zero, S2.RA and S2.Ex0; ET record ll. 85–93, "Unchanged: verdicts and ≃_c;
M⁰ restricted to 0-free types is M_c^gen, and restricted to inhabited types it is equivalent to it
(VET)"; ET report §1.7, R13, ll. 322–341; VET report §1.6, ll. 265–280, its repair l. 279;
the plan, l. 650):
1. *verdicts, `≃_c`, members and case-defined arrows on the `0`-free types*: the base's three
   shapes of conservativity hold at `emptyBaseSignature` (`ConservativeVerdicts`,
   `ConservativeEquivC`, `ConservativeArrows`), so adding `0` changes no pair verdict, no `≃_c` and
   no member or case-defined arrow at the generated types and R00 sites;
2. *M⁰ on the `0`-free types is M_c^gen*: between lifted generated types, the arrows of M⁰ are
   exactly the case-defined arrows of `genSignature` (RA adds `∅`, which is no member there), with
   the same `≃_c`;
3. *on inhabited types, M⁰'s identities and composition are R_c⁺'s*: the identity is
   `[+i(x), −o(x)]`, and for case-defined arrows the composites under Ex⁰ are the composites under
   freezing (`CompositeExecution`), both factors having a star.
Equivalence with M_c^gen on the inhabited types, which have isomorphic copies such as `1 + 0 ≅ 1`
(VET's repair), is not stated: it is the plan's item 6. -/
def conservativity : Prop :=
  (ConservativeVerdicts emptyBaseSignature ∧ ConservativeEquivC emptyBaseSignature ∧
    ConservativeArrows emptyBaseSignature) ∧
  (∀ (A B : CaseSort genSignature.Base) (f : RawConstellation signature),
      ZeroArrow (liftGenSort emptyBaseSignature A) (liftGenSort emptyBaseSignature B) f ↔
        CaseArrow (arrowTyping A B) 0 1 f) ∧
  (∀ (A B : CaseSort genSignature.Base) (f g : RawConstellation signature),
      EquivC (zeroLocation (liftGenSort emptyBaseSignature A) (liftGenSort emptyBaseSignature B))
          f g ↔
        EquivC (arrowLocation (arrowTyping A B) 0 1) f g) ∧
  (∀ A : ZeroSort, inhabited A = true → zeroId A = Fixtures.idArrow) ∧
  ∀ (A B C : ZeroSort) (f g E : RawConstellation signature),
    CaseArrow (arrowQuotientTyping A B) 0 1 f → CaseArrow (arrowQuotientTyping B C) 0 1 g →
      (SelectedCompositeExecution 1 f g E ↔ CompositeExecution 1 f g E)

/-- **The statement: the comparison under inhabited contexts** (target, proved in
`CaseTyped.Empty.ConventionProofs`: `contextComparison_holds`; ledger G2.T0, given S0.* and S2.zero;
the plan, l. 277, "a normalised context convention with a proved comparison under inhabited
contexts"; the review of #480, §3, through `CaseTyped.EmptySortCalibration`): over every sort
signature, for a sort context `Γ` all of whose sorts are inhabited and a term `t` whose variables
are variables of the star `s`, the instance set of `t` under `Γ` is its instance set under `Γ`
normalised to `s` (`restrictCtx Γ s`). So, under inhabited contexts, the convention changes no
instance set. The premise cannot be dropped (`CaseTyped.Empty.ContextCalibration`,
`contextComparisonNeedsInhabited`). -/
def contextComparison : Prop :=
  ∀ (S : SortSignature) (Γ : SortCtx S) (s : RawStar signature) (t v : Term signature),
    (∀ x τ, Γ x = some τ → SortInhabited S τ) → (∀ x, t.HasVar x → x ∈ starVars s) →
      (InstanceSet S Γ t v ↔ InstanceSet S (restrictCtx Γ s) t v)

/-- **The statement: under the convention, every term of a typed star has a closed instance**
(target, proved in `CaseTyped.Empty.ConventionProofs`: `normalisedInstances_holds`; ledger G2.T0,
given S0.* and S2.zero; ET report §1.1, Lemma 0, ll. 98–102: "Under Z2, for
every type built from 0, 1, + and ×: T_τ = ∅ iff V_τ = ∅; Lemma A (i)–(iii) hold", for Lemma A (i)):
over every sort signature, with no `BasesInhabited`, for a star `s` typed at a location `L` by a
context `Γ`, the normalised context `restrictCtx Γ s` has a closed sorted substitution, and every
payload of `s` at a case-typed site of sort `τ` has a closed instance, a value of `τ`, under it.
Under the whole context `Γ` the second fails when `Γ` sorts an unused name by an uninhabited sort
(`CaseTyped.EmptySortCalibration`, `instanceSet_ctxBad_empty`). -/
def normalisedInstances : Prop :=
  ∀ (S : SortSignature) (L : Location S) (Γ : SortCtx S) (s : RawStar signature),
    (∀ i, RayTyped S L Γ (s.2 i)) →
      (∃ θ, ClosedSorted S (restrictCtx Γ s) θ) ∧
      ∀ (i : Fin s.1) (b : Bool) (ℓ : StableSite) (t : Term signature) (τ : CaseSort S.Base),
        s.2 i = LocalisedStellar.siteRay b ℓ t → L.sortAt ℓ = some τ →
          ∃ v, IsValue S τ v ∧ InstanceSet S (restrictCtx Γ s) t v

/-! ## 2. E6, with `T_0 = ∅` -/

/-- **The statement: `T_0 = ∅ = Bas_0^⊥⊥`** (target, proved in `CaseTyped.Empty.HomSetProofs`:
`zeroTypeEmpty_holds`; ledger G2.T0, given S0.* and S2.zero; ET record l. 97, "T_0 = ∅ = Bas_0^⊥⊥";
ET report §1.1, Lemma 0, ll. 98–103: "T_τ = ∅ iff V_τ = ∅"; tfsorts `inhabited`, ll. 86–87): for
every type `τ` of R_c⁰,
1. `inhabited` decides `SortInhabited`;
2. `T_τ` is nonempty under some sort context iff `τ` is inhabited (with Z2, built into `InT`);
3. at an uninhabited `τ` and every site, the basis `Bas_τ` and the type `⟦τ⟧ = Bas_τ^⊥⊥` have no
   member. -/
def zeroTypeEmpty : Prop :=
  (∀ τ : ZeroSort, inhabited τ = true ↔ SortInhabited emptyBaseSignature τ) ∧
  (∀ τ : ZeroSort, (∃ (Γ : SortCtx emptyBaseSignature) (t : Term signature),
      InT emptyBaseSignature Γ τ t) ↔ inhabited τ = true) ∧
  ∀ (τ : ZeroSort) (ℓ : StableSite), inhabited τ = false →
    ∀ Φ : RawConstellation signature, ¬ basisPoints emptyBaseSignature τ ℓ Φ ∧ ¬ caseType τ ℓ Φ

/-- **The statement: at an uninhabited domain the sequent has no test, and the only RA arrow is
`∅`** (target, proved in `CaseTyped.Empty.HomSetProofs`: `noTestOutOfEmpty_holds`; ledger
G2.notest, given S0.*, S2.zero and S2.RA; ET record l. 31: "At an uninhabited domain the sequent
has no test. Bas_0^⊥⊥ = ∅, so ⊢ 0^⊥, B has no test, and every located universe constellation is a
member, ∅ among them. The only RA arrow is ∅"; ET report §1.2, R1 (a) and (c), ll. 113, 118; VET
report §1.3 (b), ll. 193–202):
1. at an uninhabited `A`, `⊢ A^⊥, B` has no test; its members are the members' universe at its
   location, typed with finite support; and `∅` is an arrow of M⁰;
2. if `A` or `B` is uninhabited, the only RA constellation at `⊢ A^⊥, B` is `∅`. -/
def noTestOutOfEmpty : Prop :=
  (∀ A B : ZeroSort, inhabited A = false →
    (∀ T, ¬ placedTestsC (arrowQuotientTyping A B) (arrowPlacement 0 1) T) ∧
    (∀ f, arrowSequent (arrowQuotientTyping A B) 0 1 f ↔ MemberUniverse (zeroLocation A B) f) ∧
    ZeroArrow A B (emptyConstellation signature)) ∧
  ∀ A B : ZeroSort, (inhabited A = false ∨ inhabited B = false) →
    ∀ f : RawConstellation signature,
      RelaxedAdmissible (arrowQuotientTyping A B) (arrowPlacement 0 1) f ↔ ∀ k, f k = none

/-- **The statement: an RA arrow is a member iff it is exhaustive, in all cases** (target, proved
in `CaseTyped.Empty.HomSetProofs`: `relaxedMemberIffExhaustive_holds`; ledger G2.notest, given S0.*,
S2.zero and S2.RA; ET record l. 32: "An RA arrow is a member iff it is
exhaustive holds in all cases"; ET report §1.2, R1 (c), ll. 116–119; VET report §1.3 (b),
ll. 196–201): for all types `A` and `B` of R_c⁰ and every RA constellation `f` at `⊢ A^⊥, B`, `f` is
a member exactly when it is exhaustive at its input. At an uninhabited `A` both hold; at an
inhabited `A`, `∅` is neither. It is IC6 (`memberIffExhaustive`) for RA arrows, at every type of
R_c⁰. -/
def relaxedMemberIffExhaustive : Prop :=
  ∀ (A B : ZeroSort) (f : RawConstellation signature),
    RelaxedAdmissible (arrowQuotientTyping A B) (arrowPlacement 0 1) f →
      (arrowSequent (arrowQuotientTyping A B) 0 1 f ↔
        ExhaustiveAt emptyBaseSignature (zeroLocation A B) (rootSite 0) A f)

/-- **The statement: M⁰'s hom-sets** (target, proved in `CaseTyped.Empty.HomSetProofs`:
`homSets_holds`; ledger G2.notest, given S0.*, S2.zero and S2.RA; ET record ll. 35–38:
"M⁰(A, B) := RA members / ≃_c are: M_c^gen(A, B) for inhabited A; {[∅]} for uninhabited A; empty
for inhabited A and uninhabited B"; ET report §1.2, R1 (d), ll. 120–123, and §1.3, R2, l. 143,
"M⁰(A, B) is a singleton, on the nose"):
1. at an inhabited `A`, the arrows `A → B` of M⁰ are the case-defined arrows of R_c⁺ at the same
   types;
2. at an uninhabited `A`, the one arrow `A → B` is `∅`, on the nose;
3. at an inhabited `A` and an uninhabited `B`, there is none. -/
def homSets : Prop :=
  (∀ A B : ZeroSort, inhabited A = true →
    ∀ f, ZeroArrow A B f ↔ CaseArrow (arrowQuotientTyping A B) 0 1 f) ∧
  (∀ A B : ZeroSort, inhabited A = false → ∀ f, ZeroArrow A B f ↔ ∀ k, f k = none) ∧
  ∀ A B : ZeroSort, inhabited A = true → inhabited B = false → ∀ f, ¬ ZeroArrow A B f

/-! ## 3. E9, strictness -/

/-- **The statement: arrows into an uninhabited type come only from uninhabited types** (target,
proved in `CaseTyped.Empty.HomSetProofs`: `strictness_holds`; ledger G2.strict, given S0.* and
S2.zero; ET record ll. 72–75: "For inhabited A and uninhabited B, ⊢ A^⊥, B has no member, under Z2
and under Z1. B has no point, so ∅ and [] are both co-points. A blank star adds exactly one class,
so nothing passes both [−p(a)] ⊎ ∅ and [−p(a)] ⊎ []"; ET report §1.5, R8, ll. 262–267; VET report
§1.4, ll. 233–240): at an inhabited `A` and an uninhabited `B`,
`⊢ A^⊥, B` has no member of any shape, RA or not. Under Z2 only: Z1 is not the regime here. With
`homSets` and `zeroStrictInitial`, the arrows into `0` come only from uninhabited types, and those
are `≅ 0`. -/
def strictness : Prop :=
  ∀ A B : ZeroSort, inhabited A = true → inhabited B = false →
    ∀ f : RawConstellation signature, ¬ arrowSequent (arrowQuotientTyping A B) 0 1 f

/-! ## 4. Ex⁰, absorption on the nose, and `0` as a strict initial object -/

/-- **The statement: at a cut whose sites are case-typed, Ex⁰ is H3c's selected execution** (target;
ledger G2.absorb, given S0.*, S1.wire and S2.Ex0; ET report §1.4, R6, l. 181; H3c's selection,
`CaseTyped.CutDischarge`): over every sort signature, at the cut of an atom `b` with a sort, from
`(2, [])` to `(3, [])`, every case-typed cut site is a cut site and conversely, so the executions
under Ex⁰ (`ConcealedWiredCutExecution`) are the selected executions of the cut union; and so the
composites of M⁰ (`SelectedCompositeExecution 1`) are Ex⁰'s, at every typing with a sort at the atom
`1`. Not proved here. -/
def concealedIsSelected : Prop :=
  (∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (b : Nat) (B : CaseSort S.Base),
    κ b = some B → ∀ f g E : RawConstellation signature,
      ConcealedWiredCutExecution κ (.negAtom b) (2, []) (3, []) f g E ↔
        IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (cutUnion (.negAtom b) (2, []) (3, []) f g) E) ∧
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (B : CaseSort S.Base),
    κ 1 = some B → ∀ f g E : RawConstellation signature,
      SelectedCompositeExecution 1 f g E ↔ ∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ ∧
        ConcealedWiredCutExecution κ (.negAtom 1) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E

/-- **The statement: absorption on the nose, with the empty wiring immaterial under Ex⁰** (target;
ledger G2.absorb, given S0.*, S1.wire, S2.zero, S2.RA, S2.Ex0 and S2.wire0; ET record l. 55:
"Absorption, on the nose: h ∘⁰ ∅ = ∅ and ∅ ∘⁰ e = ∅"; l. 34: "id_0 = ∅ is a two-sided identity on
the nose under Ex⁰. Under freezing it is one only with the empty wiring"; ET report §1.4, R6 (b),
ll. 200–203, and §1.2, R1 (e), ll. 130–133; VET report §1.2 (c), ll. 155–159):
1. *absorption*: for RA constellations `e : A → B` and `h : B → C`, one of them `∅`, the one
   composite under Ex⁰ is `∅` itself;
2. *the empty wiring is immaterial under Ex⁰*: at an uninhabited cut type `B`, for RA `e` and `h`,
   at every relocations of a composite, the executions under Ex⁰ through R00's wire and through
   the empty wiring (S4) are both exactly `∅`;
3. *the empty wiring under freezing*: the cut of `∅` against `∅` through the empty wiring has one
   execution under freezing, `∅`, so `id_0 = ∅` is an identity there; through R00's wire it is not
   (H3b's bare wire, `EmptyTypeCalibration.bareWireExecutionNonempty`, a calibration).
Not proved here. -/
def absorption : Prop :=
  (∀ (A B C : ZeroSort) (e h : RawConstellation signature),
    RelaxedAdmissible (arrowQuotientTyping A B) (arrowPlacement 0 1) e →
    RelaxedAdmissible (arrowQuotientTyping B C) (arrowPlacement 0 1) h →
    ((∀ k, e k = none) ∨ ∀ k, h k = none) →
      ∀ E, SelectedCompositeExecution 1 e h E ↔ E = emptyConstellation signature) ∧
  (∀ (A B C : ZeroSort) (e h : RawConstellation signature), inhabited B = false →
    RelaxedAdmissible (arrowQuotientTyping A B) (arrowPlacement 0 1) e →
    RelaxedAdmissible (arrowQuotientTyping B C) (arrowPlacement 0 1) h →
      ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∀ E,
        (IsSelectedExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
            (compositeUnion 1 ρ₀ ρ₁ e h) E ↔ E = emptyConstellation signature) ∧
        (IsSelectedExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
            (emptyWiringUnion (ρ₀.relocate e) (ρ₁.relocate h)) E ↔
          E = emptyConstellation signature)) ∧
  ∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature),
    IsExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
        (emptyWiringUnion (ρ₀.relocate (emptyConstellation signature))
          (ρ₁.relocate (emptyConstellation signature))) E ↔
      E = emptyConstellation signature

/-- **The statement: M⁰ is a category under Ex⁰** (target; ledger G2.absorb, given S0.*, S1.wire,
S2.zero, S2.RA, S2.Ex0 and L.hMGU; ET record l. 56, "M⁰ is a category, with 0 strict initial"; ET
report §1.4, R6 (c), ll. 207–214; VET report §1.2 (d), ll. 161–169): the statements that M⁰'s
category data reads hold: the identity is an arrow of M⁰ at every type, every composite under Ex⁰
of two arrows is one, with the composite relation, `≃_c` is a congruence, the identity is a unit
and composition is associative, up to `≃_c`; composites exist with principal unifiers (`HMGU`,
which enters this clause only); and the classes' unit and associativity equations follow, at every
proof of the statements that they read. Not proved here. -/
def zeroCategory : Prop :=
  zeroIdentityAt ∧ zeroLemmaAAt ∧ zeroCongrAt ∧ zeroUnitsAt ∧ zeroAssocAt ∧
    (HMGU → zeroExecutionsAt) ∧
    ∀ (hι : zeroIdentityAt) (hex : zeroExecutionsAt) (hA : zeroLemmaAAt) (hc : zeroCongrAt),
      zeroClassLawsAt hι hex hA hc

/-- **The statement: `0` is a strict initial object of M⁰** (target; ledger G2.strict, given S0.*,
S1.wire, S2.zero, S2.RA, S2.Ex0 and L.hMGU; ET record l. 56, "M⁰ is a category, with 0 strict
initial", and l. 75, "arrows into 0 come only from uninhabited types, and those are ≅ 0"; ET report
§1.3, R2, l. 143, and §1.5, R8, l. 267: "Then A ≅ 0: ∅ goes both ways, and ∅∘⁰∅ = ∅ = id"; VET
report l. 168): in M⁰'s category data, at every proof of its hypotheses, there is exactly one arrow
from `0` to each type, and every arrow into `0` is an isomorphism. Not proved here. -/
def zeroStrictInitial : Prop :=
  ∀ (hι : zeroIdentityAt) (hex : zeroExecutionsAt) (hA : zeroLemmaAAt) (hc : zeroCongrAt)
    (hl : zeroClassLawsAt hι hex hA hc),
    (∀ B : ZeroSort, ∃ f : (zeroCategoryOf hι hex hA hc hl).Hom zero B,
      ∀ f' : (zeroCategoryOf hι hex hA hc hl).Hom zero B, f' = f) ∧
    ∀ (A : ZeroSort) (f : (zeroCategoryOf hι hex hA hc hl).Hom A zero),
      (zeroCategoryOf hι hex hA hc hl).IsIso f

/-! ## 5. The trilemma, and VET's proposition -/

/-- **The statement: the trilemma at `∅`, ET's obstruction R7** (target, proved in
`CaseTyped.Empty.TrilemmaProofs`: `trilemmaAtEmpty_holds`; ledger G2.trilemma, given S0.*, S1.wire
and S2.zero; ET record ll. 58–65: "Keep P_sh on cut unions. Take f = ∅ : 0 → B with B
inhabited, g = id_B, and the empty test T = ∅. The cut union K ⊎ id_B is one tree component with one
shadow, so it passes. GC's closure principle (B2) then forces (id_B ∘ ∅) ⊥ ∅. Under the identity law
id_B ∘ ∅ ≃_c ∅, that says ∅ ⊥ ∅, which fails: there is no class. So these three cannot all hold:
E8's identity law at ∅, even only up to ≃_c; a located arrow out of 0; (B2) with the pole
unchanged"; ET report §1.4, R7 (a), ll. 225–230; VET report §1.1 (a), ll. 45–63,
"Execution-independent"): for every inhabited `B` and every relocations of a composite,
1. `∅`, as the member, passes `K ⊎ id_B` (with the empty test) under `P_sh` at the cut's location;
2. `∅` fails the empty test at `⊢ 0^⊥, B`;
3. so no constellation `E`, standing for `id_B ∘ ∅` under any execution, is both `≃_c` to `∅` (the
   identity law at the located arrow `∅`) and the composite of GC's closure principle at
   `(∅, id_B)` with the pole unchanged. -/
def trilemmaAtEmpty : Prop :=
  ∀ B : ZeroSort, inhabited B = true → ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
    PSh (closureLocation zero B B) (ρ₀.relocate (emptyConstellation signature))
        (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) ∧
      ¬ PSh (zeroLocation zero B) (emptyConstellation signature) (emptyConstellation signature) ∧
      ∀ E : RawConstellation signature,
        ¬ (EquivC (zeroLocation zero B) E (emptyConstellation signature) ∧
          ClosurePrinciple zero B B ρ₀ ρ₁ (emptyConstellation signature) Fixtures.idArrow E)

/-- **The statement: VET's proposition, the trilemma for every located arrow out of `0` that passes
some test** (target, proved in `CaseTyped.Empty.TrilemmaPassingProofs`:
`trilemmaPassingArrows_holds`; ledger G2.trilemma, given S0.*, S1.syntax, S1.wire and S2.zero;
VET record ll. 42–51: "Let B be inhabited, and let e be a located typed member of ⊢ 0^⊥, B.
Assume: id_B ∘ e ≃_c e and const_a ∘ e ≃_c const_b ∘ e …; (B2) at e, for id_B and for the two
constants B → 2, with P_sh unchanged. Then e fails every test"; VET report §1.1 (c), ll. 115–131,
the hand proof in three cases; ET record l. 70): for every inhabited `B`, every member `e` of
`⊢ 0^⊥, B` (located and typed, with finite support), every relocations of a composite, and
constellations `Eid`, `Ea` and `Eb` standing for `id_B ∘ e`, `const_a ∘ e` and `const_b ∘ e` under
any execution, `a = inl ⋆` and `b = inr ⋆` in `2 = 1 + 1`: if `Eid ≃_c e` and `Ea ≃_c Eb`, and
GC's closure principle holds at `(e, id_B)`, `(e, const_a)` and `(e, const_b)` for those composites
with the pole unchanged, then `e` fails every interface test at `⊢ 0^⊥, B`. So the three
requirements fail together at every located arrow out of `0` that passes some test. -/
def trilemmaPassingArrows : Prop :=
  ∀ B : ZeroSort, inhabited B = true → ∀ e : RawConstellation signature,
    arrowSequent (arrowQuotientTyping zero B) 0 1 e →
    ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
    ∀ Eid Ea Eb : RawConstellation signature,
      EquivC (zeroLocation zero B) Eid e →
      EquivC (zeroLocation zero (.sum .one .one)) Ea Eb →
      ClosurePrinciple zero B B ρ₀ ρ₁ e Fixtures.idArrow Eid →
      ClosurePrinciple zero B (.sum .one .one) ρ₀ ρ₁ e
        (CoproductContexts.constArrow (inlTerm unitTerm)) Ea →
      ClosurePrinciple zero B (.sum .one .one) ρ₀ ρ₁ e
        (CoproductContexts.constArrow (inrTerm unitTerm)) Eb →
      ∀ T, TestUniverse (zeroLocation zero B) T → ¬ PSh (zeroLocation zero B) e T

/-- **The statement: `[] ⊎ []` meets all three requirements, and fails every observation** (target,
proved in `CaseTyped.Empty.BlankPairProofs`: `blankPairMeetsAll_holds`; ledger G2.trilemma, given
S0.*, S1.wire, S2.zero, S2.RA and S2.Ex0; VET record ll. 37–40: "ET's open
problem 1 is refuted as stated. Take e = [] ⊎ [], two blank stars. It is a member out of 0 … E8
holds on the nose, under Ex⁰: h ∘ e = e … (B2) holds under the unchanged pole. Both sides contain
the two blank stars, so both always fail"; l. 56, corner D: "It is neither RA nor material"; VET
report §1.1 (c), ll. 94–113; ET record l. 70, "ET's hypothesis, for every located arrow, is
refuted"): for every inhabited `B`,
1. `[] ⊎ []` (`blanks 2`) is a member of `⊢ 0^⊥, B`, and not RA;
2. it fails every interface test at `⊢ 0^⊥, B`;
3. for every R_c-shaped `h : B → C`, at every relocation of a composite, every execution of the cut
   of `[] ⊎ []` against `h` under Ex⁰ is `[] ⊎ []` up to plain-site equivalence (`~ps`), and GC's
   closure principle holds at `([] ⊎ [], h)` for it, with the pole unchanged.
So ET's broader hypothesis, the trilemma for every located arrow out of `0`, is false; the trilemma
stands for `∅` (`trilemmaAtEmpty`) and for the located arrows that pass some test
(`trilemmaPassingArrows`). -/
def blankPairMeetsAll : Prop :=
  ∀ B : ZeroSort, inhabited B = true →
    (arrowSequent (arrowQuotientTyping zero B) 0 1 (blanks 2) ∧
      ¬ RelaxedAdmissible (arrowQuotientTyping zero B) (arrowPlacement 0 1) (blanks 2)) ∧
    (∀ T, TestUniverse (zeroLocation zero B) T → ¬ PSh (zeroLocation zero B) (blanks 2) T) ∧
    ∀ (C : ZeroSort) (h : RawConstellation signature),
      RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) h →
      ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∀ E, IsSelectedExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
          (compositeUnion 1 ρ₀ ρ₁ (blanks 2) h) E →
        LocalisedStellar.PlainSiteEquivalent E (blanks 2) ∧
          ClosurePrinciple zero B C ρ₀ ρ₁ (blanks 2) h E

/-! ## 6. The D1 re-test, from E10, depending on the composition chosen -/

/-- **The statement: in M⁰, the diagonal of `2` has its pullbacks, with fibre `0` off the diagonal,
and #562's `d1Test` family is admitted** (target; ledger G2.FinSet, given S0.*, S1.syntax,
S1.wire, S2.zero, S2.RA, S2.Ex0 and L.hMGU; ET record ll. 78–79: "TS's pullback rule with no piece
gives P = 0, with empty legs. TS's Theorems 3 (pullbacks) and 4 (comprehension) extend to M⁰, with
0 among the contexts and strict reindexing"; ET report §1.6, R9, ll. 273–281; VET report §1.5,
ll. 242–263; Review C, shared on 2026-12-04: "Investigate empty contexts and fibres, then test
comprehension again"; #568's review, l. 116 of its record: "distinct-point identity requires an
empty fibre"; #562's `FibreComprehension.d1Test`, which this re-tests in M⁰). **It depends on the
composition chosen**: it is stated for M⁰ under Ex⁰, the extension's own composition; under
Resolution A's composition (GC's `Ex_sl` with freezing), not defined here, it would have to be
stated again. `2 = 1 + 1`, `a = inl ⋆` and `b = inr ⋆`.
1. *The arrows*: the diagonal `[+i(x), −o(pair(x, x))] : 2 → 2 × 2`, the points
   `pair(a, b), pair(b, a) : 1 → 2 × 2` and the injections `ι₁, ι₂ : 1 → 2` are arrows of M⁰.
2. *In M⁰'s category data, at every proof of its hypotheses*:
   - the diagonal is carrable: it has a pullback along every arrow into `2 × 2`, relative to every
     object;
   - along the points `(a, b)` and `(b, a)` it has a pullback whose apex is `0`: fibre `0` off the
     diagonal;
   - `ι₁ : 1 → 2`, #562's `d1Test` family, is admitted (`FibreComprehension.Admitted`: a chosen
     pullback along every arrow), and its pullback along `ι₂` has apex `0`.
Pullback existence only: no identity type is claimed (the module docstring's [to do] list). Not
proved here. -/
def emptyFibrePullbacks : Prop :=
  (ZeroArrow (.sum .one .one) (.prod (.sum .one .one) (.sum .one .one))
      (diagStar (rootSite 0) (rootSite 1)) ∧
    ZeroArrow .one (.prod (.sum .one .one) (.sum .one .one))
      (CoproductContexts.constArrow (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))) ∧
    ZeroArrow .one (.prod (.sum .one .one) (.sum .one .one))
      (CoproductContexts.constArrow (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
    ZeroArrow .one (.sum .one .one) (injArrow false) ∧
    ZeroArrow .one (.sum .one .one) (injArrow true)) ∧
  ∀ (hι : zeroIdentityAt) (hex : zeroExecutionsAt) (hA : zeroLemmaAAt) (hc : zeroCongrAt)
    (hl : zeroClassLawsAt hι hex hA hc)
    (hd : ZeroArrow (.sum .one .one) (.prod (.sum .one .one) (.sum .one .one))
      (diagStar (rootSite 0) (rootSite 1)))
    (hab : ZeroArrow .one (.prod (.sum .one .one) (.sum .one .one))
      (CoproductContexts.constArrow (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))))
    (hba : ZeroArrow .one (.prod (.sum .one .one) (.sum .one .one))
      (CoproductContexts.constArrow (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))))
    (h₁ : ZeroArrow .one (.sum .one .one) (injArrow false))
    (h₂ : ZeroArrow .one (.sum .one .one) (injArrow true)),
    (zeroCategoryOf hι hex hA hc hl).Carrable (fun _ => True) (ZeroHom.ofRep ⟨_, hd⟩) ∧
    (∃ c : (zeroCategoryOf hι hex hA hc hl).Cone (ZeroHom.ofRep ⟨_, hd⟩)
        (ZeroHom.ofRep ⟨_, hab⟩) zero,
      (zeroCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c) ∧
    (∃ c : (zeroCategoryOf hι hex hA hc hl).Cone (ZeroHom.ofRep ⟨_, hd⟩)
        (ZeroHom.ofRep ⟨_, hba⟩) zero,
      (zeroCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c) ∧
    Nonempty (FibreComprehension.Admitted (zeroCategoryOf hι hex hA hc hl)
      (ZeroHom.ofRep ⟨_, h₁⟩)) ∧
    ∃ c : (zeroCategoryOf hι hex hA hc hl).Cone (ZeroHom.ofRep ⟨_, h₁⟩)
        (ZeroHom.ofRep ⟨_, h₂⟩) zero,
      (zeroCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c

end TranscendentalSyntax.MLL.CaseTyped.Empty
