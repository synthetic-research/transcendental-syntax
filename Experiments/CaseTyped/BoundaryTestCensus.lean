import Experiments.CaseTyped.ConstantSplitCensus

/-!
# R_c⁺: the constant and its split against a test with both boundary polarities, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states the step that the review of #557 (review
6177802951), items 3 and 4, sets: the census of #546's constant `x ↦ v : 2 → T`
(`CoproductContexts.constArrow v`, `[+i(x), −o(v)]`) and its ground split (#557's `splitArrow v`,
`[+i(inl ⋆), −o(v)] + [+i(inr ⋆), −o(v)]`) against a test that supplies both boundary polarities,
the two separate unary stars `P = [−i(inl ⋆)] + [+o(v)]`, under B1.5's own execution and
observations (#557's carrier: the library's ray-injective execution of ES2022 Def 2.27 and
`TranscendentalSyntax.Orthogonality`'s `⊥1`, `⊥fin` and `⊥R`); a single two-ray test star, kept
apart; and the admissibility of these tests by the regime's own typing rule for the arrows' tests,
B18's `arrowSequentTests`, which is specified independently of `≃_c`. It is a statement-first
specification: every target and fixture is a `def … : Prop`, stated before any proof. The proofs
are in `CaseTyped.BoundaryTestCensusProofs`, the fixtures' in
`CaseTyped.BoundaryTestCensusCalibration`; each docstring names its proof. Every declaration here is
in the namespace `BoundaryTestCensus`. **Status: ten of the eleven statements are proved, as
stated, and none was found false: the census and the observations, the review's prediction holding
as stated; the co-point criterion, the two admissibility statements and the four contract
statements; and the two fixtures. The single two-ray star's statement, `singleStarCensus`, is left
a target: its census is argued by hand below, and the proofs had reached the brief's size limit.**
The module's code has not changed since the commit that stated it.

**What it states.** The review, item 4, by hand: "the constant has one three-vertex saturated
correct class yielding []; the split has that class and another two-vertex class linking the right
branch to the output point, yielding [+i(inr ⋆)]. … If admissible, this should separate raw ⊥1 in
both readings, class multiplicity, and raw ⊥R (all rays are coloured, so Roots = []). … Check this
prediction by Lean, and establish or explicitly reject admissibility using the independent typing
rule."
- *1. The census at the two separate unary stars* (`boundaryTestCensus`, `boundaryObservations`):
  at every closed value `v` of every generated type `T`, at the review's candidate `P_v`, whose
  co-point candidate is `[+o(v)]`, and at `P_ε`, whose co-point is R_c⁺'s total consumer
  `ε = [+o(X)]`: the links, the classes, their saturation, correctness and entries, and which of
  `⊥1` in both readings, class multiplicity, `⊥R` in both readings and `⊥fin` separate the two
  arrows.
- *2. A single two-ray test star, kept apart* (`singleStarCensus`, a target, not proved): the star
  `[−i(inl ⋆), +o(v)]` is linked twice to the constant's star, and twice to the split's first star:
  a cycle. Both unions then have infinitely many classes, so neither `⊥fin` nor `⊥1` counting
  classes holds for either arrow. By hand, not stated: every class of either union is a closed
  cover of that double link, the cycle of `2k` vertices for some `k ≥ 1`, with entry `[]`, and the
  split's second star lies in no saturated diagram (each test vertex uses its `−i` port with a
  first star and its `+o` port with a first or a second star, by saturation, and each first star
  uses one port of each kind; so the second stars use none); so on sets of entries both have the
  one entry `[]`, and `⊥1`, `⊥fin` and `⊥R` on sets of entries hold for both, and the classes
  correspond cover to cover, so class multiplicity agrees. By hand, the single star separates none
  of the observations that the two unary stars separate.
- *3. Admissibility by B18's typing rule* (`outputCoPoint`, `boundaryTestAdmissible`, `testKinds`):
  the tests of `⊢ 2^⊥, T` are the unions `P ⊎ (Q ⊎ ∅)` of a member `P` of `⟦2⟧` at the input with a
  co-point `Q` of `T` at the output (`arrowSequentTests`); `[+o(v)]` is a co-point of `T` exactly
  when `v` is `T`'s only closed value, as at `T = 1`, so `P_v` is a test of the sequent exactly
  then; `P_ε` is one at every `T`, and so is the input point alone, `[−i(inl ⋆)] ⊎ (∅ ⊎ ∅)`; the
  raw empty test is none, and neither is the single two-ray star.
- *3. B1.5's contract on the regime's own tests* (`boundaryTestContractFails`,
  `epsilonTestContractFails`, `inputEvaluationContractFails`): with the admissibility proved, not
  assumed, no interface that sees only the arrow's function meets the contract over the sequent's
  tests (`SequentTest T`): at every `T` with one closed value through `P_v`, at every `T` through
  `P_ε`, for `⊥1` in both readings, class multiplicity and `⊥R` in both readings; and at every `T`
  through the input point, for `⊥1` in both readings and class multiplicity, #557's conditional
  with its hypothesis discharged.
- *3. The raw domain* (`rawDomainContractFails`): #557's conditionals at `Adm := fun _ => True`, for
  the point and for the empty test, the review's item 3: "For the raw domain of all
  constellations, the negative theorem is already unconditional after instantiating
  Adm := fun _ => True".

**The three kinds of test.** The review: "Distinguish input evaluation, tests supplying both
boundary polarities, and complete/closing observations."
- *Input evaluation*: a point at the input alone, `[−i(inl ⋆)]`, #557's test; B18 admits it with
  the empty co-point. It is closed as a term, but closes nothing at the output, which stays exposed:
  the constant's entry against it is `[−o(v)]`.
- *Tests with both boundary polarities*: a point at the input with a nonempty co-point at the
  output, `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, here with `g = v` (`P_v`) or `g = X` (`P_ε`). Against
  them the constant's class has no free ray (entry `[]`), but the split's second class keeps its
  input ray `+i(inr ⋆)`: whether a test leaves a free ray depends on the arrow, so these tests are
  not closing observations.
- *Complete or closing observations*: observations that leave no free ray whatever the arrow, such
  as ES2022 Def 2.28's concealing, which the library does not define
  (`TranscendentalSyntax.Execution`). Not stated here: the review calls it "a *different named
  observation*, not a repair of raw execution", and at `P_v` "both supports after concealing would
  be {[]}".

**The test domain, the selected colours and the carrier, for every statement.**
- *The tests* are constellations joined to the arrow by `⊎` (ES2022 Def 5.1), #557's kind:
  `boundaryTest g`, `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, in B18's shape `P ⊎ (Q ⊎ ∅)`, so that its
  admissibility is read off `arrowSequentTests` with no change of presentation (`Q ⊎ ∅` is `Q` up
  to presentation, `RawConstellation.disjointUnion_empty_right`); `singleStarTest v`, one star
  `[−i(inl ⋆), +o(v)]`; #557's `inputPoint` and `emptyTest`. The raw tests and the sequent's tests
  are kept apart: `SequentTest T` is B18's typed domain, and `Adm := fun _ => True` the raw one.
- *The selected colours*: every selection `A` of both boundary sites' colours in both polarities
  (`MatchesBoth`), as `selectStable` (R_c⁺'s B21) and the selection of all colours do, so that each
  of the test's two rays can meet the arrow's ray at its site.
- *The carrier*: #557's, unchanged. A class (`ConstantSplitCensus.Classes`) is a correct saturated
  class of the library's ray-injective execution of the union, its shape a representative's stars
  and edge count (`ConstantSplitCensus.OnStars`), its entry `rayInjectiveExecution hMGU d`, up to
  α-equivalence and reindexing; the entries as a set are `rayInjectiveExecutionEntries`.

**Which observation, which reading, which equality.** Each statement names its observations: the
classes (class multiplicity), the entries (entry support), `⊥1` counting classes
(`OrthogonalOneClasses`) and on sets of entries (`OrthogonalOne`), `⊥R` counting classes
(`OrthogonalRootsClasses`) and on sets of entries (`OrthogonalRoots`), `⊥fin` counting classes
(`OrthogonalFinClasses`). The interface's equality is the arrow's function, `CaseHom.toFun` of its
class, of kernel `≃_c` at the fixed typing (#557's `SeesOnlyFunction`). Extensional equality stays
the equality for functional substitution; `⊥1`, `⊥R` and the classes are an operational, or
provenance, observation, a separate one.

**Source contract.**
- The review of #557 (review 6177802951), item 4, quoted above, and item 3: "a ground input point is
  closed as a term, but is not a closing test of the full arrow interface (the output is exposed).
  For the raw domain of all constellations, the negative theorem is already unconditional after
  instantiating Adm := fun _ => True; for an independently typed domain it remains conditional."
  Item 4 also: "Do not conflate two separate unary stars with a single two-ray test star, which can
  introduce cycles", and "Do not infer a general theorem from this hand calculation"; item 5: "Do
  not add arbitrary restrictions just to make the observation descend to ≃c".
- #58's B1.5: "test the falsifiable contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`" for "entry
  support, class multiplicity, `⊥fin`, `⊥1`, `⊥R`".
- The typing rule, none changed: `arrowSequentTests` (`CaseTyped.Targets`, l. 1286, proved in
  `CaseTyped.Roles`), `copoints` (`CaseTyped.Targets`, l. 409, proved in `CaseTyped.CoPoints`),
  `coPoints`, `caseType`, `placedTestsC` and `arrowPlacement` (`CaseTyped.Behaviours`, ll. 95, 90,
  181 and 197), `consumer` and `point` (`CaseTyped.Constellations`, ll. 250 and 246),
  `discardStar`, `ε` (`CaseTyped.Execution`, l. 280), `arrowTyping` and `rootSite`
  (`CaseTyped.Targets`, ll. 993 and 317).
- The observations, none changed: `OrthogonalOne`, `OrthogonalRoots`, `OrthogonalRootsClasses`,
  `OrthogonalFinClasses` and `OrthogonalOneClasses` (`TranscendentalSyntax.Orthogonality`, ll. 238,
  244, 252, 261 and 266, ES2022 Def 5.1 and thesis §69.4); `UnorderedAlphaStar.empty`
  (`TranscendentalSyntax.ConstellationIdentity`, l. 269).
- #557's specification, none changed: `splitArrow`, `inputPoint`, `emptyTest`, `MatchesInput`,
  `Classes`, `OnStars`, `Contract`, `SeesOnlyFunction`, `AgreeOneClasses`, `AgreeOne` and
  `AgreeMultiplicity` (`CaseTyped.ConstantSplitCensus`).

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`.
- *A general theorem*: the statements are about these two arrows, these tests and the selections
  named, at every closed value of every generated type. No other arrow, test or selection.
- *That `P_v` is admissible at every `T`*: `boundaryTestAdmissible` says exactly at which `T` it is.
- *That a test with both polarities is a closing observation*: the split keeps a free ray against
  it. Concealing (ES2022 Def 2.28) is not stated, and is left to a later step.
- *That finiteness fails at the two unary stars*: `⊥fin` holds for both arrows there.
- *A new interface*, *a universal property at the finer observation*, or a restriction of the
  tests to make the observation agree with functions: none. The typed domain is B18's, as
  specified before this step.
- No closure of C3 or of B1.5, no positive half of B1.5, nothing about HoTT, dependent types or
  identity types, and nothing at N. Seiller's construction is an analogy of motivation only, and
  not used.
- A change to any definition or statement: Gate 0, the targets, `OrthogonalOne`, `EquivC`,
  `CaseArrow`, `coPoints` and #557's statements are as they were.

**Choices made here.**
- *The census is stated at every closed value `v` of every generated type `T`*, as #557's is, and
  for the two co-point candidates at once, `g = v` and `g = X`, since the census reads the
  co-point's payload only through its unifying with `v`.
- *The test is written in B18's shape* `P ⊎ (Q ⊎ ∅)`, not `P ⊎ Q`, so that the census and the
  admissibility are about one constellation.
- *`⊥R` is stated in both readings*, and enters the contract as two further agreements
  (`AgreeRoots`, `AgreeRootsClasses`), beside #557's three.
- *The sequent's tests are named* `SequentTest T`, B18's `placedTestsC` at the fixed typing
  `arrowTyping 2 T` and the arrows' placement, the domain on which `CaseArrow`'s membership is read.
- *The single two-ray star is written in the review's order*, `[−i(inl ⋆), +o(v)]`.
- *`HMGU` is a hypothesis of the statements about entries only*, as in #557.

**Choice.** As in #557: the library's class carrier depends on `Classical.choice` through its
correctness (`SourceDiagram.correct2022`), and so do the observations, `rayInjectiveExecution` and
#498's `CaseHom.toFun`. So every declaration here that mentions a class, an entry, an observation
or the arrow's function depends on it: the census bodies and statements, the agreements, the
contract statements and the fixtures, fifteen declarations in all, as the axiom probe reports.
`boundaryTest`, `singleStarTest`, `SequentTest`, `unmatchedInputStar`, `outputCoPoint`,
`boundaryTestAdmissible` and `testKinds` rest on `propext` and `Quot.sound`, and `MatchesBoth` on
no axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `boundaryTest`, `singleStarTest`, `MatchesBoth`, `unmatchedInputStar`,
`boundaryTestCensusAt`, `boundaryObservationsAt` and `singleStarCensusAt` (S0.exec); `SequentTest`
(S0.sequent); `AgreeRoots`, `AgreeRootsClasses` and `TypedContractFailsAt` (S0.interface).
Generated, each stated here and proved in `CaseTyped.BoundaryTestCensusProofs`, marked proved:
`boundaryTestCensus` and `boundaryObservations` (G1.eqc, given S0.* and L.hMGU); `outputCoPoint`
(G0.copoints, given S0.*); `boundaryTestAdmissible` and `testKinds` (G0.roles, given S0.*);
`boundaryTestContractFails`, `epsilonTestContractFails`, `inputEvaluationContractFails` and
`rawDomainContractFails` (G1.eqc, given S0.* and L.hMGU). Generated, stated here and not proved,
lean target: `singleStarCensus` (G1.eqc, given S0.* and L.hMGU). Calibration, proved in
`CaseTyped.BoundaryTestCensusCalibration`, marked proved: `fixtureUnitBoundary` and
`fixtureTwoBoundary` (G1.eqc, given S0.* and L.hMGU).

**Imports.** `CaseTyped.ConstantSplitCensus`, for #557's arrows, tests, carrier and contract;
through it `CaseTyped.TerminalObject` and the regime's definitions (`coPoints`, `placedTestsC`,
`arrowPlacement`, `consumer`, `arrowTyping`, `CaseArrowRep`, `CaseHom`), and
`TranscendentalSyntax.Orthogonality`, for B1.5's observations. No proof module and no calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace BoundaryTestCensus

open ConstantSplitCensus

/-! ## The tests, the selection and the sequent's tests -/

/-- **The test `[−i(inl ⋆)] + [+o(g)]`, two separate unary stars, in B18's shape `P ⊎ (Q ⊎ ∅)`**
(support; ledger S0.exec; the review of #557, item 4: "the two *separate unary* stars
P = [-i(inl ⋆)] + [+o(v)]"): #557's closed input point `[−i(inl ⋆)]`, R_c⁺'s point of `inl ⋆` at
the arrows' input site, joined to R_c⁺'s consumer `[+o(g)]` (B8) at the arrows' output site, with
`∅`. At `g = v` it is the review's candidate `P_v`; at `g = X` the consumer is `ε`
(`discardStar (rootSite 1)`), and the test is `P_ε`. -/
abbrev boundaryTest (g : Term signature) : RawConstellation signature :=
  inputPoint.disjointUnion ((consumer (rootSite 1) g).disjointUnion emptyTest)

/-- **The single two-ray test star `[−i(inl ⋆), +o(v)]`** (support; ledger S0.exec; the review of
#557, item 4: "Do not conflate two separate unary stars with a single two-ray test star, which can
introduce cycles"): one star with the point's ray and the consumer's. -/
abbrev singleStarTest (v : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm),
    LocalisedStellar.siteRay true (rootSite 1) v]]

/-- **The selection matches both boundary sites** (support; ledger S0.exec): `A` selects the colour
of the input site `(0, [])` and of the output site `(1, [])`, each in both polarities (ES2022
Def 2.11, `Dual`), so that the test's `−i` ray can meet an arrow's `+i` ray and its `+o` ray an
arrow's `−o` ray. `selectStable` does, and so does the selection of all colours. -/
def MatchesBoth (A : Bool → Nat → Prop) : Prop :=
  MatchesInput A ∧ A true (rootSite 1).colour ∧ A false (rootSite 1).colour

/-- **The tests of `⊢ 2^⊥, T`** (support; ledger S0.sequent; B18): `placedTestsC` at the arrows'
fixed typing `arrowTyping 2 T` and their placement, the domain whose members are the arrows `2 → T`
(`arrowSequent`, `CaseArrow`). By `arrowSequentTests` they are the unions `P ⊎ (Q ⊎ ∅)` of a member
`P` of `⟦2⟧` at the input and a co-point `Q` of `T` at the output. It is specified by the regime's
pole `P_sh`, independently of `≃_c`. -/
abbrev SequentTest (T : CaseSort genSignature.Base) : RawConstellation signature → Prop :=
  placedTestsC (arrowTyping Fixtures.two T) (arrowPlacement 0 1)

/-- **The unmatched input ray as an entry, `[+i(inr ⋆)]`** (support; ledger S0.exec): the free ray
of the split's second class against `[+o(v)]` or `ε`. -/
abbrev unmatchedInputStar : UnorderedAlphaStar signature :=
  Quotient.mk _ (unaryStar (LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)))

/-! ## `⊥R` as two agreements -/

/-- **`⊥R`, on sets of entries, agrees on `Φ` and `Ψ` against `X`** (support; ledger
S0.interface): the observation `OrthogonalRoots hMGU A · X` is the same for both. -/
def AgreeRoots (hMGU : HMGU) (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) :
    Prop :=
  OrthogonalRoots hMGU A Φ X ↔ OrthogonalRoots hMGU A Ψ X

/-- **`⊥R`, counting classes, agrees on `Φ` and `Ψ` against `X`** (support; ledger S0.interface):
the observation `OrthogonalRootsClasses hMGU A · X` is the same for both. -/
def AgreeRootsClasses (hMGU : HMGU) (A : Bool → Nat → Prop)
    (Φ Ψ X : RawConstellation signature) : Prop :=
  OrthogonalRootsClasses hMGU A Φ X ↔ OrthogonalRootsClasses hMGU A Ψ X

/-! ## 1. The census at the two separate unary stars -/

/-- **The census at `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, at the closed value `v`** (support; ledger
S0.exec): the body of `boundaryTestCensus`. For every selection `A` of both boundary sites' colours
(`MatchesBoth`):
- *the links* (the selected colours): in the constant's union, the references `(0, 0)`, its
  `+i(x)`, and `(1, 0)`, the point `−i(inl ⋆)`, and the references `(0, 1)`, its `−o(v)`, and
  `(3, 0)`, the consumer `+o(g)`, and no other two; in the split's union, the same two links at its
  first star, at `0`, and the link of its second star's `−o(v)`, at `(2, 1)`, with the consumer, and
  no other two: the second guard `inr ⋆` meets no ray;
- *the constant: one class* (class multiplicity), on its star and the two test stars, three
  vertices and two edges, saturated and correct, whose entry is the empty star `[]`;
- *the split: two classes*, distinct, and no other: the same shape on its first star and the two
  test stars, with entry `[]`; and the class of two vertices, its second star linked to the
  consumer, saturated and correct, whose entry is its free ray `[+i(inr ⋆)]`;
- *the entry supports* (entry support): `{[]}` against `{[], [+i(inr ⋆)]}`, two distinct stars. -/
def boundaryTestCensusAt (v g : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesBoth A →
    (∀ a b, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
        (a = (0, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (0, 1))) ∧
    (∀ a b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
        (a = (0, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (0, 1)) ∨
        (a = (2, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (2, 1))) ∧
    (∃ c : Classes A (CoproductContexts.constArrow v) (boundaryTest g),
      (∀ d, d = c) ∧ OnStars c [0, 1, 3] 2 ∧ RayInjectiveSaturated c.val ∧
        c.val.val.correct2022 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c = UnorderedAlphaStar.empty) ∧
    (∃ c₁ c₂ : Classes A (splitArrow v) (boundaryTest g),
      c₁ ≠ c₂ ∧ (∀ d, d = c₁ ∨ d = c₂) ∧ OnStars c₁ [0, 1, 3] 2 ∧ OnStars c₂ [2, 3] 1 ∧
        RayInjectiveSaturated c₁.val ∧ c₁.val.val.correct2022 ∧
        RayInjectiveSaturated c₂.val ∧ c₂.val.val.correct2022 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c₁ = UnorderedAlphaStar.empty ∧
          rayInjectiveExecution hMGU c₂ = unmatchedInputStar) ∧
    (∀ hMGU : HMGU,
      (∀ s, rayInjectiveExecutionEntries hMGU
          ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)) A s ↔
        s = UnorderedAlphaStar.empty) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((splitArrow v).disjointUnion (boundaryTest g)) A s ↔
        s = UnorderedAlphaStar.empty ∨ s = unmatchedInputStar) ∧
    (UnorderedAlphaStar.empty : UnorderedAlphaStar signature) ≠ unmatchedInputStar

/-- **The census at the two separate unary stars: one closed class against that class and the
unmatched branch linked to the output** (generated, proved in `CaseTyped.BoundaryTestCensusProofs`:
`boundaryTestCensus_holds`; ledger G1.eqc, given S0.* and L.hMGU; the review of #557, item 4: "By
hand (not Lean checked), the constant has one three-vertex saturated correct class yielding []; the
split has that class and another two-vertex class linking the right branch to the output point,
yielding [+i(inr ⋆)]. The unary test stars prevent a chain joining two arrow occurrences; the
unmatched input cannot link to the left input point"): at every closed value `v` of every generated
type `T`, `boundaryTestCensusAt v v`, at the review's candidate `P_v`, and
`boundaryTestCensusAt v X`, at `P_ε`.

*The test domain:* the raw test `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, two separate unary stars, `g = v`
or `g = X`; whether it is a test of the sequent is `boundaryTestAdmissible` and `testKinds`. *The
selected colours:* both boundary sites, in both polarities. *The carrier:* #557's. The consumer
`[+o(g)]` has one ray, so it joins at most one arrow star in a ray-injective diagram, and the
split's two stars compete for it: the split's union is the case that the library's census lemmas
exclude, a ray with two partners (`ClassLinearity`'s "at most one partner"). Not a general theorem:
these two arrows, these two tests. -/
def boundaryTestCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    boundaryTestCensusAt v v ∧ boundaryTestCensusAt v X

/-- **The observations at `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, at the closed value `v`** (support; ledger
S0.exec): the body of `boundaryObservations`. For every selection `A` of both boundary sites'
colours:
- *`⊥1` counting classes* holds for the constant and fails for the split, and *class multiplicity*
  disagrees, one class against two;
- *`⊥fin` counting classes* holds for both (and so on sets of entries,
  `OrthogonalFinClasses.orthogonalFin`);
- for every `hMGU`: *`⊥1` on sets of entries*, *`⊥R` on sets of entries* and *`⊥R` counting
  classes* hold for the constant and fail for the split. Every ray of either union is a site ray,
  coloured, so the star of uncoloured rays `Roots` is `[]`, the constant's one entry. -/
def boundaryObservationsAt (v g : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesBoth A →
    OrthogonalOneClasses A (CoproductContexts.constArrow v) (boundaryTest g) ∧
    ¬ OrthogonalOneClasses A (splitArrow v) (boundaryTest g) ∧
    ¬ AgreeMultiplicity A (CoproductContexts.constArrow v) (splitArrow v) (boundaryTest g) ∧
    OrthogonalFinClasses A (CoproductContexts.constArrow v) (boundaryTest g) ∧
    OrthogonalFinClasses A (splitArrow v) (boundaryTest g) ∧
    ∀ hMGU : HMGU,
      OrthogonalOne hMGU A (CoproductContexts.constArrow v) (boundaryTest g) ∧
      ¬ OrthogonalOne hMGU A (splitArrow v) (boundaryTest g) ∧
      OrthogonalRoots hMGU A (CoproductContexts.constArrow v) (boundaryTest g) ∧
      ¬ OrthogonalRoots hMGU A (splitArrow v) (boundaryTest g) ∧
      OrthogonalRootsClasses hMGU A (CoproductContexts.constArrow v) (boundaryTest g) ∧
      ¬ OrthogonalRootsClasses hMGU A (splitArrow v) (boundaryTest g)

/-- **`⊥1` in both readings, class multiplicity and `⊥R` in both readings separate the constant from
its split at the two separate unary stars; `⊥fin` does not** (generated, proved in
`CaseTyped.BoundaryTestCensusProofs`: `boundaryObservations_holds`; ledger G1.eqc, given S0.* and
L.hMGU; the review of #557, item 4: "If admissible, this should separate raw ⊥1 in both readings,
class multiplicity, and raw ⊥R (all rays are coloured, so Roots = [])"): at every closed value `v`
of every generated type `T`, `boundaryObservationsAt v v` and `boundaryObservationsAt v X`.

*The observations:* ES2022 Def 5.1's `⊥1` and `⊥R`, each counting classes (thesis §69.4) and on
sets of entries, class multiplicity, and `⊥fin` counting classes. They are raw observations of the
raw test; their reading on the sequent's tests is the contract statements below. Not a general
theorem: these two arrows, these two tests. -/
def boundaryObservations : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    boundaryObservationsAt v v ∧ boundaryObservationsAt v X

/-! ## 2. A single two-ray test star, kept apart -/

/-- **The census at the single two-ray star `[−i(inl ⋆), +o(v)]`, at the closed value `v`**
(support; ledger S0.exec): the body of `singleStarCensus`. For every selection `A` of both boundary
sites' colours:
- *the links*: in the constant's union, its `+i(x)` at `(0, 0)` with the test's `−i(inl ⋆)` at
  `(1, 0)`, and its `−o(v)` at `(0, 1)` with the test's `+o(v)` at `(1, 1)`, and no other two: two
  links between the same two stars, a cycle; in the split's union, the same two at its first star,
  and its second star's `−o(v)` at `(2, 1)` with `(1, 1)`, and no other two;
- *infinitely many classes*: neither union has finitely many correct saturated classes, so `⊥fin`
  counting classes and `⊥1` counting classes fail for both arrows. -/
def singleStarCensusAt (v : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesBoth A →
    (∀ a b,
      ((CoproductContexts.constArrow v).disjointUnion (singleStarTest v)).LinkedRefs A a b ↔
        (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
          (a = (0, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 1))) ∧
    (∀ a b, ((splitArrow v).disjointUnion (singleStarTest v)).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
        (a = (0, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 1)) ∨
        (a = (2, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (2, 1))) ∧
    ¬ OrthogonalFinClasses A (CoproductContexts.constArrow v) (singleStarTest v) ∧
    ¬ OrthogonalFinClasses A (splitArrow v) (singleStarTest v) ∧
    ¬ OrthogonalOneClasses A (CoproductContexts.constArrow v) (singleStarTest v) ∧
    ¬ OrthogonalOneClasses A (splitArrow v) (singleStarTest v)

/-- **A single two-ray test star introduces a cycle: infinitely many classes for both arrows**
(generated, a target: stated, not proved, the proofs having reached the brief's size limit; its
proof would be `singleStarCensus_holds` in `CaseTyped.BoundaryTestCensusProofs`; ledger G1.eqc,
given S0.* and L.hMGU; the review of #557, item 4: "Do not conflate two separate unary stars with a
single two-ray test star, which can introduce cycles"): at every closed value `v` of every
generated type `T`, `singleStarCensusAt v`.

*The cycle, by hand:* the two-vertex diagram on the arrow's first star and the test star, with both
links, is ray-injective, closed, so saturated, and correct; its edges lie on a cycle, so its covers
are infinitely many classes (`RawConstellation.not_finiteClasses_of_onCycle`, the route a proof
would take). *By hand, not stated:* every class of either union is such a cover, closed with entry
`[]`, and the split's second star is in none (a counting argument on the ports, in the module
docstring); so on sets of entries both arrows have the one entry `[]`, `⊥1` and `⊥R` on sets of
entries hold for both, and class multiplicity agrees: the single star separates neither arrow from
the other in these. Its admissibility is a separate question (`testKinds`: it is no sequent test).
-/
def singleStarCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    singleStarCensusAt v

/-! ## 3. Admissibility by the regime's own typing rule -/

/-- **`[+o(v)]` is a co-point of `T` at the output exactly when `v` is `T`'s only closed value**
(generated, proved in `CaseTyped.BoundaryTestCensusProofs`: `outputCoPoint_holds`; ledger
G0.copoints, given S0.*; the brief of this step: "the question is whether `[+o(v)]` is a co-point of
`T` at the output. It may hold exactly when `T` has one closed value"): for every generated type `T`
and closed value `v` of `T`, R_c⁺'s consumer `[+o(v)]` is a co-point of `T` at `(1, [])`
(`coPoints`: every member of `⟦T⟧` passes it under `P_sh`) exactly when every closed value of `T`
is `v`. A closed point `[−o(w)]` with `w ≠ v` meets no guard of it, and fails it. -/
def outputCoPoint : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    (coPoints T (rootSite 1) (consumer (rootSite 1) v) ↔ ∀ w, IsValue genSignature T w → w = v)

/-- **`P_v` is a test of `⊢ 2^⊥, T` exactly when `v` is `T`'s only closed value** (generated, proved
in `CaseTyped.BoundaryTestCensusProofs`: `boundaryTestAdmissible_holds`; ledger G0.roles, given
S0.*; the review of #557, item 4: "establish or explicitly reject admissibility using the
independent typing rule"): for every generated type `T` and closed value `v` of `T`,
`[−i(inl ⋆)] ⊎ ([+o(v)] ⊎ ∅)` is a test of the sequent (`SequentTest T`, B18) exactly when every
closed value of `T` is `v`, as at `T = 1` (`fixtureUnitBoundary`), and not at `T = 2`
(`fixtureTwoBoundary`). By `arrowSequentTests`, the test's input part `[−i(inl ⋆)]` is a member of
`⟦2⟧`, and the test is one exactly when `[+o(v)]` is a co-point of `T` (`outputCoPoint`). -/
def boundaryTestAdmissible : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    (SequentTest T (boundaryTest v) ↔ ∀ w, IsValue genSignature T w → w = v)

/-- **The kinds of test, by B18's typing rule** (generated, proved in
`CaseTyped.BoundaryTestCensusProofs`: `testKinds_holds`; ledger G0.roles, given S0.*; the review of
#557, item 4: "Distinguish input evaluation, tests supplying both boundary polarities, and
complete/closing observations"): at every generated type `T`,
- *input evaluation*, #557's point `[−i(inl ⋆)]` alone, is a test of `⊢ 2^⊥, T`: it is
  `[−i(inl ⋆)] ⊎ (∅ ⊎ ∅)`, with the empty co-point; the output stays exposed;
- *the test with both boundary polarities through `ε`*, `P_ε = [−i(inl ⋆)] ⊎ (ε ⊎ ∅)`, is one: `ε`
  is a co-point of every type (`discardStar_coPoints`);
- *the raw empty test* is none: its input part would be `∅`, which is no member of `⟦2⟧`;
- *the single two-ray star* `[−i(inl ⋆), +o(v)]` is none, for every `v`: its input part would hold
  a ray at the output site, which `⟦2⟧`'s location does not type. -/
def testKinds : Prop :=
  ∀ T : CaseSort genSignature.Base,
    SequentTest T inputPoint ∧ SequentTest T (boundaryTest X) ∧ ¬ SequentTest T emptyTest ∧
      ∀ v : Term signature, ¬ SequentTest T (singleStarTest v)

/-- **B1.5's contract fails on the sequent's tests at the test `X`, for the interfaces that see only
the arrow's function** (support; ledger S0.interface): the body of the contract statements below,
at the generated type `T`, the closed value `v` and the selection `A`:
- *the witnesses:* the constant `x ↦ v` and its split are case-defined arrows `2 → T` with one
  function, and against `X` they differ in `⊥1` counting classes and on sets of entries for every
  `hMGU`, in class multiplicity, and in `⊥R` on sets of entries and counting classes for every
  `hMGU`;
- *the failure:* for every interface `I` on the case-defined arrows `2 → T` that sees only the
  arrow's function, B1.5's contract over the sequent's tests (`Adm := SequentTest T`) fails for each
  of the five observations. -/
def TypedContractFailsAt (T : CaseSort genSignature.Base) (v : Term signature)
    (X : RawConstellation signature) (A : Bool → Nat → Prop) : Prop :=
  (∃ f g : CaseArrowRep Fixtures.two T, f.1 = CoproductContexts.constArrow v ∧
    g.1 = splitArrow v ∧ CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g) ∧
    ¬ AgreeOneClasses A f.1 g.1 X ∧ (∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 X) ∧
    ¬ AgreeMultiplicity A f.1 g.1 X ∧ (∀ hMGU : HMGU, ¬ AgreeRoots hMGU A f.1 g.1 X) ∧
    ∀ hMGU : HMGU, ¬ AgreeRootsClasses hMGU A f.1 g.1 X) ∧
  ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
    ¬ Contract I (SequentTest T) (AgreeOneClasses A) ∧
    (∀ hMGU : HMGU, ¬ Contract I (SequentTest T) (AgreeOne hMGU A)) ∧
    ¬ Contract I (SequentTest T) (AgreeMultiplicity A) ∧
    (∀ hMGU : HMGU, ¬ Contract I (SequentTest T) (AgreeRoots hMGU A)) ∧
    ∀ hMGU : HMGU, ¬ Contract I (SequentTest T) (AgreeRootsClasses hMGU A)

/-- **At a type with one closed value, `P_v` is a test of the sequent, and no interface that sees
only the arrow's function meets B1.5's contract on the sequent's tests** (generated, proved in
`CaseTyped.BoundaryTestCensusProofs`: `boundaryTestContractFails_holds`; ledger G1.eqc, given S0.*
and L.hMGU; the brief of this step: "If P is a sequent test only at some T, say at which, and state
the census and the contract's failure there with the admissibility proved, not assumed"): for every
generated type `T` whose only closed value is `v`, as `T = 1` and `v = ⋆`, and every selection of
both boundary sites' colours, `P_v` is a test of `⊢ 2^⊥, T` (`boundaryTestAdmissible`), and the
contract fails over the sequent's tests (`TypedContractFailsAt`). An unconditional statement for
the regime's own tests at those `T`. -/
def boundaryTestContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    (∀ w, IsValue genSignature T w → w = v) → ∀ A : Bool → Nat → Prop, MatchesBoth A →
      SequentTest T (boundaryTest v) ∧ TypedContractFailsAt T v (boundaryTest v) A

/-- **At every type, `P_ε` is a test of the sequent, and no interface that sees only the arrow's
function meets B1.5's contract on the sequent's tests** (generated, proved in
`CaseTyped.BoundaryTestCensusProofs`: `epsilonTestContractFails_holds`; ledger G1.eqc, given S0.*
and L.hMGU; the brief of this step: "state the strongest typed test of both polarities that is
admissible … A co-point that every member passes, such as one with a variable, is a candidate"): for
every generated type `T` with a closed value `v`, and every selection of both boundary sites'
colours, `P_ε = [−i(inl ⋆)] ⊎ (ε ⊎ ∅)` is a test of `⊢ 2^⊥, T` (`testKinds`), and the contract
fails over the sequent's tests for `⊥1` in both readings, class multiplicity and `⊥R` in both
readings (`TypedContractFailsAt`). -/
def epsilonTestContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    ∀ A : Bool → Nat → Prop, MatchesBoth A →
      SequentTest T (boundaryTest X) ∧ TypedContractFailsAt T v (boundaryTest X) A

/-- **Input evaluation is a test of the sequent, so #557's conditional holds on the sequent's
tests** (generated, proved in `CaseTyped.BoundaryTestCensusProofs`:
`inputEvaluationContractFails_holds`; ledger G1.eqc, given S0.* and L.hMGU; the review of #557,
item 3: "for an independently typed domain it remains conditional"): for every generated type `T`
with a closed value `v`, and every selection
of the input site's colour in both polarities, #557's closed input point is a test of `⊢ 2^⊥, T`
(`testKinds`), and so, by #557's `inputPointContractFails` with `Adm := SequentTest T`, no
interface that sees only the arrow's function meets the contract over the sequent's tests, for
`⊥1` in both readings or class multiplicity. The point closes nothing at the output: the classes'
entries keep the output ray. -/
def inputEvaluationContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    ∀ A : Bool → Nat → Prop, MatchesInput A →
      SequentTest T inputPoint ∧
        ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
          ¬ Contract I (SequentTest T) (AgreeOneClasses A) ∧
            (∀ hMGU : HMGU, ¬ Contract I (SequentTest T) (AgreeOne hMGU A)) ∧
            ¬ Contract I (SequentTest T) (AgreeMultiplicity A)

/-- **The raw domain: #557's conditionals at `Adm := fun _ => True`** (generated, proved in
`CaseTyped.BoundaryTestCensusProofs`: `rawDomainContractFails_holds`; ledger G1.eqc, given S0.* and
L.hMGU; the review of #557, item 3: "For the raw domain of all constellations, the negative theorem
is already unconditional after instantiating Adm := fun _ => True"): for every generated type `T`
with a closed value `v` and every selection `A`, over the raw domain of all constellations no
interface that sees only the arrow's function meets the contract for `⊥1` in both readings or class
multiplicity; through the point, when `A` selects the input site's colour in both polarities
(#557's `inputPointContractFails`), and through the raw empty test, at every `A` (#557's
`rawEmptyTestContractFails`). The second implies the first; both are stated, each from its own
test's census. -/
def rawDomainContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    ∀ A : Bool → Nat → Prop,
      (MatchesInput A → ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
        ¬ Contract I (fun _ => True) (AgreeOneClasses A) ∧
          (∀ hMGU : HMGU, ¬ Contract I (fun _ => True) (AgreeOne hMGU A)) ∧
          ¬ Contract I (fun _ => True) (AgreeMultiplicity A)) ∧
      ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
        ¬ Contract I (fun _ => True) (AgreeOneClasses A) ∧
          (∀ hMGU : HMGU, ¬ Contract I (fun _ => True) (AgreeOne hMGU A)) ∧
          ¬ Contract I (fun _ => True) (AgreeMultiplicity A)

/-! ## The fixtures at `T = 1` and `T = 2` -/

/-- **At `T = 1`, `v = ⋆`: `P_⋆` is a test of `⊢ 2^⊥, 1`, and the census holds there** (calibration,
proved in `CaseTyped.BoundaryTestCensusCalibration`: `fixtureUnitBoundary_holds`; ledger G1.eqc,
given S0.* and L.hMGU; the brief of this step: "At every closed value `v` of every generated type
`T`, or at `T = 1`, `v = ⋆` first"): `[+o(⋆)]` is a co-point of `1`, `P_⋆` is a test of the
sequent, the census and the observations hold at `⋆`, and the contract fails on the sequent's tests
of `⊢ 2^⊥, 1` at `selectStable`. The constant at `⋆` is #498's arrow `2 → 1` and the split is in its
class (#557's `fixtureUnitCensus`): representatives, not arrows of the extensional category. -/
def fixtureUnitBoundary : Prop :=
  coPoints (S := genSignature) .one (rootSite 1) (consumer (rootSite 1) unitTerm) ∧
    SequentTest .one (boundaryTest unitTerm) ∧ boundaryTestCensusAt unitTerm unitTerm ∧
    boundaryObservationsAt unitTerm unitTerm ∧
    TypedContractFailsAt .one unitTerm (boundaryTest unitTerm) selectStable

/-- **At `T = 2`: neither `P_{inl ⋆}` nor `P_{inr ⋆}` is a test of `⊢ 2^⊥, 2`, and `P_ε` is**
(calibration, proved in `CaseTyped.BoundaryTestCensusCalibration`: `fixtureTwoBoundary_holds`;
ledger G1.eqc, given S0.* and L.hMGU): `2` has two closed values, so neither consumer of a closed
value is a co-point of it, and the census at `P_ε` holds at `inl ⋆`. -/
def fixtureTwoBoundary : Prop :=
  ¬ coPoints Fixtures.two (rootSite 1) (consumer (rootSite 1) (inlTerm unitTerm)) ∧
    ¬ SequentTest Fixtures.two (boundaryTest (inlTerm unitTerm)) ∧
    ¬ SequentTest Fixtures.two (boundaryTest (inrTerm unitTerm)) ∧
    SequentTest Fixtures.two (boundaryTest X) ∧ boundaryTestCensusAt (inlTerm unitTerm) X

end BoundaryTestCensus

end TranscendentalSyntax.MLL.CaseTyped
