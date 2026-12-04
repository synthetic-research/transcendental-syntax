import Experiments.CaseTyped.ContextualSufficiency

/-!
# R_c⁺: positive B1.5 over the split tests and the typed points, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states the step after #564 and #566, positive B1.5
for the case-defined arrows between generated types, over more of B18's sequent tests. #564 and #566
took the tests `[−i(c)] ⊎ (Q ⊎ ∅)` with `c` a closed value and `Q` the co-point `∅` or `ε`. B18's
tests of `⊢ A^⊥, B` are a member of `⟦A⟧` at the input joined with a co-point of `B` at the output
(`arrowSequentTests`), and TFa's classification of the co-points (verified by VTa; G2′ in Lean,
`coPoints_of_shape`, `shape_of_coPoints`) has `∅`, the total single consumers and the exhaustive
disjoint splits. So the class here has two more kinds of test:
- *split co-points* (item 1): a closed point at the input with an exhaustive disjoint split
  `[+o(h₀)] + … + [+o(hₘ₋₁)]` at the output (`splitTest`, `SplitTestClass`); `ε` is the split with
  one guard `x`, so the closed points with every co-point are `ClosedTestClass`;
- *points with variables* (item 2): a typed point `[−i(p)]`, `p ∈ T_A` possibly with variables, with
  `∅` or `ε` (`VarPointTestClass`).

It is a statement-first specification: every target and every fixture is a `def … : Prop`, stated
before any proof. The proofs are in `CaseTyped.ContextualSufficiencyFullProofs` (item 1) and
`CaseTyped.ContextualSufficiencyFullTable` (items 2 and 3), the fixtures' and separators' in
`CaseTyped.ContextualSufficiencyFullCalibration` and
`CaseTyped.ContextualSufficiencyFullTableCalibration`, which nothing imports. Every declaration here
is in the namespace `ContextualSufficiencyFull`. **Status: the eight statements of item 1 are proved
as stated, and none was found false: `splitTestAdmissible`, `splitPoleConstant`, `splitCensus`,
`outputMeetsSemantic`, `splitMultiplicityAt` and `splitMultiplicityStated`, in
`CaseTyped.ContextualSufficiencyFullProofs`, and the separators `splitCountSeparator` and
`splitKernelCoarser`, in `CaseTyped.ContextualSufficiencyFullCalibration`; each docstring names its
proof. That step left the nine statements of items 2 and 3 as targets, its proofs having passed its
brief's 1,500 lines; the next step proves them as stated, and none was found false. Item 2:
`varPointTestAdmissible` and `varPointCensus`, in `CaseTyped.ContextualSufficiencyFullTable`, and
the separators `varPointEntriesSeparator` and `varPointOneSeparator`, in
`CaseTyped.ContextualSufficiencyFullTableCalibration`. Item 3: `splitOrVarPointMultiplicity`,
`splitOrVarPointFin`, `splitOrVarPointRoots` and `splitOrVarPointEntries`, in
`CaseTyped.ContextualSufficiencyFullTable`, and the separators' statement
`splitOrVarPointSeparators`, in `CaseTyped.ContextualSufficiencyFullTableCalibration`. Every
statement here is proved. The module's code has not changed since the commit that stated it, apart
from one renaming that the review of #570 asked for: the union of the two classes, `FullTestClass`
when stated, is `SplitOrVarPointTestClass`, a name for what it is, a selected subfamily of B18's
tests; and the five statements of item 3, `fullMultiplicity`, `fullFin`, `fullRoots`, `fullEntries`
and `fullSeparators` when stated, are `splitOrVarPointMultiplicity`, `splitOrVarPointFin`,
`splitOrVarPointRoots`, `splitOrVarPointEntries` and `splitOrVarPointSeparators`.**

**B1.5's contract**, as #564 states it (`FragmentContract`): an interface `I` on presentations meets
it for an observation over a test class when any two arrows of the fragment with one interface
agree in the observation against every test of the class. The fragment, the interfaces and the
agreements are #564's (`InFragment`, `functionOf`, `starCount`, `oneStar`, `guardedPartition`,
`guardSet`, `guardedIncidence`, `sharing`; `AgreeMultiplicity`, `AgreeOneClasses`, `AgreeOne`,
`AgreeEntries`, `AgreeRoots`, `AgreeRootsClasses`), unchanged.

**1. Split co-points**, proved [Lean].
- *The tests* (`splitTestAdmissible`, `splitPoleConstant`): `[−i(c)] ⊎ (H ⊎ ∅)`, `H` the consumers
  of an exhaustive disjoint split, is a test of `⊢ A^⊥, B` by `arrowSequentTests` and G2′'s (⇐), and
  every arrow of the fragment passes it under the regime's pole `P_sh`, which so separates nothing
  here; the raw observations are kept apart from it.
- *The census* (`splitCensus`): the links are a matched guard with the point and every output `tₖ`
  with every consumer `hₛ` it unifies with. The classes are indexed by `SplitIndex`:
  - the matched star `k₀` with the point and the one consumer `s₀` whose guard holds `f c`, a closed
    fork with entry `[]` (a fork with another consumer the output unifies with is saturated but
    not correct);
  - for each unmatched star `j` and each consumer `s` that `tⱼ` unifies with, the leg `(j, s)`,
    whose entry is the guard ray `[+i(gⱼσ)]` for a principal unifier `σ` of `tⱼ` and `hₛ`;
  - each consumer that no output unifies with, alone, with its own ray as entry.

  So the count is `1 + Σ_{j ≠ k₀} #{s : tⱼ ~ hₛ} + #{s : no tₖ ~ hₛ}`, #564's hand count.
- *Nothing finer than the function is read* (`outputMeetsSemantic`): an output `tₖ` unifies with a
  guard `hₛ` exactly when `f` sends some value of `gₖ`'s block into `⟦hₛ⟧`, at every sort, those
  with one closed value included: typed patterns of one sort that unify share a closed instance, by
  the sorted grounding (`SortOracle.sortedGrounding`).
- *Class multiplicity* (`splitMultiplicityAt`, `splitMultiplicityStated`): at a split test two
  arrows have equally many classes exactly when their `SplitIndex` are in bijection; the function
  with the guard partition meets the contract over the closed points with every co-point, and so do
  the guarded incidence and the sharing, which refine it. Among the stated maps it is the minimum:
  the star count, `oneStar`, the guard set and the function do not meet it (`splitCountSeparator`).
  It is not the kernel: the split identity and the swap of `2` agree at every test of the class,
  with two functions (`splitKernelCoarser`).

*Items 2 and 3 are proved [Lean], as stated, in `CaseTyped.ContextualSufficiencyFullTable` and its
calibration; the hand arguments below are their docstrings'.*

**2. Points with variables** (`varPointTestAdmissible`, `varPointCensus`): `[−i(p)] ⊎ (Q ⊎ ∅)` with
`p ∈ T_A` and `Q` the co-point `∅` or `ε` is a sequent test, `[−i(p)]` being a member of `⟦A⟧`
(`typeMembers`). Every star whose guard unifies with `p` makes one class with the point (and `ε`),
every other one class without it: one class per star, as #564's hand argument says, with several
stars matched now. The matched star's entry against `∅` is its output `[−o(tσ)]` for a principal
unifier `σ` of its guard and `p`, so the entries keep variables. *What changes in the kernels*: the
entries see the outputs' syntax: at one star, `[(x, x)]` and `[(x, ⋆)]` at `1 → 1` have one function
and guard set and differ at the generic point (`varPointEntriesSeparator`), so #564's kernel of
entries at one star, the function, no longer suffices; and `⊥1` on sets of entries, decided at a
closed point by `oneStar`, separates two arrows of two stars with one guarded incidence at the
generic point (`varPointOneSeparator`).

**3. The table over `SplitOrVarPointTestClass`**, the split tests or the typed points with `∅` or
`ε`. It is a selected subfamily of B18's tests, not all of them: it has no point with variables
against a split, and no test only `~E` to one of these. Each observation, with its minimum among the
stated maps and its separators:
- class multiplicity and `⊥1` counting classes: the guarded partition
  (`splitOrVarPointMultiplicity`); the star count, `oneStar`, the guard set and the function fail
  (`splitCountSeparator`, `splitOrVarPointSeparators`); the kernel is strictly coarser
  (`splitOrVarPointSeparators`);
- `⊥R` in both readings: the guarded partition (`splitOrVarPointRoots`); `oneStar`, the star count
  and the guard set fail (`splitOrVarPointSeparators`), the function by #566's `functionSeparator`;
- `⊥fin`: every interface, as it always holds (`splitOrVarPointFin`);
- entry support and `⊥1` on sets of entries: the sharing (`splitOrVarPointEntries`); the guarded
  incidence, the guarded partition and the function fail (`varPointEntriesSeparator`,
  `varPointOneSeparator`).

The table claims "minimum" only among the seven stated maps, each with its separator, and a kernel
only where one is stated.

**4. Compositionality**, not stated here. A composite is an execution of the wired cut
(`CompositeExecution`), whose classes D-3's Lemma A describes; `CaseTyped.ContextualCuts` states and
proves the first two points below over every composite, and that the entry kernels are no
congruence. By hand: the third point, and the sharing's compositionality (#564's header). Open: a
converse or full abstraction, and the preservation of this module's observations under cut contexts.
#564's hand analysis, read again here:
- *the function with the guard partition is compositional*: the composite's blocks are the nonempty
  `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`, a value `c = θgₖ` with `f c = θtₖ = ψg'ⱼ` giving a unifier of `tₖ` and `g'ⱼ`,
  which factors through their mgu `σ`, so `c` is an instance of `σgₖ`; conversely every instance of
  `σgₖ` is one of `gₖ` that `f` sends into `⟦g'ⱼ⟧`. By `outputMeetsSemantic` the pairs `(k, j)` with
  `tₖ ~ g'ⱼ` are themselves read off `f` and the blocks [Lean:
  `ContextualCuts.guardedPartitionLaw`];
- *the star count is not*: the constant `inl ⋆` and the identity on `2`, each followed by the split
  identity of `2`, give one star and two [Lean: `ContextualCuts.splitCutSeparator`];
- *the guards up to renaming are not*: `[(inl x, x), (inr y, ⋆)]` and `[(inl x, ⋆), (inr y, ⋆)]`,
  `x, y : 1`, have one function and one guard set, and followed by `[+i(⋆), −o(w)]`, `w` a closed
  value (a variable would break determinacy), give the guards `{inl ⋆, inr y}` and `{inl x, inr y}`
  [hand].

**Which observation, which reading, which equality.** Each statement names its interface, its
observation, its test class and the fragment, #564's list presentations. The observations are
ES2022's raw ones, not the regime's pole `P_sh`, which every arrow of the fragment passes at every
sequent test. Extensional equality stays the equality for functional substitution (`≃_c`, the
function's kernel); the raw execution and its provenance keep their own equality, the agreement of
each observation. No test is restricted to make an observation descend to `≃_c`: the classes are
B18's tests, restricted only as stated below.

**Source contract.**
- The review of #557 (review 6177802951), item 5: "specify a nontrivial, compositionally useful
  interface (for example guarded star incidence plus variable sharing, with a finite fragment and
  explicit test class). Prove a contextual sufficiency theorem or find a separator; do not use the
  whole original constellation or the entire observation profile as a vacuous solution." And: "Do
  not add arbitrary restrictions just to make the observation descend to ≃c. Retain functional
  substitution at ≃c, and raw execution/provenance at its own equality. No claims about dependent
  types, HoTT or C3 completion."
- #58's B1.5: "Claim "minimum" only relative to a specified set of forgetting maps and matching
  negative tests."
- The co-points and the sequent's tests, none changed: `GuardFamily`, `WellSortedFamily`,
  `DisjointFamily` and `ExhaustiveFamily` (`CaseTyped.Patterns`, ll. 63, 66, 71 and 80);
  `familyConsumers` and `point` (`CaseTyped.Constellations`, ll. 260 and 245); `InT`, `IsValue`
  and `InstanceSet` (`CaseTyped.Sorts`, ll. 382, 357 and 392); `caseType`, `coPoints` and
  `placedTestsC` (`CaseTyped.Behaviours`, ll. 88, 95 and 181); `typeMembers` and
  `arrowSequentTests` (`CaseTyped.Targets`, ll. 430 and 1286); G2′'s two directions,
  `coPoints_of_shape` and `shape_of_coPoints` (`CaseTyped.CoPoints`, ll. 537 and 548).
- #564's specification, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `caseStars`,
  `InFragment`, `inputTest`, `TestClass`, `SequentTestAt`, `MatchesAt` and `CensusLink` (ll. 296,
  300, 306, 337, 342, 351, 357 and 363); `outputEntry`, `guardEntry` and `starEntry` (ll. 405,
  410 and 414); the interfaces `functionOf`, `starCount`, `oneStar`, `blockOf`, `guardPartition`,
  `guardedPartition`, `guardSet`, `guardedIncidence` and `sharing` (ll. 504–551); `AgreeEntries`,
  `FragmentContract` and `RefinesOn` (ll. 558, 571 and 582).
- #557's and #561's, none changed: `Classes`, `OnStars`, `AgreeOneClasses`, `AgreeOne` and
  `AgreeMultiplicity` (`CaseTyped.ConstantSplitCensus`, ll. 251, 258, 476, 481 and 486);
  `MatchesBoth`, `AgreeRoots` and `AgreeRootsClasses` (`CaseTyped.BoundaryTestCensus`, ll. 221,
  241 and 247).
- The observations, none changed: `OrthogonalOne`, `OrthogonalFinClasses` and `SingleEntry`
  (`TranscendentalSyntax.Orthogonality`, ll. 238, 261 and 84; ES2022 Def 5.1, thesis §69.4);
  `rayInjectiveExecution` (`TranscendentalSyntax.Execution`, l. 659), of the union `⊎` (ES2022
  Notation 2.10, Defs 2.27 and 5.1).

**What is not claimed.**
- Any proof here: every statement is a `Prop`.
- *Tests beyond the classes stated*: the split co-points are taken in G2′'s normal form
  (`familyConsumers` of the split, without pads or blank stars, as `shape_of_coPoints` gives them up
  to `~E`), and a test `~E` to one is not claimed; points with variables are taken with `∅` or `ε`
  only, not with a split; selections that miss a boundary colour are not stated.
- *A kernel where none is stated*: the kernels of `⊥1`, `⊥R` and the entries over
  `SplitOrVarPointTestClass` are not stated; "minimum" is among the seven stated maps only, with the
  separators.
- *That the sharing is a solution*: it is the constellation up to renaming and reindexing; the table
  states that the entries over `SplitOrVarPointTestClass` need it among the stated maps, not that
  it compresses.
- *Compositionality in Lean* here: none. `CaseTyped.ContextualCuts` proves the guarded partition's
  law and the star count's counterexample over every composite; the rest stays by hand.
- No closure of B1.5 or of C3; nothing about HoTT, dependent types or identity types; nothing at N.
  No universal property at the raw observation.
- A change to any definition or statement: Gate 0, the targets, `OrthogonalOne`, `EquivC`,
  `CaseArrow`, `coPoints`, and the statements of #557, #561, #564 and #566 are as they were.

**Choices made here.**
- *The split's consumers sit at `8s + 3` in the union* with an arrow: `splitTest` is written in
  B18's shape `P ⊎ (H ⊎ ∅)`, as #561's and #564's tests, so that its `ε` case is #564's
  `inputTest c true` by definition, `ε` being the split `[(x : B)]`.
- *A matched star is told by unification with the point* (`MatchesAt`, #564's); with a point with
  variables, several stars match.
- *The classes at a split test are indexed by a type* (`SplitIndex`), not counted by a number, so
  that no decision of unifiability is needed; class multiplicity is a bijection of classes.
- *An entry with a variable is stated through a principal unifier* (`PrincipalUnifier`), every
  unifier of the two terms factoring through it, which fixes the entry up to renaming.
- *`HMGU` is a hypothesis* of the statements that read an entry, as in #557, #561 and #564.

**Choice.** As in #557, #561 and #564, the library's class carrier depends on `Classical.choice`,
through its correctness, and so do the observations and `rayInjectiveExecution`: every declaration
here that mentions a class, an entry or an observation depends on it.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `IsSplit`, `splitTest`, `SplitTestClass`, `ClosedTestClass`,
`VarPointTestClass` and `SplitOrVarPointTestClass` (S0.sequent); `OutputMeets`, `SplitLink`,
`MatchedPair`, `LegIndex`, `LoneIndex`, `SplitIndex`, `PrincipalUnifier`, `consumerEntry`,
`splitCensusAt` and `varPointCensusAt` (S0.exec); the fixtures `discreteTwo`, `splitIdTwo`,
`splitConstTwo`, `splitSwapTwo`, `constTwo`, `idTwo`, `idOne`, `constOne`, `constGuardsTwo` and
`sharedGuardsTwo` (calibration data). Generated, each stated here and proved, its proof `X_holds` in
`CaseTyped.ContextualSufficiencyFullProofs` (item 1), `CaseTyped.ContextualSufficiencyFullTable`
(items 2 and 3) or a calibration: `splitTestAdmissible`, `splitPoleConstant` and
`varPointTestAdmissible` (G0.roles, given S0.*); `outputMeetsSemantic`, `splitMultiplicityAt`,
`splitMultiplicityStated`, `splitOrVarPointMultiplicity` and `splitOrVarPointFin` (G1.eqc, given
S0.*); `splitCensus`, `varPointCensus`, `splitOrVarPointRoots` and `splitOrVarPointEntries` (G1.eqc,
given S0.* and L.hMGU). Calibration: `splitCountSeparator`, `splitKernelCoarser` and
`splitOrVarPointSeparators` (G1.eqc, given S0.* and L.hMGU where an entry is read);
`varPointEntriesSeparator` and `varPointOneSeparator` (G1.eqc, given S0.* and L.hMGU).

**Imports.** `CaseTyped.ContextualSufficiency`, for #564's fragment, tests, interfaces, agreements
and contract, and through it #557's and #561's carrier and agreements, the regime's definitions and
`TranscendentalSyntax.Orthogonality`. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency

/-! ## The test classes -/

/-- **An exhaustive disjoint split at `B`** (support; ledger S0.sequent; TFa's G2′): a nonempty
family of guards, each in `T_B` under its own context, pairwise non-unifiable, and covering every
closed value of `B`. Its consumers are a co-point of `B` (G2′'s (⇐), `coPoints_of_shape`). -/
def IsSplit (B : CaseSort genSignature.Base) (G : GuardFamily genSignature) : Prop :=
  G ≠ [] ∧ WellSortedFamily genSignature B G ∧ DisjointFamily genSignature G ∧
    ExhaustiveFamily genSignature B G

/-- **The test `[−i(c)] ⊎ (H ⊎ ∅)`, `H` the consumers of the family `G`** (support; ledger
S0.sequent): R_c⁺'s point of `c` at the input joined, in B18's shape, with the consumers
`[+o(h₀)] + … + [+o(hₘ₋₁)]` at the output. In the union with an arrow, the consumer `s` is at
`8s + 3`. With `G = [(Γ, x)]`, `x : B`, it is #564's `inputTest c true`, by definition. -/
def splitTest (c : Term signature) (G : GuardFamily genSignature) : RawConstellation signature :=
  (point (rootSite 0) c).disjointUnion
    ((familyConsumers (rootSite 1) G).disjointUnion (emptyConstellation signature))

/-- **The split tests at `A → B`** (support; ledger S0.sequent): `c` a closed value of `A`, `G` an
exhaustive disjoint split at `B`. -/
def SplitTestClass (A B : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  ∃ c G, IsValue genSignature A c ∧ IsSplit B G ∧ X = splitTest c G

/-- **The closed points with every co-point** (support; ledger S0.sequent): #564's tests, with `∅`
or `ε`, and the split tests. Up to `~E`, these are all the co-points (G2′). -/
def ClosedTestClass (A B : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  TestClass A X ∨ SplitTestClass A B X

/-- **The typed points with `∅` or `ε`** (support; ledger S0.sequent): `[−i(p)] ⊎ (Q ⊎ ∅)`, `p` a
term of `T_A` under a context `Δ`, possibly with variables, and `Q` the co-point `∅` or `ε`. A
closed value is such a `p`, so #564's class is in it. -/
def VarPointTestClass (A : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  ∃ (Δ : SortCtx genSignature) (p : Term signature) (e : Bool),
    InT genSignature Δ A p ∧ X = inputTest p e

/-- **The split tests or the typed points with `∅` or `ε`** (support; ledger S0.sequent): the union
of the two classes that items 1 and 2 reach, `FullTestClass` when stated, renamed after the review
of #570. A selected subfamily of B18's tests, not all of them: a point with variables against a
split is not in it, nor is a test only `~E` to one of these. -/
def SplitOrVarPointTestClass (A B : CaseSort genSignature.Base) (X : RawConstellation signature) :
    Prop :=
  SplitTestClass A B X ∨ VarPointTestClass A X

/-! ## 1. Split co-points: the census -/

/-- **The output of the star `k` meets the consumer `s`** (support; ledger S0.exec): `tₖ` unifies
with `hₛ`, their variables kept apart. -/
def OutputMeets (l : Cases) (G : GuardFamily genSignature) (k s : Nat) : Prop :=
  ∃ p h, l[k]? = some p ∧ G[s]? = some h ∧ LocalisedStellar.Unifiable p.2 h.2

/-- **The links at a split test, one orientation** (support; ledger S0.exec): the guard `(2k, 0)` of
a matched star with the point `(1, 0)`, and every output `(2k, 1)` with every consumer `(8s + 3, 0)`
that it meets. -/
def SplitLink (l : Cases) (c : Term signature) (G : GuardFamily genSignature)
    (a b : Nat × Nat) : Prop :=
  (∃ k, MatchesAt l c k ∧ a = (2 * k, 0) ∧ b = (1, 0)) ∨
    (∃ k s, OutputMeets l G k s ∧ a = (2 * k, 1) ∧ b = (8 * s + 3, 0))

/-- **The matched star `k` and the consumer `s` that holds its output** (support; ledger S0.exec):
`σ` sends `gₖ` to `c`, and `tₖσ = f c` unifies with `hₛ`. -/
def MatchedPair (l : Cases) (c : Term signature) (G : GuardFamily genSignature) (k s : Nat) :
    Prop :=
  ∃ p h σ, l[k]? = some p ∧ G[s]? = some h ∧ Term.subst σ p.1 = c ∧
    LocalisedStellar.Unifiable (Term.subst σ p.2) h.2

/-- **The legs at a split test** (support; ledger S0.exec): an unmatched star `j` and a consumer `s`
that its output meets. -/
abbrev LegIndex (l : Cases) (c : Term signature) (G : GuardFamily genSignature) : Type :=
  {q : Nat × Nat // ¬ MatchesAt l c q.1 ∧ OutputMeets l G q.1 q.2}

/-- **The lone consumers** (support; ledger S0.exec): those that no output meets. -/
abbrev LoneIndex (l : Cases) (G : GuardFamily genSignature) : Type :=
  {s : Nat // s < G.length ∧ ∀ k, ¬ OutputMeets l G k s}

/-- **The index of the classes at a split test** (support; ledger S0.exec): `none` for the matched
star's class, then the legs and the lone consumers. Its size is #564's hand count
`1 + Σ_{j ≠ k₀} #{s : tⱼ ~ hₛ} + #{s : no tₖ ~ hₛ}`. -/
abbrev SplitIndex (l : Cases) (c : Term signature) (G : GuardFamily genSignature) : Type :=
  Option (LegIndex l c G ⊕ LoneIndex l G)

/-- **A principal unifier of `t` and `h`, their variables kept apart** (support; ledger S0.exec):
`σ` on `t`'s side and `ρ` on `h`'s unify them, and every unifier factors through them. -/
def PrincipalUnifier (t h : Term signature) (σ ρ : Nat → Term signature) : Prop :=
  Term.subst σ t = Term.subst ρ h ∧
    ∀ σ' ρ' : Nat → Term signature, Term.subst σ' t = Term.subst ρ' h →
      ∃ μ : Nat → Term signature, (∀ x, σ' x = Term.subst μ (σ x)) ∧
        ∀ y, ρ' y = Term.subst μ (ρ y)

/-- **The consumer `[+o(h)]` up to renaming, as an entry** (support; ledger S0.exec). -/
def consumerEntry (h : Term signature) : UnorderedAlphaStar signature :=
  Quotient.mk _ (unaryStar (LocalisedStellar.siteRay true (rootSite 1) h))

/-- **The census against `[−i(c)] ⊎ (H ⊎ ∅)`** (support; ledger S0.exec): the body of `splitCensus`.
- *the match*: exactly one star matches `c`, and exactly one consumer holds its output `f c`;
- for every selection of both boundary sites' colours in both polarities:
  - *the links* (the selected colours): exactly the split links, in either orientation;
  - *the classes* (class multiplicity): one class `cls i` for each index `i : SplitIndex`, distinct,
    and no other;
  - *the matched class*: the matched star with the point and its consumer, `[2k₀, 1, 8s₀ + 3]` with
    two edges, closed, with entry `[]`;
  - *a leg* `(j, s)`: `[2j, 8s + 3]` with one edge, its entry the guard ray `[+i(gⱼσ)]` for a
    principal unifier `σ` of `tⱼ` and `hₛ`;
  - *a lone consumer* `s`: `[8s + 3]` alone, its entry its own ray `[+o(hₛ)]`. -/
def splitCensusAt (l : Cases) (c : Term signature) (G : GuardFamily genSignature) : Prop :=
  (∃ k s, MatchedPair l c G k s ∧ ∀ k' s', MatchedPair l c G k' s' → k' = k ∧ s' = s) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      (∀ a b, ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel a b ↔
        SplitLink l c G a b ∨ SplitLink l c G b a) ∧
      ∃ cls : SplitIndex l c G → Classes Asel (caseStars l) (splitTest c G),
        (∀ d, ∃ i, d = cls i) ∧ (∀ i i', cls i = cls i' → i = i') ∧
        (∀ k s, MatchedPair l c G k s →
          OnStars (cls none) [2 * k, 1, 8 * s + 3] 2 ∧
            ∀ hMGU : HMGU, rayInjectiveExecution hMGU (cls none) = UnorderedAlphaStar.empty) ∧
        (∀ q : LegIndex l c G,
          OnStars (cls (some (Sum.inl q))) [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
            ∀ hMGU : HMGU, ∃ p h σ ρ, l[q.1.1]? = some p ∧ G[q.1.2]? = some h ∧
              PrincipalUnifier p.2 h.2 σ ρ ∧
              rayInjectiveExecution hMGU (cls (some (Sum.inl q))) =
                guardEntry (Term.subst σ p.1)) ∧
        ∀ s : LoneIndex l G,
          OnStars (cls (some (Sum.inr s))) [8 * s.1 + 3] 0 ∧
            ∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧
              rayInjectiveExecution hMGU (cls (some (Sum.inr s))) = consumerEntry h.2

/-! ## 1. Split co-points: the statements -/

/-- **Every split test is a test of the sequent** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `splitTestAdmissible_holds`; ledger G0.roles, given
S0.*):
`[−i(c)]` is a closed point of `⟦A⟧`'s basis, and an exhaustive disjoint split's consumers are a
co-point of `B` (G2′'s (⇐), `coPoints_of_shape`), so `[−i(c)] ⊎ (H ⊎ ∅)` is a test of `⊢ A^⊥, B`
by `arrowSequentTests`. -/
def splitTestAdmissible : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (X : RawConstellation signature), SplitTestClass A B X →
    SequentTestAt A B X

/-- **The regime's pole separates nothing at the split tests** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `splitPoleConstant_holds`; ledger G0.roles, given
S0.*): every arrow of the fragment passes every split test under `P_sh`, being a member of the
sequent and the test a test of it. So the raw observations below are kept apart from `P_sh`. -/
def splitPoleConstant : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ X, SplitTestClass A B X → PSh (arrowLocation (arrowTyping A B) 0 1) (caseStars l) X

/-- **The census at the split tests** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `splitCensus_holds`; ledger G1.eqc, given S0.* and
L.hMGU; the brief:
"The census: the classes and their entries. Check #564's hand count before you rely on it"): for
every arrow `l` of the fragment at `A → B`, every closed value `c` of `A` and every exhaustive
disjoint split `G` at `B`, `splitCensusAt l c G`.

*By hand.* A star of the arrow has one `+i` ray and one `−o` ray, the point one `−i` ray and each
consumer one `+o` ray, so a diagram is a path `point – k – s` or a part of one. A saturated diagram
with the matched star `k₀` has its guard linked to the point, and its output to some consumer `s`
with `tₖ₀ ~ hₛ`; it is correct exactly when `f c ∈ ⟦hₛ⟧`, so for `s = s₀` only. A saturated diagram
with an unmatched star `j` links its output to some `s` with `tⱼ ~ hₛ`, and its guard stays free:
the leg, correct by the unifier. A consumer that some output meets lies only in diagrams with that
star; one that none meets is a class alone. The labels tell the classes apart. -/
def splitCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ c G, IsValue genSignature A c → IsSplit B G → splitCensusAt l c G

/-- **The census reads the function and the guard partition only** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `outputMeetsSemantic_holds`; ledger G1.eqc, given
S0.*; the brief: "Or something finer, if the outputs' unification with the patterns matters beyond
the function, as it may at sorts with one closed value. Find out, and say which"): for an arrow of
the fragment and a well-sorted family at `B`, an output `tₖ` meets a guard `hₛ` exactly when the
function sends some value of `gₖ`'s block into `⟦hₛ⟧`. *By hand:* two terms of `T_B` that unify have
a common closed sorted instance, the sorted grounding of the unifier
(`SortOracle.subst_sortedGrounding_of_inT`), and a closed instance of `tₖ` is `f` of the same
instance of `gₖ`, the case being determinate; conversely a common instance unifies them. -/
def outputMeetsSemantic : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ G, WellSortedFamily genSignature B G →
      ∀ k s, OutputMeets l G k s ↔ ∃ p h, l[k]? = some p ∧ G[s]? = some h ∧
        ∃ v w, blockOf A p.1 v ∧ functionOf A B l v w ∧ InstanceSet genSignature h.1 h.2 w

/-- **Class multiplicity at a split test: the index of the classes** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `splitMultiplicityAt_holds`; ledger G1.eqc, given
S0.*): two arrows of the fragment have equally many classes against a split test exactly when
their indices `SplitIndex` are in bijection. *By hand:* `splitCensus`. -/
def splitMultiplicityAt : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l l', InFragment A B l → InFragment A B l' →
      ∀ c G, IsValue genSignature A c → IsSplit B G →
        (AgreeMultiplicity Asel (caseStars l) (caseStars l') (splitTest c G) ↔
          Nonempty (IndexBijection (SplitIndex l c G) (SplitIndex l' c G)))

/-- **Class multiplicity over the closed points with every co-point: the function with the guard
partition, and the stated maps that refine it** (generated, proved in
`CaseTyped.ContextualSufficiencyFullProofs`: `splitMultiplicityStated_holds`; ledger G1.eqc, given
S0.*): the guarded
partition meets B1.5's contract for class multiplicity over `ClosedTestClass`, and so do the guarded
incidence and the sharing, each of which refines it on the fragment. *By hand:* against `∅` or `ε`
the classes are the stars (#564's `multiplicityKernel`), and the blocks are the stars, being
pairwise disjoint and nonempty; at a split test, a bijection of the stars keeping their blocks
keeps the matched star and, by `outputMeetsSemantic`, which consumers each output meets, so it
gives one of the indices. The guard set fixes the blocks, a guard's block being its instances. -/
def splitMultiplicityStated : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    FragmentContract A B (guardedPartition A B) (ClosedTestClass A B) (AgreeMultiplicity Asel) ∧
      FragmentContract A B (guardedIncidence A B) (ClosedTestClass A B)
        (AgreeMultiplicity Asel) ∧
      FragmentContract A B sharing (ClosedTestClass A B) (AgreeMultiplicity Asel) ∧
      RefinesOn A B (guardedIncidence A B)
        (fun l l' => guardedPartition A B l = guardedPartition A B l') ∧
      RefinesOn A B sharing (fun l l' => guardedPartition A B l = guardedPartition A B l')

/-! ## 1. Split co-points: the fixtures and separators -/

/-- **The discrete split of `2`**, `[+o(inl ⋆)] + [+o(inr ⋆)]` (support; ledger calibration). -/
abbrev discreteTwo : GuardFamily genSignature :=
  [((fun _ => none), inlTerm unitTerm), ((fun _ => none), inrTerm unitTerm)]

/-- **The split identity of `2`**, `[(inl ⋆, inl ⋆), (inr ⋆, inr ⋆)]` (support; ledger
calibration). -/
abbrev splitIdTwo : Cases :=
  [(inlTerm unitTerm, inlTerm unitTerm), (inrTerm unitTerm, inrTerm unitTerm)]

/-- **The split constant `inl ⋆` on `2`**, `[(inl ⋆, inl ⋆), (inr ⋆, inl ⋆)]` (support; ledger
calibration). -/
abbrev splitConstTwo : Cases :=
  [(inlTerm unitTerm, inlTerm unitTerm), (inrTerm unitTerm, inlTerm unitTerm)]

/-- **The swap of `2`**, `[(inl ⋆, inr ⋆), (inr ⋆, inl ⋆)]` (support; ledger calibration). -/
abbrev splitSwapTwo : Cases :=
  [(inlTerm unitTerm, inrTerm unitTerm), (inrTerm unitTerm, inlTerm unitTerm)]

/-- **The constant `inl ⋆` on `2`, one star**, `[(x, inl ⋆)]` (support; ledger calibration). -/
abbrev constTwo : Cases := [(X, inlTerm unitTerm)]

/-- **The identity of `2`, one star**, `[(x, x)]` (support; ledger calibration). -/
abbrev idTwo : Cases := [(X, X)]

/-- **At split tests the star count, `oneStar`, the guard set and the function do not meet the
contract for class multiplicity** (calibration, proved in
`CaseTyped.ContextualSufficiencyFullCalibration`: `splitCountSeparator_holds`; ledger G1.eqc, given
S0.*; it checks #564's hand example): at `2 → 2`, the split identity, the split
constant and the one-star constant are arrows of the fragment, and the discrete split of `2` is an
exhaustive disjoint split; the split identity and the split constant have one guard set and two
stars each, and at `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)` the split constant has three
classes and the split identity two; the one-star constant and the split constant have one function.
So for every selection of both boundary sites' colours, none of the star count, `oneStar`, the guard
set and the function meets the contract for class multiplicity over `ClosedTestClass`.

*By hand, from `splitCensus`:* the split constant has the matched class, the leg of its second star
to the consumer `inl ⋆`, and the consumer `inr ⋆` alone; the split identity has the matched class
and the leg of its second star to `inr ⋆`. The one-star constant and the split constant have one
star against two at an `ε` test (#564's `multiplicityKernel`). -/
def splitCountSeparator : Prop :=
  InFragment Fixtures.two Fixtures.two splitIdTwo ∧
    InFragment Fixtures.two Fixtures.two splitConstTwo ∧
    InFragment Fixtures.two Fixtures.two constTwo ∧ IsSplit Fixtures.two discreteTwo ∧
    guardSet splitIdTwo = guardSet splitConstTwo ∧
    functionOf Fixtures.two Fixtures.two constTwo =
      functionOf Fixtures.two Fixtures.two splitConstTwo ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      Nonempty (IndexBijection
        (Classes Asel (caseStars splitConstTwo) (splitTest (inlTerm unitTerm) discreteTwo))
        (Fin 3)) ∧
      Nonempty (IndexBijection
        (Classes Asel (caseStars splitIdTwo) (splitTest (inlTerm unitTerm) discreteTwo))
        (Fin 2)) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two starCount
        (ClosedTestClass Fixtures.two Fixtures.two) (AgreeMultiplicity Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two oneStar
        (ClosedTestClass Fixtures.two Fixtures.two) (AgreeMultiplicity Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two guardSet
        (ClosedTestClass Fixtures.two Fixtures.two) (AgreeMultiplicity Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two (functionOf Fixtures.two Fixtures.two)
        (ClosedTestClass Fixtures.two Fixtures.two) (AgreeMultiplicity Asel)

/-- **The guarded partition is not the kernel of class multiplicity** (calibration, proved in
`CaseTyped.ContextualSufficiencyFullCalibration`: `splitKernelCoarser_holds`; ledger G1.eqc, given
S0.*): at `2 → 2`, the split identity and the swap are arrows of the fragment with two
functions, so two guarded partitions, and for every selection of both boundary sites' colours they
have equally many classes against every test of `ClosedTestClass`. So the kernel of class
multiplicity over the closed points with every co-point is strictly coarser than the guarded
partition, and "minimum" holds only among the stated maps. *By hand, from `splitCensus`:* both
have two stars and closed outputs that cover `2`; each unmatched output meets exactly one consumer
of an exhaustive disjoint split, and no consumer is lone, so both have two classes at every split
test, and two against `∅` or `ε`. -/
def splitKernelCoarser : Prop :=
  InFragment Fixtures.two Fixtures.two splitIdTwo ∧
    InFragment Fixtures.two Fixtures.two splitSwapTwo ∧
    functionOf Fixtures.two Fixtures.two splitIdTwo ≠
      functionOf Fixtures.two Fixtures.two splitSwapTwo ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ X, ClosedTestClass Fixtures.two Fixtures.two X →
        AgreeMultiplicity Asel (caseStars splitIdTwo) (caseStars splitSwapTwo) X

/-! ## 2. Points with variables -/

/-- **The census against `[−i(p)] ⊎ (Q ⊎ ∅)`, `p` a typed point** (support; ledger S0.exec): the
body of `varPointCensus`.
- *the match*: some star matches `p`, possibly several;
- for every selection of both boundary sites' colours in both polarities:
  - *the links*: exactly #564's census links, with `p` for `c`;
  - *the classes*: one class `cls k` for each star `k`, distinct, and no other;
  - *a matched star*: with the point, `[2k, 1]` with one edge, and with `ε` the consumer too,
    `[2k, 1, 3]` with two edges; against `∅` its entry is the output `[−o(tσ)]` for a principal
    unifier `σ` of its guard and `p`, against `ε` it is `[]`;
  - *an unmatched star*: as #564's, alone or with `ε`, its entry the star or its guard ray. -/
def varPointCensusAt (l : Cases) (p : Term signature) (e : Bool) : Prop :=
  (∃ k, MatchesAt l p k) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      (∀ a b, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b ↔
        CensusLink l p e a b ∨ CensusLink l p e b a) ∧
      ∃ cls : Fin l.length → Classes Asel (caseStars l) (inputTest p e),
        (∀ d, ∃ k, d = cls k) ∧ (∀ k k', cls k = cls k' → k = k') ∧
        ∀ (k : Fin l.length) (q : Term signature × Term signature), l[(k : Nat)]? = some q →
          (MatchesAt l p k →
            OnStars (cls k) (cond e [2 * (k : Nat), 1, 3] [2 * (k : Nat), 1]) (cond e 2 1) ∧
            ∀ hMGU : HMGU,
              (e = true → rayInjectiveExecution hMGU (cls k) = UnorderedAlphaStar.empty) ∧
              (e = false → ∃ σ ρ, PrincipalUnifier q.1 p σ ρ ∧
                rayInjectiveExecution hMGU (cls k) = outputEntry (Term.subst σ q.2))) ∧
          (¬ MatchesAt l p k →
            OnStars (cls k) (cond e [2 * (k : Nat), 3] [2 * (k : Nat)]) (cond e 1 0) ∧
            ∀ hMGU : HMGU,
              rayInjectiveExecution hMGU (cls k) = cond e (guardEntry q.1) (starEntry q))

/-- **Every typed point with `∅` or `ε` is a test of the sequent** (generated, proved in
`CaseTyped.ContextualSufficiencyFullTable`: `varPointTestAdmissible_holds`; ledger G0.roles, given
S0.*): `[−i(p)]`, `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers`), and `∅` and `ε` are
co-points of every type, so `[−i(p)] ⊎ (Q ⊎ ∅)` is a test of `⊢ A^⊥, B` by `arrowSequentTests`. -/
def varPointTestAdmissible : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (X : RawConstellation signature), VarPointTestClass A X →
    SequentTestAt A B X

/-- **The census at the typed points** (generated, proved in
`CaseTyped.ContextualSufficiencyFullTable`: `varPointCensus_holds`; ledger G1.eqc, given S0.* and
L.hMGU; #564's hand argument: "with `∅` or `ε`, each star whose guard unifies with the point makes
one class with a copy of it, and the others are as above, so one class per star again; the entries
then depend on how each guard unifies with the point"): for every arrow `l` of the fragment at
`A → B`, every typed point `p` of `A` and both co-points, `varPointCensusAt l p e`. *By hand:* a
star's guard ray has the point as its only partner and its output ray `ε` as its only partner, so
the classes around one star are #564's; the point and `ε` lie only in classes with a star, `p`
having a closed instance that some guard matches. -/
def varPointCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ (Δ : SortCtx genSignature) (p : Term signature), InT genSignature Δ A p →
      ∀ e : Bool, varPointCensusAt l p e

/-- **The identity of `1`, `[(x, x)]`, `x : 1`** (support; ledger calibration). -/
abbrev idOne : Cases := [(X, X)]

/-- **The constant `⋆` on `1`, `[(x, ⋆)]`, `x : 1`** (support; ledger calibration). -/
abbrev constOne : Cases := [(X, unitTerm)]

/-- **At one star, the entries at the typed points need more than the function** (calibration,
proved in `CaseTyped.ContextualSufficiencyFullTableCalibration`: `varPointEntriesSeparator_holds`;
ledger G1.eqc, given S0.* and L.hMGU): at `1 → 1`, `[(x, x)]` and `[(x, ⋆)]`, `x : 1`, are arrows of
the fragment with one star each, one function, one guard set, so one guarded incidence and one
guarded partition; against the generic point `[−i(y)] ⊎ (∅ ⊎ ∅)`, `y : 1`, their entries are
`{[−o(y)]}` and `{[−o(⋆)]}`, which differ. So for every selection of both boundary sites' colours
and every `hMGU`, neither the guarded incidence nor the guarded partition meets the contract for
entry support over the typed points, and #564's kernel of entries at one star, one function, does
not hold there. -/
def varPointEntriesSeparator : Prop :=
  InFragment .one .one idOne ∧ InFragment .one .one constOne ∧
    guardedIncidence .one .one idOne = guardedIncidence .one .one constOne ∧
    guardedPartition .one .one idOne = guardedPartition .one .one constOne ∧
    VarPointTestClass .one (inputTest X false) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ AgreeEntries hMGU Asel (caseStars idOne) (caseStars constOne) (inputTest X false) ∧
      ¬ FragmentContract .one .one (guardedIncidence .one .one) (VarPointTestClass .one)
        (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract .one .one (guardedPartition .one .one) (VarPointTestClass .one)
        (AgreeEntries hMGU Asel)

/-- **`[(inl y, inl ⋆), (inr z, inl ⋆)]` at `2 → 2`, `y, z : 1`** (support; ledger calibration). -/
abbrev constGuardsTwo : Cases :=
  [(inlTerm X, inlTerm unitTerm), (inrTerm X, inlTerm unitTerm)]

/-- **`[(inl y, inl y), (inr z, inl ⋆)]` at `2 → 2`, `y, z : 1`** (support; ledger calibration). -/
abbrev sharedGuardsTwo : Cases :=
  [(inlTerm X, inlTerm X), (inrTerm X, inlTerm unitTerm)]

/-- **At the typed points, `⊥1` on sets of entries needs more than the guarded incidence**
(calibration, proved in `CaseTyped.ContextualSufficiencyFullTableCalibration`:
`varPointOneSeparator_holds`; ledger G1.eqc, given S0.* and L.hMGU): at `2 → 2`, the two
presentations above are arrows of the fragment with one function, the constant `inl ⋆`, and one
guard set, so one guarded incidence, and two stars each; against the generic point
`[−i(x)] ⊎ (∅ ⊎ ∅)`, `x : 2`, both stars of each match, and the entries are `{[−o(inl ⋆)]}` for the
first and `{[−o(inl y)], [−o(inl ⋆)]}` for the second: `⊥1` on sets of entries holds for the first
and not for the second. So for every selection of both boundary sites' colours and every `hMGU`, the
guarded incidence does not meet the contract for `⊥1` on sets of entries over the typed points; at a
closed point `oneStar` decides it (#566's `orthogonalOneKernel`). -/
def varPointOneSeparator : Prop :=
  InFragment Fixtures.two Fixtures.two constGuardsTwo ∧
    InFragment Fixtures.two Fixtures.two sharedGuardsTwo ∧
    guardedIncidence Fixtures.two Fixtures.two constGuardsTwo =
      guardedIncidence Fixtures.two Fixtures.two sharedGuardsTwo ∧
    VarPointTestClass Fixtures.two (inputTest X false) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      OrthogonalOne hMGU Asel (caseStars constGuardsTwo) (inputTest X false) ∧
      ¬ OrthogonalOne hMGU Asel (caseStars sharedGuardsTwo) (inputTest X false) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two (guardedIncidence Fixtures.two Fixtures.two)
        (VarPointTestClass Fixtures.two) (AgreeOne hMGU Asel)

/-! ## 3. The table over the split tests and the typed points -/

/-- **Class multiplicity and `⊥1` counting classes over `SplitOrVarPointTestClass`: the guarded
partition** (generated, proved in `CaseTyped.ContextualSufficiencyFullTable`:
`splitOrVarPointMultiplicity_holds`; ledger G1.eqc, given S0.*): the guarded partition meets the
contract for class multiplicity and for `⊥1` counting classes over `SplitOrVarPointTestClass`. *By
hand:* at a typed point there is one class per star (`varPointCensus`), and the blocks are the
stars; at a split test, `splitMultiplicityStated`. One class is a matter of the count. -/
def splitOrVarPointMultiplicity : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B)
        (AgreeMultiplicity Asel) ∧
      FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B)
        (AgreeOneClasses Asel)

/-- **`⊥fin` over `SplitOrVarPointTestClass`: it always holds** (generated, proved in
`CaseTyped.ContextualSufficiencyFullTable`: `splitOrVarPointFin_holds`; ledger G1.eqc, given S0.*):
every arrow of the fragment has finitely many classes against every test of
`SplitOrVarPointTestClass`, so every interface meets the contract for it. *By hand:* the classes are
indexed by the stars, or by `SplitIndex`, whose legs and lone consumers are below the stars and the
consumers. -/
def splitOrVarPointFin : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l, InFragment A B l → ∀ X, SplitOrVarPointTestClass A B X →
      OrthogonalFinClasses Asel (caseStars l) X

/-- **`⊥R` in both readings over `SplitOrVarPointTestClass`: the guarded partition** (generated,
proved in `CaseTyped.ContextualSufficiencyFullTable`: `splitOrVarPointRoots_holds`; ledger G1.eqc,
given S0.* and L.hMGU): the guarded partition meets the contract for `⊥R`, on sets of entries and
counting classes, over `SplitOrVarPointTestClass`. *By hand:* every ray is coloured, so the roots
are `[]`; against a typed point with `∅` the matched output is an entry other than `[]`, so `⊥R`
fails for every arrow; with `ε` the entries are `[]` and the unmatched guard rays, so `⊥R` on
entries holds exactly when every guard unifies with `p`, which is the blocks' meeting `⟦p⟧`, and
counting classes exactly at one star; at a split test it holds, in both readings, exactly when there
is no leg and no lone consumer, which the guarded partition decides (`outputMeetsSemantic`). -/
def splitOrVarPointRoots : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ hMGU : HMGU,
      FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B)
          (AgreeRoots hMGU Asel) ∧
        FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B)
          (AgreeRootsClasses hMGU Asel)

/-- **Entry support and `⊥1` on sets of entries over `SplitOrVarPointTestClass`: the sharing**
(generated, proved in `CaseTyped.ContextualSufficiencyFullTable`: `splitOrVarPointEntries_holds`;
ledger G1.eqc, given S0.* and L.hMGU): the sharing, the stars up to renaming, meets the contract for
entry support and for `⊥1` on sets of entries over `SplitOrVarPointTestClass`. *By hand:* two arrows
with one sharing have stars that one bijection and one renaming per star identify; matching, meeting
a consumer, principal unifiers and the entries `[−o(tσ)]`, `[+i(gσ)]`, the stars and the guard rays
are carried by a renaming of a star, and the lone consumers are those that no output meets. -/
def splitOrVarPointEntries : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ hMGU : HMGU,
      FragmentContract A B sharing (SplitOrVarPointTestClass A B) (AgreeEntries hMGU Asel) ∧
        FragmentContract A B sharing (SplitOrVarPointTestClass A B) (AgreeOne hMGU Asel)

/-- **Over `SplitOrVarPointTestClass`, `oneStar`, the star count and the guard set do not meet the
contract for `⊥1` or `⊥R`, and the guarded partition is not the kernel of class multiplicity**
(calibration, proved in `CaseTyped.ContextualSufficiencyFullTableCalibration`:
`splitOrVarPointSeparators_holds`; ledger G1.eqc, given S0.* and L.hMGU):
- at `2 → 2`, the one-star identity `[(x, x)]` and constant `[(x, inl ⋆)]` are arrows of the
  fragment with one guard set, and against `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)` the
  identity has one class, with entry `[]`, and the constant two, the consumer `inr ⋆` being lone;
  so for every selection of both boundary sites' colours and every `hMGU`, none of `oneStar`, the
  star count and the guard set meets the contract for `⊥1` in both readings or for `⊥R` in both
  readings over `SplitOrVarPointTestClass`;
- the split identity and the swap of `2` have two functions and equally many classes against every
  test of `SplitOrVarPointTestClass`, two, so the kernel of class multiplicity over that class is
  strictly coarser than the guarded partition. -/
def splitOrVarPointSeparators : Prop :=
  InFragment Fixtures.two Fixtures.two idTwo ∧ InFragment Fixtures.two Fixtures.two constTwo ∧
    guardSet idTwo = guardSet constTwo ∧
    (∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ FragmentContract Fixtures.two Fixtures.two oneStar
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeOneClasses Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two oneStar
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeOne hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two oneStar
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeRoots hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two oneStar
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeRootsClasses hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two starCount
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeOneClasses Asel) ∧
      ¬ FragmentContract Fixtures.two Fixtures.two guardSet
        (SplitOrVarPointTestClass Fixtures.two Fixtures.two) (AgreeOneClasses Asel)) ∧
    functionOf Fixtures.two Fixtures.two splitIdTwo ≠
      functionOf Fixtures.two Fixtures.two splitSwapTwo ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ X, SplitOrVarPointTestClass Fixtures.two Fixtures.two X →
        AgreeMultiplicity Asel (caseStars splitIdTwo) (caseStars splitSwapTwo) X

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
