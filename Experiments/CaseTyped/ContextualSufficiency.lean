import Experiments.CaseTyped.BoundaryTestCensus

/-!
# R_c⁺: positive B1.5, interfaces of case-defined arrows over the sequent's tests, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states the step that the review of #557 (review
6177802951), item 5, sets: positive B1.5, "specify a nontrivial, compositionally useful interface
(for example guarded star incidence plus variable sharing, with a finite fragment and explicit test
class). Prove a contextual sufficiency theorem or find a separator; do not use the whole original
constellation or the entire observation profile as a vacuous solution." It is a statement-first
specification: every target and every fixture is a `def … : Prop`, stated before any proof. The
proofs are in `CaseTyped.ContextualSufficiencyProofs`, the fixtures' and separators' in
`CaseTyped.ContextualSufficiencyCalibration`, which nothing imports; each docstring names its proof.
Every declaration here is in the namespace `ContextualSufficiency`. **Status: all seventeen
statements are proved as stated, and none was found false. Seven in the first step:
`fragmentCharacterised`, `testClassAdmissible`, `poleConstant`, `classCensus`, `entryCensus` and
`multiplicityKernel`, in `CaseTyped.ContextualSufficiencyProofs`, and the separator
`countSeparator`, in `CaseTyped.ContextualSufficiencyCalibration`. The ten that the first step left
as targets, in the second: `observationCensus`, `orthogonalOneKernel`, `rootsKernel`,
`finConstant`, `epsilonEntriesKernel`, `entriesKernel` and `statedRefinements`, in
`CaseTyped.ContextualSufficiencyKernels`, and the separators `functionSeparator`,
`sharingSeparator` and `guardSeparator`, in `CaseTyped.ContextualSufficiencyKernelsCalibration`;
each docstring names its proof.** The module's code has not changed since the commit that stated
it.

**B1.5's contract.** #58's B1.5 asks for an interface `I`, a context operation, here `⊎`, and a
class of admissible external tests, and, for each selected observation `O`, tests "the falsifiable
contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`" (`FragmentContract`). #557 and #561 showed that no
interface that sees only a case-defined arrow's function meets it for class multiplicity, raw `⊥1`
or raw `⊥R` over the sequent's own tests. This module states which interfaces do meet it, over an
explicit finite fragment and an explicit test class, and which fail, each failure by a separator.

**The fragment** (`Cases`, `caseStars`, `InFragment`, `CaseConditions`). A presentation is a list
`l = [(g₀, t₀), …]` of cases; its constellation `caseStars l` has the star `[+i(gₖ), −o(tₖ)]`
(`groundStar gₖ tₖ`) at `k`. The fragment at `A → B` is the presentations whose constellation is a
case-defined arrow `A → B` at the fixed typing (`CaseArrow (arrowTyping A B) 0 1`), for generated
types `A` and `B`. At fixed generated `A` and `B`, it is finite up to renaming and order: a
generated type has finitely many patterns up to renaming, so `A → B` has finitely many
presentations up to renaming and order, but not across all generated types. The restriction to
lists is one of presentation: an R_c-admissible arrow's stars hold one `+i` and one `−o` ray each
and otherwise pads (`ArrowShape`); the fragment takes them with no pad, the input ray first and the
stars at `0, 1, …`. `fragmentCharacterised` states what the fragment is: a nonempty list of typed,
determinate cases with pairwise non-unifiable, exhaustive guards.

**The test class** (`inputTest`, `TestClass`, `EpsilonTest`). B18's tests of `⊢ A^⊥, B` are a member
of `⟦A⟧` at the input joined with a co-point of `B` at the output (`arrowSequentTests`). The class
here is the tests `[−i(c)] ⊎ (Q ⊎ ∅)` with `c` a closed value of `A` and `Q` the empty co-point `∅`
or the total consumer `ε = [+o(x)]` (`discardStar`); TFa's classification of the co-points, verified
by VTa, has `∅` and `ε` as the co-points up to `≃_c`. `testClassAdmissible` states that each is a
sequent test. Input evaluation (#557's test) is the case `Q = ∅`, the test with both boundary
polarities (#561's `P_ε`) the case `Q = ε`. Exact restriction: the class has neither the
exhaustive splits as co-points nor the points with variables at the input; both are analysed by
hand below, not stated.

**The selection.** Every statement takes a selection of both boundary sites' colours in both
polarities (#561's `MatchesBoth`), as `selectStable` and the selection of all colours are. With a
selection that misses the input's colour, nothing links at the input; that case is not stated.

**The observations**, ES2022's raw ones, as #557 and #561 state them: class multiplicity
(`AgreeMultiplicity`), `⊥1` counting classes and on sets of entries (`AgreeOneClasses`, `AgreeOne`),
entry support (`AgreeEntries`), `⊥fin` counting classes (`AgreeFin`) and `⊥R` in both readings
(`AgreeRoots`, `AgreeRootsClasses`). They are not the regime's pole `P_sh`: every arrow of the
fragment passes every test of the class under `P_sh`, being a member (`poleConstant`), so `P_sh`
separates nothing here, and the raw observation is kept apart from it.

**The interfaces, as forgetting maps on presentations.** Each is a function on `Cases`; what it
forgets is stated, so that none is vacuous.
- `functionOf A B`: the function, DT's relation `R_f` (#557's interface, whose kernel on the
  fragment is `≃_c`, by D1-b). It forgets the presentation, keeping the graph on closed values.
- `starCount`: the number of stars. It forgets everything else.
- `oneStar`: whether there is one star. It forgets everything else.
- `guardedPartition A B`: the function with the guard partition, the blocks `⟦gₖ⟧` as sets of closed
  values (`guardPartition`). It forgets the guards' syntax beyond their instances, and the outputs'
  beyond their values.
- `guardSet`: the guards up to renaming, each as the α-class of `[+i(gₖ)]`. It forgets the outputs
  entirely, the order of the stars and the variables' names.
- `guardedIncidence A B`: the guards up to renaming with the function, so with each block's
  function. It forgets the outputs' syntax beyond their values, the order and the names.
- `sharing`: the stars up to renaming, each as the α-class of `[+i(gₖ), −o(tₖ)]`: each guard with
  its output and which guard variables the output uses, and where. It forgets only the order of
  the stars and of their rays, and the variables' names: it is the constellation up to the
  library's identity of stars. It is the boundary that the review names ("do not use the whole
  original constellation … as a vacuous solution"); it is not proposed as a solution here, and
  `entriesKernel` states that the entries at input evaluation force it.

**What it states.**
- *The fragment and the tests* (`fragmentCharacterised`, `testClassAdmissible`, `poleConstant`).
- *The census, in general* (`classCensus`, `entryCensus`, `observationCensus`): for every arrow of
  the fragment and every test of the class, exactly one star matches `c`; the links are that star's
  guard with the point and, with `ε`, every output with the consumer; there is one class per star:
  the matched star with the point (and with `ε`, the consumer), and each unmatched star alone (with
  `ε`, linked to the consumer). The entries are the matched output `[−o(f c)]` (with `ε`, `[]`) and
  each unmatched star whole (with `ε`, its guard ray `[+i(gⱼ)]`). So `⊥1` in both readings holds
  exactly at one star, `⊥R` in both readings exactly at one star against `ε`, and `⊥fin` always.
  `⊥fin` counts classes; the entries' finiteness is no separate statement, following from the
  finite carrier.
- *The kernels* (`multiplicityKernel`, `orthogonalOneKernel`, `rootsKernel`, `finConstant`,
  `epsilonEntriesKernel`, `entriesKernel`): for each observation, exactly when two arrows of the
  fragment agree over the class. Class multiplicity agrees at a test exactly when the star counts
  are equal; `⊥1` in both readings exactly when both or neither have one star; `⊥R` the same at `ε`,
  and always at `∅`; `⊥fin` always. Entry support at the `ε` tests agrees exactly when both have one
  star, or both have two or more with one guard set (`SameEpsilonEntries`); over the whole class,
  exactly when both have one star and one function, or both have two or more with the same stars up
  to renaming (`SameEntries`).
- *The stated interfaces* (`statedRefinements`, and the calibration's four separators): an interface
  meets the contract for an observation exactly when it refines the observation's kernel on the
  fragment, since the contract asks that one interface give agreement at every test, and the kernel
  says when two arrows agree there (by hand; not a stated theorem). So `starCount` is the kernel of
  class multiplicity, `oneStar` that of `⊥1` and `⊥R`, and the trivial interface suffices for
  `⊥fin`. For the entries the stated maps are sufficient, not exact. `guardSet` suffices at `ε` and
  is the minimum among the stated maps there, but not the kernel, which identifies all the arrows
  with one star (`SameEpsilonEntries`). `sharing` suffices over the class and is forced only at two
  stars or more; at one star the kernel is the function (`SameEntries`). At `1 → 1`, `[(x, x)]` and
  `[(⋆, ⋆)]` have one function and different guards and stars up to renaming, and their entries
  agree at both tests. The separators: the function fails for multiplicity, `⊥1` and `⊥R`
  (`functionSeparator`, #557's constant and its split); `oneStar` and the function fail for
  multiplicity (`countSeparator`); the guarded incidence, the guarded partition and the guard set
  fail for entries over the class (`sharingSeparator`: an output that shares the guard's variable of
  sort `1` against the constant `⋆`); the guarded partition fails for entries at `ε`
  (`guardSeparator`: the guards `inl x` and `inl ⋆` at a variable of sort `1`, one block).

**The brief's hand analysis, checked here** ([Lean] where proved, here or in
`CaseTyped.ContextualSufficiencyKernels` and its calibration; [hand] where only argued).
- *One class per star*: right, against `∅` and `ε`, for a selection of both sites' colours, with
  the entries the brief names [Lean: `classCensus`, `entryCensus`]. With pads, which the fragment
  excludes, every entry would carry its star's pads [hand].
- *"The function with the guard partition would suffice for class multiplicity and `⊥1` counting
  classes"*: right, and more holds: the star count alone suffices for multiplicity and is its
  kernel, one test deciding [Lean: `multiplicityKernel`], and neither `oneStar` nor the function
  suffices [Lean: `countSeparator`]; `oneStar` alone suffices for `⊥1` in both readings and for
  `⊥R` in both readings [Lean: `orthogonalOneKernel`, `rootsKernel`].
- *"Guarded star incidence" names two different maps*: the guard partition (blocks as sets of
  values) and the guards up to renaming. They differ at sorts with one closed value, where the
  guards `inl x` (`x : 1`) and `inl ⋆` have one block. The difference matters: entries at `ε` need
  more than the guard partition [Lean: `guardSeparator`], and the partition is compositional while
  the guards are not [hand, below].
- *"Entries need variable sharing"*: right at input evaluation, where an unmatched star is an entry
  whole [Lean: `entryCensus`, `sharingSeparator`]; and at `ε` the outputs are not seen at all [Lean:
  `entryCensus`], so `guardSet` suffices there [Lean: `epsilonEntriesKernel`]. For two stars or
  more, the sharing is then forced: entry support over the class agrees exactly when the stars agree
  up to renaming [Lean: `entriesKernel`]. At one star the function suffices, and is the kernel there
  [Lean: `entriesKernel`].
- *"The interface would be compositional: the composite's blocks are `f`'s blocks intersected with
  the preimages of `g`'s"*: right for the function with the guard partition, wrong for the guards up
  to renaming [hand, below].

**Compositionality** ([Lean] where `CaseTyped.ContextualCuts` proves it, over every composite;
[hand] otherwise). A composite `g ∘ f` is an execution of the wired cut
(`CompositeExecution`); by D-3's Lemma A its classes are the pairs of a star `[+i(gₖ), −o(tₖ)]` of
`f` and a star `[+i(g'ⱼ), −o(t'ⱼ)]` of `g` with `tₖ` and `g'ⱼ` unifiable, each with the output star
`[+i(σgₖ), −o(σt'ⱼ)]` for an mgu `σ` (`CaseTyped.Composition`).
- *The function*: compositional, `CaseHom.toFun_comp` [Lean, in `CaseTyped.ArrowCategory`].
- *The guarded partition*: compositional [Lean: `ContextualCuts.guardedPartitionLaw`,
  `guardedPartitionCongruence`]. The composite's function is `g ∘ f`, and its blocks are the
  nonempty `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`: a value `c = θgₖ` with `f c = θtₖ = ψg'ⱼ` gives a unifier of `tₖ` and
  `g'ⱼ`, which factors through `σ`, so `c` is an instance of `σgₖ`; conversely every instance of
  `σgₖ` is one of `gₖ` that `f` sends into `⟦g'ⱼ⟧`.
- *The star count and `oneStar`*: not compositional [Lean: `ContextualCuts.splitCutSeparator`].
  `f = [+i(x), −o(inl ⋆)]` and the identity `f' = [+i(x), −o(x)]` on `2` have one star each, and
  `g`, the identity of `2` split into its two ground cases, has two; `g ∘ f` has one star and
  `g ∘ f'` two.
- *The guards up to renaming, and the guarded incidence*: not compositional [hand].
  `f = {[+i(inl x), −o(x)], [+i(inr y), −o(⋆)]}` and
  `f' = {[+i(inl x), −o(⋆)], [+i(inr y), −o(⋆)]}`, `x, y : 1`, are arrows `2 → 1` with one function
  and one guard set; with `g = [+i(⋆), −o(w)] : 1 → C`, `w` a closed value of `C` (say `⋆`, at
  `C = 1`; a variable `w` would break determinacy), `g ∘ f` has the guards `{inl ⋆, inr y}` and
  `g ∘ f'` the guards `{inl x, inr y}`.
- *The sharing*: compositional [hand]: the composite's stars up to renaming are the
  `[+i(σgₖ), −o(σt'ⱼ)]`, determined up to renaming by the factors' stars up to renaming, an mgu
  being unique up to renaming.

So among the stated maps, the compositional ones that suffice for the counts are the guarded
partition and the sharing; for entries at `ε` only the sharing, of those stated, is both sufficient
and compositional. Whether a compositional map strictly between the guard set and the sharing
suffices for entries at `ε` is open.

**Beyond the test class.** Neither is stated here. `CaseTyped.ContextualSufficiencyFull` states
both, and both are proved [Lean]: the first in `CaseTyped.ContextualSufficiencyFullProofs`, the
second in `CaseTyped.ContextualSufficiencyFullTable`.
- *An exhaustive disjoint split `[+o(h₁)] + … + [+o(hₘ)]` as the co-point*: the matched star takes
  the point and the one consumer whose guard holds `f c`; each unmatched star `j` makes one class
  with each consumer whose guard unifies with `tⱼ`; and each consumer that no output meets is a
  class alone (`ContextualSufficiencyFull.splitCensus`). So the count is
  `1 + Σ_{j ≠ k₀} #{m : tⱼ ~ hₘ} + #{m : no tₖ ~ hₘ}`, `k₀` the matched star: the star count no
  longer suffices. At `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)])`, the split identity of `2` and
  the split constant `inl ⋆` have two stars each, and two and three classes: the identity the
  matched fork and the leg of its `inr` star; the constant the matched fork, the leg of its `inr`
  star to the consumer `inl ⋆`, and the consumer `inr ⋆` alone
  (`ContextualSufficiencyFull.splitCountSeparator`). The function with the guard partition does
  suffice, typed patterns over generated types unifying exactly when they share a closed instance
  (`ContextualSufficiencyFull.outputMeetsSemantic` and `splitMultiplicityStated`). It is not the
  kernel: the split identity and the swap of `2` agree at every closed-point test
  (`ContextualSufficiencyFull.splitKernelCoarser`).
- *A point with variables at the input*: with `∅` or `ε`, each star whose guard unifies with the
  point makes one class with a copy of it, and the others are as above, so one class per star again;
  the entries then depend on how each guard unifies with the point
  (`ContextualSufficiencyFull.varPointCensus`, proved).

**Which observation, which reading, which equality.** Each statement names its interface, its
observation, the test class and the fragment. Extensional equality stays the equality for
functional substitution (`≃_c`, the function's kernel); the raw execution and its provenance keep
their own equality, here the agreement of each observation. No universal property is sought at the
finer observation, and no test is restricted to make an observation descend to `≃_c`: the class is
the sequent's own tests with the two co-points of B18, restricted only as stated above. Seiller's
construction is an analogy of motivation only, and not used.

**Source contract.**
- The review of #557 (review 6177802951), item 5, quoted above, and: "The existing negative half
  (#281) concerns a different forgetting map; #557 rules out function-only information for the
  named raw observation and admissibility premise. Do not add arbitrary restrictions just to make
  the observation descend to ≃c. Retain functional substitution at ≃c, and raw execution/provenance
  at its own equality. No claims about dependent types, HoTT or C3 completion."
- #58's B1.5: "Specify a source-qualified open-interface abstraction `I`, an actual
  composition/context operation, and a class of **admissible external tests** `T`. For each
  selected observation `O` … test the falsifiable contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`.
  Start by comparing **boundary ports only** against enriched summaries containing occurrence/scope
  identity, equations, sharing, resource incidence and witness multiplicity. Deliver either a Lean
  theorem with exact restrictions or a fully source-grounded distinguishing context. Claim
  "minimum" only relative to a specified set of forgetting maps and matching negative tests."
- The arrows, none changed: `groundStar` (`CaseTyped.Realisation`, l. 157), `CaseArrow`,
  `arrowSequent`, `arrowLocation`, `arrowPlacement`, `placedTestsC`, `caseType` and `coPoints`
  (`CaseTyped.Behaviours`, ll. 211, 200, 204, 197, 181, 90 and 95), `RcShaped`, `RcAdmissible`,
  `SplitsWellShaped`, `Determinate`, `ArrowRel`, `ExhaustiveAt`, `point` and `consumer`
  (`CaseTyped.Constellations`, ll. 396, 413, 341, 375, 423, 433, 246 and 250), `InT`, `IsValue` and
  `InstanceSet` (`CaseTyped.Sorts`, ll. 382, 357 and 392), `arrowTyping`, `rootSite`,
  `memberIffExhaustive` and `arrowSequentTests` (`CaseTyped.Targets`, ll. 993, 317, 456 and 1286),
  `discardStar` and `HMGU` (`CaseTyped.Execution`, ll. 280 and 267), `PSh` and `membersOf`
  (`CaseTyped.Shadows`, ll. 325 and 340).
- The observations, none changed: `OrthogonalOne`, `OrthogonalRoots`, `OrthogonalRootsClasses`,
  `OrthogonalFinClasses` and `OrthogonalOneClasses` (`TranscendentalSyntax.Orthogonality`, ll. 238,
  244, 252, 261 and 266; ES2022 Def 5.1, thesis §69.4); `rayInjectiveExecutionEntries`
  (`TranscendentalSyntax.ExecutionEntries`, l. 227); `UnorderedAlphaStar.empty`
  (`TranscendentalSyntax.ConstellationIdentity`, l. 269). The execution is the library's
  ray-injective execution of ES2022 Def 2.27 of the union `⊎` (ES2022 Notation 2.10, Def 5.1).
- #557's and #561's specifications, none changed: `Classes`, `OnStars`, `AgreeOneClasses`,
  `AgreeOne` and `AgreeMultiplicity` (`CaseTyped.ConstantSplitCensus`, ll. 251, 258, 476, 481 and
  486); `MatchesBoth`, `SequentTest`, `AgreeRoots` and `AgreeRootsClasses`
  (`CaseTyped.BoundaryTestCensus`, ll. 221, 229, 241 and 247).
- The function's comparison and composition, read: `valueFunction_arrowRel`,
  `equivC_iff_arrowRel_arrowTyping`, `CaseHom.toFun` and `CaseHom.toFun_comp`
  (`CaseTyped.ArrowCategory`, ll. 546, 561, 898 and 928); `CompositeExecution`
  (`CaseTyped.Targets`, l. 869) and D-3's Lemma A (`CaseTyped.Composition`).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`; the proofs are in
  `CaseTyped.ContextualSufficiencyProofs`, `CaseTyped.ContextualSufficiencyKernels` and the two
  calibrations.
- *Anything beyond the fragment and the test class*: no theorem here about pads, other
  presentations, split co-points, points with variables or other selections; the hand analyses
  above are not statements here (`CaseTyped.ContextualSufficiencyFull` states the split co-points
  and the points with variables).
- *A minimum beyond the stated maps*: "minimum" is the kernel of an observation on the fragment over
  the class, and among the stated maps it is relative to them and to the four separators.
- *That the sharing is a solution*: it is the constellation up to renaming and reindexing, stated
  as what entries at input evaluation force, not as a compression.
- *Compositionality in Lean* here: none apart from the function's. `CaseTyped.ContextualCuts` proves
  the guarded partition's law and the star count's counterexample; the rest is by hand.
- No closure of B1.5 or of C3; nothing about HoTT, dependent types or identity types; nothing at N.
  No universal property at the finer observation.
- A change to any definition or statement: Gate 0, the targets, `OrthogonalOne`, `EquivC`,
  `CaseArrow`, `coPoints`, and #557's and #561's statements are as they were.

**Choices made here.**
- *The fragment is presented by lists*, the stars at `0, 1, …` with the input ray first and no pad,
  so that the interfaces are functions on presentations; `fragmentCharacterised` says which lists.
- *The co-point is a `Bool`* (`coPointAt`): `false` for `∅`, `true` for `ε`.
- *The test is written in B18's shape* `P ⊎ (Q ⊎ ∅)`, as #561's, so that `inputTest (inl ⋆) true`
  is #561's `boundaryTest X` by definition.
- *A star matches `c` when its guard unifies with `c`* (`MatchesAt`); `c` is closed, so this is
  `c` being an instance of the guard.
- *The census is stated per class* for the shapes (`classCensusAt`: the classes are indexed by the
  stars) *and as a set* for the entries (`entryCensusAt`), which is the observation.
- *The kernels are stated per test* where one test decides (multiplicity, `⊥1`, `⊥R`), and over the
  class or its `ε` part where only the family does (entries).
- *`HMGU` is a hypothesis* of the statements that read an entry, as in #557 and #561.

**Choice.** As in #557 and #561, the library's class carrier depends on `Classical.choice`, through
its correctness (`SourceDiagram.correct2022`), and so do the observations and
`rayInjectiveExecution`. So every declaration here that mentions a class, an entry or an
observation depends on it, eighteen as the axiom probe reports: the census bodies and statements
(`classCensusAt`, `entryCensusAt`, `observationCensusAt`, `classCensus`, `entryCensus`,
`observationCensus`), the agreements `AgreeEntries` and `AgreeFin`, the six kernels and the four
separators. The fragment, the tests, the interfaces, the contract, the kernels' relations and
`statedRefinements` rest on `propext` and `Quot.sound` at most, `oneStar` and `starCount` on no
axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `Cases`, `caseStars`, `InFragment`, `CaseConditions`, `coPointAt`,
`inputTest`, `TestClass`, `EpsilonTest` and `SequentTestAt` (S0.sequent); `MatchesAt`,
`CensusLink`, `outputEntry`, `guardEntry`, `starEntry`, `ExpectedEntry`, `classCensusAt`,
`entryCensusAt` and `observationCensusAt` (S0.exec); `functionOf`, `starCount`, `oneStar`,
`blockOf`, `guardPartition`, `guardedPartition`, `guardSet`, `guardedIncidence`, `sharing`,
`AgreeEntries`, `AgreeFin`, `FragmentContract`, `RefinesOn`, `SameEpsilonEntries` and `SameEntries`
(S0.interface). Generated, each stated here and proved in `CaseTyped.ContextualSufficiencyProofs`:
`fragmentCharacterised` (G0.exhaustive, given S0.*); `testClassAdmissible` and `poleConstant`
(G0.roles, given S0.*); `classCensus`, `multiplicityKernel`, `finConstant` and `statedRefinements`
(G1.eqc, given S0.*); `entryCensus`, `observationCensus`, `orthogonalOneKernel`, `rootsKernel`,
`epsilonEntriesKernel` and `entriesKernel` (G1.eqc, given S0.* and L.hMGU). Calibration, proved in
`CaseTyped.ContextualSufficiencyCalibration`: `countSeparator` (G1.eqc, given S0.*);
`functionSeparator`, `sharingSeparator` and `guardSeparator` (G1.eqc, given S0.* and L.hMGU).

**Imports.** `CaseTyped.BoundaryTestCensus`, for #561's selection, sequent tests and agreements;
through it `CaseTyped.ConstantSplitCensus` (#557's carrier, agreements and contract), the regime's
definitions (`CaseArrow`, `ArrowRel`, `placedTestsC`, `discardStar`, `PSh`, `groundStar`) and
`TranscendentalSyntax.Orthogonality`, for the observations. No proof module and no calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiency

open ConstantSplitCensus BoundaryTestCensus

/-! ## The fragment -/

/-- **A presentation of a case-defined arrow** (support; ledger S0.sequent): the list of its cases
`(gₖ, tₖ)`, a guard at the input and an output. -/
abbrev Cases : Type := List (Term signature × Term signature)

/-- **The constellation of a presentation** (support; ledger S0.sequent): the star
`[+i(gₖ), −o(tₖ)]` (`groundStar gₖ tₖ`, DT's star) at `k`, and none past the list. -/
def caseStars (l : Cases) : RawConstellation signature :=
  RawConstellation.ofList (l.map fun p => groundStar p.1 p.2)

/-- **The fragment at `A → B`** (support; ledger S0.sequent): the presentations whose constellation
is a case-defined arrow `A → B` at the fixed typing (`CaseArrow`, B23): R_c-admissible and a member
of `⊢ A^⊥, B`. -/
def InFragment (A B : CaseSort genSignature.Base) (l : Cases) : Prop :=
  CaseArrow (arrowTyping A B) 0 1 (caseStars l)

/-- **The conditions on a presentation** (support; ledger S0.sequent): a nonempty list of cases,
each typed under one sort context (the guard in `T_A`, the output in `T_B`) and determinate (every
variable of the output is one of the guard), with pairwise non-unifiable guards that cover every
closed value of `A`. `fragmentCharacterised` states that they are the fragment. -/
structure CaseConditions (A B : CaseSort genSignature.Base) (l : Cases) : Prop where
  /-- At least one case. -/
  nonempty : l ≠ []
  /-- Each case typed under one context. -/
  typed : ∀ p ∈ l, ∃ Γ : SortCtx genSignature, InT genSignature Γ A p.1 ∧ InT genSignature Γ B p.2
  /-- Each case determinate. -/
  determinate : ∀ p ∈ l, ∀ x, p.2.HasVar x → p.1.HasVar x
  /-- Pairwise non-unifiable guards. -/
  disjoint : ∀ (k k' : Nat) (p p' : Term signature × Term signature), l[k]? = some p →
    l[k']? = some p' → k ≠ k' → ¬ LocalisedStellar.Unifiable p.1 p'.1
  /-- Exhaustive guards. -/
  exhaustive : ∀ c, IsValue genSignature A c → ∃ p ∈ l, LocalisedStellar.Unifiable p.1 c

/-! ## The test class -/

/-- **The co-point at the output** (support; ledger S0.sequent): the empty co-point `∅` (`false`)
or the total consumer `ε = [+o(x)]` (`true`, `discardStar (rootSite 1)`). -/
def coPointAt : Bool → RawConstellation signature
  | false => emptyConstellation signature
  | true => discardStar (rootSite 1)

/-- **The test `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.sequent): R_c⁺'s point of `c` at the input
joined, in B18's shape, with the co-point `Q` at the output. At `c = inl ⋆` and `ε` it is #561's
`boundaryTest X`, by definition. -/
def inputTest (c : Term signature) (e : Bool) : RawConstellation signature :=
  (point (rootSite 0) c).disjointUnion ((coPointAt e).disjointUnion (emptyConstellation signature))

/-- **The test class at `A`** (support; ledger S0.sequent): the tests `[−i(c)] ⊎ (Q ⊎ ∅)`, `c` a
closed value of `A`, `Q` the co-point `∅` or `ε`. -/
def TestClass (A : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  ∃ c e, IsValue genSignature A c ∧ X = inputTest c e

/-- **The tests of the class with the co-point `ε`** (support; ledger S0.sequent). -/
def EpsilonTest (A : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  ∃ c, IsValue genSignature A c ∧ X = inputTest c true

/-- **The tests of `⊢ A^⊥, B`** (support; ledger S0.sequent; B18): `placedTestsC` at the fixed
typing `arrowTyping A B` and the arrows' placement; #561's `SequentTest T` is its case `A = 2`. -/
abbrev SequentTestAt (A B : CaseSort genSignature.Base) : RawConstellation signature → Prop :=
  placedTestsC (arrowTyping A B) (arrowPlacement 0 1)

/-! ## The census -/

/-- **The star `k` matches `c`** (support; ledger S0.exec): its guard unifies with `c`. -/
def MatchesAt (l : Cases) (c : Term signature) (k : Nat) : Prop :=
  ∃ p, l[k]? = some p ∧ LocalisedStellar.Unifiable p.1 c

/-- **The links of the census, one orientation** (support; ledger S0.exec): the guard `(2k, 0)` of a
matching star with the point `(1, 0)`; and, with `ε`, every output `(2k, 1)` with the consumer
`(3, 0)`. -/
def CensusLink (l : Cases) (c : Term signature) (e : Bool) (a b : Nat × Nat) : Prop :=
  (∃ k, MatchesAt l c k ∧ a = (2 * k, 0) ∧ b = (1, 0)) ∨
    (e = true ∧ ∃ k, k < l.length ∧ a = (2 * k, 1) ∧ b = (3, 0))

/-- **The census of the classes against `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.exec): the body
of `classCensus`.
- *the match*: exactly one star matches `c`;
- for every selection of both boundary sites' colours in both polarities:
  - *the links* (the selected colours): exactly the census links, in either orientation;
  - *the classes* (class multiplicity): one class `cls k` for each star `k`, distinct, and no other;
  - *their shapes* (`OnStars`): the matched star with the point, `[2k, 1]` with one edge, and, with
    `ε`, with the consumer too, `[2k, 1, 3]` with two edges; an unmatched star alone, `[2k]` with no
    edge, and, with `ε`, with the consumer, `[2k, 3]` with one edge. Every class is saturated and
    correct, as the carrier's classes are. -/
def classCensusAt (l : Cases) (c : Term signature) (e : Bool) : Prop :=
  (∃ k, MatchesAt l c k ∧ ∀ k', MatchesAt l c k' → k' = k) ∧
    ∀ A : Bool → Nat → Prop, MatchesBoth A →
      (∀ a b, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A a b ↔
        CensusLink l c e a b ∨ CensusLink l c e b a) ∧
      ∃ cls : Fin l.length → Classes A (caseStars l) (inputTest c e),
        (∀ d, ∃ k, d = cls k) ∧ (∀ k k', cls k = cls k' → k = k') ∧
        ∀ k : Fin l.length,
          (MatchesAt l c k →
            OnStars (cls k) (cond e [2 * (k : Nat), 1, 3] [2 * (k : Nat), 1]) (cond e 2 1)) ∧
          (¬ MatchesAt l c k →
            OnStars (cls k) (cond e [2 * (k : Nat), 3] [2 * (k : Nat)]) (cond e 1 0))

/-- **The census of the classes, in general** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `classCensus_holds`; ledger G1.eqc, given S0.*; the brief:
"For every arrow of the fragment and every test of the class, the classes and their entries"): for
every arrow `l` of the fragment at `A → B`, every closed value `c` of `A` and both co-points,
`classCensusAt l c e`.

*The fragment, the tests, the selection*: as the module states them. *The carrier*: #557's. With
the point, the one link at the input is the matched guard's, the guards being disjoint and
exhaustive; with `ε`, the consumer's ray has one partner per star, so the classes are found by
saturation and embeddings, #561's method, not by the components of the links. -/
def classCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ c, IsValue genSignature A c → ∀ e : Bool, classCensusAt l c e

/-- **The entry `[−o(v)]`** (support; ledger S0.exec). -/
def outputEntry (v : Term signature) : UnorderedAlphaStar signature :=
  Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v))

/-- **The guard `g` up to renaming, as the entry `[+i(g)]`** (support; ledger S0.exec). At
`g = inr ⋆` it is #561's `unmatchedInputStar`. -/
def guardEntry (g : Term signature) : UnorderedAlphaStar signature :=
  Quotient.mk _ (unaryStar (LocalisedStellar.siteRay true (rootSite 0) g))

/-- **The star `[+i(g), −o(t)]` up to renaming** (support; ledger S0.exec). -/
def starEntry (p : Term signature × Term signature) : UnorderedAlphaStar signature :=
  Quotient.mk _ (groundStar p.1 p.2)

/-- **The entry that the census expects of the case `p`** (support; ledger S0.exec): if its guard
matches `c` by `σ`, the output `[−o(σt)]`, or `[]` with `ε`; if not, the star `[+i(g), −o(t)]`, or
its guard ray `[+i(g)]` with `ε`. -/
def ExpectedEntry (p : Term signature × Term signature) (c : Term signature) (e : Bool)
    (s : UnorderedAlphaStar signature) : Prop :=
  (∃ σ : Nat → Term signature, Term.subst σ p.1 = c ∧
      s = cond e UnorderedAlphaStar.empty (outputEntry (Term.subst σ p.2))) ∨
    (¬ LocalisedStellar.Unifiable p.1 c ∧ s = cond e (guardEntry p.1) (starEntry p))

/-- **The census of the entries against `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.exec): the body of
`entryCensus`. For every selection of both boundary sites' colours in both polarities and every
`hMGU`, the entries of the union, as a set (`rayInjectiveExecutionEntries`), are the expected
entries of its cases. -/
def entryCensusAt (l : Cases) (c : Term signature) (e : Bool) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesBoth A → ∀ (hMGU : HMGU) s,
    rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c e)) A s ↔
      ∃ p ∈ l, ExpectedEntry p c e s

/-- **The census of the entries, in general** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `entryCensus_holds`; ledger G1.eqc, given S0.* and L.hMGU):
for every arrow `l` of the fragment at `A → B`, every closed value `c` of `A` and both co-points,
`entryCensusAt l c e`: the matched output `[−o(f c)]`, with `ε` the empty star; each unmatched star
whole, with `ε` its guard ray. The matched output is closed, the case being determinate. -/
def entryCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ c, IsValue genSignature A c → ∀ e : Bool, entryCensusAt l c e

/-- **The observations against `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.exec): the body of
`observationCensus`. For every selection of both boundary sites' colours in both polarities:
`⊥1` counting classes holds exactly at one star; `⊥fin` counting classes holds; and for every
`hMGU`, `⊥1` on sets of entries holds exactly at one star, and `⊥R`, on sets of entries and counting
classes, exactly at one star against `ε`. -/
def observationCensusAt (l : Cases) (c : Term signature) (e : Bool) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesBoth A →
    (OrthogonalOneClasses A (caseStars l) (inputTest c e) ↔ l.length = 1) ∧
    OrthogonalFinClasses A (caseStars l) (inputTest c e) ∧
    ∀ hMGU : HMGU,
      (OrthogonalOne hMGU A (caseStars l) (inputTest c e) ↔ l.length = 1) ∧
      (OrthogonalRoots hMGU A (caseStars l) (inputTest c e) ↔ e = true ∧ l.length = 1) ∧
      (OrthogonalRootsClasses hMGU A (caseStars l) (inputTest c e) ↔ e = true ∧ l.length = 1)

/-- **The observations, in general** (generated, proved in `CaseTyped.ContextualSufficiencyKernels`:
`observationCensus_holds`; ledger G1.eqc, given S0.* and L.hMGU): for every arrow of
the fragment and every test of the class, `observationCensusAt l c e`. *By hand, from the proved
census:* with one star there is one class, so `⊥1` counting classes and on entries, whose entry is
`[]` against `ε`, the star of uncoloured rays `Roots`, every ray being coloured, so `⊥R` in both
readings there, and `[−o(f c)] ≠ []` against `∅`; with two or more, two classes, and the matched
class's entry and an unmatched one differ in size (`1` against `2` at `∅`, `0` against `1` at
`ε`), so neither `⊥1` nor `⊥R`; the classes are listed, so `⊥fin`. -/
def observationCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ c, IsValue genSignature A c → ∀ e : Bool, observationCensusAt l c e

/-! ## The fragment and the tests -/

/-- **The fragment is the presentations that meet the conditions** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `fragmentCharacterised_holds`; ledger G0.exhaustive, given
S0.*): for generated types `A` and `B`, a list of cases is a case-defined arrow `A → B` exactly when
it meets `CaseConditions`. Membership is exhaustiveness (`memberIffExhaustive`), and the shape is
R_c-shapedness with determinacy. -/
def fragmentCharacterised : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l ↔ CaseConditions A B l

/-- **Every test of the class is a test of the sequent** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `testClassAdmissible_holds`; ledger G0.roles, given S0.*;
#561's `testKinds` at `A = 2`): `[−i(c)]` is a member of `⟦A⟧`, a closed point of the basis, and
`∅` and `ε` are co-points of every type, so `[−i(c)] ⊎ (Q ⊎ ∅)` is a test of `⊢ A^⊥, B` by
`arrowSequentTests`. -/
def testClassAdmissible : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (X : RawConstellation signature), TestClass A X →
    SequentTestAt A B X

/-- **The regime's pole separates nothing here** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `poleConstant_holds`; ledger G0.roles, given S0.*): every
arrow of the fragment passes every test of the class under `P_sh`, being a member of the sequent
and the test a test of it. So the raw observations below are kept apart from `P_sh`, which is
constant on the fragment over the class. -/
def poleConstant : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ X, TestClass A X → PSh (arrowLocation (arrowTyping A B) 0 1) (caseStars l) X

/-! ## The interfaces, as forgetting maps on presentations -/

/-- **The function** (support; ledger S0.interface; #557's interface): DT's relation `R_f` of the
presented arrow, its graph on closed values. On the fragment its kernel is `≃_c` (D1-b,
`equivC_iff_arrowRel_arrowTyping`), so it is #557's `SeesOnlyFunction` on presentations. It forgets
the presentation. -/
def functionOf (A B : CaseSort genSignature.Base) (l : Cases) :
    Term signature → Term signature → Prop :=
  ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
    (caseStars l)

/-- **The star count** (support; ledger S0.interface). It forgets all but the number of stars. -/
def starCount (l : Cases) : Nat := l.length

/-- **One star or not** (support; ledger S0.interface). It forgets all but whether the arrow has
one star. -/
def oneStar (l : Cases) : Bool := decide (l.length = 1)

/-- **The block of a guard** (support; ledger S0.interface): the closed values of `A` that are its
instances. -/
def blockOf (A : CaseSort genSignature.Base) (g : Term signature) : Term signature → Prop :=
  fun c => IsValue genSignature A c ∧ LocalisedStellar.Unifiable g c

/-- **The guard partition** (support; ledger S0.interface): the blocks of the guards, as a set of
sets of closed values. -/
def guardPartition (A : CaseSort genSignature.Base) (l : Cases) :
    (Term signature → Prop) → Prop :=
  fun β => ∃ p ∈ l, β = blockOf A p.1

/-- **The function with the guard partition** (support; ledger S0.interface; the brief: "the
function with the guard partition"): it keeps each block and the function on it. It forgets the
guards' syntax beyond their instances and the outputs' beyond their values. -/
def guardedPartition (A B : CaseSort genSignature.Base) (l : Cases) :
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop) :=
  (functionOf A B l, guardPartition A l)

/-- **The guards up to renaming** (support; ledger S0.interface): the set of the entries `[+i(gₖ)]`.
It forgets the outputs, the order of the stars and the variables' names. -/
def guardSet (l : Cases) : UnorderedAlphaStar signature → Prop :=
  fun s => ∃ p ∈ l, s = guardEntry p.1

/-- **The guarded star incidence** (support; ledger S0.interface; the brief: "the guards up to
renaming with each block's function"): the guards up to renaming with the function, which gives
each block's function. It forgets the outputs' syntax beyond their values, the order and the
names. -/
def guardedIncidence (A B : CaseSort genSignature.Base) (l : Cases) :
    (Term signature → Term signature → Prop) × (UnorderedAlphaStar signature → Prop) :=
  (functionOf A B l, guardSet l)

/-- **The guarded star incidence with variable sharing** (support; ledger S0.interface; the brief:
"which guard variables each output uses, and where"): the set of the stars `[+i(gₖ), −o(tₖ)]` up to
renaming. It forgets only the order of the stars and of their rays and the variables' names: it is
the constellation up to the library's identity of stars. -/
def sharing (l : Cases) : UnorderedAlphaStar signature → Prop :=
  fun s => ∃ p ∈ l, s = starEntry p

/-! ## The observations as agreements, and the contract on the fragment -/

/-- **Entry support agrees on `Φ` and `Ψ` against `X`** (support; ledger S0.interface): the sets of
entries of `Φ ⊎ X` and `Ψ ⊎ X` are equal. -/
def AgreeEntries (hMGU : HMGU) (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) :
    Prop :=
  ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion X) A s ↔
    rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion X) A s

/-- **`⊥fin`, counting classes, agrees on `Φ` and `Ψ` against `X`** (support; ledger
S0.interface). -/
def AgreeFin (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) : Prop :=
  OrthogonalFinClasses A Φ X ↔ OrthogonalFinClasses A Ψ X

/-- **B1.5's contract on the fragment** (support; ledger S0.interface; #58's B1.5: "the falsifiable
contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`"): any two arrows of the fragment at `A → B` with one
interface agree, by `Agree`, against every test of `Adm`. -/
def FragmentContract {ι : Type} (A B : CaseSort genSignature.Base) (I : Cases → ι)
    (Adm : RawConstellation signature → Prop)
    (Agree : RawConstellation signature → RawConstellation signature →
      RawConstellation signature → Prop) : Prop :=
  ∀ l l', InFragment A B l → InFragment A B l' → I l = I l' →
    ∀ X, Adm X → Agree (caseStars l) (caseStars l') X

/-- **The interface `I` refines the relation `K` on the fragment** (support; ledger S0.interface):
two arrows of the fragment with one interface are related by `K`. When `K` is an observation's
kernel, this is exactly the contract for it: the contract asks that one interface give agreement at
every test, and the kernel says when it does (by hand; not a stated theorem). -/
def RefinesOn {ι : Type} (A B : CaseSort genSignature.Base) (I : Cases → ι)
    (K : Cases → Cases → Prop) : Prop :=
  ∀ l l', InFragment A B l → InFragment A B l' → I l = I l' → K l l'

/-- **The kernel of entry support at the `ε` tests** (support; ledger S0.interface): both arrows
have one star, or both have two or more and one guard set. -/
def SameEpsilonEntries (l l' : Cases) : Prop :=
  (l.length = 1 ∧ l'.length = 1) ∨ (2 ≤ l.length ∧ 2 ≤ l'.length ∧ guardSet l = guardSet l')

/-- **The kernel of entry support over the class** (support; ledger S0.interface): both arrows have
one star and one function, or both have two or more and the same stars up to renaming. -/
def SameEntries (A B : CaseSort genSignature.Base) (l l' : Cases) : Prop :=
  (l.length = 1 ∧ l'.length = 1 ∧ functionOf A B l = functionOf A B l') ∨
    (2 ≤ l.length ∧ 2 ≤ l'.length ∧ sharing l = sharing l')

/-! ## The kernels: when two arrows agree over the test class -/

/-- **Class multiplicity: one test decides, by the star count** (generated, proved in
`CaseTyped.ContextualSufficiencyProofs`: `multiplicityKernel_holds`; ledger G1.eqc, given S0.*):
for every selection of both boundary sites' colours, two arrows of the fragment have equally many
classes against a test of the class exactly when they have equally many stars. So `starCount` meets
B1.5's contract for class multiplicity, and every interface that meets it refines `starCount`: it is
the minimum among all interfaces. -/
def multiplicityKernel : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l l', InFragment A B l → InFragment A B l' → ∀ X, TestClass A X →
      (AgreeMultiplicity Asel (caseStars l) (caseStars l') X ↔ starCount l = starCount l')

/-- **`⊥1`, in both readings: one test decides, by `oneStar`** (generated, proved in
`CaseTyped.ContextualSufficiencyKernels`: `orthogonalOneKernel_holds`; ledger G1.eqc, given S0.*
and L.hMGU): two arrows of the fragment agree in `⊥1` counting classes, and on sets of entries for
every `hMGU`, against a test of the class exactly when both or neither have one star. *By hand:*
`observationCensus` at the test, each side `⊥1` exactly at one star. -/
def orthogonalOneKernel : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l l', InFragment A B l → InFragment A B l' → ∀ X, TestClass A X →
      (AgreeOneClasses Asel (caseStars l) (caseStars l') X ↔ oneStar l = oneStar l') ∧
      ∀ hMGU : HMGU, (AgreeOne hMGU Asel (caseStars l) (caseStars l') X ↔ oneStar l = oneStar l')

/-- **`⊥R`, in both readings: always at `∅`, by `oneStar` at `ε`** (generated, proved in
`CaseTyped.ContextualSufficiencyKernels`: `rootsKernel_holds`; ledger G1.eqc, given S0.* and
L.hMGU): against
`[−i(c)] ⊎ (∅ ⊎ ∅)` no arrow of the fragment is `⊥R`-orthogonal, so all agree; against
`[−i(c)] ⊎ (ε ⊎ ∅)` two agree, on sets of entries and counting classes, exactly when both or neither
have one star. *By hand:* `observationCensus` at the test. -/
def rootsKernel : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l l', InFragment A B l → InFragment A B l' → ∀ c, IsValue genSignature A c →
      ∀ (e : Bool) (hMGU : HMGU),
        (AgreeRoots hMGU Asel (caseStars l) (caseStars l') (inputTest c e) ↔
          (e = true → oneStar l = oneStar l')) ∧
        (AgreeRootsClasses hMGU Asel (caseStars l) (caseStars l') (inputTest c e) ↔
          (e = true → oneStar l = oneStar l'))

/-- **`⊥fin` holds at every test, so every interface meets the contract for it** (generated, proved
in `CaseTyped.ContextualSufficiencyKernels`: `finConstant_holds`; ledger G1.eqc, given S0.*): every
arrow of the fragment has finitely many classes against every test of the class, one per star.
*By hand:* the proved `classCensus` lists the classes by the stars, so finitely many. -/
def finConstant : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l, InFragment A B l → ∀ X, TestClass A X → OrthogonalFinClasses Asel (caseStars l) X

/-- **Entry support at the `ε` tests: the guards up to renaming** (generated, proved in
`CaseTyped.ContextualSufficiencyKernels`: `epsilonEntriesKernel_holds`; ledger G1.eqc, given S0.*
and L.hMGU): two arrows of the fragment have the same entries against every `[−i(c)] ⊎ (ε ⊎ ∅)`
exactly when both have one star (the one entry `[]`), or both have two or more and one guard set.
The outputs are not seen at `ε`. *By hand, from the proved `entryCensus`:* the entries at `c` are
`[]` and the unmatched guards `[+i(gⱼ)]`; whether a guard matches `c` depends only on its class up
to renaming, so the guard set fixes them; conversely, with two stars or more each guard is
unmatched at a value of another star's block, blocks being nonempty, and `[+i(g)]`, of size `1`, is
not `[]`, so the entries give back the guard set; one star against two or more differ by that
guard. -/
def epsilonEntriesKernel : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ hMGU : HMGU, ∀ l l', InFragment A B l → InFragment A B l' →
      ((∀ X, EpsilonTest A X → AgreeEntries hMGU Asel (caseStars l) (caseStars l') X) ↔
        SameEpsilonEntries l l')

/-- **Entry support over the class: the function at one star, the stars up to renaming at two or
more** (generated, proved in `CaseTyped.ContextualSufficiencyKernels`: `entriesKernel_holds`; ledger
G1.eqc,
given S0.* and L.hMGU): two arrows of the fragment have the same entries against every test of the
class exactly when both have one star and one function, or both have two or more and the same
stars up to renaming. At input evaluation an unmatched star is an entry whole, so for two stars or
more the sharing is forced: no interface that forgets more of the stars meets the contract for
entry support. *By hand, from the proved `entryCensus`:* as for `epsilonEntriesKernel`, with the
unmatched stars `[+i(gⱼ), −o(tⱼ)]`, of size `2`, in place of the guards, and the matched output
`[−o(f c)]`, of size `1`, giving the function at one star; a renaming of a star is one of its guard
and its output, so the matched output and the matching are invariant. -/
def entriesKernel : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ hMGU : HMGU, ∀ l l', InFragment A B l → InFragment A B l' →
      ((∀ X, TestClass A X → AgreeEntries hMGU Asel (caseStars l) (caseStars l') X) ↔
        SameEntries A B l l')

/-- **The stated maps that refine the entries' kernels** (generated, proved in
`CaseTyped.ContextualSufficiencyKernels`: `statedRefinements_holds`; ledger G1.eqc, given S0.*): on
the fragment, the sharing
refines both kernels of entry support, and the guard set and the guarded incidence refine the
kernel at `ε`. With the kernels, these meet the contracts; the calibration's separators show that
the other stated maps do not. *By hand:* distinct stars of an arrow have non-unifiable guards, so
distinct classes up to renaming; so one star and two or more never share a guard set or a star
set, and at one star a star up to renaming fixes the function. -/
def statedRefinements : Prop :=
  ∀ A B : CaseSort genSignature.Base,
    RefinesOn A B sharing (SameEntries A B) ∧ RefinesOn A B sharing SameEpsilonEntries ∧
      RefinesOn A B guardSet SameEpsilonEntries ∧
      RefinesOn A B (guardedIncidence A B) SameEpsilonEntries

/-! ## The separators, calibration -/

/-- **The function does not meet the contract for multiplicity, `⊥1` or `⊥R`** (calibration, proved
in `CaseTyped.ContextualSufficiencyKernelsCalibration`: `functionSeparator_holds`; ledger G1.eqc,
given S0.*
and L.hMGU; #557's and #561's constant and its split, read on the fragment): at `2 → B`, for every
closed value `v` of `B`, the constant `[(x, v)]` and its split `[(inl ⋆, v), (inr ⋆, v)]` are in the
fragment with one function, and one star against two; so for every selection of both boundary
sites' colours the function fails the contract over the class for class multiplicity, `⊥1` in both
readings and `⊥R` in both readings. *By hand:* #546's `constantSplitApart` makes both case-defined
and `≃_c`, so of one function (D1-b); `multiplicityKernel` and `observationCensus` at
`[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` separate them, as #561's `boundaryObservations` does for these two. The
function's failure for class multiplicity alone is proved, by `countSeparator`. -/
def functionSeparator : Prop :=
  ∀ (B : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature B v →
    InFragment Fixtures.two B [(X, v)] ∧
    InFragment Fixtures.two B [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] ∧
    functionOf Fixtures.two B [(X, v)] =
      functionOf Fixtures.two B [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ¬ FragmentContract Fixtures.two B (functionOf Fixtures.two B) (TestClass Fixtures.two)
        (AgreeMultiplicity Asel) ∧
      ¬ FragmentContract Fixtures.two B (functionOf Fixtures.two B) (TestClass Fixtures.two)
        (AgreeOneClasses Asel) ∧
      ∀ hMGU : HMGU,
        ¬ FragmentContract Fixtures.two B (functionOf Fixtures.two B) (TestClass Fixtures.two)
          (AgreeOne hMGU Asel) ∧
        ¬ FragmentContract Fixtures.two B (functionOf Fixtures.two B) (TestClass Fixtures.two)
          (AgreeRoots hMGU Asel) ∧
        ¬ FragmentContract Fixtures.two B (functionOf Fixtures.two B) (TestClass Fixtures.two)
          (AgreeRootsClasses hMGU Asel)

/-- **`oneStar` does not meet the contract for multiplicity** (calibration, proved in
`CaseTyped.ContextualSufficiencyCalibration`: `countSeparator_holds`; ledger G1.eqc, given S0.*): at
`(1 + 1) + 1 → 1`, the presentations `[(inl x, ⋆), (inr x, ⋆)]`, `x : 1 + 1` in the first case and
`x : 1` in the second, and `[(inl (inl x), ⋆), (inl (inr x), ⋆), (inr x, ⋆)]`, `x : 1`, are in the
fragment with one function and neither with one star, and two stars against three; so neither
`oneStar` nor the function meets the contract over the class for class multiplicity. -/
def countSeparator : Prop :=
  InFragment (.sum Fixtures.two .one) .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ∧
    InFragment (.sum Fixtures.two .one) .one
      [(inlTerm (inlTerm X), unitTerm), (inlTerm (inrTerm X), unitTerm), (inrTerm X, unitTerm)] ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ¬ FragmentContract (.sum Fixtures.two .one) .one oneStar (TestClass (.sum Fixtures.two .one))
        (AgreeMultiplicity Asel) ∧
      ¬ FragmentContract (.sum Fixtures.two .one) .one (functionOf (.sum Fixtures.two .one) .one)
        (TestClass (.sum Fixtures.two .one)) (AgreeMultiplicity Asel)

/-- **Entries over the class need the variable sharing** (calibration, proved in
`CaseTyped.ContextualSufficiencyKernelsCalibration`: `sharingSeparator_holds`; ledger G1.eqc, given
S0.* and L.hMGU; the brief: "At a
sort with one closed value, an output variable shared with the guard and the constant `⋆` give one
function but different unmatched stars"): at `2 → 1`, with `x : 1`, `[(inl x, x), (inr x, ⋆)]` and
`[(inl x, ⋆), (inr x, ⋆)]` are in the fragment with one guarded incidence, one guarded partition,
one guard set and one star count, and different stars up to renaming; so for every selection of
both boundary sites' colours and every `hMGU`, none of these four maps, nor the function or
`oneStar`, meets the contract over the class for entry support. *By hand, from the proved
`entryCensus`:* against `[−i(inr ⋆)] ⊎ (∅ ⊎ ∅)` the entries are `{[−o(⋆)], [+i(inl x), −o(x)]}`
and `{[−o(⋆)], [+i(inl x), −o(⋆)]}`, and no renaming sends the variable `x` to `⋆`. -/
def sharingSeparator : Prop :=
  InFragment Fixtures.two .one [(inlTerm X, X), (inrTerm X, unitTerm)] ∧
    InFragment Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ∧
    guardedIncidence Fixtures.two .one [(inlTerm X, X), (inrTerm X, unitTerm)] =
      guardedIncidence Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ∧
    sharing [(inlTerm X, X), (inrTerm X, unitTerm)] ≠
      sharing [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ FragmentContract Fixtures.two .one (guardedIncidence Fixtures.two .one)
        (TestClass Fixtures.two) (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one (guardedPartition Fixtures.two .one)
        (TestClass Fixtures.two) (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one guardSet (TestClass Fixtures.two)
        (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one starCount (TestClass Fixtures.two)
        (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one (functionOf Fixtures.two .one) (TestClass Fixtures.two)
        (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one oneStar (TestClass Fixtures.two)
        (AgreeEntries hMGU Asel)

/-- **Entries at `ε` need the guards up to renaming, not the guard partition** (calibration, proved
in `CaseTyped.ContextualSufficiencyKernelsCalibration`: `guardSeparator_holds`; ledger G1.eqc, given
S0.*
and L.hMGU): at `2 → 1`, with `x : 1`, `[(inl x, ⋆), (inr x, ⋆)]` and #557's split
`[(inl ⋆, ⋆), (inr ⋆, ⋆)]` are in the fragment with one guarded partition (one function, the
blocks `{inl ⋆}` and `{inr ⋆}`) and one star count, and different guard sets; so for every
selection of both boundary sites' colours and every `hMGU`, neither the guarded partition nor the
function, the star count or `oneStar` meets the contract at the `ε` tests for entry support. *By
hand, from the proved `entryCensus`:* against `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` the entries are
`{[], [+i(inr x)]}` and `{[], [+i(inr ⋆)]}`. -/
def guardSeparator : Prop :=
  InFragment Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ∧
    InFragment Fixtures.two .one
      [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] ∧
    guardedPartition Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] =
      guardedPartition Fixtures.two .one
        [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] ∧
    guardSet [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ≠
      guardSet [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ FragmentContract Fixtures.two .one (guardedPartition Fixtures.two .one)
        (EpsilonTest Fixtures.two) (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one (functionOf Fixtures.two .one)
        (EpsilonTest Fixtures.two) (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one starCount (EpsilonTest Fixtures.two)
        (AgreeEntries hMGU Asel) ∧
      ¬ FragmentContract Fixtures.two .one oneStar (EpsilonTest Fixtures.two)
        (AgreeEntries hMGU Asel)

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
