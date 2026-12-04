import Experiments.CaseTyped.ContextualCuts

/-!
# R_c⁺: B1.5's observations under cut contexts, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense (role
X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. #564 and #566 prove the exact kernels of the observations over
#564's direct class, the closed points with `∅` or `ε`; #570 and #571 prove the stated interfaces'
sufficiency over `SplitOrVarPointTestClass`, the split tests or the typed points with `∅` or `ε`,
with separators; and #572 (`CaseTyped.ContextualCuts`) proves that every composite of an actual cut
has presentations in the fragment (`compositeStars`), the guarded partition's composition law and
its congruence for one binary cut, and separators showing that the direct-test kernels are no
congruence. This module states the next step, as the review of #572 (6187045648, next item 1) asks:
"Combine this closure and congruence theorem with #570/#571's contracts into one cut-context
preservation theorem: finite well-typed sequential pre‐/post-composition with actual executions, at
every presentation, and then an admissible SplitOrVarPointTestClass test. State which observations
are preserved, and retain HMGU only where existence is asserted. Do not silently add variable-point
× split tests or closure under arbitrary stellar contexts." At the user's direction (2026-12-04),
the preservation theorem is stated as the soundness of a contextual observational equivalence,
defined first. It is a statement-first specification: every target and every fixture is a
`def … : Prop`, stated before any proof. The proofs are in `CaseTyped.ContextualCutContextsProofs`,
the fixtures' in `CaseTyped.ContextualCutContextsCalibration`, which nothing imports. Every
declaration here is in the namespace `ContextualCutContexts`. **Status: the nine generated
statements are proved as stated, and none was found false: item 1's `fillingExists` and
`fillingClosure`, and item 2's `contextGuardedLaw`, `contextCongruence`, `contextualSoundness`,
`emptyContextContracts`, `contextualReflexivity`, `contextualFin` and `contextualSymmTrans`, in
`CaseTyped.ContextualCutContextsProofs`; and the two calibration statements, `entryContextSeparator`
and `prePostAgreement`, in `CaseTyped.ContextualCutContextsCalibration`. Item 2's
observation clause, `contextObservations` when first stated, a contract under each context, was
restated before any proof of it as the soundness of the relation `ContextuallyEquivalent`
(`contextualSoundness`), with its corollaries, at the user's direction; `ContextContract`, which it
used, was withdrawn, and so was the separator's clause that used it. The calibration gained the
check that its two arrows are related. The module's code has not changed since that
restatement.**

**Cut contexts and their fillings.** A cut context (`CutContext`) is a finite list of pre-factors,
each with its domain, and a finite list of post-factors, each with its codomain, each list in the
order of its cuts, the first next to the hole. From `A → B` to `A' → B'` (`CutContextAt`) the
pre-factors are arrows of #564's fragment `D₁ → A`, `D₂ → D₁`, …, the last from `A'`, and the
post-factors `B → C₁`, `C₁ → C₂`, …, the last to `B'` (`PreChain`, `PostChain`), all between
generated types. Its fillings by an arrow `l : A → B` (`Filling`) are an inductive relation: the
empty context is filled by `l` itself; otherwise the next pre-factor `u` is cut before the arrow, or
the next post-factor `v` after it, by any execution of the wired cut (`CompositeExecution`), at any
cut atom and relocation, and the filling continues from any presentation of that composite (#572's
`Presents`). So every execution and every presentation is taken at every step, not a chosen one,
and so is every order of the pre- and post-factors' cuts: composition is associative in the regime
up to `≃_c` only (`compositionAssoc`), so different orders give different presentations, and each is
a filling.

**The contextual observational equivalence.** The observations are five (`PreservedObservation`):
class multiplicity, `⊥1` counting classes, `⊥R` on sets of entries and counting classes, and `⊥fin`,
each read as #571's contracts read it (`PreservedObservation.Agree`). Two arrows `l, l'` of #564's
fragment at `A → B` are contextually equivalent in `O` (`ContextuallyEquivalent O A B l l'`) when,
for every cut context from `A → B` to `A' → B'`, every filling of it by `l` and every filling of it
by `l'`, every test of `SplitOrVarPointTestClass A' B'` and every selection of both boundary sites'
colours, `O` agrees at the two fillings joined with the test. The relation mentions no interface:
neither the guarded partition, nor the sharing, nor any other summary. Being quantified over every
filling, it holds vacuously at a context with no filling by `l` or by `l'`: such a context relates
every pair. With principal unifiers every context has fillings (`fillingExists`); so transitivity,
which needs a filling by the middle arrow, is stated under `HMGU`.

**What it states.**
- *1. Existence, apart* (`fillingExists`): with principal unifiers, every context has a filling by
  every arrow, from `compositeStars`' existence clause.
- *1. Closure* (`fillingClosure`): every filling is an arrow of the fragment at `A' → B'`, from
  `compositeStars`.
- *2. The guarded partitions*:
  - *the law* (`contextGuardedLaw`): every filling's guarded partition is `contextGuarded` of the
    arrow's, read off the factors' guarded partitions by #572's `composeGuarded`, the pre-factors
    first; so it is one for every order of the cuts;
  - *the congruence* (`contextCongruence`): two arrows with one guarded partition have, at every
    context, fillings with one guarded partition, at every execution and presentation.
- *2. Soundness* (`contextualSoundness`): two arrows of the fragment with one guarded partition are
  contextually equivalent in each of the five observations; through closure, the congruence and
  #571's contracts at `A' → B'`. Its corollaries:
  - *the empty context* (`emptyContextContracts`): its fillings of an arrow are exactly the arrow
    itself, so soundness there gives back #571's direct-test contracts for the five;
  - *reflexivity on the fragment* (`contextualReflexivity`): every two fillings of one context by
    one arrow agree in each observation, at every test; representative invariance;
  - *`⊥fin`* (`contextualFin`): it holds at every filling, so every two arrows of the fragment are
    related in it;
  - *symmetry, and transitivity under `HMGU`* (`contextualSymmTrans`).
- *2. The observations not preserved* (`entryContextSeparator`): entry support and `⊥1` on sets of
  entries. #572's `entryCutSeparator` is a one-step context: `h = [(inl x, x), (inr y, y)]` cut
  before the hole (`forkContext`, from `1 → 1` to `2 → 1`) separates two arrows of one guarded
  partition, `[(x, x)]` and `[(⋆, ⋆)]`, in entry support at the `ε` test `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`,
  a test of `SplitOrVarPointTestClass 2 1`, every filling of the one against every filling of the
  other. For `⊥1` on sets of entries the empty context is enough, by hand from two Lean facts: its
  one filling of an arrow is the arrow itself (`emptyContextContracts`), and #571's
  `varPointOneSeparator` gives two arrows of `2 → 2` with one guarded incidence, so one guarded
  partition, that disagree in it at the generic point of `2`.
- *3. Calibration* (`prePostAgreement`): a context with a pre-factor and a post-factor
  (`forkConstContext`, from `1 → 1` to `2 → 2`): `h` before the hole, and #570's `[(x, inl ⋆)]`
  (`constTwo`), read at `1 → 2`, after it. The arrows `[(x, x)]` and `[(⋆, ⋆)]` at `1 → 1` have one
  guarded partition and different stars, and are contextually equivalent in the five observations;
  with principal unifiers each has a filling; and every filling of the one and every filling of
  the other have one guarded partition and agree in the five at the split test
  `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`, a test of `SplitOrVarPointTestClass 2 2`.

**Source contract.**
- The review of #572 (6187045648), next item 1, above; and its corrections: "Keep HMGU visible in
  summaries, and do not promote guardedPartition to a universal equality: #571 already separates it
  for entry observations with variable points. It is a congruence for this binary cut and a
  sufficient interface for the observations and test classes already established, not a complete
  observational semantics." Its next item 2 is the user's direction here: "Specify the
  context-generated observational equivalence independently (hole, finite cut chains, admissible
  final tests, chosen observation, treatment of existence). Prove the forward direction using the
  compositional invariant, and test the converse."
- The review of #571 (7409005871): `SplitOrVarPointTestClass` "is exactly the disjunction of the
  closed-input split class and typed-input ∅/ε class, not the whole sequent test space"; "The root
  result is on presentations; do not transport it through ~E or the constellation quotient without a
  new invariance proof"; "A test-only kernel is not a compositional congruence."
- The composite, none changed: `CompositeExecution` and `compositionAssoc` (`CaseTyped.Targets`,
  ll. 869 and 968); `exists_composite_arrowTyping` (`CaseTyped.ArrowCategory`, l. 453).
- #572's specification, none changed (`CaseTyped.ContextualCuts`): `Presents`, `composeGuarded`,
  `compositeStars`, `guardedPartitionLaw`, `guardedPartitionCongruence` and `entryCutSeparator`
  (ll. 222, 243, 294, 315, 330 and 447), and the fixtures `unitOne` and `forkTwoOne` (ll. 344 and
  349).
- #570's and #571's specification, none changed (`CaseTyped.ContextualSufficiencyFull`): `IsSplit`,
  `splitTest`, `SplitOrVarPointTestClass`, `varPointOneSeparator`, `splitOrVarPointMultiplicity`,
  `splitOrVarPointFin`, `splitOrVarPointRoots`, `splitOrVarPointEntries` and
  `splitOrVarPointSeparators` (ll. 241, 249, 274, 624, 644, 657, 671, 686 and 705), and the
  fixtures `discreteTwo`, `splitIdTwo`, `splitSwapTwo`, `constTwo` and `idOne` (ll. 446, 451, 460,
  464 and 580).
- #564's specification, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `caseStars`,
  `InFragment`, `inputTest`, `TestClass`, `guardedPartition`, `sharing`, `AgreeEntries`, `AgreeFin`
  and `FragmentContract` (ll. 323, 327, 333, 364, 369, 557, 578, 585, 592 and 598).
- #557's and #561's, none changed: `Classes`, `AgreeOneClasses` and `AgreeMultiplicity`
  (`CaseTyped.ConstantSplitCensus`, ll. 251, 476 and 486); `MatchesBoth`, `AgreeRoots` and
  `AgreeRootsClasses` (`CaseTyped.BoundaryTestCensus`, ll. 221, 241 and 247).
- The observations and their classes, none changed: `RawConstellation.FiniteClasses`,
  `OrthogonalRoots`, `OrthogonalRootsClasses`, `OrthogonalFinClasses` and `OrthogonalOneClasses`
  (`TranscendentalSyntax.Orthogonality`, ll. 89, 244, 252, 261 and 266; ES2022 Def 5.1, thesis
  §69.4); `RayInjectiveCorrectSaturatedDiagram` (`TranscendentalSyntax.Execution`, l. 313), a
  subtype of `SourceDiagram`, the diagrams up to isomorphism
  (`TranscendentalSyntax.DiagramQuotient`, l. 125).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`.
- *Tests beyond `SplitOrVarPointTestClass A' B'`*: no point with variables against a split, and no
  test only `~E` to one of these.
- *Arbitrary stellar contexts*: a context here is a finite sequence of actual cuts with arrows of
  the fragment between generated types, before or after the hole; no cut against a constellation
  outside the fragment, with pads, or at another site, and no union with anything but the final
  test.
- *Completeness*: that contextually equivalent arrows have one guarded partition is not stated, in
  any observation; nor is any quotient or category by the relation or by the guarded partition, nor
  full abstraction. The first candidate for a failure of completeness is #571's pair, the split
  identity and the swap of `2` (`splitOrVarPointSeparators`), not studied here.
- *The relation for entry support or for `⊥1` on sets of entries*: these are not preserved
  (`entryContextSeparator`, and #571's `varPointOneSeparator` at the empty context).
- *The raw observations as the regime's pole*: they stay apart from `P_sh`, and `≃_c` stays the
  equality for functional substitution.
- *The observations at the raw composites*: they are read at the fillings, presentations, as #564's
  interfaces and #571's contracts read them; nothing here transports them to the last composite.
- No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types.
- A change to any definition or statement: Gate 0, the targets, `CompositeExecution`, Lemma A, and
  the statements of #557 to #572 are as they were.

**Choices made here.**
- *Two lists, typed in sequence*: each factor carries the type at its far end, the near one being
  its neighbour's, so a context's typing (`CutContextAt`) fixes every type from `A → B` out.
- *Every order of the cuts is a filling*: a step cuts the next pre-factor or the next post-factor.
- *The empty context's filling is the arrow itself*, its own presentation as given, not every
  presentation of its constellation; so the empty context gives back #571's direct-test contracts
  exactly.
- *The five observations are one type* (`PreservedObservation`), so that soundness is one theorem
  over them; each one's agreement is #571's (`PreservedObservation.Agree`).
- *The relation is on the fragment*: it asks both arrows to be arrows of the fragment at `A → B`.
- *`contextGuarded` composes the pre-factors first*; the law makes the order immaterial.
- *`HMGU`*: a hypothesis only where existence is used, `fillingExists`, transitivity and the
  calibrations' existence clauses. `⊥R` and the entries read entries, so they are taken at every
  `hMGU`, the observation's own parameter, as in #571; under it the separator also asserts its
  fillings' existence.
- *The fixtures*: #570's `idOne`, `constTwo` and `discreteTwo`, and #572's `unitOne` and
  `forkTwoOne`; the two contexts are new.

**Choice.** The class carrier, the entries and `CompositeExecution` depend on `Classical.choice`,
so every declaration here that mentions a filling, a class or an entry does: `Filling`,
`PreservedObservation.Agree`, `ContextuallyEquivalent`, the nine generated statements and the two
calibration statements. `CutContext`, `PreChain`, `PostChain`, `CutContextAt`, `preGuarded`,
`postGuarded`, `contextGuarded`, `PreservedObservation` and the two contexts rest on `propext` and
`Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `CutContext`, `PreChain`, `PostChain` and `CutContextAt` (S0.sequent);
`Filling` (S0.exec); `preGuarded`, `postGuarded`, `contextGuarded`, `PreservedObservation`,
`PreservedObservation.Agree` and `ContextuallyEquivalent` (S0.interface). Calibration data, lean
target: `forkContext` and `forkConstContext` (G1.comp). Generated, each stated here and proved in
`CaseTyped.ContextualCutContextsProofs`: `fillingExists` (G1.comp, given S0.*, S1.wire and
L.hMGU); `fillingClosure`, `contextGuardedLaw`, `contextCongruence` and `contextualFin` (G1.comp,
given S0.* and S1.wire); `contextualSoundness`, `emptyContextContracts`, `contextualReflexivity` and
`contextualSymmTrans` (G1.comp, given S0.*, S1.wire and L.hMGU). Calibration, proved in
`CaseTyped.ContextualCutContextsCalibration`: `entryContextSeparator` and `prePostAgreement`
(G1.comp, given S0.*, S1.wire and L.hMGU).

**Imports.** `CaseTyped.ContextualCuts`, for #572's `Presents`, `composeGuarded` and fixtures, and
through it #570's and #571's test classes and fixtures, #564's fragment, interfaces, agreements and
contract, #557's and #561's agreements, and the regime's `CompositeExecution` and `HMGU`. No proof
module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCutContexts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualCuts

/-! ## 1. Cut contexts and their fillings -/

/-- **A cut context** (support; ledger S0.sequent): a finite list of pre-factors, each with its
domain, and a finite list of post-factors, each with its codomain, each list in the order of its
cuts, the first next to the hole. Its typing is `CutContextAt`. -/
structure CutContext where
  /-- The pre-factors `(D₁, u₁), …, (Dₙ, uₙ)`, `uᵢ : Dᵢ → Dᵢ₋₁`, the first next to the hole. -/
  pre : List (CaseSort genSignature.Base × Cases)
  /-- The post-factors `(v₁, C₁), …, (vₘ, Cₘ)`, `vⱼ : Cⱼ₋₁ → Cⱼ`, the first next to the hole. -/
  post : List (Cases × CaseSort genSignature.Base)

/-- **The pre-factors, typed in sequence from `A` back to `A'`** (support; ledger S0.sequent): each
is an arrow of the fragment into the domain before it, the first into `A`, and `A'` is the last
one's domain, or `A` when there is none. -/
def PreChain : CaseSort genSignature.Base → List (CaseSort genSignature.Base × Cases) →
    CaseSort genSignature.Base → Prop
  | A, [], A' => A' = A
  | A, p :: us, A' => InFragment p.1 A p.2 ∧ PreChain p.1 us A'

/-- **The post-factors, typed in sequence from `B` on to `B'`** (support; ledger S0.sequent): each
is an arrow of the fragment from the codomain before it, the first from `B`, and `B'` is the last
one's codomain, or `B` when there is none. -/
def PostChain : CaseSort genSignature.Base → List (Cases × CaseSort genSignature.Base) →
    CaseSort genSignature.Base → Prop
  | B, [], B' => B' = B
  | B, q :: vs, B' => InFragment B q.2 q.1 ∧ PostChain q.2 vs B'

/-- **A cut context from `A → B` to `A' → B'`** (support; ledger S0.sequent): its pre-factors lead
from `A` back to `A'` and its post-factors from `B` on to `B'`, every factor an arrow of #564's
fragment between generated types. -/
def CutContextAt (A B A' B' : CaseSort genSignature.Base) (K : CutContext) : Prop :=
  PreChain A K.pre A' ∧ PostChain B K.post B'

/-- **The fillings of a cut context by an arrow** (support; ledger S0.exec): `Filling K l r` when
`r` is reached from `l` by cutting the context's factors one at a time, each list in its order and
the two lists in any interleaving: every execution of each wired cut (`CompositeExecution`), at
every cut atom and relocation, and every presentation of each composite (#572's `Presents`), from
which the next step continues. The empty context is filled by the arrow itself. -/
inductive Filling : CutContext → Cases → Cases → Prop
  /-- **The empty context**: its filling by `l` is `l`. -/
  | hole (l : Cases) : Filling ⟨[], []⟩ l l
  /-- **The next pre-factor `u`, cut before the arrow**: every execution `E` of the composite of
  `u` and `l`, `l ∘ u`, every presentation `n` of it, and every filling of the rest by `n`. -/
  | pre {D : CaseSort genSignature.Base} {u : Cases}
      {us : List (CaseSort genSignature.Base × Cases)}
      {vs : List (Cases × CaseSort genSignature.Base)} {l n r : Cases} {b : Nat}
      {E : RawConstellation signature} :
      CompositeExecution b (caseStars u) (caseStars l) E → Presents E n →
        Filling ⟨us, vs⟩ n r → Filling ⟨(D, u) :: us, vs⟩ l r
  /-- **The next post-factor `v`, cut after the arrow**: every execution `E` of the composite of
  `l` and `v`, `v ∘ l`, every presentation `n` of it, and every filling of the rest by `n`. -/
  | post {v : Cases} {C : CaseSort genSignature.Base}
      {us : List (CaseSort genSignature.Base × Cases)}
      {vs : List (Cases × CaseSort genSignature.Base)} {l n r : Cases} {b : Nat}
      {E : RawConstellation signature} :
      CompositeExecution b (caseStars l) (caseStars v) E → Presents E n →
        Filling ⟨us, vs⟩ n r → Filling ⟨us, (v, C) :: vs⟩ l r

/-- **With principal unifiers, every context has a filling by every arrow** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `fillingExists_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the brief: "Existence, apart: with principal unifiers (`HMGU`), every context
has a filling by every arrow, from #572's `compositeStars` (its existence clause)"): for every cut
context from `A → B` to `A' → B'` and every arrow `l : A → B` of the fragment, some `r` fills it by
`l`. *By hand:* cut the pre-factors, then the post-factors, each by a composite at the atom `1`,
which exists under `HMGU`, and a presentation of it (`compositeStars`), itself an arrow of the
fragment. -/
def fillingExists : Prop :=
  HMGU → ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ l, InFragment A B l → ∃ r, Filling K l r

/-- **Every filling is an arrow of the fragment** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `fillingClosure_holds`; ledger G1.comp, given S0.* and
S1.wire; the brief: "Closure: every filling is an arrow of the fragment at `A' → B'`, from
`compositeStars`"): for every cut context from `A → B` to `A' → B'`, every arrow `l : A → B` of the
fragment and every filling `r` of the context by `l`, at every step's execution and presentation,
`r` is an arrow of the fragment at `A' → B'`. *By hand:* induction on the filling; each step's
presentation is in the fragment between the next factor's far type and the other end
(`compositeStars`). -/
def fillingClosure : Prop :=
  ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ l, InFragment A B l → ∀ r, Filling K l r → InFragment A' B' r

/-! ## 2. The guarded partitions under a context -/

/-- **The guarded partition after the pre-factors** (support; ledger S0.interface): from a guarded
partition `P` at `A → B`, #572's `composeGuarded` of each pre-factor's guarded partition with it,
the first first. It reads the factors' guarded partitions and `P` only. -/
def preGuarded : CaseSort genSignature.Base → List (CaseSort genSignature.Base × Cases) →
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop) →
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)
  | _, [], P => P
  | A, p :: us, P => preGuarded p.1 us (composeGuarded (guardedPartition p.1 A p.2) P)

/-- **The guarded partition after the post-factors** (support; ledger S0.interface): from a guarded
partition `P` at `A → B`, #572's `composeGuarded` of it with each post-factor's guarded partition,
the first first. It reads the factors' guarded partitions and `P` only. -/
def postGuarded : CaseSort genSignature.Base → List (Cases × CaseSort genSignature.Base) →
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop) →
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)
  | _, [], P => P
  | B, q :: vs, P => postGuarded q.2 vs (composeGuarded P (guardedPartition B q.2 q.1))

/-- **The guarded partition a context gives** (support; ledger S0.interface): from a guarded
partition `P` at `A → B`, the pre-factors' composites first (`preGuarded`), then the post-factors'
(`postGuarded`). It reads the factors' guarded partitions and `P` only. -/
def contextGuarded (A B : CaseSort genSignature.Base) (K : CutContext)
    (P : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop) :=
  postGuarded B K.post (preGuarded A K.pre P)

/-- **The guarded partition's law under a context** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `contextGuardedLaw_holds`; ledger G1.comp, given S0.* and
S1.wire; #572's `guardedPartitionLaw`, one cut at a time): for every cut context from `A → B` to
`A' → B'`, every arrow `l : A → B` of the fragment and every filling `r` of the context by `l`, at
every step's execution and presentation and in every order of the cuts, `r`'s guarded partition is
`contextGuarded` of `l`'s. *By hand:* induction on the filling, by #572's law at each step; a step
that cuts a post-factor before a pre-factor is put back in order by the associativity of
`composeGuarded` when its first relation is a function, as every arrow's of the fragment is. -/
def contextGuardedLaw : Prop :=
  ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ l, InFragment A B l → ∀ r, Filling K l r →
      guardedPartition A' B' r = contextGuarded A B K (guardedPartition A B l)

/-- **The guarded partition is a congruence for cut contexts** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `contextCongruence_holds`; ledger G1.comp, given S0.* and
S1.wire; the brief: "two arrows with one guarded partition have, at every context, fillings with
one guarded partition, at every execution and presentation. By induction, through
`guardedPartitionCongruence`"): for every cut context from `A → B` to `A' → B'` and arrows
`l, l' : A → B` of the fragment with one guarded partition, every filling of the context by `l` and
every filling of it by `l'` have one guarded partition. *By hand:* `contextGuardedLaw` on each side.
Not claimed: the converse, nor any quotient by it. -/
def contextCongruence : Prop :=
  ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ l l', InFragment A B l → InFragment A B l' →
      guardedPartition A B l = guardedPartition A B l' →
      ∀ r r', Filling K l r → Filling K l' r' → guardedPartition A' B' r = guardedPartition A' B' r'

/-! ## 2. The contextual observational equivalence -/

/-- **The five observations that cut contexts preserve** (support; ledger S0.interface): ES2022
Def 5.1's and thesis §69.4's observations on the class carrier, as #571's contracts read them
(`PreservedObservation.Agree`). Entry support and `⊥1` on sets of entries are not among them
(`entryContextSeparator`). -/
inductive PreservedObservation : Type
  /-- **Class multiplicity**: the classes of the two unions are in bijection. -/
  | multiplicity
  /-- **`⊥1`, counting classes**: exactly one class. -/
  | oneClasses
  /-- **`⊥R`, on sets of entries**: the one entry is the star of uncoloured rays. -/
  | rootsEntries
  /-- **`⊥R`, counting classes**: one class, whose entry is the star of uncoloured rays. -/
  | rootsClasses
  /-- **`⊥fin`, counting classes**: finitely many classes. -/
  | fin

/-- **An observation's agreement on `Φ` and `Ψ` against `X`, as #571's contracts read it**
(support; ledger S0.interface): class multiplicity is `AgreeMultiplicity` (#557's, a bijection of
the classes `Classes`, the library's correct saturated ray-injective classes of diagrams up to
isomorphism, `RayInjectiveCorrectSaturatedDiagram`), as `splitOrVarPointMultiplicity` reads it;
`⊥1` counting classes is `AgreeOneClasses` (#557's, `OrthogonalOneClasses`), as
`splitOrVarPointMultiplicity` reads it; `⊥R` on sets of entries and counting classes are
`AgreeRoots` and `AgreeRootsClasses` (#561's, `OrthogonalRoots` and `OrthogonalRootsClasses`), at
every `hMGU`, as `splitOrVarPointRoots` reads them, the entries being read through an mgu oracle;
`⊥fin` is `AgreeFin` (#564's, `OrthogonalFinClasses`), which `splitOrVarPointFin` decides, every
arrow of the fragment passing it. -/
def PreservedObservation.Agree : PreservedObservation → (Bool → Nat → Prop) →
    RawConstellation signature → RawConstellation signature → RawConstellation signature → Prop
  | .multiplicity, Asel => AgreeMultiplicity Asel
  | .oneClasses, Asel => AgreeOneClasses Asel
  | .rootsEntries, Asel => fun Φ Ψ X => ∀ hMGU : HMGU, AgreeRoots hMGU Asel Φ Ψ X
  | .rootsClasses, Asel => fun Φ Ψ X => ∀ hMGU : HMGU, AgreeRootsClasses hMGU Asel Φ Ψ X
  | .fin, Asel => AgreeFin Asel

/-- **Contextual observational equivalence in an observation** (support; ledger S0.interface; the
review of #572, next item 2: "Specify the context-generated observational equivalence
independently (hole, finite cut chains, admissible final tests, chosen observation, treatment of
existence)"): two arrows `l, l'` of #564's fragment at `A → B` are related in `O` when, for every
cut context from `A → B` to `A' → B'` (finite typed lists of pre- and post-factors of the
fragment, the empty one the hole), every filling `r` of it by `l` and every filling `r'` of it by
`l'` (every execution, cut atom, relocation, presentation and order of the cuts), every test `X` of
`SplitOrVarPointTestClass A' B'` (the admissible final tests) and every selection of both boundary
sites' colours, `O` agrees at `r ⊎ X` and `r' ⊎ X`. It mentions no interface: neither the guarded
partition, nor the sharing, nor any other summary. *Existence*: being quantified over every
filling, it holds vacuously at a context with no filling by `l` or by `l'`, so such a context
relates every pair; with `HMGU` every context has fillings (`fillingExists`). -/
def ContextuallyEquivalent (O : PreservedObservation) (A B : CaseSort genSignature.Base)
    (l l' : Cases) : Prop :=
  InFragment A B l ∧ InFragment A B l' ∧
    ∀ (A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
      ∀ r r', Filling K l r → Filling K l' r' →
        ∀ X, SplitOrVarPointTestClass A' B' X →
          ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
            O.Agree Asel (caseStars r) (caseStars r') X

/-- **Soundness: arrows of one guarded partition are contextually equivalent in the five
observations** (generated, proved in `CaseTyped.ContextualCutContextsProofs`:
`contextualSoundness_holds`; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of #572,
next item 1, "one cut-context preservation theorem … State which observations are preserved", and
next item 2, "Prove the forward direction using the compositional invariant"): for every
observation `O` among class multiplicity, `⊥1` counting classes, `⊥R` on sets of entries, `⊥R`
counting classes and `⊥fin`, and every two arrows `l, l'` of #564's fragment at `A → B` with one
guarded partition: for every cut context from `A → B` to `A' → B'`, every filling of it by `l` and
every filling of it by `l'`, at every cut atom, execution, relocation, presentation and order of
the cuts, every test of `SplitOrVarPointTestClass A' B'` and every selection of both boundary sites'
colours, `O` agrees at the two fillings joined with the test (`ContextuallyEquivalent`). No `HMGU`:
soundness asserts no existence; `⊥R`'s two readings are taken at every `hMGU`, the observation's
own parameter. *By hand:* the fillings are arrows of the fragment at `A' → B'` (`fillingClosure`)
with one guarded partition (`contextCongruence`), and #571's contracts at `A' → B'`
(`splitOrVarPointMultiplicity`, `splitOrVarPointRoots`, `splitOrVarPointFin`) give the agreement.
Not claimed: the converse, completeness (`splitOrVarPointSeparators`' split identity and swap of `2`
are the first candidate against it), nor any quotient or category. -/
def contextualSoundness : Prop :=
  ∀ (O : PreservedObservation) (A B : CaseSort genSignature.Base) (l l' : Cases),
    InFragment A B l → InFragment A B l' →
      guardedPartition A B l = guardedPartition A B l' → ContextuallyEquivalent O A B l l'

/-- **The empty context gives back #571's direct-test contracts** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `emptyContextContracts_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU): the empty context's fillings of an arrow are exactly the arrow itself, its own
presentation as given; so soundness at the empty context is, for each of the five observations and
every selection of both boundary sites' colours, the contract of the guarded partition over
`SplitOrVarPointTestClass A B` (`FragmentContract`), #571's `splitOrVarPointMultiplicity`,
`splitOrVarPointRoots` and, through `splitOrVarPointFin`, `⊥fin`'s. *By hand:* `Filling`'s
constructors; `contextualSoundness` at `⟨[], []⟩`, from `A → B` to `A → B`. -/
def emptyContextContracts : Prop :=
  (∀ l r : Cases, Filling ⟨[], []⟩ l r ↔ r = l) ∧
    ∀ (O : PreservedObservation) (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop),
      MatchesBoth Asel →
        FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B) (O.Agree Asel)

/-- **Reflexivity on the fragment: representative invariance** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `contextualReflexivity_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU): every arrow `l` of the fragment is contextually equivalent to itself in each of
the five observations: every two fillings of one context by `l`, at any executions, presentations
and orders of the cuts, agree in the observation at every test of the class. *By hand:*
`contextualSoundness` at `l = l'`. -/
def contextualReflexivity : Prop :=
  ∀ (O : PreservedObservation) (A B : CaseSort genSignature.Base) (l : Cases),
    InFragment A B l → ContextuallyEquivalent O A B l l

/-- **`⊥fin` holds at every filling, so it relates every two arrows** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `contextualFin_holds`; ledger G1.comp, given S0.* and
S1.wire): every filling of a cut context by an arrow of the fragment passes `⊥fin` at every test of
`SplitOrVarPointTestClass A' B'`, for every selection of both boundary sites' colours; so every two
arrows of the fragment are contextually equivalent in `⊥fin`, with no guarded partition asked.
*How it follows:* the filling is an arrow of the fragment at `A' → B'` (`fillingClosure`), and
#571's `splitOrVarPointFin` gives it finitely many classes against every test of the class.
*What it counts:* `⊥fin` is `OrthogonalFinClasses`, read on the library's execution classes,
`RayInjectiveCorrectSaturatedDiagram`, the correct saturated ray-injective diagrams up to
isomorphism (a subtype of the quotient `SourceDiagram`), all of which lie in one list
(`RawConstellation.FiniteClasses`); not on raw diagrams (`DiagramOver`), of which each class has
many. A count of classes says nothing about raw diagrams without the correspondence between them
(`sourceDiagramOf`), which this statement does not use. -/
def contextualFin : Prop :=
  (∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ l, InFragment A B l → ∀ r, Filling K l r → ∀ X, SplitOrVarPointTestClass A' B' X →
      ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → OrthogonalFinClasses Asel (caseStars r) X) ∧
    ∀ (A B : CaseSort genSignature.Base) (l l' : Cases), InFragment A B l → InFragment A B l' →
      ContextuallyEquivalent .fin A B l l'

/-- **Symmetry, and transitivity under `HMGU`** (generated, proved in
`CaseTyped.ContextualCutContextsProofs`: `contextualSymmTrans_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU): the relation is symmetric in each of the five observations, each agreement
being symmetric; and with principal unifiers it is transitive, through a filling of each context
by the middle arrow (`fillingExists`), each agreement being transitive. Without a filling by the
middle arrow the two relations say nothing at that context, so transitivity is stated under
`HMGU` only. Not claimed: any quotient or category by the relation. -/
def contextualSymmTrans : Prop :=
  (∀ (O : PreservedObservation) (A B : CaseSort genSignature.Base) (l l' : Cases),
      ContextuallyEquivalent O A B l l' → ContextuallyEquivalent O A B l' l) ∧
    (HMGU → ∀ (O : PreservedObservation) (A B : CaseSort genSignature.Base) (l l' l'' : Cases),
      ContextuallyEquivalent O A B l l' → ContextuallyEquivalent O A B l' l'' →
        ContextuallyEquivalent O A B l l'')

/-! ## The contexts of the fixtures -/

/-- **`h = [(inl x, x), (inr y, y)]` cut before the hole** (support; ledger calibration): #572's
`forkTwoOne`, a pre-factor `2 → 1`; a context from `1 → 1` to `2 → 1`. -/
abbrev forkContext : CutContext := ⟨[(Fixtures.two, forkTwoOne)], []⟩

/-- **`h` before the hole and `[(x, inl ⋆)]` after it** (support; ledger calibration): #572's
`forkTwoOne`, a pre-factor `2 → 1`, and #570's `constTwo`, read at `1 → 2`, a post-factor; a
context from `1 → 1` to `2 → 2`. -/
abbrev forkConstContext : CutContext :=
  ⟨[(Fixtures.two, forkTwoOne)], [(constTwo, Fixtures.two)]⟩

/-! ## 2. The observations not preserved, calibration -/

/-- **Entry support is not preserved: #572's entry separator as a one-step context** (calibration,
proved in `CaseTyped.ContextualCutContextsCalibration`: `entryContextSeparator_holds`; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the brief: "#572's `entryCutSeparator` is a one-step
context that separates two arrows with one guarded partition; state it as such"): `h` cut before
the hole is a cut context from `1 → 1` to `2 → 1`; `[(x, x)]` and `[(⋆, ⋆)]` are arrows of the
fragment at `1 → 1` with one guarded partition; `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` is a test of
`SplitOrVarPointTestClass 2 1`; and for every selection of both boundary sites' colours and every
`hMGU`,
- *the arrows agree* in entry support at every test of #564's class at `1` (not at every test of
  `SplitOrVarPointTestClass 1 1`: the generic point separates them);
- *each has a filling*, under that `hMGU`;
- *their fillings do not agree*: every filling of the one and every filling of the other, at any
  cut atom, execution, relocation and presentation, disagree in entry support at
  `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`.

*What it shows:* entry support is not among the observations that the guarded partition carries
through a context, even where the two arrows agree at every closed point; the same two arrows are
contextually equivalent in the five preserved observations (`prePostAgreement`). *By hand:* #572's
`entryCutSeparator`, read at the presentations: every filling of the first has `h`'s stars up to
renaming, and every filling of the second those of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`; at the `ε` test the
first has the entry `[+i(inr y)]` and the second does not. -/
def entryContextSeparator : Prop :=
  CutContextAt .one .one Fixtures.two .one forkContext ∧
    InFragment .one .one idOne ∧ InFragment .one .one unitOne ∧
    guardedPartition .one .one idOne = guardedPartition .one .one unitOne ∧
    SplitOrVarPointTestClass Fixtures.two .one (inputTest (inlTerm unitTerm) true) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      (∀ X, TestClass .one X → AgreeEntries hMGU Asel (caseStars idOne) (caseStars unitOne) X) ∧
      (∃ r, Filling forkContext idOne r) ∧ (∃ r', Filling forkContext unitOne r') ∧
      ∀ r r', Filling forkContext idOne r → Filling forkContext unitOne r' →
        ¬ AgreeEntries hMGU Asel (caseStars r) (caseStars r') (inputTest (inlTerm unitTerm) true)

/-! ## 3. A context with a pre-factor and a post-factor, calibration -/

/-- **A context with a pre-factor and a post-factor carries the preserved observations**
(calibration, proved in `CaseTyped.ContextualCutContextsCalibration`: `prePostAgreement_holds`;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; the brief: "A context with both a pre-factor and a
post-factor, at small generated types, with two arrows of one guarded partition and different
stars: their fillings agree in the preserved observations at a test of the class", and "one check
that your calibration's two arrows are related at these observations, by soundness"): `h` before
the hole and `[(x, inl ⋆)]` after it is a cut context from `1 → 1` to `2 → 2`; `[(x, x)]` and
`[(⋆, ⋆)]` are arrows of the fragment at `1 → 1` with one guarded partition and different stars,
and contextually equivalent in each of the five observations; `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] +
[+o(inr ⋆)] ⊎ ∅)` is a test of `SplitOrVarPointTestClass 2 2`; with principal unifiers each arrow
has a filling; and for every selection of both boundary sites' colours, every filling of the one
and every filling of the other, at any cut atom, execution, relocation, presentation and order of
the two cuts, have one guarded partition and agree at that test in each of the five. *By hand:*
`contextualSoundness`, `contextCongruence` and the relation at the fixtures.

*Not proved here, a note:* the converse of soundness, completeness, is not stated. Its first
candidate counterexample is #571's pair, the split identity and the swap of `2`
(`splitOrVarPointSeparators`): two arrows of `2 → 2` with two guarded partitions, their functions
differing, that agree in class multiplicity at every test of `SplitOrVarPointTestClass 2 2`; whether
they are contextually equivalent is the next step's question. -/
def prePostAgreement : Prop :=
  CutContextAt .one .one Fixtures.two Fixtures.two forkConstContext ∧
    InFragment .one .one idOne ∧ InFragment .one .one unitOne ∧
    guardedPartition .one .one idOne = guardedPartition .one .one unitOne ∧
    sharing idOne ≠ sharing unitOne ∧
    (∀ O : PreservedObservation, ContextuallyEquivalent O .one .one idOne unitOne) ∧
    SplitOrVarPointTestClass Fixtures.two Fixtures.two (splitTest (inlTerm unitTerm) discreteTwo) ∧
    (HMGU → (∃ r, Filling forkConstContext idOne r) ∧ ∃ r', Filling forkConstContext unitOne r') ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ r r', Filling forkConstContext idOne r → Filling forkConstContext unitOne r' →
        guardedPartition Fixtures.two Fixtures.two r =
            guardedPartition Fixtures.two Fixtures.two r' ∧
          ∀ O : PreservedObservation,
            O.Agree Asel (caseStars r) (caseStars r') (splitTest (inlTerm unitTerm) discreteTwo)

end ContextualCutContexts

end TranscendentalSyntax.MLL.CaseTyped
