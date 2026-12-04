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
× split tests or closure under arbitrary stellar contexts." It is a statement-first specification:
every target and every fixture is a `def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.ContextualCutContextsProofs`, the fixtures' in
`CaseTyped.ContextualCutContextsCalibration`, which nothing imports. Every declaration here is in
the namespace `ContextualCutContexts`.
**Status: stated, none proved yet.**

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
- *2. The observations preserved* (`contextObservations`): at every context, the guarded partition
  meets B1.5's contract under the context (`ContextContract`) for class multiplicity, `⊥1` counting
  classes, `⊥R` in both readings and `⊥fin`, over `SplitOrVarPointTestClass A' B'`, for every
  selection of both boundary sites' colours, through #571's contracts at `A' → B'`.
- *2. The observations not preserved* (`entryContextSeparator`): entry support and `⊥1` on sets of
  entries. #572's `entryCutSeparator` is a one-step context: `h = [(inl x, x), (inr y, y)]` cut
  before the hole (`forkContext`, from `1 → 1` to `2 → 1`) separates two arrows of one guarded
  partition, `[(x, x)]` and `[(⋆, ⋆)]`, in entry support at the `ε` test `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`,
  a test of `SplitOrVarPointTestClass 2 1`, every filling of the one against every filling of the
  other; so the guarded partition does not meet the contract for entry support under that context.
  For `⊥1` on sets of entries the empty context is enough, by hand from two Lean facts: its one
  filling of an arrow is the arrow itself, and #571's `varPointOneSeparator` gives two arrows of
  `2 → 2` with one guarded incidence, so one guarded partition, that disagree in it at the generic
  point of `2`.
- *3. Calibration* (`prePostAgreement`): a context with a pre-factor and a post-factor
  (`forkConstContext`, from `1 → 1` to `2 → 2`): `h` before the hole, and #570's `[(x, inl ⋆)]`
  (`constTwo`), read at `1 → 2`, after it. The arrows `[(x, x)]` and `[(⋆, ⋆)]` at `1 → 1` have one
  guarded partition and different stars; with principal unifiers each has a filling; and every
  filling of the one and every filling of the other have one guarded partition and agree in the
  preserved observations at the split test `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`, a test
  of `SplitOrVarPointTestClass 2 2`.

**Source contract.**
- The review of #572 (6187045648), next item 1, above; and its corrections: "Keep HMGU visible in
  summaries, and do not promote guardedPartition to a universal equality: #571 already separates it
  for entry observations with variable points. It is a congruence for this binary cut and a
  sufficient interface for the observations and test classes already established, not a complete
  observational semantics."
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
  `splitOrVarPointFin`, `splitOrVarPointRoots` and `splitOrVarPointEntries` (ll. 241, 249, 274,
  624, 644, 657, 671 and 686), and the fixtures `discreteTwo`, `constTwo` and `idOne` (ll. 446, 464
  and 580).
- #564's specification, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `caseStars`,
  `InFragment`, `inputTest`, `TestClass`, `guardedPartition`, `sharing`, `AgreeEntries`, `AgreeFin`
  and `FragmentContract` (ll. 323, 327, 333, 364, 369, 557, 578, 585, 592 and 598).
- #557's and #561's, none changed: `AgreeOneClasses` and `AgreeMultiplicity`
  (`CaseTyped.ConstantSplitCensus`, ll. 476 and 486); `MatchesBoth`, `AgreeRoots` and
  `AgreeRootsClasses` (`CaseTyped.BoundaryTestCensus`, ll. 221, 241 and 247).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`.
- *Tests beyond `SplitOrVarPointTestClass A' B'`*: no point with variables against a split, and no
  test only `~E` to one of these.
- *Arbitrary stellar contexts*: a context here is a finite sequence of actual cuts with arrows of
  the fragment between generated types, before or after the hole; no cut against a constellation
  outside the fragment, with pads, or at another site, and no union with anything but the final
  test.
- *A category or a quotient by the guarded partition, its converse or full abstraction*: that arrows
  whose fillings agree at every context and test have one guarded partition is not stated, nor is
  any context-generated observational equivalence.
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
- *The empty context's filling is the arrow itself*, a presentation of the fragment as it is given.
- *The contract under a context* (`ContextContract`) is #564's `FragmentContract` with every filling
  of each arrow in its place, so the observations are read at presentations of the fragment.
- *`contextGuarded` composes the pre-factors first*; the law makes the order immaterial.
- *`HMGU`*: a hypothesis of the existence clauses only. `⊥R` and the entries read entries, so they
  are stated for every `hMGU`, the observation's own parameter, as in #571; under it the separator
  also asserts its fillings' existence.
- *The fixtures*: #570's `idOne`, `constTwo` and `discreteTwo`, and #572's `unitOne` and
  `forkTwoOne`; the two contexts are new.

**Choice.** The class carrier, the entries and `CompositeExecution` depend on `Classical.choice`,
so every declaration here that mentions a filling, a class or an entry does: `Filling`,
`ContextContract`, the five generated statements and the two calibration statements. `CutContext`,
`PreChain`, `PostChain`, `CutContextAt`, `preGuarded`, `postGuarded`, `contextGuarded` and the two
contexts rest on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `CutContext`, `PreChain`, `PostChain` and `CutContextAt` (S0.sequent);
`Filling` (S0.exec); `ContextContract`, `preGuarded`, `postGuarded` and `contextGuarded`
(S0.interface). Calibration data, lean target: `forkContext` and `forkConstContext` (G1.comp).
Generated, each stated here and proved in `CaseTyped.ContextualCutContextsProofs`: `fillingExists`
(G1.comp, given S0.*, S1.wire and L.hMGU); `fillingClosure`, `contextGuardedLaw` and
`contextCongruence` (G1.comp, given S0.* and S1.wire); `contextObservations` (G1.comp, given S0.*,
S1.wire and L.hMGU). Calibration, proved in `CaseTyped.ContextualCutContextsCalibration`:
`entryContextSeparator` and `prePostAgreement` (G1.comp, given S0.*, S1.wire and L.hMGU).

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

/-! ## 2. The observations under a context -/

/-- **B1.5's contract under a cut context** (support; ledger S0.interface; #58's B1.5: "the
falsifiable contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`", with an actual context before the
test): any two arrows of the fragment at `A → B` with one interface have, at the context `K`,
fillings that agree, by `Agree`, against every test of `Adm`: every filling of the one with every
filling of the other. With the empty context, whose one filling of an arrow is the arrow itself, it
is #564's `FragmentContract`. -/
def ContextContract {ι : Type} (A B : CaseSort genSignature.Base) (K : CutContext)
    (I : Cases → ι) (Adm : RawConstellation signature → Prop)
    (Agree : RawConstellation signature → RawConstellation signature →
      RawConstellation signature → Prop) : Prop :=
  ∀ l l', InFragment A B l → InFragment A B l' → I l = I l' →
    ∀ r r', Filling K l r → Filling K l' r' → ∀ X, Adm X → Agree (caseStars r) (caseStars r') X

/-- **The observations that a cut context preserves: class multiplicity, `⊥1` counting classes,
`⊥R` in both readings and `⊥fin`** (generated, proved in `CaseTyped.ContextualCutContextsProofs`:
`contextObservations_holds`; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of #572,
next item 1: "one cut-context preservation theorem … State which observations are preserved"): for
every cut context from `A → B` to `A' → B'` and every selection of both boundary sites' colours, the
guarded partition meets the contract under the context (`ContextContract`) over
`SplitOrVarPointTestClass A' B'` for class multiplicity, for `⊥1` counting classes, for `⊥fin`, and,
for every `hMGU`, the observation's own parameter, for `⊥R` on sets of entries and counting classes.
*By hand:* the fillings are arrows of the fragment at `A' → B'` (`fillingClosure`) with one guarded
partition (`contextCongruence`), and #571's contracts at `A' → B'` (`splitOrVarPointMultiplicity`,
`splitOrVarPointRoots`) give the agreement; `⊥fin` holds at every filling (`splitOrVarPointFin`),
so every interface meets it. Not claimed: entry support and `⊥1` on sets of entries, which
`entryContextSeparator` and #571's `varPointOneSeparator` show are not preserved. -/
def contextObservations : Prop :=
  ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext), CutContextAt A B A' B' K →
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ContextContract A B K (guardedPartition A B) (SplitOrVarPointTestClass A' B')
          (AgreeMultiplicity Asel) ∧
        ContextContract A B K (guardedPartition A B) (SplitOrVarPointTestClass A' B')
          (AgreeOneClasses Asel) ∧
        ContextContract A B K (guardedPartition A B) (SplitOrVarPointTestClass A' B')
          (AgreeFin Asel) ∧
        ∀ hMGU : HMGU,
          ContextContract A B K (guardedPartition A B) (SplitOrVarPointTestClass A' B')
              (AgreeRoots hMGU Asel) ∧
            ContextContract A B K (guardedPartition A B) (SplitOrVarPointTestClass A' B')
              (AgreeRootsClasses hMGU Asel)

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
  `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`;
- so the guarded partition does not meet the contract for entry support under this context.

*What it shows:* entry support is not among the observations that the guarded partition carries
through a context, even where the two arrows agree at every closed point. *By hand:* #572's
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
      (∀ r r', Filling forkContext idOne r → Filling forkContext unitOne r' →
        ¬ AgreeEntries hMGU Asel (caseStars r) (caseStars r')
          (inputTest (inlTerm unitTerm) true)) ∧
      ¬ ContextContract .one .one forkContext (guardedPartition .one .one)
        (SplitOrVarPointTestClass Fixtures.two .one) (AgreeEntries hMGU Asel)

/-! ## 3. A context with a pre-factor and a post-factor, calibration -/

/-- **A context with a pre-factor and a post-factor carries the preserved observations**
(calibration, proved in `CaseTyped.ContextualCutContextsCalibration`: `prePostAgreement_holds`;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; the brief: "A context with both a pre-factor and a
post-factor, at small generated types, with two arrows of one guarded partition and different
stars: their fillings agree in the preserved observations at a test of the class"): `h` before the
hole and `[(x, inl ⋆)]` after it is a cut context from `1 → 1` to `2 → 2`; `[(x, x)]` and `[(⋆, ⋆)]`
are arrows of the fragment at `1 → 1` with one guarded partition and different stars;
`[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)` is a test of `SplitOrVarPointTestClass 2 2`; with
principal unifiers each arrow has a filling; and for every selection of both boundary sites'
colours, every filling of the one and every filling of the other, at any cut atom, execution,
relocation, presentation and order of the two cuts, have one guarded partition and agree at that
test in class multiplicity, `⊥1` counting classes, `⊥fin` and, for every `hMGU`, `⊥R` in both
readings. *By hand:* `contextCongruence` and `contextObservations` at the fixtures. -/
def prePostAgreement : Prop :=
  CutContextAt .one .one Fixtures.two Fixtures.two forkConstContext ∧
    InFragment .one .one idOne ∧ InFragment .one .one unitOne ∧
    guardedPartition .one .one idOne = guardedPartition .one .one unitOne ∧
    sharing idOne ≠ sharing unitOne ∧
    SplitOrVarPointTestClass Fixtures.two Fixtures.two (splitTest (inlTerm unitTerm) discreteTwo) ∧
    (HMGU → (∃ r, Filling forkConstContext idOne r) ∧ ∃ r', Filling forkConstContext unitOne r') ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      ∀ r r', Filling forkConstContext idOne r → Filling forkConstContext unitOne r' →
        guardedPartition Fixtures.two Fixtures.two r =
            guardedPartition Fixtures.two Fixtures.two r' ∧
          AgreeMultiplicity Asel (caseStars r) (caseStars r')
            (splitTest (inlTerm unitTerm) discreteTwo) ∧
          AgreeOneClasses Asel (caseStars r) (caseStars r')
            (splitTest (inlTerm unitTerm) discreteTwo) ∧
          AgreeFin Asel (caseStars r) (caseStars r') (splitTest (inlTerm unitTerm) discreteTwo) ∧
          ∀ hMGU : HMGU,
            AgreeRoots hMGU Asel (caseStars r) (caseStars r')
                (splitTest (inlTerm unitTerm) discreteTwo) ∧
              AgreeRootsClasses hMGU Asel (caseStars r) (caseStars r')
                (splitTest (inlTerm unitTerm) discreteTwo)

end ContextualCutContexts

end TranscendentalSyntax.MLL.CaseTyped
