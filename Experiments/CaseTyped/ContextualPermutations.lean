import Experiments.CaseTyped.ContextualCutContexts
import Experiments.CaseTyped.TableCategory

/-!
# R_c⁺: the counting observations and the permutations of a type, statement first

The case-typed regime R_c⁺ (#58, question II, gate B1.5) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. #575 (`CaseTyped.ContextualCutContexts`)
defines the contextual observational equivalence of #564's case-defined arrows between generated
types, over finite chains of actual cuts, in five counting observations, and proves the guarded
partition sound for it. It states no completeness, and names #571's split identity and swap of `2`
as the first candidate against it. This module states the next step of #58's B1.5 question, which
observations determine substitutability: do the counting observations see a type's automorphisms? It
is a specific characterisation of contextual distinguishability for permutations, not full
abstraction for the calculus. It is a statement-first specification: every target and every fixture
is a `def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.ContextualPermutationsProofs`, the fixtures' in
`CaseTyped.ContextualPermutationsCalibration`, which nothing imports. Every declaration here is in
the namespace `ContextualPermutations`. **Status: the six statements are proved as stated, and none
was found false: the five generated ones, `fullySplitCharacterised`, `fullySplitFragment`,
`splitTwoFullySplit`, `swapTwoContextual` and `permutationVisible`, the last in general, in
`CaseTyped.ContextualPermutationsProofs`; and the calibration statement, `entrySwapSeparator`, in
`CaseTyped.ContextualPermutationsCalibration`. The module's code has not changed since the commit
that stated it.**

**The hypothesis**, by hand: the counting observations, class multiplicity, `⊥1` counting classes,
`⊥R` in both readings and `⊥fin`, cannot tell the swap of `2` from the identity in any cut context,
while class multiplicity sees every nontrivial permutation of a type with three or more closed
values. **What is shown,** after the review of #578: all five observations are blind to the fully
split permutations of `2` in #575's one-hole cut chains; class multiplicity separates each
nontrivial fully split permutation of three or more closed values from the fully split identity,
under `HMGU` for the non-equivalence; the other observations' kernels at three or more values are
not characterised here, and `⊥fin` relates every two arrows of the fragment (#575's
`contextualFin`). In cut contexts these observations identify the two automorphisms of `2`; entry
support separates them, and so does a context with pairing (agent HS's study, by hand). This refutes
the faithfulness of these observations on the supplied automorphisms in these contexts; it is no
general impossibility for identifications derived from interaction. If it holds, counting cannot
support witnessed equivalence uniformly: the swap's invisibility is an accident at `2`, and
identifications must come from finer observations or from structure. If counting were blind beyond
`2`, that blindness would be a uniform symmetry, worth studying as a source of identifications.

**What it states.**
- *1. Fully split arrows* (`FullySplit`, `FullySplitPermutation`, `FullySplitIdentity`): a fully
  split arrow `A → B` has exactly one star per closed value of `A`, whose guard is that value, and
  closed outputs. It is #528's table grammar read between the carriers of two generated types
  (`IsTableArrow`, `TableCarrier.IsValuesOf`), which is that definition (`fullySplitCharacterised`).
  A fully split arrow is an arrow of #564's fragment, its function is its rows, and its blocks are
  the singletons of `A`'s closed values (`fullySplitFragment`). A fully split permutation of `A` is
  a fully split arrow `A → A` whose function is a bijection; the fully split identity's function is
  the identity. #570's split identity and swap of `2` are fully split permutations, the first the
  fully split identity (`splitTwoFullySplit`).
- *2. The swap of `2` in every cut context* (`swapTwoContextual`): any two fully split permutations
  of `2` are contextually equivalent in each of the five observations; so are the split identity and
  the swap, whose guarded partitions differ. So the guarded partition is not the kernel of the
  contextual equivalence in any of the five: soundness has no converse.
- *3. Every nontrivial permutation of three or more values is visible* (`permutationVisible`): for
  a generated type `X` with at least three closed values and a fully split permutation `σ` of `X`
  other than the identity, take `a` with `σ(a) = b ≠ a` and `c` distinct from `a` and `b`; the
  context `i` before the hole and `h` after it (`indicatorContext`), with `i : 2 → X` sending
  `inl ⋆` to `a` and `inr ⋆` to `c`, and `h : X → 2` the indicator of `b`, both fully split,
  separates `σ` from the fully split identity in class multiplicity: at the split test of `inl ⋆`
  against the discrete split of `2`, every filling by `σ` has 2 classes and every filling by the
  identity 3. With principal unifiers the two are not contextually equivalent in class
  multiplicity.
- *4. The entries see the swap* (`entrySwapSeparator`, calibration): in the one-step context of
  the constant `⋆ ↦ inl ⋆` before the hole (`unitInlContext`, from `2 → 2` to `1 → 2`), every
  filling by the split identity and every filling by the swap disagree in entry support at the
  split test of `⋆` against the discrete split of `2`: the lone consumer differs.

So in cut contexts, the counting observations identify the two automorphisms of `2`, and entry
support does not; a context with pairing separates them (HS's study, #58 record 7411236719, by
hand), and nothing about such contexts is stated here.

**Source contract.**
- The brief, from a review the user shared on 2026-12-04 (not posted): "This is a specific
  characterisation of contextual distinguishability for permutations, not full abstraction for the
  calculus." Its construction for three or more values: "for a nonidentity permutation σ, choose a
  with σ(a) = b ≠ a and a third value c distinct from a and b; the pre-factor sends the two values
  of 2 to a and c, and the post-factor is the indicator of b."
- HS's study (#58 record 7411236719, its results, "My three hand claims", (2)): "the swap of `2` is
  invisible in all 14,952 chain contexts with one or two holes [script]"; "every nontrivial
  permutation of 3 or 4 values is separated, 3 classes against 2, with codomain `2`, the post-factor
  being the indicator of a point of `σ(S) ∖ S` [script]"; "(2) is false for contexts with pairing".
- #575's specification, none changed (`CaseTyped.ContextualCutContexts`): `CutContext`,
  `CutContextAt`, `Filling`, `contextGuarded`, `contextGuardedLaw`, `PreservedObservation`,
  `PreservedObservation.Agree`, `ContextuallyEquivalent` and `contextualSoundness` (ll. 218, 243,
  251, 318, 331, 356, 378, 398 and 424).
- #528's table grammar, none changed (`CaseTyped.TableCategory`): `TableCarrier`, `IsTableArrow`,
  `TableCarrier.IsValuesOf` and `tableConservative` (ll. 238, 258, 336 and 591).
- #570's and #571's specification, none changed (`CaseTyped.ContextualSufficiencyFull`): `IsSplit`,
  `splitTest`, `SplitOrVarPointTestClass`, `consumerEntry`, `splitKernelCoarser` and
  `splitOrVarPointSeparators` (ll. 241, 249, 274, 324, 517 and 705), and the fixtures
  `discreteTwo`, `splitIdTwo` and `splitSwapTwo` (ll. 446, 451 and 460).
- #564's specification, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `InFragment`,
  `functionOf`, `blockOf`, `guardPartition`, `guardedPartition` and `AgreeEntries` (ll. 323, 333,
  531, 545, 550, 557 and 585); #557's `Classes` and `AgreeMultiplicity`
  (`CaseTyped.ConstantSplitCensus`, ll. 251 and 486); #561's `MatchesBoth`
  (`CaseTyped.BoundaryTestCensus`, l. 221).
- The entries and the unifiers, none changed: `rayInjectiveExecutionEntries`
  (`TranscendentalSyntax.ExecutionEntries`, l. 227); `HMGU` (`CaseTyped.Execution`, l. 267).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`.
- *Completeness or full abstraction* of anything, a quotient or a category by the relation, and a
  kernel of it: `swapTwoContextual` says only that the guarded partition is not its kernel.
- *Contexts beyond #575's*: no pairing, no context with two holes, no arbitrary stellar context;
  the swap's invisibility is claimed for finite chains of cuts only.
- *Tests beyond `SplitOrVarPointTestClass`*, and the observations beyond the five; entry support is
  in the calibration only.
- *Permutations beyond the fully split ones*: a permutation is a fully split presentation of a
  bijection; other presentations of the same function are not studied here.
- No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types
  beyond the sentence above on the automorphisms of `2`.
- A change to any definition or statement: Gate 0, the targets, `CompositeExecution`, and the
  statements of #557 to #575 are as they were.

**Choices made here.**
- *Fully split arrows are #528's table arrows*, at the carriers of generated types, rather than a
  new grammar: the brief asks to reuse a construction from a function on closed values to a
  case-defined arrow, and `tableConservative` already proves that such tables are arrows of the
  fragment whose function is their rows. `fullySplitCharacterised` states that the reading is the
  brief's definition.
- *A permutation's bijectivity is its function's* (`functionOf`): injective, and onto the closed
  values; it is total, being an arrow's.
- *The identity is any fully split identity*: they differ only in the order of their rows, so they
  have one guarded partition and are contextually equivalent to one another, by #575's soundness.
- *Item 3's context is given*, by its two factors' functions: its existence, the typing and the
  separation are one statement, so that the separating context is the review's construction.
- *Item 3 counts the classes*, 2 against 3, and so refutes the agreement at every two fillings,
  with no hypothesis; the relation's failure asks for fillings, and so for `HMGU`.
- *Item 4's pre-factor is a new fixture*, the fully split constant `[(⋆, inl ⋆)]` at `1 → 2`.
- *`HMGU`* is a hypothesis only where a filling's existence is used, item 3's last clause and the
  calibration's existence clause; `⊥R` reads the entries at every `hMGU`, as in #575.

**Choice.** The class carrier, the entries and `CompositeExecution` depend on `Classical.choice`,
so every statement here that mentions a filling, a class, an entry or the relation does:
`swapTwoContextual`, `permutationVisible` and `entrySwapSeparator`. `fullySplitFragment`,
`fullySplitCharacterised` and `splitTwoFullySplit` mention `functionOf`, whose definition uses none.
`FullySplit`, `FullySplitPermutation`, `FullySplitIdentity`, `indicatorContext`, `unitInlTwo` and
`unitInlContext` rest on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `FullySplit`, `FullySplitPermutation`, `FullySplitIdentity` and
`indicatorContext` (S0.sequent). Calibration data, lean target: `unitInlTwo` and `unitInlContext`
(G1.comp). Generated, each stated here and proved in `CaseTyped.ContextualPermutationsProofs`:
`fullySplitCharacterised`, `fullySplitFragment` and `splitTwoFullySplit` (G1.cmor, given S0.*);
`swapTwoContextual` and `permutationVisible` (G1.comp, given S0.*, S1.wire and L.hMGU).
Calibration, proved in `CaseTyped.ContextualPermutationsCalibration`: `entrySwapSeparator`
(G1.comp, given S0.*, S1.wire and L.hMGU).

**Imports.** `CaseTyped.ContextualCutContexts`, for #575's contexts, fillings and relation, and
through it #557's to #572's tests, fixtures, interfaces and agreements; `CaseTyped.TableCategory`,
for #528's table grammar. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualPermutations

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualCutContexts

/-! ## 1. Fully split arrows -/

/-- **A fully split arrow `A → B`** (support; ledger S0.sequent; the brief: "a fully split arrow
at a generated type has exactly one star per closed value, whose guard is that value"): a table
arrow of #528's grammar (`IsTableArrow`) from a carrier of `A` to a carrier of `B`
(`TableCarrier.IsValuesOf`): its guards are the closed values of `A`, each once, in any order, and
its outputs closed values of `B`. `fullySplitCharacterised` states that this is the brief's
definition, and `fullySplitFragment` that it is an arrow of #564's fragment. -/
def FullySplit (A B : CaseSort genSignature.Base) (l : Cases) : Prop :=
  ∃ X Y : TableCarrier, X.IsValuesOf A ∧ Y.IsValuesOf B ∧ IsTableArrow X Y l

/-- **A fully split permutation of `A`** (support; ledger S0.sequent; the brief: "a fully split
arrow `X → X` whose function is a bijection"): a fully split arrow `A → A` whose function
(`functionOf`) is injective and onto the closed values of `A`; it is total, being an arrow's. -/
def FullySplitPermutation (A : CaseSort genSignature.Base) (l : Cases) : Prop :=
  FullySplit A A l ∧ (∀ x x' y, functionOf A A l x y → functionOf A A l x' y → x = x') ∧
    ∀ y, IsValue genSignature A y → ∃ x, functionOf A A l x y

/-- **A fully split identity of `A`** (support; ledger S0.sequent): a fully split arrow `A → A`
whose function is the identity of the closed values of `A`. Any two differ only in the order of
their rows. -/
def FullySplitIdentity (A : CaseSort genSignature.Base) (l : Cases) : Prop :=
  FullySplit A A l ∧ ∀ x y, functionOf A A l x y ↔ IsValue genSignature A x ∧ y = x

/-- **A fully split arrow is the brief's** (generated, proved in
`CaseTyped.ContextualPermutationsProofs`: `fullySplitCharacterised_holds`; ledger G1.cmor, given
S0.*): a presentation is fully split `A → B` exactly when its guards and outputs are closed values
of `A` and of `B`, and every closed value of `A` is the guard of exactly one star. *By hand:* a
carrier lists the closed values with no repetition, so the guards of a table arrow, a permutation of
its source carrier, are the values, each once; conversely, the guards of such a presentation have no
repetition and the same members as `genValues A`, so they are a permutation of it. -/
def fullySplitCharacterised : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), FullySplit A B l ↔
    (∀ p ∈ l, IsValue genSignature A p.1 ∧ IsValue genSignature B p.2) ∧
      ∀ c, IsValue genSignature A c → ∃ (k : Nat) (p : Term signature × Term signature),
        l[k]? = some p ∧ p.1 = c ∧
          ∀ (k' : Nat) (p' : Term signature × Term signature), l[k']? = some p' → p'.1 = c → k' = k

/-- **A fully split arrow is an arrow of the fragment, its function is its rows, and its blocks are
the singletons** (generated, proved in `CaseTyped.ContextualPermutationsProofs`:
`fullySplitFragment_holds`; ledger G1.cmor, given S0.*): for a fully split `l : A → B`, `l` is an
arrow of #564's fragment at `A → B`, its function relates `x` to `y` exactly when `(x, y)` is a row,
and its guard partition is the set of the singletons of the closed values of `A`. *By hand:*
`tableConservative`'s second clause, and a closed value's block is the value alone, a closed guard
unifying with a closed value only when they are equal. So any two fully split arrows `A → B` have
one guard partition, and their guarded partitions differ at most in the function. -/
def fullySplitFragment : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), FullySplit A B l →
    InFragment A B l ∧ (∀ x y, functionOf A B l x y ↔ (x, y) ∈ l) ∧
      guardPartition A l = fun β => ∃ v, IsValue genSignature A v ∧ β = fun x => x = v

/-- **The split identity and the swap of `2` are fully split permutations** (generated, proved in
`CaseTyped.ContextualPermutationsProofs`: `splitTwoFullySplit_holds`; ledger G1.cmor, given S0.*;
the brief: "Show that `splitIdTwo` and `splitSwapTwo` are fully split"): #570's
`[(inl ⋆, inl ⋆), (inr ⋆, inr ⋆)]` is the fully split identity of `2` and a fully split
permutation, and `[(inl ⋆, inr ⋆), (inr ⋆, inl ⋆)]` a fully split permutation. *By hand:* their
guards are `genValues 2`, in its order, and their functions are their rows
(`fullySplitFragment`). -/
def splitTwoFullySplit : Prop :=
  FullySplitIdentity Fixtures.two splitIdTwo ∧ FullySplitPermutation Fixtures.two splitIdTwo ∧
    FullySplitPermutation Fixtures.two splitSwapTwo

/-! ## 2. The swap of `2` in every cut context -/

/-- **The counting observations cannot tell the automorphisms of `2` apart in any cut context**
(generated, proved in `CaseTyped.ContextualPermutationsProofs`: `swapTwoContextual_holds`; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the brief: "`splitIdTwo` and `splitSwapTwo` are
`ContextuallyEquivalent O` for every `O : PreservedObservation`, and their guarded partitions
differ. So the guarded partition is not the kernel of the contextual equivalence for these
observations"; HS's study, #58 record 7411236719, by script over the chain contexts with one or two
holes):
- *every two fully split permutations of `2`* are contextually equivalent in each of the five
  observations of #575, at every cut context, every two fillings, every test of
  `SplitOrVarPointTestClass` and every selection of both boundary sites' colours;
- *the split identity and the swap* have different guarded partitions, their functions differing;
- *they are contextually equivalent* in each of the five;
- *so for each of the five, the guarded partition is not the kernel of the relation*: soundness
  (`contextualSoundness`) has no converse.

*By hand, the coordinator's argument checked.* The law (`contextGuardedLaw`) reads every filling's
guarded partition off the context and the hole's. The hole's blocks are the singletons of `2`
(`fullySplitFragment`), so after the pre-factors the blocks are the pre-composite's blocks cut along
the preimages of the two values, the same for both arrows, and the function is constant on each.
These blocks are not singletons in general, as the argument's wording suggests; what keeps them
whole is that constancy: a post-factor cuts a block along the preimages of its own blocks, and a
block's image is one value, in one of them. So both fillings have one guard partition, and their
functions are constant on each block. The census reads nothing else: at a typed point with `∅` or
`ε` there is one class per star (#571's `varPointCensus`), and a star matches exactly when its
block meets the point (#571's `matchesAt_iff_meets`); at a split test, by #570's `splitCensus` and
`outputMeetsSemantic`, each unmatched block's one image value meets exactly one consumer of the
exhaustive disjoint split, so there are as many classes as stars, plus the consumers that the image
misses. The pre-composite's image in `2` is both values, or at most one; a permutation of `2` keeps
both values, and sends one value to one value; and the post-factors send one image to one image, so
the two fillings' images are equal, or both single values, and then each misses all the consumers
but one. So the counts agree, and `⊥1` and `⊥R`, which read the count and the matched class
(#571's `splitRoots_iff`, `varPointRoots_iff`), agree; `⊥fin` holds everywhere (#575's
`contextualFin`). That the outputs are closed, as the argument says, is true, by determinacy through
each principal case, but not used: the census reads the function on each block, not the outputs'
syntax. Where the argument says "the pre-factors' image in `2` is either all of `2` or one value",
it is nonempty because generated types are inhabited; the proof needs only "both values, or at most
one". -/
def swapTwoContextual : Prop :=
  (∀ (O : PreservedObservation) (l l' : Cases), FullySplitPermutation Fixtures.two l →
      FullySplitPermutation Fixtures.two l' →
        ContextuallyEquivalent O Fixtures.two Fixtures.two l l') ∧
    guardedPartition Fixtures.two Fixtures.two splitIdTwo ≠
      guardedPartition Fixtures.two Fixtures.two splitSwapTwo ∧
    (∀ O : PreservedObservation,
      ContextuallyEquivalent O Fixtures.two Fixtures.two splitIdTwo splitSwapTwo) ∧
    ∀ O : PreservedObservation, ¬ ∀ l l', ContextuallyEquivalent O Fixtures.two Fixtures.two l l' →
      guardedPartition Fixtures.two Fixtures.two l = guardedPartition Fixtures.two Fixtures.two l'

/-! ## 3. Every nontrivial permutation of three or more values is visible -/

/-- **`i` cut before the hole and `h` after it** (support; ledger S0.sequent): a pre-factor
`i : 2 → X` and a post-factor `h : X → 2`, a context from `X → X` to `2 → 2`. -/
abbrev indicatorContext (i h : Cases) : CutContext :=
  ⟨[(Fixtures.two, i)], [(h, Fixtures.two)]⟩

/-- **Class multiplicity sees every nontrivial permutation of three or more values** (generated,
proved in `CaseTyped.ContextualPermutationsProofs`: `permutationVisible_holds`; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; the brief's item 3, from the review the user shared on 2026-12-04;
HS's study, #58 record 7411236719, by script for 3 and 4 values): for a generated type `X` with
three distinct closed values, a fully split permutation `σ` of `X` that moves some value, and a
fully split identity `ι` of `X`, there are `a` with `σ(a) = b ≠ a`, a value `c` distinct from `a`
and `b`, a fully split `i : 2 → X` sending `inl ⋆` to `a` and `inr ⋆` to `c`, and a fully split
`h : X → 2`, the indicator of `b`, such that the context `i` before the hole and `h` after it is a
cut context from `X → X` to `2 → 2`, the split test `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`
is a test of `SplitOrVarPointTestClass 2 2`, and for every selection of both boundary sites'
colours, every filling by `σ` has 2 classes against it and every filling by `ι` has 3, so they
disagree in class multiplicity; and with principal unifiers, `σ` and `ι` are not contextually
equivalent in class multiplicity.

*By hand.* By the law, each filling's guarded partition is the composite of `i`'s, the hole's and
`h`'s. Its blocks are `i`'s, the two singletons of `2`: each factor's function is constant on the
blocks before it, and nothing is cut. Its function is `h ∘ σ ∘ i`, a bijection, since `h(σ a) =
h(b) = inr ⋆` and `σ(c) ≠ σ(a) = b`, injectivity, gives `h(σ c) = inl ⋆`; or `h ∘ ι ∘ i`, the
constant `inl ⋆`, `a` and `c` not being `b`. At the split test the matched block is `inl ⋆`'s, the
other block's image meets one consumer, and the constant misses the consumer `inr ⋆`: 2 classes
against 3 (#570's `splitCensus`). With principal unifiers both have fillings (#575's
`fillingExists`), so the relation fails. -/
def permutationVisible : Prop :=
  ∀ (X : CaseSort genSignature.Base) (σ ι : Cases), FullySplitPermutation X σ →
    FullySplitIdentity X ι →
    (∃ v₁ v₂ v₃, IsValue genSignature X v₁ ∧ IsValue genSignature X v₂ ∧
      IsValue genSignature X v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) →
    (∃ a, IsValue genSignature X a ∧ ¬ functionOf X X σ a a) →
      ∃ (a b c : Term signature) (i h : Cases),
        functionOf X X σ a b ∧ b ≠ a ∧ IsValue genSignature X c ∧ c ≠ a ∧ c ≠ b ∧
        FullySplit Fixtures.two X i ∧
        (∀ x y, functionOf Fixtures.two X i x y ↔
          x = inlTerm unitTerm ∧ y = a ∨ x = inrTerm unitTerm ∧ y = c) ∧
        FullySplit X Fixtures.two h ∧
        (∀ x y, functionOf X Fixtures.two h x y ↔ IsValue genSignature X x ∧
          (x = b ∧ y = inrTerm unitTerm ∨ x ≠ b ∧ y = inlTerm unitTerm)) ∧
        CutContextAt X X Fixtures.two Fixtures.two (indicatorContext i h) ∧
        SplitOrVarPointTestClass Fixtures.two Fixtures.two
          (splitTest (inlTerm unitTerm) discreteTwo) ∧
        (∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
          ∀ r r', Filling (indicatorContext i h) σ r → Filling (indicatorContext i h) ι r' →
            Nonempty (IndexBijection
              (Classes Asel (caseStars r) (splitTest (inlTerm unitTerm) discreteTwo)) (Fin 2)) ∧
            Nonempty (IndexBijection
              (Classes Asel (caseStars r') (splitTest (inlTerm unitTerm) discreteTwo)) (Fin 3)) ∧
            ¬ AgreeMultiplicity Asel (caseStars r) (caseStars r')
              (splitTest (inlTerm unitTerm) discreteTwo)) ∧
        (HMGU → ¬ ContextuallyEquivalent .multiplicity X X σ ι)

/-! ## 4. The entries see the swap, calibration -/

/-- **The constant `⋆ ↦ inl ⋆` at `1 → 2`, fully split**, `[(⋆, inl ⋆)]` (support; ledger
calibration). -/
abbrev unitInlTwo : Cases := [(unitTerm, inlTerm unitTerm)]

/-- **`[(⋆, inl ⋆)]` cut before the hole** (support; ledger calibration): a pre-factor `1 → 2`; a
context from `2 → 2` to `1 → 2`. -/
abbrev unitInlContext : CutContext := ⟨[(.one, unitInlTwo)], []⟩

/-- **Entry support sees the swap of `2`** (calibration, proved in
`CaseTyped.ContextualPermutationsCalibration`: `entrySwapSeparator_holds`; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the brief: "In a one-step context, a constant pre-factor `1 → 2`, every
filling by `splitIdTwo` and every filling by `splitSwapTwo` disagree in entry support at the split
test of the discrete split of `2`. The lone consumer differs"): the constant `[(⋆, inl ⋆)]` before
the hole is a cut context from `2 → 2` to `1 → 2`; the split test `[−i(⋆)] ⊎ ([+o(inl ⋆)] +
[+o(inr ⋆)] ⊎ ∅)` is a test of `SplitOrVarPointTestClass 1 2`; and for every selection of both
boundary sites' colours and every `hMGU`, each of the two arrows has a filling, and every filling
`r` by the split identity and every filling `r'` by the swap have different lone consumers: the
entry `[+o(inr ⋆)]` is one of `r`'s and not of `r'`'s, and `[+o(inl ⋆)]` one of `r'`'s and not of
`r`'s; so they disagree in entry support.

*What it shows:* the two automorphisms of `2`, which the counting observations identify in every
cut context (`swapTwoContextual`), are told apart by entry support in a one-step context. *By hand:*
by the law, `r` has one block, `1`, and the function `⋆ ↦ inl ⋆`, and `r'` the function
`⋆ ↦ inr ⋆`; at the split test the one star is matched, so the classes are the matched class, entry
`[]`, and the consumer that its output misses, alone, its ray as entry (#570's `splitCensus`). -/
def entrySwapSeparator : Prop :=
  CutContextAt Fixtures.two Fixtures.two .one Fixtures.two unitInlContext ∧
    SplitOrVarPointTestClass .one Fixtures.two (splitTest unitTerm discreteTwo) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      (∃ r, Filling unitInlContext splitIdTwo r) ∧ (∃ r', Filling unitInlContext splitSwapTwo r') ∧
      ∀ r r', Filling unitInlContext splitIdTwo r → Filling unitInlContext splitSwapTwo r' →
        rayInjectiveExecutionEntries hMGU
            ((caseStars r).disjointUnion (splitTest unitTerm discreteTwo)) Asel
            (consumerEntry (inrTerm unitTerm)) ∧
          ¬ rayInjectiveExecutionEntries hMGU
            ((caseStars r').disjointUnion (splitTest unitTerm discreteTwo)) Asel
            (consumerEntry (inrTerm unitTerm)) ∧
          rayInjectiveExecutionEntries hMGU
            ((caseStars r').disjointUnion (splitTest unitTerm discreteTwo)) Asel
            (consumerEntry (inlTerm unitTerm)) ∧
          ¬ rayInjectiveExecutionEntries hMGU
            ((caseStars r).disjointUnion (splitTest unitTerm discreteTwo)) Asel
            (consumerEntry (inlTerm unitTerm)) ∧
          ¬ AgreeEntries hMGU Asel (caseStars r) (caseStars r') (splitTest unitTerm discreteTwo)

end ContextualPermutations

end TranscendentalSyntax.MLL.CaseTyped
