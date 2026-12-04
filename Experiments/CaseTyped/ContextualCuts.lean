import Experiments.CaseTyped.ContextualSufficiencyFull

/-!
# R_c⁺: B1.5's interfaces under actual cut, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense (role
X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. #564, #566, #570 and #571 state and prove positive B1.5 for the
case-defined arrows between generated types against direct tests, an arrow joined with a test (`⊎`):
#564 and #566 prove the exact kernels of the observations over their direct class, and #570 and #571
the stated interfaces' sufficiency over the larger classes, with separators, not all the exact
kernels there. A kernel of direct tests need not be a congruence under composition. This module
states that step, as the reviews of #564 (7404353405, items 1–3), #566 (7404349667) and #570
(6184892318, item 2) ask: "a kernel of direct tests is not necessarily a congruence under actual
cut. Do not introduce a category or quotient by these kernels until preservation is proved." It is a
statement-first specification: every target and every fixture is a `def … : Prop`, stated before any
proof. The proofs are in `CaseTyped.ContextualCutsProofs`, the fixtures' and the counterexamples' in
`CaseTyped.ContextualCutsCalibration`, which nothing imports. Every declaration here is in the
namespace `ContextualCuts`. **Status: all nine statements are proved as stated, and none was found
false: `multiplicityContract`, `blockBridge`, `principalBlock`, `compositeStars`,
`guardedPartitionLaw` and `guardedPartitionCongruence` in `CaseTyped.ContextualCutsProofs`, and
`splitComposites`, `splitCutSeparator` and `entryCutSeparator` in
`CaseTyped.ContextualCutsCalibration`; each docstring names its proof.** The module's code has not
changed since the commit that stated it.

**The composition is an actual execution.** A composite of `f : A → B` and `g : B → C` is an
execution of the wired cut of `f` against `g` at the arrows' placement (`CompositeExecution`), every
one, for every choice of the cut's atom and of the relocations, not a chosen one. Such executions
exist under `HMGU` (`compositionExecutions`), which stays a hypothesis, stated apart in each
statement that would otherwise be vacuous. D-3's Lemma A (`CaseTyped.Composition`) describes
every execution: one star for each pair of a star `[+i(gₖ), −o(tₖ)]` of `f` and a star
`[+i(g'ⱼ), −o(t'ⱼ)]` of `g` whose `tₖ` and `g'ⱼ` unify (`composite_execution_pairs_perStar`), a
variant of the output star of that pair's diagram under its principal solution.

**Reading a composite as a presentation.** #564's interfaces are functions on presentations
(`Cases`), lists of cases. A composite is a raw constellation, its stars at any indices and each
star's two rays in either order. It is read through its presentations: `n` presents `E` when
`caseStars n` is an equivalence of presentations of `E` (`Presents`, ES2022's stars up to
α-equivalence and reindexing, `RawConstellation.PresentationEquivalent`). This keeps #564's
definitions unchanged, and the observations do not see the choice: an equivalence of presentations
carries the classes one to one and keeps every entry (`transportBijection`,
`rayInjectiveExecution_transport`). Every composite has a presentation, every presentation of a
composite is in the fragment, and its cases are those of Lemma A (`compositeStars`). Reading the
interfaces on the constellation instead would have needed second definitions of #564's interfaces
beside the first, and a census over raw constellations; the presentation needs neither.

**What it states.**
- *1. The contract and the kernel, for multiplicity* (`multiplicityContract`): #564's hand argument
  made a statement. Over #564's test class, which is nonempty at every generated `A`, an interface
  meets B1.5's contract for class multiplicity (`FragmentContract … (AgreeMultiplicity Asel)`)
  exactly when it refines equality of star counts on the fragment (`RefinesOn`).
- *2. The cut counterexample* (`splitCutSeparator`): at `2`, the constant `[(x, inl ⋆)]` and the
  identity `[(x, x)]` have one star each, so they agree in class multiplicity and in `⊥1` counting
  classes at every test of #564's class; composed with the split identity of `2`, every composite of
  the first has one class and every composite of the second two, at every test of the class.
- *3. The guarded partition's composition law*:
  - *the stars of every composite* (`compositeStars`): every composite has a presentation, every
    presentation is in the fragment at `A → C`, and its cases correspond one to one to the
    unifiable pairs (`UnifiablePair`), the case of the pair `(k, j)` being `(σgₖ, τt'ⱼ)` for a
    principal unifier `(σ, τ)` of `tₖ` and `g'ⱼ`, their variables kept apart (`PrincipalCase`);
  - *the bridge* (`blockBridge`): `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧` is nonempty exactly when `tₖ` and `g'ⱼ` unify;
  - *the block of a principal case* (`principalBlock`): `⟦σgₖ⟧ = ⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`, by the mgu and
    the typed grounding;
  - *the law* (`guardedPartitionLaw`): every presentation of every composite has the guarded
    partition `composeGuarded` of the factors' guarded partitions: the function `g ∘ f`, and the
    blocks the nonempty `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`;
  - *so the guarded partition is a congruence for composition* (`guardedPartitionCongruence`): two
    pairs of factors with equal guarded partitions have composites with equal guarded partitions,
    at every execution and every presentation;
  - *with a split as the second factor* (`splitComposites`): composed with the split identity of
    `2`, the constant keeps one star and its guarded partition, and the identity has two stars and
    the split identity's.
- *4. The entry kernels under cut* (`entryCutSeparator`): the review of #566's fixture. At `1 → 1`,
  `[(x, x)]` and `[(⋆, ⋆)]` have one star each and one function, so they agree in both entry kernels
  (`SameEntries`, `SameEpsilonEntries`) and in entry support at every test of #564's class.
  Precomposed with `h = [(inl x, x), (inr y, y)] : 2 → 1`, every composite of the first presents `h`
  up to renaming, and every composite of the second `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`; and they disagree in
  entry support at the `ε` test `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`.

**What items 2 and 4 show.** The star count and `oneStar` are the direct-test kernels of class
multiplicity and of `⊥1` (#564's `multiplicityKernel`, #566's `orthogonalOneKernel`), and the
entries' kernels are `SameEntries` and `SameEpsilonEntries` (#566). None of them is a congruence for
composition: two arrows that a kernel identifies have composites, with one third arrow, that the
observation separates. This is a failure of congruence, not of the proved direct-test kernels. So
the direct-test kernels cannot serve as the equality for substitution, even where the function
agrees, and no category or quotient is formed by them.

**Source contract.**
- The review of #564 (7404353405), next items 1–3: "Prove the direct FragmentContract iff refinement
  corollary for multiplicity, with nonempty test class"; "Promote the hand cut counterexample to a
  Lean theorem: constant and identity on 2 have equal starCount and oneStar, but postcomposition by
  the split identity yields different counts. Use actual CompositeExecution and admissible outputs;
  quantify over representatives where needed. This demonstrates failure of congruence, not failure
  of the proved direct-test kernel"; "Prove the guarded-partition composition law on actual cuts,
  including the nonempty-intersection iff unifiable bridge, MGU/typed grounding, and independence of
  representatives at that finer equality".
- The review of #566 (7404349667): "a kernel of direct tests is not necessarily a congruence under
  actual cut. Do not introduce a category or quotient by these kernels until preservation is
  proved", and its fixture at `1 → 1`, "a proposed hand fixture, not a Lean-verified theorem; prove
  through actual cuts and check the domain/representative assumptions".
- The review of #570 (6184892318), next item 2: "Formalise the guarded-partition composition law
  using actual wired-cut execution, proving the nonempty preimage-intersection blocks, output
  function and closure, with the exact domain/HMGU hypotheses. A formula on extensional functions
  is not yet a theorem about execution. Test sequential composition with a subsequent split."
- The composite, none changed: `CompositeRelocations`, `CompositeExecution`, `compositionExecutions`
  and `compositionLemmaA` (`CaseTyped.Targets`, ll. 859, 869, 885 and 916); D-3's Lemma A and its
  occurrences (`CaseTyped.Composition`: `composite_execution_pairs_perStar`, l. 3902;
  `composite_execution`, l. 4016; `compositionExecutions_holds` and `compositionLemmaA_holds`,
  ll. 4494 and 4501); `exists_composite_arrowTyping`, `composite_arrowTyping` and
  `compositeExecution_cutAtom` (`CaseTyped.ArrowCategory`, ll. 453, 462 and 418).
- Presentations, none changed: `RawConstellation.PresentationEquiv` and
  `RawConstellation.PresentationEquivalent` (`TranscendentalSyntax.ConstellationIdentity`, ll. 374
  and 413), `RawConstellation.PresentationEquiv.disjointUnion`
  (`TranscendentalSyntax.ConstellationUnion`, l. 149), `transportBijection` and
  `rayInjectiveExecution_transport` (`TranscendentalSyntax.PresentationExecution`, ll. 57 and 99).
- #564's specification, none changed: `caseStars`, `InFragment`, `inputTest`, `TestClass`,
  `EpsilonTest`, `functionOf`, `starCount`, `oneStar`, `blockOf`, `guardPartition`,
  `guardedPartition`, `sharing`, `AgreeEntries`, `FragmentContract`, `RefinesOn`,
  `SameEpsilonEntries`, `SameEntries` and `multiplicityKernel` (`CaseTyped.ContextualSufficiency`,
  ll. 321, 327, 358, 363, 367, 525, 531, 535, 539, 544, 551, 572, 579, 592, 603, 609, 614 and 626).
- #570's specification, none changed: `PrincipalUnifier`, `outputMeetsSemantic` and the
  fixtures `splitIdTwo`, `constTwo`, `idTwo` and `idOne` (`CaseTyped.ContextualSufficiencyFull`,
  ll. 292, 381, 426, 439, 442 and 553).
- #557's and #561's, none changed: `Classes`, `AgreeOneClasses` and `AgreeMultiplicity`
  (`CaseTyped.ConstantSplitCensus`, ll. 251, 476 and 486), `MatchesBoth`
  (`CaseTyped.BoundaryTestCensus`, l. 221).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`.
- *A category or a quotient by the direct-test kernels*: items 2 and 4 show that these are no
  congruence, and nothing is formed from them. The guarded partition's congruence is stated as a
  law about executions, with no quotient formed either.
- *That the guarded partition is minimal or fully abstract for composition*: only that it is
  preserved (`guardedPartitionCongruence`); the converse, that arrows with every composite
  observationally equal have one guarded partition, is not stated.
- *The raw observations as the regime's pole*: `P_sh` is constant on the fragment over these tests
  (#564's `poleConstant`), and the raw observations are kept apart from it. Extensional equality,
  `≃_c`, stays the equality for functional substitution, and raw execution and provenance keep their
  own.
- *Anything beyond the fragment, #564's test class and the composites of its arrows*: no split
  co-point or point with variables as a test of a composite, no pads, no other presentations than
  lists of two-ray stars.
- No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types.
- A change to any definition or statement: Gate 0, the targets, `CompositeExecution`, Lemma A,
  `OrthogonalOne`, `coPoints`, `EquivC`, `CaseArrow`, and #557's, #561's, #564's, #566's and #570's
  statements are as they were.

**Choices made here.**
- *Presentations, not interfaces on the constellation*, for the reasons above.
- *The cut's atom and the relocations are quantified*: every `b` and every composite, as
  `CompositeExecution` quantifies the relocations; existence is at the atom `1`, the fixed typing's,
  under `HMGU`.
- *A principal unifier keeps the two stars' variables apart*: #570's `PrincipalUnifier`, `σ` on
  `f`'s star and `τ` on `g`'s, through which every unifier factors.
- *The composite of two guarded partitions* (`composeGuarded`) is written on the pair of a relation
  and a set of blocks, so that the law says that the composite's guarded partition is a function of
  the factors' alone.
- *The fixtures*: #570's `constTwo`, `idTwo`, `splitIdTwo` and `idOne`, and three new ones at
  `1 → 1` and `2 → 1`; `h`'s two variables are written as the variable `0` of each star, a star's
  variables being its own.

**Choice.** The class carrier, the entries and `CompositeExecution` depend on `Classical.choice`
(the carrier's correctness, `SiteRelocation.relocate`'s renaming of colours and `freezeRay`). So
every statement here that mentions a composite, a class or an entry depends on it, seven of the
nine: `multiplicityContract`, through `AgreeMultiplicity`, `compositeStars`,
`guardedPartitionLaw`, `guardedPartitionCongruence`, `splitComposites`, `splitCutSeparator` and
`entryCutSeparator`. `blockBridge`, `principalBlock`, `Presents`, `UnifiablePair`,
`PrincipalCase`, `composeGuarded` and the three fixtures rest on `propext` and `Quot.sound` at
most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `Presents` and `composeGuarded` (S0.interface); `UnifiablePair` and
`PrincipalCase` (S0.exec). Calibration data, lean target: `unitOne`, `forkTwoOne` and
`unitForkTwoOne` (G1.comp). Generated, each stated here and proved in
`CaseTyped.ContextualCutsProofs`: `multiplicityContract` (G1.eqc, given S0.*); `blockBridge` and
`principalBlock` (G1.comp, given S0.*); `compositeStars` (G1.comp, given S0.*, S1.wire and L.hMGU);
`guardedPartitionLaw` and `guardedPartitionCongruence` (G1.comp, given S0.* and S1.wire).
Calibration, proved in `CaseTyped.ContextualCutsCalibration`: `splitComposites`,
`splitCutSeparator` and `entryCutSeparator` (G1.comp, given S0.*, S1.wire and L.hMGU).

**Imports.** `CaseTyped.ContextualSufficiencyFull`, for #570's `PrincipalUnifier` and fixtures, and
through it #564's fragment, tests, interfaces, agreements and contract, #557's and #561's carrier
and agreements, and the regime's `CompositeExecution` and `HMGU`. No proof module and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCuts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull

/-! ## 1. The contract and the kernel, for multiplicity -/

/-- **An interface meets B1.5's contract for class multiplicity exactly when it refines the star
count** (generated, proved in `CaseTyped.ContextualCutsProofs`: `multiplicityContract_holds`;
ledger G1.eqc, given S0.*; the review of #564, next item 1: "Prove the direct
FragmentContract iff refinement corollary for multiplicity, with nonempty test class"): #564's test
class is nonempty at every generated type `A`; and for every selection of both boundary sites'
colours and every interface `I` on presentations, `I` meets the contract for class multiplicity
over the class (`FragmentContract … (AgreeMultiplicity Asel)`) exactly when it refines equality of
star counts on the fragment (`RefinesOn`). *By hand:* `multiplicityKernel` says that two arrows of
the fragment agree in class multiplicity at a test of the class exactly when their star counts are
equal; the contract asks agreement at every test, and one test exists. So the star count is the
minimum among all interfaces, as #564's header argues; the statement is about direct tests, not
composition. -/
def multiplicityContract : Prop :=
  (∀ A : CaseSort genSignature.Base, ∃ X, TestClass A X) ∧
    ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
      ∀ (ι : Type) (I : Cases → ι),
        (FragmentContract A B I (TestClass A) (AgreeMultiplicity Asel) ↔
          RefinesOn A B I fun l l' => starCount l = starCount l')

/-! ## Composites, read through their presentations -/

/-- **`n` presents `E`** (support; ledger S0.interface): `caseStars n` is an equivalence of
presentations of `E`: a bijection of their occurrences, and at each a variant of the star, its
variables renamed and its rays reindexed (`RawConstellation.PresentationEquivalent`). #564's
interfaces, functions on presentations, are read on a composite through its presentations. -/
def Presents (E : RawConstellation signature) (n : Cases) : Prop :=
  E.PresentationEquivalent (caseStars n)

/-- **A unifiable pair** (support; ledger S0.exec): the output `tₖ` of `l`'s star `k` and the guard
`g'ⱼ` of `m`'s star `j` unify, their variables kept apart. For presentations these are the solvable
pairs of D-3 (`SolvablePair`), the cut's equations through the wire. -/
def UnifiablePair (l m : Cases) (kj : Nat × Nat) : Prop :=
  ∃ p q, l[kj.1]? = some p ∧ m[kj.2]? = some q ∧ LocalisedStellar.Unifiable p.2 q.1

/-- **The case of a composite at a pair** (support; ledger S0.exec; D-3's Lemma A, "one star
`[+i(σgₖ), −o(σt'ⱼ)]` for each pair … whose `tₖ` and `g'ⱼ` unify, `σ` an mgu"): `r` is
`(σgₖ, τt'ⱼ)` for a principal unifier `(σ, τ)` of `tₖ` and `g'ⱼ`, `σ` on `l`'s star and `τ` on `m`'s
(#570's `PrincipalUnifier`). -/
def PrincipalCase (l m : Cases) (kj : Nat × Nat) (r : Term signature × Term signature) : Prop :=
  ∃ p q σ τ, l[kj.1]? = some p ∧ m[kj.2]? = some q ∧ PrincipalUnifier p.2 q.1 σ τ ∧
    r = (Term.subst σ p.1, Term.subst τ q.2)

/-- **The composite of two guarded partitions** (support; ledger S0.interface; #564's hand analysis:
"a composite's blocks are `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`"): for a guarded partition `P` of `f` and `Q` of `g`,
the relational composite `Q.1 ∘ P.1`, and the blocks `U ∩ P.1⁻¹ V` that are nonempty, for `U` a
block of `P` and `V` one of `Q`. It reads the two guarded partitions only. -/
def composeGuarded
    (P Q : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop) :=
  (fun x z => ∃ y, P.1 x y ∧ Q.1 y z,
    fun β => ∃ U V, P.2 U ∧ Q.2 V ∧ (∃ x, U x ∧ ∃ y, P.1 x y ∧ V y) ∧
      β = fun x => U x ∧ ∃ y, P.1 x y ∧ V y)

/-! ## 3. The guarded partition's composition law -/

/-- **The bridge: a block meets a preimage exactly when the output and the guard unify**
(generated, proved in `CaseTyped.ContextualCutsProofs`: `blockBridge_holds`; ledger G1.comp,
given S0.*; the review of #564, next item 3, "the nonempty-intersection
iff unifiable bridge"): for arrows `l : A → B` and `m : B → C` of the fragment, a case `(gₖ, tₖ)` of
`l` and a case `(g'ⱼ, t'ⱼ)` of `m`, `tₖ` and `g'ⱼ` unify exactly when `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧` is nonempty,
`f` the function of `l`. *By hand:* #570's `outputMeetsSemantic`, for the family of the one guard
`g'ⱼ` at `B`, whose closed sorted instances are its block. -/
def blockBridge : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l m : Cases), InFragment A B l → InFragment B C m →
    ∀ p ∈ l, ∀ q ∈ m, (LocalisedStellar.Unifiable p.2 q.1 ↔
      ∃ x, blockOf A p.1 x ∧ ∃ y, functionOf A B l x y ∧ blockOf B q.1 y)

/-- **The block of a principal case** (generated, proved in `CaseTyped.ContextualCutsProofs`:
`principalBlock_holds`; ledger G1.comp, given S0.*; the review of #564,
next item 3, "MGU/typed grounding"; #564's hand analysis: "a value `c = θgₖ` with `f c = θtₖ = ψg'ⱼ`
gives a unifier of `tₖ` and `g'ⱼ`, which factors through `σ`, so `c` is an instance of `σgₖ`;
conversely every instance of `σgₖ` is one of `gₖ` that `f` sends into `⟦g'ⱼ⟧`"): for arrows
`l : A → B` and `m : B → C` of the fragment, cases `(gₖ, tₖ)` of `l` and `(g'ⱼ, t'ⱼ)` of `m`, and a
principal unifier `(σ, τ)` of `tₖ` and `g'ⱼ`, the block of `σgₖ` is `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`. -/
def principalBlock : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l m : Cases), InFragment A B l → InFragment B C m →
    ∀ p ∈ l, ∀ q ∈ m, ∀ σ τ : Nat → Term signature, PrincipalUnifier p.2 q.1 σ τ →
      blockOf A (Term.subst σ p.1) =
        fun x => blockOf A p.1 x ∧ ∃ y, functionOf A B l x y ∧ blockOf B q.1 y

/-- **The stars of every composite, read through its presentations** (generated, proved in
`CaseTyped.ContextualCutsProofs`: `compositeStars_holds`; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; D-3's Lemma A; the review of #570, next item 2, "using actual
wired-cut execution … with the exact domain/HMGU hypotheses"): for arrows `l : A → B` and
`m : B → C` of the fragment,
- *existence, apart*: with principal unifiers, a composite exists, at the atom `1`;
- *every* composite `E`, for every cut atom `b` and every execution of the wired cut, at every
  relocation (`CompositeExecution`), has a presentation; and every presentation `n` of `E` is in the
  fragment at `A → C`, and its cases correspond one to one to the unifiable pairs, the case at the
  pair `(k, j)` being `(σgₖ, τt'ⱼ)` for a principal unifier `(σ, τ)` of `tₖ` and `g'ⱼ`.
*By hand:* Lemma A's occurrences are the solvable pairs (`composite_execution_pairs_perStar`); the
principal solution of an occurrence's diagram is a principal unifier of the pair, every unifier
giving a solution of the diagram's equations; its output star is `[+i(σgₖ), −o(τt'ⱼ)]`, nothing
being frozen and the factors having no pads; an equivalence of presentations renames each star, and
a renamed principal unifier is principal. The composite is typed (Lemma A), so each presentation is;
it is determinate through the two factors' determinacy and the unifier; its guards are disjoint and
exhaustive by `principalBlock` and `blockBridge`. -/
def compositeStars : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l m : Cases), InFragment A B l → InFragment B C m →
    (HMGU → ∃ E, CompositeExecution 1 (caseStars l) (caseStars m) E) ∧
      ∀ (b : Nat) (E : RawConstellation signature),
        CompositeExecution b (caseStars l) (caseStars m) E →
        (∃ n, Presents E n) ∧
          ∀ n, Presents E n → InFragment A C n ∧
            ∃ π : IndexBijection (Fin n.length) {kj : Nat × Nat // UnifiablePair l m kj},
              ∀ i : Fin n.length, PrincipalCase l m (π.forward i).1 n[(i : Nat)]

/-- **The guarded partition's composition law** (generated, proved in
`CaseTyped.ContextualCutsProofs`: `guardedPartitionLaw_holds`; ledger G1.comp, given S0.* and
S1.wire; the review of #564, next item 3, and of #570, next item 2: "proving the nonempty
preimage-intersection blocks, output function and closure"): for arrows `l : A → B` and
`m : B → C` of the fragment, every presentation `n` of every composite of `l` and `m`, at every cut
atom, execution and relocation, has the guarded partition that `composeGuarded` reads off the
factors': its function is `g ∘ f`, and its blocks are the nonempty `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`. The closure,
that `n` is an arrow of the fragment at `A → C`, is `compositeStars`'. *By hand:* `compositeStars`
gives `n`'s cases, `principalBlock` their blocks and `blockBridge` which pairs occur; the function
is read through the cases, a unifier of the two matched cases factoring through the principal
one. -/
def guardedPartitionLaw : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l m : Cases), InFragment A B l → InFragment B C m →
    ∀ (b : Nat) (E : RawConstellation signature),
      CompositeExecution b (caseStars l) (caseStars m) E →
      ∀ n, Presents E n →
        guardedPartition A C n = composeGuarded (guardedPartition A B l) (guardedPartition B C m)

/-- **The guarded partition is a congruence for composition** (generated, proved in
`CaseTyped.ContextualCutsProofs`: `guardedPartitionCongruence_holds`; ledger G1.comp, given S0.* and
S1.wire; the review of #564, next item 3: "independence of representatives at that finer
equality"): for arrows `l, l' : A → B` and `m, m' : B → C` of the fragment with
`guardedPartition l = guardedPartition l'` and `guardedPartition m = guardedPartition m'`, every
presentation of every composite of `l` and `m` and every presentation of every composite of `l'` and
`m'` have one guarded partition, at every cut atom, execution and relocation. *By hand:*
`guardedPartitionLaw` on each side. Not claimed: the converse, nor any quotient by it. -/
def guardedPartitionCongruence : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l l' m m' : Cases), InFragment A B l →
    InFragment A B l' → InFragment B C m → InFragment B C m' →
    guardedPartition A B l = guardedPartition A B l' →
    guardedPartition B C m = guardedPartition B C m' →
    ∀ (b b' : Nat) (E E' : RawConstellation signature),
      CompositeExecution b (caseStars l) (caseStars m) E →
      CompositeExecution b' (caseStars l') (caseStars m') E' →
      ∀ n n', Presents E n → Presents E' n' → guardedPartition A C n = guardedPartition A C n'

/-! ## The fixtures -/

/-- **The constant `⋆` on `1`, `[(⋆, ⋆)]`** (support; ledger calibration; the review of #566's
`f' = [+i(⋆), −o(⋆)]`). -/
abbrev unitOne : Cases := [(unitTerm, unitTerm)]

/-- **`h = [(inl x, x), (inr y, y)] : 2 → 1`, `x, y : 1`** (support; ledger calibration; the review
of #566's `h`): each star's variable written as the variable `0`, a star's variables being its own.
-/
abbrev forkTwoOne : Cases := [(inlTerm X, X), (inrTerm X, X)]

/-- **`[(inl ⋆, ⋆), (inr ⋆, ⋆)] : 2 → 1`** (support; ledger calibration): the review of #566's
predicted composite of `[(⋆, ⋆)]` with `h`. -/
abbrev unitForkTwoOne : Cases := [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)]

/-! ## 3. A composite with a split second factor, calibration -/

/-- **Composition with a subsequent split** (calibration, proved in
`CaseTyped.ContextualCutsCalibration`: `splitComposites_holds`; ledger G1.comp, given S0.*, S1.wire
and L.hMGU; the review of #570, next item 2: "Test sequential composition with a subsequent
split"): at `2 → 2`, the one-star constant `[(x, inl ⋆)]`, the one-star identity `[(x, x)]` and
the split identity `[(inl ⋆, inl ⋆), (inr ⋆, inr ⋆)]` are arrows of the fragment; with principal
unifiers each of the first two has a composite with the split identity; and at every cut atom,
every presentation of every composite of the constant with the split identity has one star and the
constant's guarded partition, and every presentation of every composite of the identity with it
has two stars and the split identity's guarded partition. *By hand:* the constant's output `inl ⋆`
meets the split's first guard only; the identity's output `x` meets both; the law gives the
guarded partitions. -/
def splitComposites : Prop :=
  InFragment Fixtures.two Fixtures.two constTwo ∧ InFragment Fixtures.two Fixtures.two idTwo ∧
    InFragment Fixtures.two Fixtures.two splitIdTwo ∧
    (HMGU → (∃ E, CompositeExecution 1 (caseStars constTwo) (caseStars splitIdTwo) E) ∧
      ∃ E, CompositeExecution 1 (caseStars idTwo) (caseStars splitIdTwo) E) ∧
    ∀ (b : Nat) (E : RawConstellation signature),
      (CompositeExecution b (caseStars constTwo) (caseStars splitIdTwo) E →
        ∀ n, Presents E n → starCount n = 1 ∧
          guardedPartition Fixtures.two Fixtures.two n =
            guardedPartition Fixtures.two Fixtures.two constTwo) ∧
      (CompositeExecution b (caseStars idTwo) (caseStars splitIdTwo) E →
        ∀ n, Presents E n → starCount n = 2 ∧
          guardedPartition Fixtures.two Fixtures.two n =
            guardedPartition Fixtures.two Fixtures.two splitIdTwo)

/-! ## 2. The cut counterexample, calibration -/

/-- **The star count and `oneStar` are no congruence for composition** (calibration, proved in
`CaseTyped.ContextualCutsCalibration`: `splitCutSeparator_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the review of #564, next item 2: "constant and identity on 2 have
equal starCount and oneStar, but postcomposition by the split identity yields different counts. Use
actual CompositeExecution and admissible outputs; quantify over representatives where needed"):
at `2 → 2`, the constant `[(x, inl ⋆)]` and the identity `[(x, x)]` are arrows of the fragment
with one star each; with principal unifiers each has a composite with the split identity; and for
every selection of both boundary sites' colours,
- *the factors agree*: at every test of #564's class, in class multiplicity and in `⊥1` counting
  classes;
- *the composites do not*: for every two composites `E`, of the constant with the split identity,
  and `E'`, of the identity with it, at any cut atoms, executions and relocations, and every test of
  the class (which is nonempty), `E` has one class and `E'` two, so they disagree in class
  multiplicity and in `⊥1` counting classes.

*What it shows:* the star count and `oneStar` are the direct-test kernels of class multiplicity and
of `⊥1` (`multiplicityKernel`, `orthogonalOneKernel`), yet two arrows they identify have composites
with one third arrow that these observations separate. So neither is a congruence for composition,
and neither kernel is the equality for substitution; the direct-test kernels themselves are as
proved. *By hand:* the composites present one star and two (`splitComposites`), and #564's census
counts one class per star. -/
def splitCutSeparator : Prop :=
  InFragment Fixtures.two Fixtures.two constTwo ∧ InFragment Fixtures.two Fixtures.two idTwo ∧
    InFragment Fixtures.two Fixtures.two splitIdTwo ∧
    starCount constTwo = starCount idTwo ∧ oneStar constTwo = oneStar idTwo ∧
    (HMGU → (∃ E, CompositeExecution 1 (caseStars constTwo) (caseStars splitIdTwo) E) ∧
      ∃ E', CompositeExecution 1 (caseStars idTwo) (caseStars splitIdTwo) E') ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      (∀ X, TestClass Fixtures.two X →
        AgreeMultiplicity Asel (caseStars constTwo) (caseStars idTwo) X ∧
          AgreeOneClasses Asel (caseStars constTwo) (caseStars idTwo) X) ∧
      ∀ (b b' : Nat) (E E' : RawConstellation signature),
        CompositeExecution b (caseStars constTwo) (caseStars splitIdTwo) E →
        CompositeExecution b' (caseStars idTwo) (caseStars splitIdTwo) E' →
        ∀ X, TestClass Fixtures.two X →
          Nonempty (IndexBijection (Classes Asel E X) (Fin 1)) ∧
            Nonempty (IndexBijection (Classes Asel E' X) (Fin 2)) ∧
            ¬ AgreeMultiplicity Asel E E' X ∧ ¬ AgreeOneClasses Asel E E' X

/-! ## 4. The entry kernels under cut, calibration -/

/-- **The entry kernels are no congruence for composition** (calibration, proved in
`CaseTyped.ContextualCutsCalibration`: `entryCutSeparator_holds`; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the review of #566: "test whether *the exact entry kernels*, rather than
merely guardSet/sharing, fail congruence: candidate at 1→1, f=[+i(x),−o(x)] and f'=[+i(⋆),−o(⋆)]
are one-star, same function, hence SameEntries and SameEpsilonEntries. Precompose with
h:2→1 = {[+i(inl x),−o(x)],[+i(inr y),−o(y)]}, x,y:1 … prove through actual cuts and check the
domain/representative assumptions"): at `1 → 1`, `[(x, x)]` and `[(⋆, ⋆)]` are arrows of the
fragment with one function, so in both entry kernels; `h` is an arrow `2 → 1` of the fragment;
`[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` is an `ε` test at `2`; with principal unifiers each of the two has a
composite after `h`; and for every selection of both boundary sites' colours and every `hMGU`,
- *the factors agree* in entry support at every test of #564's class at `1`;
- *the composites, after `h`*, at any cut atoms, executions and relocations: every presentation of
  every composite with `[(x, x)]` has `h`'s stars up to renaming, `[(inl x, x), (inr y, y)]`; every
  presentation of every composite with `[(⋆, ⋆)]` has the stars of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`; and
  the two composites disagree in entry support at `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`, where the first has the
  unmatched guard `[+i(inr y)]` and the second `[+i(inr ⋆)]`.

*What it shows:* the entry kernels, not merely the guard set or the sharing, are no congruence for
composition, even where the function agrees: the principal unifier keeps `x`'s variable through
the cut and specialises it to `⋆` through the other, and the `ε` test reads the guards. So the
direct-test kernels cannot serve as the equality for substitution. -/
def entryCutSeparator : Prop :=
  InFragment .one .one idOne ∧ InFragment .one .one unitOne ∧
    InFragment Fixtures.two .one forkTwoOne ∧
    functionOf .one .one idOne = functionOf .one .one unitOne ∧
    SameEntries .one .one idOne unitOne ∧ SameEpsilonEntries idOne unitOne ∧
    EpsilonTest Fixtures.two (inputTest (inlTerm unitTerm) true) ∧
    (HMGU → (∃ E, CompositeExecution 1 (caseStars forkTwoOne) (caseStars idOne) E) ∧
      ∃ E', CompositeExecution 1 (caseStars forkTwoOne) (caseStars unitOne) E') ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel → ∀ hMGU : HMGU,
      (∀ X, TestClass .one X → AgreeEntries hMGU Asel (caseStars idOne) (caseStars unitOne) X) ∧
      ∀ (b b' : Nat) (E E' : RawConstellation signature),
        CompositeExecution b (caseStars forkTwoOne) (caseStars idOne) E →
        CompositeExecution b' (caseStars forkTwoOne) (caseStars unitOne) E' →
        (∀ n, Presents E n → sharing n = sharing forkTwoOne) ∧
          (∀ n', Presents E' n' → sharing n' = sharing unitForkTwoOne) ∧
          ¬ AgreeEntries hMGU Asel E E' (inputTest (inlTerm unitTerm) true)

end ContextualCuts

end TranscendentalSyntax.MLL.CaseTyped
