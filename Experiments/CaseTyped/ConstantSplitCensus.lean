import Experiments.CaseTyped.TerminalObject
import TranscendentalSyntax.Orthogonality

/-!
# R_c⁺: the constant and its split under B1.5's own execution and `⊥1`, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states the census that the review of #554 (review
6176184052), item 4, asks for: #546's constant `x ↦ v : 2 → T` (`CoproductContexts.constArrow v`,
`[+i(x), −o(v)]`) and its ground split (`splitArrow v`, `[+i(inl ⋆), −o(v)] + [+i(inr ⋆), −o(v)]`),
two case-defined arrows that are `≃_c` (#546's `constantSplitApart`, clause 1), executed and
observed as #58's B1.5 executes and observes them: by the library's ray-injective execution of
ES2022 Def 2.27 (`RayInjectiveCorrectSaturatedDiagram`, `rayInjectiveExecution`) of the union
`Φ ⊎ X` with a test `X` (ES2022 Notation 2.10), and by ES2022 Def 5.1's `⊥1` as
`TranscendentalSyntax.Orthogonality` states it (`OrthogonalOneClasses`, counting classes;
`OrthogonalOne`, on sets of entries). It is not another R_c⁺ context grammar: the tests are
constellations joined by `⊎`, not #550's or #554's contexts. It is a statement-first
specification: every target and the fixture are `def … : Prop`, stated before any proof. The
proofs are in `CaseTyped.ConstantSplitCensusProofs`, the fixture's in
`CaseTyped.ConstantSplitCensusCalibration`; each docstring names its proof. Every declaration
here is in the namespace `ConstantSplitCensus`. **Status: the six statements, the census's four
and the contract's two, and the fixture are proved, as stated, and none was found false.** The
module's code has not changed since the commit that stated it.

**What it states.** #554's §4 argued all of it by hand; the review: "These are hand arguments here,
not Lean results."
- *The raw empty test* (`emptyTestCensus`): for every selection, no two rays of `Φ ⊎ ∅` are dual,
  for either arrow; the constant has one class, the one-vertex diagram on its star, and the split
  two, one on each of its stars: isolated, saturated and correct singleton classes, one against
  two. Their entries are the stars themselves, and the entry supports differ, since the two
  guards, `inl ⋆` and `inr ⋆`, differ, and neither is the constant's variable guard.
- *The closed input point* `[−i(inl ⋆)]` (`inputPointCensus`): for every selection of the input
  site's colour in both polarities (`MatchesInput`), the one link of either union joins the
  arrow's `+i` ray to the point; the constant has one class, a connected diagram on its star and
  the point with one edge, whose entry is `[−o(v)]`; the split has that result, on its first star
  and the point with the same entry, and the unmatched branch `[+i(inr ⋆), −o(v)]`, whose
  one-vertex diagram is saturated, since no ray of it has a partner, and correct, having no
  equation; its entry is that star.
- *`⊥1` itself, in both readings* (`orthogonalOneCensus`): the constant is `⊥1`-orthogonal to each
  test and the split to neither, counting classes, and on sets of entries for every `hMGU`.
- *`⊥fin` and `⊥R` do not separate them at these tests* (`finRootsCensus`): both unions have
  finitely many classes, against each test, and neither arrow is `⊥R`-orthogonal to either test,
  since every ray is coloured, so the star of uncoloured rays is empty, and no entry is.
- *B1.5's contract, as a conditional* (`inputPointContractFails`, `rawEmptyTestContractFails`):
  the constant and its split are case-defined arrows `2 → T` with one function `V_2 → V_T`
  (#498's `CaseHom.toFun`), and they differ in `⊥1`, in both readings, and in class multiplicity,
  against the point and against the raw empty test. So if the point is in B1.5's admissible class
  of tests, no interface that sees only the arrow's function meets B1.5's contract for `⊥1` or
  for class multiplicity; the same for the raw empty test, which "is not necessarily a complete
  typed test".
- *The fixture at `T = 1`, `v = ⋆`* (`fixtureUnitCensus`): there the constant is #498's arrow
  `2 → 1`, `toUnitArrow`, and the split is in its class, the one class `2 → 1`; the census holds at
  `⋆`.

**The test domain, the selected colours and the carrier, for every statement.**
- *The test domain.* Each test is a constellation `X` joined to the arrow by `⊎`
  (`RawConstellation.disjointUnion`), the context operation of ES2022 Def 5.1: B1.5's kind of
  external test, `O(Φ ⊎ T)`. There are two.
  - *The raw empty test* `∅` (`emptyTest`, main's `emptyConstellation`): `Φ ⊎ ∅` is `Φ` up to
    presentation (`RawConstellation.disjointUnion_empty_right`), so against it the observation
    reads the arrow's own execution. The review: "The raw empty test is not necessarily a
    complete typed test."
  - *The closed input point* `[−i(inl ⋆)]` (`inputPoint`): R_c⁺'s point
    `point (rootSite 0) (inlTerm unitTerm)` (B8), the value `inl ⋆` of `2`, with the sign `−` that
    a value carries, at the arrows' input site `(0, [])`, where each arrow has its `+i` ray. It has
    no variable, so it is not one of the nondeterminate contexts that #554's restriction
    excluded.

  Whether either test lies in B1.5's admissible class is not decided here: B1.5 specifies that
  class independently, and the contract statements take membership as a hypothesis. #281's test,
  `[−p(a)] + [−q(b)]` against a centre with two input rays and no output, is not a typed arrow
  context, and #554's grammar of contexts is not B1.5's test domain; neither is used.
- *The selected colours.* At the empty test, every selection `A`: no ray of either arrow is dual to
  another, whatever is selected, since the input and output sites differ and every star has one
  `+` ray, at the input, and one `−` ray, at the output. At the point, every `A` that selects the
  colour of the input site `(0, [])` in both polarities (`MatchesInput`), as `selectStable`
  (ES2022's `D` on site rays, R_c⁺'s B21) and the selection of all colours do: the rays matched are
  the arrow's `+i` ray, at position 0 of its first star, and the point's `−i(inl ⋆)`, and no other
  pair (`RawConstellation.LinkedRefs`). The split's second guard, `inr ⋆`, does not unify with
  `inl ⋆`, and nothing matches an output ray `−o(v)`.
- *The carrier.* A class (`Classes A Φ X`) is a correct saturated class of `Φ ⊎ X` for `A`: an
  isomorphism class of ray-injective diagrams over the constellation of `Φ ⊎ X`, saturated among
  ray-injective diagrams and correct in ES2022's sense (Notation 2.26's `CSatDiags_A`, on the
  ray-injective domain), which is what `OrthogonalOneClasses` counts. Its shape is stated by
  `OnStars`: the stars that a representative lies on, one vertex each, and its edges. An entry is
  a class's normal form `rayInjectiveExecution hMGU d`, the output star of any presentation of the
  class, up to α-equivalence and reindexing (`UnorderedAlphaStar`), which is what `OrthogonalOne`
  reads, as a set (`rayInjectiveExecutionEntries`).
- *Saturation and correctness.* Every class is saturated and correct, by definition; the census
  names the diagram of each (`OnStars`), and states both properties of the unmatched branch
  explicitly.

**Which observation, which reading, which equality.** Each statement names its observation: the
classes (class multiplicity), the entries (entry support), `⊥1` counting classes
(`OrthogonalOneClasses`, thesis §69.4's `|AEx_C(Φ₁ ⊎ Φ₂)| = 1`) and on sets of entries
(`OrthogonalOne`, ES2022 Def 5.1 with Def 2.27's execution as a set), `⊥fin` counting classes and
`⊥R` on sets of entries. The interface's equality is the arrow's function, `CaseHom.toFun` of its
class, which at the fixed typing `arrowTyping 2 T` has the kernel `≃_c`
(`CaseHom.ofRep_eq_ofRep_iff`, `CaseHom.toFun_injective`). Extensional equality stays the
equality for ordinary functional substitution; `⊥1` and the classes are an operational, or
provenance, observation, a separate one (the review's item 5).

**Source contract.**
- The review of #554 (review 6176184052), item 4: "B1.5 is the important next decision.
  Formalise the simple constant/split census against the *actual* B1.5 execution and
  observation, not another R_c+ context grammar. For distinct input/output sites and the matching
  colours, the empty test yields one vs two isolated saturated singleton classes (also distinct
  entry supports, since the two guards differ); a closed input point yields one connected
  saturated result vs that result plus the unmatched branch. State the test domain, selected
  colours, class/entry carrier and the unmatched branch's saturation and correctness. … If the
  closed-point test is admissible in the independently specified B1.5 domain, this falsifies any
  function-only interface for ⊥1 even without nondeterminate fixed arrows. It does not refute
  finiteness or every possible typed observation. The raw empty test is not necessarily a
  complete typed test. #281's test is not a typed arrow context; keep that distinction."
- The same review, item 5: "Do not try to restore universal properties at the finer operational
  observation by continually restricting tests until they agree with functions. Keep extensional
  equality for ordinary functional substitution and a separate operational/provenance
  observation; seek an enriched interface only relative to a named context domain and
  observation. No C3/B1.5 positive exit, dependent types or HoTT claims."
- #58's B1.5 (its row and checklist item): "Specify a source-qualified open-interface abstraction
  `I`, an actual composition/context operation, and a class of **admissible external tests** `T`.
  For each selected observation `O` (entry support, class multiplicity, `⊥fin`, `⊥1`, `⊥R`, or a
  justified subset), test the falsifiable contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`."
- The observation and execution, none changed: `OrthogonalOne`, `OrthogonalOneClasses`,
  `OrthogonalFinClasses`, `OrthogonalRoots`, `RawConstellation.SingleClass` and
  `RawConstellation.FiniteClasses` (`TranscendentalSyntax.Orthogonality`, ll. 238, 266, 261, 244,
  93 and 89, ES2022 Def 5.1 and thesis §69.4); `rayInjectiveExecutionEntries`
  (`TranscendentalSyntax.ExecutionEntries`, l. 227); `RayInjectiveCorrectSaturatedDiagram` and
  `rayInjectiveExecution` (`TranscendentalSyntax.Execution`, ll. 313 and 661, ES2022 Def 2.27);
  `RawConstellation.LinkedRefs` (`TranscendentalSyntax.LinearAssociativity`, l. 881);
  `emptyConstellation` (`TranscendentalSyntax.Syntax`, l. 136).
- The arrows and the point, none changed: `CoproductContexts.constArrow`
  (`CaseTyped.ConstantArrowsAt`, l. 280), `groundSplit` and `groundStar` (`CaseTyped.Realisation`,
  ll. 164 and 157), `genValues` (`CaseTyped.PointBiorthogonals`, l. 172), `point`
  (`CaseTyped.Constellations`, l. 246), `arrowTyping` and `Fixtures.two` (`CaseTyped.Targets`,
  ll. 993 and 1348), `CaseArrow` and `EquivC` (`CaseTyped.Behaviours`, ll. 211 and 105),
  `CaseArrowRep`, `CaseHom`, `CaseHom.ofRep` and `CaseHom.toFun` (`CaseTyped.ArrowCategory`,
  ll. 744, 758, 828 and 898), `HMGU` (`CaseTyped.Execution`, l. 267), `toUnitArrow` and
  `CaseHom.toUnit` (`CaseTyped.TerminalObject`, ll. 219 and 415), and #546's statement
  `constantSplitApart` (`CaseTyped.CoproductEta`, l. 691), which the proofs read.
- B1.5's negative half for one other test, #281's, in the same style:
  `sharing_decides_orthogonalOne` (`Calibration/ContextualSharingCensus.lean`, l. 1072), and
  `orthogonalOneClasses_not_perRayAlpha` and `orthogonalOne_not_perRayAlpha`
  (`Experiments/PortwiseShape.lean`, ll. 182 and 192).

**What is not claimed.**
- Any proof here: every statement and the fixture are `Prop`s.
- *That either test lies in B1.5's admissible class.* The contract statements are conditionals on
  it.
- *That finiteness fails* (`finRootsCensus` says that `⊥fin` holds for both), *or that every
  possible typed observation fails*: only `⊥1`, in its two readings, and class multiplicity are
  shown to fail the contract, against these two tests, for the interfaces that see only the
  arrow's function.
- *That the raw empty test is a complete typed test.*
- *A new interface*: none is proposed. *A universal property at the finer observation*: none is
  sought, and no test is restricted to make the observation agree with functions.
- *That #281's test is a typed arrow context, or that #554's grammar is B1.5's test domain.*
- No closure of C3 or of B1.5, no positive half of B1.5, nothing about HoTT, dependent types or
  identity types, and nothing at N. Seiller's construction is an analogy of motivation only, and
  not used.
- A change to any definition or statement: Gate 0, the targets, `OrthogonalOne`, `EquivC` and
  `CaseArrow` are as they were.

**Choices made here.**
- *The census is stated at every closed value `v` of every generated type `T`* (`…At v`, under
  `IsValue genSignature T v`), and at `T = 1`, `v = ⋆` as the fixture: the census reads `v` only
  through its being closed and plain, and `T` only through the contract.
- *The constant's entry is written `groundStar X v`*, DT's star `[+i(c), −o(v)]` at the generic
  guard `x`, the constant's one star up to its presentation, so that the three stars read side by
  side; the split's are `groundStar (inl ⋆) v` and `groundStar (inr ⋆) v`.
- *A class's shape is a representative's labels and edge count* (`OnStars`), not a constructed
  diagram, so that this module holds no proof.
- *Class multiplicity is compared by a bijection of the classes* (`AgreeMultiplicity`), which is
  equality of their numbers, finite or not.
- *The contract is stated on the case-defined arrows `2 → T`* (`Contract`), the arrows of the
  census, for an interface `I` on them and a class `Adm` of admissible tests; an interface that
  sees only the arrow's function factors through `CaseHom.toFun` (`SeesOnlyFunction`). Restricting
  the contract's arrows to these only weakens the contract, so its failure is the stronger
  statement.
- *`HMGU` is a hypothesis* of the entries' statements only, as #281's, since `Experiments` may not
  import the bridge; the counting statements take none.

**Choice.** The library's class carrier depends on `Classical.choice`, through its correctness
(`SourceDiagram.correct2022`), and so do `OrthogonalOneClasses`, `OrthogonalOne`,
`rayInjectiveExecution`, which chooses a presentation, and #498's `CaseHom.toFun`, defined by
`Classical.choose`. So every declaration here that mentions a class, an entry, `⊥1` or the arrow's
function depends on it: `Classes`, `OnStars`, the four census bodies and their statements, the
three agreements, `SeesOnlyFunction`, the contract's two statements and the fixture. `splitArrow`,
`inputPoint`, `emptyTest`, `MatchesInput` and `Contract` rest on `propext` and `Quot.sound` at
most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `splitArrow`, `inputPoint`, `emptyTest`, `MatchesInput`, `Classes`,
`OnStars`, `emptyTestCensusAt`, `inputPointCensusAt`, `orthogonalOneCensusAt` and
`finRootsCensusAt` (S0.exec); `Contract`, `SeesOnlyFunction`, `AgreeOneClasses`, `AgreeOne` and
`AgreeMultiplicity` (S0.interface). Generated, each stated here and proved in
`CaseTyped.ConstantSplitCensusProofs`: `emptyTestCensus`, `inputPointCensus`, `orthogonalOneCensus`
and `finRootsCensus` (G1.eqc, given S0.* and L.hMGU), and `inputPointContractFails` and
`rawEmptyTestContractFails` (G1.eqc, given S0.* and L.hMGU). Calibration, proved in
`CaseTyped.ConstantSplitCensusCalibration`: `fixtureUnitCensus` (G1.eqc, given S0.* and L.hMGU).

**Imports.** `CaseTyped.TerminalObject`, for `toUnitArrow` and `CaseHom.toUnit`; through it
`CaseTyped.ArrowCategory` (`CaseArrowRep`, `CaseHom`, `CaseHom.toFun`), `CaseTyped.Realisation`
(`groundSplit`, `groundStar`), `CaseTyped.ConstantArrowsAt` (`CoproductContexts.constArrow`) and the
regime's definitions. `TranscendentalSyntax.Orthogonality`, for B1.5's observation. No proof module
of this step and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ConstantSplitCensus

/-! ## The arrows, the tests and the selection -/

/-- **The ground split of the constant** `x ↦ v : 2 → T` (support; ledger S0.exec; #546's
`constantSplitApart`): DT's ground split `[+i(inl ⋆), −o(v)] + [+i(inr ⋆), −o(v)]`, the star
`groundStar (inl ⋆) v` at `0` and `groundStar (inr ⋆) v` at `1`. #546's
`groundSplit (genValues Fixtures.two) fun _ => v`, by definition. -/
abbrev splitArrow (v : Term signature) : RawConstellation signature :=
  groundSplit (genValues Fixtures.two) fun _ => v

/-- **The closed input point** `[−i(inl ⋆)]` (support; ledger S0.exec): R_c⁺'s point (B8) of the
value `inl ⋆` of `2` at the arrows' input site `(0, [])`, with the sign `−` that a value carries.
It has no variable. -/
abbrev inputPoint : RawConstellation signature :=
  point (rootSite 0) (inlTerm unitTerm)

/-- **The raw empty test** `∅` (support; ledger S0.exec): main's constellation with no star. `Φ ⊎ ∅`
is `Φ` up to presentation (`RawConstellation.disjointUnion_empty_right`). The review of #554:
"The raw empty test is not necessarily a complete typed test." -/
abbrev emptyTest : RawConstellation signature :=
  emptyConstellation signature

/-- **The selection matches the input point** (support; ledger S0.exec): `A` selects the colour of
the arrows' input site `(0, [])` in both polarities, so that an arrow's `+i` ray and the point's
`−i` ray can be dual for `A` (ES2022 Def 2.11, `Dual`). `selectStable` does, and so does the
selection of all colours. -/
def MatchesInput (A : Bool → Nat → Prop) : Prop :=
  A true (rootSite 0).colour ∧ A false (rootSite 0).colour

/-! ## The carrier -/

/-- **The classes of `Φ` against the test `X`, for `A`** (support; ledger S0.exec): the correct
saturated classes of the library's ray-injective execution of `Φ ⊎ X` (ES2022 Def 2.27, Notation
2.26's `CSatDiags_A`, on the ray-injective domain): isomorphism classes of ray-injective diagrams
over the constellation of `Φ ⊎ X`, saturated among ray-injective diagrams and correct. They are
what `OrthogonalOneClasses A Φ X` counts; a class's entry is `rayInjectiveExecution hMGU d`. -/
abbrev Classes (A : Bool → Nat → Prop) (Φ X : RawConstellation signature) : Type :=
  RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ.disjointUnion X)) A

/-- **A class on the stars `l`, with `e` edges** (support; ledger S0.exec): a representative of the
class has one vertex over each index of `l`, in the order of `l`, and `e` edges. Diagrams are
connected (ES2022 Def 2.16), so a class on two stars with one edge is those two stars linked, and a
class on one star with no edge is the one-vertex diagram on it. -/
def OnStars {R : RawConstellation signature} {A : Bool → Nat → Prop}
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) (l : List Nat) (e : Nat) :
    Prop :=
  ∃ δ : DiagramOver (quotientOfRaw R) A, sourceDiagramOf δ = d.val.val ∧
    δ.graph.vertexCount = l.length ∧ δ.graph.edgeCount = e ∧
      ∀ k : Fin δ.graph.vertexCount, l[k.val]? = some (δ.diagram.presentation.map.vertex k)

/-! ## The census at the raw empty test -/

/-- **The census at the raw empty test, at the closed value `v`** (support; ledger S0.exec): the
body of `emptyTestCensus`. For every selection `A`:
- *no link* (the selected colours): no two references of `Φ ⊎ ∅` are linked for `A`, for the
  constant and for the split;
- *the constant: one class* (class multiplicity), the one-vertex diagram on its star at `0`,
  saturated and correct as every class is, whose entry is its star, `groundStar X v`, for every
  `hMGU`;
- *the split: two classes*, distinct, and no other, the one-vertex diagrams on its stars at `0`
  and `2`, whose entries are `groundStar (inl ⋆) v` and `groundStar (inr ⋆) v`;
- *the entry supports* (entry support): the constant's is `{groundStar X v}`, the split's
  `{groundStar (inl ⋆) v, groundStar (inr ⋆) v}`, and the three stars are distinct, since the
  guards `x`, `inl ⋆` and `inr ⋆` differ up to α-equivalence. -/
def emptyTestCensusAt (v : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop,
    (∀ a b, ¬ ((CoproductContexts.constArrow v).disjointUnion emptyTest).LinkedRefs A a b) ∧
    (∀ a b, ¬ ((splitArrow v).disjointUnion emptyTest).LinkedRefs A a b) ∧
    (∃ c : Classes A (CoproductContexts.constArrow v) emptyTest,
      (∀ d, d = c) ∧ OnStars c [0] 0 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c = Quotient.mk _ (groundStar X v)) ∧
    (∃ c₁ c₂ : Classes A (splitArrow v) emptyTest,
      c₁ ≠ c₂ ∧ (∀ d, d = c₁ ∨ d = c₂) ∧ OnStars c₁ [0] 0 ∧ OnStars c₂ [2] 0 ∧
        ∀ hMGU : HMGU,
          rayInjectiveExecution hMGU c₁ = Quotient.mk _ (groundStar (inlTerm unitTerm) v) ∧
            rayInjectiveExecution hMGU c₂ = Quotient.mk _ (groundStar (inrTerm unitTerm) v)) ∧
    (∀ hMGU : HMGU,
      (∀ s, rayInjectiveExecutionEntries hMGU
          ((CoproductContexts.constArrow v).disjointUnion emptyTest) A s ↔
        s = Quotient.mk _ (groundStar X v)) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((splitArrow v).disjointUnion emptyTest) A s ↔
        s = Quotient.mk _ (groundStar (inlTerm unitTerm) v) ∨
          s = Quotient.mk _ (groundStar (inrTerm unitTerm) v)) ∧
    (Quotient.mk _ (groundStar X v) : UnorderedAlphaStar signature) ≠
      Quotient.mk _ (groundStar (inlTerm unitTerm) v) ∧
    (Quotient.mk _ (groundStar X v) : UnorderedAlphaStar signature) ≠
      Quotient.mk _ (groundStar (inrTerm unitTerm) v) ∧
    (Quotient.mk _ (groundStar (inlTerm unitTerm) v) : UnorderedAlphaStar signature) ≠
      Quotient.mk _ (groundStar (inrTerm unitTerm) v)

/-- **The census at the raw empty test: one isolated singleton class against two** (generated,
proved in `CaseTyped.ConstantSplitCensusProofs`: `emptyTestCensus_holds`; ledger G1.eqc, given
S0.* and L.hMGU; the review of #554, item 4: "the empty test yields one vs two isolated saturated
singleton classes (also distinct entry supports, since the two guards differ)"): at every closed
value `v` of every generated type `T`, `emptyTestCensusAt v`.

*The test domain:* the raw empty test `∅` alone, joined by `⊎`; not necessarily a complete typed
test. *The selected colours:* every selection; nothing is linked, since the input site `(0, [])`
and the output site `(1, [])` differ, so `+i` and `−o` have different colours, and every star has
one `+` ray and one `−` ray. *The carrier:* the classes of `Φ ⊎ ∅` (`Classes`), each the
one-vertex diagram on one star, saturated, as nothing can be linked to it, and correct, having no
equation; an entry is a class's output star, here the star itself. By hand (#554, §4), now stated
for Lean. -/
def emptyTestCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    emptyTestCensusAt v

/-! ## The census at the closed input point -/

/-- **The census at the closed input point, at the closed value `v`** (support; ledger S0.exec): the
body of `inputPointCensus`. For every selection `A` that selects the input site's colour in both
polarities (`MatchesInput`):
- *the rays matched* (the selected colours): in `Φ ⊎ [−i(inl ⋆)]`, the references `(0, 0)`, the
  arrow's `+i` ray at position 0 of its star at `0`, and `(1, 0)`, the point, are linked, and no
  other two, for the constant and for the split;
- *the constant: one class* (class multiplicity), connected, on its star at `0` and the point at
  `1` with one edge, saturated and correct as every class is, whose entry is `[−o(v)]`;
- *the split: that result and the unmatched branch*: two classes, distinct, and no other; the first
  on its star at `0` and the point with one edge, with the same entry `[−o(v)]`; the second the
  one-vertex diagram on its star at `2`, `[+i(inr ⋆), −o(v)]`, which is saturated and correct,
  stated explicitly, and whose entry is that star;
- *the entry supports* (entry support): the constant's is `{[−o(v)]}`, the split's
  `{[−o(v)], [+i(inr ⋆), −o(v)]}`, and the two stars are distinct. -/
def inputPointCensusAt (v : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop, MatchesInput A →
    (∀ a b, ((CoproductContexts.constArrow v).disjointUnion inputPoint).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) ∧
    (∀ a b, ((splitArrow v).disjointUnion inputPoint).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) ∧
    (∃ c : Classes A (CoproductContexts.constArrow v) inputPoint,
      (∀ d, d = c) ∧ OnStars c [0, 1] 1 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c =
          Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v))) ∧
    (∃ c₁ c₂ : Classes A (splitArrow v) inputPoint,
      c₁ ≠ c₂ ∧ (∀ d, d = c₁ ∨ d = c₂) ∧ OnStars c₁ [0, 1] 1 ∧ OnStars c₂ [2] 0 ∧
        RayInjectiveSaturated c₂.val ∧ c₂.val.val.correct2022 ∧
        ∀ hMGU : HMGU,
          rayInjectiveExecution hMGU c₁ =
              Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v)) ∧
            rayInjectiveExecution hMGU c₂ = Quotient.mk _ (groundStar (inrTerm unitTerm) v)) ∧
    (∀ hMGU : HMGU,
      (∀ s, rayInjectiveExecutionEntries hMGU
          ((CoproductContexts.constArrow v).disjointUnion inputPoint) A s ↔
        s = Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v))) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((splitArrow v).disjointUnion inputPoint) A s ↔
        s = Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v)) ∨
          s = Quotient.mk _ (groundStar (inrTerm unitTerm) v)) ∧
    (Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v)) :
        UnorderedAlphaStar signature) ≠
      Quotient.mk _ (groundStar (inrTerm unitTerm) v)

/-- **The census at the closed input point: one connected result against that result and the
unmatched branch** (generated, proved in `CaseTyped.ConstantSplitCensusProofs`:
`inputPointCensus_holds`; ledger G1.eqc, given S0.* and L.hMGU; the review of #554, item 4: "a
closed input point yields one connected saturated result vs that result plus the unmatched branch.
State the test domain, selected colours, class/entry carrier and the unmatched branch's saturation
and correctness"): at every closed value `v` of every generated type `T`, `inputPointCensusAt v`.

*The test domain:* the closed input point `[−i(inl ⋆)]` alone, joined by `⊎`: R_c⁺'s point of the
value `inl ⋆` of `2` at the arrows' input site, a closed point with no variable. *The selected
colours:* every selection of the input site's colour in both polarities; the arrow's `+i` ray
meets the point's `−i(inl ⋆)`, the split's second guard `inr ⋆` does not unify with `inl ⋆`, and no
ray is dual to an output ray `−o(v)`. *The carrier:* the classes of `Φ ⊎ [−i(inl ⋆)]` (`Classes`);
the connected result is the arrow's first star linked to the point, whose free ray is the output
`−o(v)`, ground, so its entry is `[−o(v)]` (`rayInjectiveExecution_ground_eq`); the unmatched
branch is saturated, since no ray of it has a partner, and correct, having no equation. By hand
(#554, §4), now stated for Lean. -/
def inputPointCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    inputPointCensusAt v

/-! ## `⊥1`, `⊥fin` and `⊥R` -/

/-- **`⊥1` at the two tests, at the closed value `v`** (support; ledger S0.exec): the body of
`orthogonalOneCensus`. For every selection `A`, the constant is `⊥1`-orthogonal to the raw empty
test and the split is not, counting classes (`OrthogonalOneClasses`) and, for every `hMGU`, on
sets of entries (`OrthogonalOne`); and, when `A` selects the input site's colour in both
polarities, the same at the closed input point. -/
def orthogonalOneCensusAt (v : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop,
    (OrthogonalOneClasses A (CoproductContexts.constArrow v) emptyTest ∧
      ¬ OrthogonalOneClasses A (splitArrow v) emptyTest ∧
      ∀ hMGU : HMGU, OrthogonalOne hMGU A (CoproductContexts.constArrow v) emptyTest ∧
        ¬ OrthogonalOne hMGU A (splitArrow v) emptyTest) ∧
    (MatchesInput A →
      OrthogonalOneClasses A (CoproductContexts.constArrow v) inputPoint ∧
        ¬ OrthogonalOneClasses A (splitArrow v) inputPoint ∧
        ∀ hMGU : HMGU, OrthogonalOne hMGU A (CoproductContexts.constArrow v) inputPoint ∧
          ¬ OrthogonalOne hMGU A (splitArrow v) inputPoint)

/-- **`⊥1` separates the constant from its split, at both tests and in both readings** (generated,
proved in `CaseTyped.ConstantSplitCensusProofs`: `orthogonalOneCensus_holds`; ledger G1.eqc, given
S0.* and L.hMGU; the review of #554, item 4; #554's §4, by hand: "under ⊥1 (ES2022's Def. 5.1, as
`Orthogonality` states it), the single closed point `[−i(inl ⋆)]` gives one class for the constant
and two for the split; with the empty test, class multiplicity is already 1 against 2"): at every
closed value `v` of every generated type `T`, `orthogonalOneCensusAt v`.

*The observation:* ES2022 Def 5.1's `⊥1`, in both of `Orthogonality`'s readings, counting classes
(thesis §69.4) and on sets of entries (Def 2.27's execution as a set). *The tests, the selection
and the carrier:* as `emptyTestCensus` and `inputPointCensus` state them; the split's two classes
have distinct entries at both tests, so it fails `⊥1` on sets of entries too. -/
def orthogonalOneCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    orthogonalOneCensusAt v

/-- **`⊥fin` and `⊥R` at the two tests, at the closed value `v`** (support; ledger S0.exec): the
body of `finRootsCensus`. For every selection `A`, both unions with the raw empty test have
finitely many classes (`OrthogonalFinClasses`), and, for every `hMGU`, neither arrow is
`⊥R`-orthogonal to it on sets of entries (`OrthogonalRoots`); and, when `A` selects the input site's
colour in both polarities, the same at the closed input point. -/
def finRootsCensusAt (v : Term signature) : Prop :=
  ∀ A : Bool → Nat → Prop,
    (OrthogonalFinClasses A (CoproductContexts.constArrow v) emptyTest ∧
      OrthogonalFinClasses A (splitArrow v) emptyTest ∧
      ∀ hMGU : HMGU, ¬ OrthogonalRoots hMGU A (CoproductContexts.constArrow v) emptyTest ∧
        ¬ OrthogonalRoots hMGU A (splitArrow v) emptyTest) ∧
    (MatchesInput A →
      OrthogonalFinClasses A (CoproductContexts.constArrow v) inputPoint ∧
        OrthogonalFinClasses A (splitArrow v) inputPoint ∧
        ∀ hMGU : HMGU, ¬ OrthogonalRoots hMGU A (CoproductContexts.constArrow v) inputPoint ∧
          ¬ OrthogonalRoots hMGU A (splitArrow v) inputPoint)

/-- **`⊥fin` and `⊥R` do not separate the constant from its split at these tests** (generated,
proved in `CaseTyped.ConstantSplitCensusProofs`: `finRootsCensus_holds`; ledger G1.eqc, given S0.*
and L.hMGU; B1.5's list of observations, "`⊥fin`, `⊥1`, `⊥R`"): at every closed value `v` of every
generated type `T`, `finRootsCensusAt v`.

*`⊥fin`*, counting classes, holds for both arrows at both tests, so on sets of entries too
(`OrthogonalFinClasses.orthogonalFin`): one class or two. *`⊥R`*, on sets of entries, fails for
both at both tests, so counting classes too (`OrthogonalRootsClasses.orthogonalRoots`): every ray of
both unions is a site ray, coloured, so the star of uncoloured rays is the empty star, and no entry
is empty; the split fails `⊥1` already. So neither observation tells the two apart here; that
says nothing about other tests. -/
def finRootsCensus : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    finRootsCensusAt v

/-! ## B1.5's contract, as a conditional -/

/-- **B1.5's contract** (support; ledger S0.interface; #58's B1.5: "the falsifiable contract
`I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`"), on the case-defined arrows `2 → T`: any two with one
interface `I` agree, by `Agree`, against every admissible test (`Adm`). `Agree Φ Ψ X` says that the
observation is the same for `Φ ⊎ X` and `Ψ ⊎ X`. -/
def Contract {ι : Type} {T : CaseSort genSignature.Base} (I : CaseArrowRep Fixtures.two T → ι)
    (Adm : RawConstellation signature → Prop)
    (Agree : RawConstellation signature → RawConstellation signature →
      RawConstellation signature → Prop) : Prop :=
  ∀ f g : CaseArrowRep Fixtures.two T, I f = I g → ∀ X, Adm X → Agree f.1 g.1 X

/-- **An interface that sees only the arrow's function** (support; ledger S0.interface): two
case-defined arrows `2 → T` with one function `V_2 → V_T` (#498's comparison `CaseHom.toFun` of
their classes) have one interface. At the fixed typing the function's kernel is `≃_c`
(`CaseHom.ofRep_eq_ofRep_iff`, `CaseHom.toFun_injective`), so these are the interfaces on the
`≃_c`-classes. -/
def SeesOnlyFunction {ι : Type} {T : CaseSort genSignature.Base}
    (I : CaseArrowRep Fixtures.two T → ι) : Prop :=
  ∀ f g : CaseArrowRep Fixtures.two T,
    CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g) → I f = I g

/-- **`⊥1`, counting classes, agrees on `Φ` and `Ψ` against `X`** (support; ledger S0.interface):
the observation `OrthogonalOneClasses A · X` is the same for both. -/
def AgreeOneClasses (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) : Prop :=
  OrthogonalOneClasses A Φ X ↔ OrthogonalOneClasses A Ψ X

/-- **`⊥1`, on sets of entries, agrees on `Φ` and `Ψ` against `X`** (support; ledger S0.interface):
the observation `OrthogonalOne hMGU A · X` is the same for both. -/
def AgreeOne (hMGU : HMGU) (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) : Prop :=
  OrthogonalOne hMGU A Φ X ↔ OrthogonalOne hMGU A Ψ X

/-- **Class multiplicity agrees on `Φ` and `Ψ` against `X`** (support; ledger S0.interface): the
classes of `Φ ⊎ X` and of `Ψ ⊎ X` for `A` are in bijection, so they are equally many. -/
def AgreeMultiplicity (A : Bool → Nat → Prop) (Φ Ψ X : RawConstellation signature) : Prop :=
  Nonempty (IndexBijection (Classes A Φ X) (Classes A Ψ X))

/-- **If the closed input point is an admissible test, no interface that sees only the arrow's
function meets B1.5's contract for `⊥1` or for class multiplicity** (generated, proved in
`CaseTyped.ConstantSplitCensusProofs`: `inputPointContractFails_holds`; ledger G1.eqc, given S0.*
and L.hMGU; the review of #554, item 4: "If the closed-point test is admissible in the
independently specified B1.5 domain, this falsifies any function-only interface for ⊥1 even
without nondeterminate fixed arrows. It does not refute finiteness or every possible typed
observation"): for every generated type `T` with a closed value `v`, and every selection `A` of the
input site's colour in both polarities,
- *the witnesses:* the constant `x ↦ v` and its split are case-defined arrows `2 → T` with one
  function (`CaseHom.toFun`), and against the closed input point they differ in `⊥1` counting
  classes, in `⊥1` on sets of entries for every `hMGU`, and in class multiplicity;
- *the conditional:* for every class `Adm` of tests that contains the point, and every interface
  `I` on the case-defined arrows `2 → T` that sees only the arrow's function, B1.5's contract
  fails for each of the three observations.

*The test domain:* `Adm`, B1.5's admissible class, specified independently and not here; the
statement is conditional on the point's membership. The point is closed, with no variable, so
the failure needs no nondeterminate fixed arrow. *The equality the interface uses:* the arrow's
function, of kernel `≃_c`. *What it does not show:* that finiteness fails (`⊥fin` holds for both
arrows, `finRootsCensus`), or that every possible typed observation fails; nor that the point is
admissible. Extensional equality stays the equality for functional substitution, and `⊥1` a
separate, operational, observation; no universal property is sought at it, and no new interface is
proposed. -/
def inputPointContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    ∀ A : Bool → Nat → Prop, MatchesInput A →
      (∃ f g : CaseArrowRep Fixtures.two T, f.1 = CoproductContexts.constArrow v ∧
        g.1 = splitArrow v ∧ CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g) ∧
        ¬ AgreeOneClasses A f.1 g.1 inputPoint ∧
        (∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 inputPoint) ∧
        ¬ AgreeMultiplicity A f.1 g.1 inputPoint) ∧
      ∀ Adm : RawConstellation signature → Prop, Adm inputPoint →
        ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
          ¬ Contract I Adm (AgreeOneClasses A) ∧
            (∀ hMGU : HMGU, ¬ Contract I Adm (AgreeOne hMGU A)) ∧
            ¬ Contract I Adm (AgreeMultiplicity A)

/-- **The same at the raw empty test, which is not necessarily a complete typed test** (generated,
proved in `CaseTyped.ConstantSplitCensusProofs`: `rawEmptyTestContractFails_holds`; ledger G1.eqc,
given S0.* and L.hMGU; the review of #554, item 4: "The raw empty test is not necessarily a
complete typed test"): for every generated type `T` with a closed value `v`, and every selection
`A`,
- *the witnesses:* the constant `x ↦ v` and its split are case-defined arrows `2 → T` with one
  function, and against the raw empty test they differ in `⊥1` counting classes, in `⊥1` on sets
  of entries for every `hMGU`, and in class multiplicity, one class against two;
- *the conditional:* for every class `Adm` of tests that contains the raw empty test, and every
  interface that sees only the arrow's function, B1.5's contract fails for each of the three.

*The test domain:* `Adm`, as for the point; `∅` is the raw empty test, and whether B1.5's
admissible tests include it, or a typed test that behaves as it does, is not settled here. *What
it does not show:* as for the point, neither that finiteness fails nor that every typed
observation does. -/
def rawEmptyTestContractFails : Prop :=
  ∀ (T : CaseSort genSignature.Base) (v : Term signature), IsValue genSignature T v →
    ∀ A : Bool → Nat → Prop,
      (∃ f g : CaseArrowRep Fixtures.two T, f.1 = CoproductContexts.constArrow v ∧
        g.1 = splitArrow v ∧ CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g) ∧
        ¬ AgreeOneClasses A f.1 g.1 emptyTest ∧
        (∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 emptyTest) ∧
        ¬ AgreeMultiplicity A f.1 g.1 emptyTest) ∧
      ∀ Adm : RawConstellation signature → Prop, Adm emptyTest →
        ∀ {ι : Type} (I : CaseArrowRep Fixtures.two T → ι), SeesOnlyFunction I →
          ¬ Contract I Adm (AgreeOneClasses A) ∧
            (∀ hMGU : HMGU, ¬ Contract I Adm (AgreeOne hMGU A)) ∧
            ¬ Contract I Adm (AgreeMultiplicity A)

/-! ## The fixture at `T = 1`, `v = ⋆` -/

/-- **At `T = 1` and `v = ⋆`: two representatives of the one arrow `2 → 1`, which the census
separates** (calibration, proved in `CaseTyped.ConstantSplitCensusCalibration`:
`fixtureUnitCensus_holds`; ledger G1.eqc, given S0.* and L.hMGU; the brief of this step: "at one
concrete typing first (`T = 1`, `v = ⋆`)"): the constant at `⋆` is #498's arrow `2 → 1`,
`toUnitArrow`; the split at `⋆` is a case-defined arrow `2 → 1` in the class of `toUnitArrow`, the
one class `2 → 1` (`CaseHom.toUnit`); and the census and `⊥1` hold at `⋆`: one class against two at
both tests, and `⊥1` separating the two in both readings. So B1.5's `⊥1` tells apart two
representatives of the arrow `2 → 1` to the terminal object of the generated types up to `≃_c`. -/
def fixtureUnitCensus : Prop :=
  CoproductContexts.constArrow unitTerm = toUnitArrow ∧
    (∃ hs : CaseArrow (arrowTyping Fixtures.two .one) 0 1 (splitArrow unitTerm),
      CaseHom.ofRep ⟨splitArrow unitTerm, hs⟩ = CaseHom.toUnit Fixtures.two) ∧
    emptyTestCensusAt unitTerm ∧ inputPointCensusAt unitTerm ∧ orthogonalOneCensusAt unitTerm

end ConstantSplitCensus

end TranscendentalSyntax.MLL.CaseTyped
