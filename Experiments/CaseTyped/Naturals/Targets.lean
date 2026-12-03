import Experiments.CaseTyped.Naturals.Grid
import Experiments.CaseTyped.Naturals.Formation
import Experiments.CaseTyped.GeneratedLift
import Experiments.CaseTyped.Targets

/-!
# R_c⁺ with N: P3's target statements and the sources' computed cases

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the targets
of P3, the naturals extension E-N, in the order of the R_c⁺ Lean plan (issuecomment-7284732686, §3,
"P3"), and the sources' computed cases at N as fixtures. Every target and every fixture is a
`def … : Prop`: **nothing is proved here but twelve `rfl` instances** (`…_eq_…At`), and nothing
here is a hypothesis of any definition. The extension is the scope `naturals`: it imports the base,
which imports nothing of it.

**The targets, in the plan's P3 order**, each with its ledger item (the synthesis's §4, P3:
"Kleene's closed form; internal completeness and its exactness theorem; M_c^N ≅ PM; the absence of
an initial object; Theorem U", 7240184179 l. 74).
1. *Conservativity, and the base theorems at N by instance.*
   - `conservativeVerdicts`, `conservativeEquivC` (G3.IC) and `conservativeArrows` (G3.PM): adding
     N, or lists over 2, changes no pair verdict, no `≃_c` and no member or case-defined arrow at
     the generated types and R00 sites (IF report ll. 423–439; IK report ll. 443–451). All three
     are proved in `CaseTyped.Naturals.Conservativity`, as instances of the base's statements for
     every signature (`CaseTyped.GeneratedLiftProofs`).
   - At every type of `M_c^N`, the base's generated-type targets, each through its statement over a
     signature (`…At`), whose generated instance is the base target by `rfl`: the co-points
     `copointsNat`, the members `typeMembersNat` and IC6 `memberIffExhaustiveNat` (G3.IC); D1-a
     `arrowMembersRcShapedNat`, D1-b `equivCIffRelNat`, the copy law `copyLawNat` with
     `copyLawExecutionsNat`, and composition `compositionExecutionsNat`, `compositionLemmaANat`,
     `compositionCongrNat`, `compositionUnitsNat` and `compositionAssocNat` (G3.PM); and IF's IC5,
     `teruiClosedPoints` (G3.IC). The base's targets for every signature hold at N by instance,
     with `finiteCtors_nat` and `basesInhabited_nat`: `lemmaB`, `negativeTestRejection`,
     `exactness`, `dEqualsDc`, `polarGalois`, `pshSymm`, `b18TestFamilies` and
     `arrowSequentTests`.
2. *Exactness* (G3.exact): `exactNaturalSorts` (N, N + N, 1 + N, 2 × N and the finite types),
   `exactListsOverTwo`, and its failure, `notExactNatPair`, witnessed by SC's set
   (`Fixtures.fixtureDiagonalInClosure`) (IF report ll. 190–192, 357–361).
3. *The split lemma, Lemma L and Result S*: `splitLemma`, `linearisation` and `separationNat`, with
   the `termLemma` of IK's route to them (G3.PM; IK report ll. 174–190, 288–297). In Lean none of
   the three uses `termLemma`: `separationNat` is by D1-b, Lemma L by IF's route, and the split
   lemma by unification at N. With them, IF's Lemma R_N,
   `realisableNat` (G3.IC; IF report l. 142); and, added after the review of #506 (its P1),
   semantic determinacy at N, `semanticDeterminacyNat` (G3.PM; DT report §1.10, ll. 320–328): a
   functional, exhaustive, R_c-shaped arrow is `≃_c` to a case-defined arrow with its relation.
4. *`M_c^N ≅ PM`* (G3.PM): `pmAdequacy` (IK's K2: objects, image and realisation, with PM as
   `IsPMFunction`; IK report ll. 299–304) and the arrows out of N, `arrowsOutOfNat` (IK's A2,
   ll. 192–199).
5. *Kleene's closed form* (G3.Kleene; IF report §1.4, ll. 195–214): `phiFormula`, `phiContinuous`,
   `phiFoldTransport`, `kleeneStages`, `kleeneClosure`, `kleeneUniquePrefixedPoint`,
   `kleeneFromGeneric` and `tailCriterion`; for lists over 2, `listsKleeneStages`,
   `listsKleeneClosure` and `listsKleeneFromGeneric`; and TFa's sum formula at N + N,
   `sumFormulaNatNat` (G3.IC).
6. *The structure* (G3.PM; IK's K3 and K4.4, ll. 328–356, 380–382): `foldIsIso`,
   `isomorphicNatSums`, `notIsomorphicNat`, `productsNat`, `coproductsNat`, `terminalNat`,
   `distributiveNat`, `displayFibresEventuallyConstant`, and (S-N2)'s well-definedness,
   `canonicalGridFormWellDefined`; and `noInitialObject` (G3.noinit, its first result: no initial
   *object*, IK's K3).
7. *Parity is no fold* (G3.noinit, its second result: no initial *algebra*, IK's K5.1,
   ll. 404–412): `parityNoMember`.
8. *`T_fix` and Theorem U's reduction* (G3.U): `tFixVerdict` (IK report ll. 239–243) and
   `counterMachineReduction` (VIK report ll. 162–176). Both are stated with the base's pole and
   relations alone, no notion of C1, the cyclic components; their proofs wait for C1.
9. *The L′ calibrations*, fixtures only: `Fixtures.fixtureChatter` (IF's `T_m`) and
   `Fixtures.fixtureGenericFailsAtLPrime` (VIF's `C(0, 1)`).
10. *The exponentials of PM*, a headline result (G3.PM; DG record 7283809000 §4, ll. 297–307,
    verified by VDG, 7284614656 §6): Proposition S, `pmEvaluationMisses`, and `pmExponentials`:
    `Y^X` exists in PM iff `X` is finite or `Y` has one closed value.

**The fixtures** (`Naturals.Fixtures`, ledger kind calibration; one is proved, `fixtureNotPM`,
the others are stated): SC's diagonal at
N × N (`fixtureDiagonalInClosure`); parity, doubling, halving and addition outside PM
(`fixtureNotPM`, proved in `CaseTyped.Naturals.PMCalibration`); `T_fix` against `succ` and `pred`
and at the finite types (`fixtureTFix`,
`fixtureTFixFinite`); a fresh output before `pred`, out of `𝒰_c` (`fixtureFreshThenPred`); IF's
sparse operator (`fixtureSparseOperator`); and, at `L′`, `T_m` and `C(0, 1)`.

**Source contract.** The P3 reports and records, read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md, reports/IF-final-report.md,
reports/VIF-final-report.md; evidence branch `research/c3-judgment-evidence` at 934b2761), the
records 7238107856 (IK), 7238822093 (VIK), 7238256438 (IF), 7238905935 (VIF) and 7238924693 (the
P3 synthesis), the P1–P4 synthesis 7240184179 §4, and DG's and VDG's records, 7283809000 and
7284614656; each target cites its lines.

**Reading choices, where the sources leave room.**
- *By instance.* A base target stated at the generated types is restated over a signature,
  verbatim with `S` for `genSignature` (`…At S`), and `rfl` checks that the base target is its
  generated instance; the N-target is its instance at `natSignature`. No base target changes.
- *Conservativity* is stated for both P3 signatures, at every location of generated types and R00
  sites and every assignment of such atoms, as three claims (verdicts, `≃_c`, arrows), the review of
  #477's separation of conservativity claims. Both sides are R_c⁺ with the same test carriers.
- *The co-points' `≃_c` clause* (`copointsNat`) is claimed at every type of `M_c^N`: IK classifies
  the co-points at every type (IK report l. 137), IF proves the two classes at N (l. 83), and the
  base's argument, η-ref, holds at infinite sorts (VIK report l. 106).
- *Result S* is stated on R_c-admissible arrows, partial ones included (IK's "possibly partial");
  it is `equivCIffRelNat` there, by another route (η-refinement and the term lemma).
- *Shapes on relations.* IK's A2 says "~ps"; a member may carry pads in its arrow stars, which `~ps`
  counts, so `arrowsOutOfNat` states the relation, which is what the hom-sets need.
- *PM* is a predicate on relations (`IsPMFunction`), IK's definition with linear patterns; the
  exponentials are stated in PM, as DG states Proposition S, and reach `M_c^N` through
  `pmAdequacy` and `separationNat`.
- *Products* use the base's supplied projections and TFb's joint refinement (`IsJointRefinement`,
  S1.syntax). *Coproducts* quantify the mediating arrow, since copairing, P1's supplied syntax, is
  not in the base; the injections and `!` are written out in the statements, as the base's
  `compositionUnits` writes the identity. *Isomorphisms* (`IsoArrows`) quantify every composite
  and assume `HMGU`, under which composites exist (`compositionExecutionsNat`).
- *G3.noinit* holds two results, which the ledger and the docstrings tell apart (the review of #506,
  its answer to question 2): the initial *object*, IK's K3, "no initial object" (the synthesis's
  bullet), `noInitialObject` with `IsInitialType`, about the objects of `M_c^N` and the arrows out
  of them; and the initial *algebra*, IK's K5, "the failure of initiality" (IK record §2),
  `parityNoMember` with `valueA`, `valueB` and `parityGraph`, about the algebra `[z, s] : 1 + N →
  N` and its mediating maps, parity being no member's relation. The algebra equation
  `h ∘ [z, s] ≃_c [a, not] ∘ (1 + h)` needs copairing and `1 + h` as syntax; by Result S it says
  that `R_h` is parity's graph, which `parityNoMember` refutes for every member.
- *Theorem U's machine* is a Minsky two-counter machine with states `0, …, halt`, `0` initial and
  `halt` halting; its states are a sum of copies of `1`, as VIK's `Q̂`; at the halting state `f_M`
  keeps the configuration and still raises the time counter, which no closed walk reaches but
  through the reset. VIK's report fixes the arrow's role and the test, not these details.
- *L′* is a location outside the interface convention: `T_m` has internal links (its `−q` rays face
  its `+q` ray), so it is no interface test, and the fixtures state the pole `P_sh`, which takes any
  pair of the pair universe, not `≃_c` or types.
- *Ledger items.* Conservativity of verdicts and `≃_c` and IF's realisable sets are G3.IC; the
  arrows, the split lemma, Lemma L, Result S and the structure are G3.PM (IK's K-results); `T_fix`
  is G3.U, as VIK's Theorem U generalises it.

**Deferred, with the reason.**
- *Pullbacks with N* (IK's K4.1 and K4.2) and *strict comprehension* (K4.3, the use of S3.grid):
  they are TS's Theorems 3 and 4 at N, and the base has not stated those yet (plan §3, base
  follow-ups); "by instance" waits for the base statements.
- *VIK's repaired decomposition* `E ≅ E_{<K} + N × F`, and the families with no display map
  (`Fin(n + 1)`, `Fin(2ⁿ)`): consequences of `displayFibresEventuallyConstant`, needing the
  objects `E_{<K}` and `F`.
- *N × N's escape criterion* (IF's IC4 (b)) and IC4's other two failures: the plan keeps the
  escape criterion hand-only "until IC7" (§6); IC7 has landed (`exactness_holds`), so it can be
  stated next, after review.
- *VTb's pairing obstruction at N* (IK report ll. 339–343): VTb's (d) is a base follow-up, not yet
  stated in the base.

**Hand-only** (plan §6): undecidability as a claim (no computability library; the reduction is
`counterMachineReduction`); the enumeration counts (IK's and VIK's exact searches, IF's batteries),
whose selected witnesses are the fixtures; the comparisons with Pavaux, Locus Solum, Terui and BDS
(IF's F3 table, the ✠ analogy), analogies; IF's IC6 (no infinite sums: infinite tests are outside
the regime) and F4's degenerate patterns (`ν = μ`, `μX.X`); IK's open problems, and VIK's question
whether every verdict at `{i : N, o : N}` is decidable.

**Proved elsewhere**, in P3's first proof wave (the review of #506's order: conservativity first),
each docstring naming its proof: `conservativeVerdicts`, `conservativeEquivC` and
`conservativeArrows`, in `CaseTyped.Naturals.Conservativity`, from the base's forms for every sort
signature (`CaseTyped.GeneratedLiftProofs`);
`equivCIffRelNat`, `copyLawNat` and `copyLawExecutionsNat`, in `CaseTyped.Naturals.Instances`, by
the base's proofs for every signature through N's sort oracle and code; and `copointsNat`,
`typeMembersNat` and `memberIffExhaustiveNat`, in `CaseTyped.Naturals.InternalCompletenessAt`, as
the instances at N's values of the base's general proofs over any sort signature with a value of
each sort, which `CaseTyped.CoPoints` and `CaseTyped.InternalCompleteness` own; and
`teruiClosedPoints`, in `CaseTyped.Naturals.ClosedPoints`, by IC7's proofs at one term, which
`CaseTyped.Exactness` owns. The first wave had restated those proofs in the naturals modules; since
the signature generalisation (#518, the review of #509, item 6 (ii)) the base owns the general
proofs, and the naturals' `…_at` names are compatibility aliases of the base's. In P3's second
proof wave (the reviews of #509 and #518): D1-a, `arrowMembersRcShapedNat`, in
`CaseTyped.Naturals.Members`, by the base's D1-a over any sort signature with a value of each sort;
and semantic determinacy, `semanticDeterminacyNat`, in `CaseTyped.Naturals.Normalisation`, by the
base's normalisation over a sort signature, at N's explicit singleton-sort classifier. After the
generalisation of `CaseTyped.Composition` over the sort signature (the review of #518, item 5 (ii)):
the five composition targets, `compositionExecutionsNat`, `compositionLemmaANat`,
`compositionCongrNat`, `compositionUnitsNat` and `compositionAssocNat`, in
`CaseTyped.Naturals.Composition`, as the instances of the base's general forms at N's sort oracle,
code and values; Result S, `separationNat`, in `CaseTyped.Naturals.Instances`, as D1-b at N on the
admissible arrows; and the failure of exactness at `N × N`, `notExactNatPair`, in
`CaseTyped.Naturals.Exactness`, by the base's exactness theorem at the diagonal. The composition
laws are laws of composition by execution up to `≃_c`: that step bundled no category at N, and
constructed no embedding of `M_c^gen` or equivalence. In P3's third proof wave (the reviews of #521
and #524, in their order): the split lemma and the realisable sets, `splitLemma` and
`realisableNat`, in `CaseTyped.Naturals.SplitLemma`; Lemma L and the term lemma, `linearisation`
and `termLemma`, in `CaseTyped.Naturals.Linearisation`, Lemma L as the base's exactness theorem,
its Ramsey step, read at each guard of an exhaustive family; A2, `arrowsOutOfNat`, in
`CaseTyped.Naturals.UnaryArrows`, on the arrow's cells (`CaseTyped.Naturals.Presentations`); parity,
`parityNoMember`, in `CaseTyped.Naturals.Parity`, through semantic determinacy; and K2's image and
objects, `pmAdequacy`, in `CaseTyped.Naturals.PM`. `pmAdequacy` is three clauses on relations: that
wave bundled no category at N, and no equivalence with PM as categories is constructed. In P3's
fourth proof wave (the review of #525, 6164060826, items 1, 6 and 7): the fixture
`Fixtures.fixtureNotPM`, in `CaseTyped.Naturals.PMCalibration`, its fourth conjunct, addition, by
the tail of a function of `PM(N × N, B)` on a far quadrant (`CaseTyped.Naturals.PMQuadrant`), read
on the cells of a presentation; PM as the relations of the functional members, one theorem, in
`CaseTyped.Naturals.PMMembers`; and the realisable sets of N with no excluded middle, beside
`realisableNat`, in `CaseTyped.Naturals.SplitLemma`. The category `M_c^N` is stated apart, in
`CaseTyped.Naturals.CategoryTargets`: IK's K1, as `LocalisedStellar.CategoryData` under `HMGU`
(`natArrowCategory`), the immateriality of its typing (`natArrowTypingImmaterial`) and K2's
comparison with PM on it (`natArrowCategoryComparison`); the three are proved in
`CaseTyped.Naturals.Category`. So a category at N is bundled, with its comparison with PM on
objects, homs, identities and composition; that wave constructed no category of PM. In P3's fifth
proof wave (the review of #531, 6165264900, items 6 and 8): PM as its own homs, stated apart in
`CaseTyped.Naturals.PMCategoryTargets` and proved in `CaseTyped.Naturals.PMCategory`, the
identity, the closure of PM under relational composition with no `HMGU`, by composing
presentations (`CaseTyped.Naturals.PMUnification`), and through actual cuts under `HMGU`, the
laws, the category of PM with no hypothesis, and #531's comparison as a fully faithful functor to
it that is the identity on objects, full onto PM and not full into sets; the absence of an
initial object, `noInitialObject`, in `CaseTyped.Naturals.NoInitialObject`, as the instance at N
of the base's form over any sort signature (`CaseTyped.ConstantArrowsAt`), apart from the initial
algebra (`parityNoMember`); and the exact sorts, `exactNaturalSorts` and `exactListsOverTwo`, in
`CaseTyped.Naturals.ExactSorts`, by the base's exactness theorem, its condition (iii) checked sort
by sort. That wave constructed no embedding of `M_c^gen`. In the quotient owner's step (the review
of #531, 6165264900, items 7 and 8): the category at N as the instance at N's signature, by
`rfl`, of one quotient of the case-defined arrows up to `≃_c` over any sort signature
(`CaseTyped.ArrowQuotient`), in `CaseTyped.Naturals.ArrowQuotient`; and the embedding of
`M_c^gen`, stated apart in `CaseTyped.Naturals.GeneratedEmbeddingTargets` and proved in
`CaseTyped.Naturals.GeneratedEmbedding`: the map from the classes of arrows between generated
types to the classes between their lifts, the identity on constellations, is injective and
surjective and keeps identities and, under `HMGU`, composition, and is bundled as a fully
faithful transfer from the generated types' category to the category at N. No equivalence of
categories is constructed, and that step has nothing about arrows from or to `N`. In the
universal properties at the quotient owner (the review of #551, 6175459804, item 6):
`terminalNat`, `coproductsNat` and `productsNat`, each proved as stated, in
`CaseTyped.Naturals.ArrowQuotientUniversalInstances`, as instances at N's signature of the
owner's terminal object, coproducts and products over any sort signature
(`CaseTyped.ArrowQuotientUniversal`). In distributivity at the quotient owner (the review of
#555, 6176968952, item 6 (a)): `distributiveNat`, proved as stated, in
`CaseTyped.Naturals.ArrowQuotientDistributiveInstances`, as the instance at N's signature of the
owner's distributivity over any sort signature (`CaseTyped.ArrowQuotientDistributive`).

**What is not claimed.** That any other target or fixture holds: they are statements for review.
The fixtures restate the sources' verdicts; that the definitions reproduce them is what the proofs
will check. DG's Theorem D, Corollary D′ and Proposition F are P4's (`M^rec`), not P3's.

**Choice.** No definition here chooses anything. Thirty-five declarations depend on
`Classical.choice` through the base definitions they mention: `WiredCutExecution` (R00's
`freezeRay`, `LinkDiagram.outputStar`), `parTwice` and `CompositeExecution`
(`SiteRelocation.relocate`), and R00's `ErasedEquivalent` (`forgetSite`). They are `copointsAt`,
`typeMembersAt`, `copyLawAt`, `copyLawExecutionsAt`, `compositionExecutionsAt`,
`compositionLemmaAAt`, `compositionCongrAt`, `compositionUnitsAt` and `compositionAssocAt`, with
their `rfl` instances and their N-targets; `IsoArrows`, `foldIsIso`, `isomorphicNatSums`,
`notIsomorphicNat`, `distributiveNat`, `productsNat` and `coproductsNat`; and
`Fixtures.fixtureFreshThenPred`. The others use at most `propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: naturals. Targets (kind target; lean target, or proved for those listed
under "Proved elsewhere"): items 1–8 and 10 above, and `semanticDeterminacyNat`, under G3.Kleene,
G3.IC, G3.exact, G3.PM, G3.noinit and G3.U, each with the supplied ids it rests on (S0.*, S1.*,
L.hMGU, S3.N, S3.grid, S3.phi). G3.noinit's two results are told apart: the initial object (IK's
K3), `noInitialObject` with its support `IsInitialType`, and the initial algebra (IK's K5),
`parityNoMember` with its support `valueA`, `valueB` and `parityGraph`. Support: the statements
over a signature (`…At`), the lifts of the generated types (`liftGenSort`, `liftGenLocation`,
`liftGenAtoms`) and the conservativity shapes (since the helpers' consolidation the base's, in
`CaseTyped.GeneratedLift`, under the same names, and these six their wrappers at their types),
`IsPMFunction`, `CoversValue`, `spine`,
`listGenericSeed`, `IsoArrows`, `IsInitialType`, `HasAtLeast`, `valueA`, `valueB`, `parityGraph`,
`tFixTest`, `HasClosedWalk`, VIK's machine and its encoding, and `IsPMTranspose`,
`IsPMExponential` and `HasPMExponential`; the twelve `rfl` instances are proved. Calibrations: the
fixtures and their data. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Naturals.Grid` (S3.grid) and `CaseTyped.Naturals.Formation` (S3.phi), and
through them `CaseTyped.Naturals.Sorts` (S3.N); `CaseTyped.Targets`, the base's targets (for their
`rfl` instances), `rootSite`, `leafSite`, `theorem2Formula`, `CompositeRelocations`,
`CompositeExecution` and `Fixtures.idArrow`, and through it `CaseTyped.Execution` and
`CaseTyped.Behaviours`; `CaseTyped.GeneratedLift`, the base's definitions of the lifts and of the
conservativity shapes, which the six old names here wrap. No proof or calibration module is
imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Item 1: conservativity on the overlap with the base -/

/-- **A generated type as a type of an extended signature** (support; ledger G3.IC): `1`, sums and
products, unchanged; `genSignature` has no base sort. The base's `CaseTyped.liftGenSort`
(`CaseTyped.GeneratedLift`), under its old name, since the helpers' consolidation. -/
def liftGenSort (S : SortSignature) : CaseSort genSignature.Base → CaseSort S.Base :=
  CaseTyped.liftGenSort S

/-- **A location of the generated types, read in an extended signature** (support; ledger G3.IC):
the same sites, each case-typed one with its type lifted, and the R00 sites unchanged. The base's
`CaseTyped.liftGenLocation` (`CaseTyped.GeneratedLift`), under its old name. -/
def liftGenLocation (S : SortSignature) (L : Location genSignature) : Location S :=
  CaseTyped.liftGenLocation S L

/-- **An assignment of generated types to atoms, read in an extended signature** (support; ledger
G3.IC): each case-typed atom's type lifted, and the R00 atoms unchanged. The base's
`CaseTyped.liftGenAtoms` (`CaseTyped.GeneratedLift`), under its old name. -/
def liftGenAtoms (S : SortSignature) (κ : Nat → Option (CaseSort genSignature.Base)) :
    Nat → Option (CaseSort S.Base) :=
  CaseTyped.liftGenAtoms S κ

/-- **Pair verdicts are unchanged on the generated fragment** (support, the statement's shape;
ledger G3.IC): at every location of the generated types and R00 sites, read in `S`, a member and a
test pass in `S` exactly when they pass in R_c⁺. The base's `CaseTyped.ConservativeVerdicts`
(`CaseTyped.GeneratedLift`), under its old name. -/
def ConservativeVerdicts (S : SortSignature) : Prop :=
  CaseTyped.ConservativeVerdicts S

/-- **`≃_c` is unchanged on the generated fragment** (support, the statement's shape; ledger G3.IC).
The base's `CaseTyped.ConservativeEquivC` (`CaseTyped.GeneratedLift`), under its old name. -/
def ConservativeEquivC (S : SortSignature) : Prop :=
  CaseTyped.ConservativeEquivC S

/-- **The members of `⊢ A^⊥, B` and the case-defined arrows are unchanged on the generated
fragment** (support, the statement's shape; ledger G3.PM), at every assignment of generated types
and R00 atoms. Composition is unchanged by definition: `CompositeExecution` does not mention the
signature. The base's `CaseTyped.ConservativeArrows` (`CaseTyped.GeneratedLift`), under its old
name. -/
def ConservativeArrows (S : SortSignature) : Prop :=
  CaseTyped.ConservativeArrows S

/-- **Conservativity, the verdicts** (target, proved in `CaseTyped.Naturals.Conservativity`:
`conservativeVerdicts_holds`; ledger G3.IC; IF report §1.11, ll. 423–426: "With
sorted constructors, a typed constellation at finite-type or R00 sites contains no N- or
L2-position … So verdicts and ≃_c on the finite types are unchanged"; IK report §1.9, ll. 443–444;
VIF report §1.8, ll. 241–244; VIK report l. 40 and ll. 230–231): adding N, or lists over 2, to the
signature leaves every pair verdict at a location of generated types and R00 sites as it was. The
plan's first target of an extension (§3: "Each starts with its conservativity theorem on the overlap
with the base"). Both sides are R_c⁺, with the same constellations and the same test carriers:
unlike conservativity over R00 (plan §1.2 (f)), no fragment of the payloads needs naming. -/
def conservativeVerdicts : Prop :=
  ConservativeVerdicts natSignature ∧ ConservativeVerdicts listTwoSignature

/-- **Conservativity, `≃_c`** (target, proved in `CaseTyped.Naturals.Conservativity`:
`conservativeEquivC_holds`; ledger G3.IC; IF report l. 106 and ll. 425–426; IK report
l. 112, "On finite types, verdicts and ≃_c are unchanged"): stated apart from the verdicts, as the
review of #477 asks of conservativity claims ("Equality of whole orthogonals or of contextual
equivalences is a separate claim"). -/
def conservativeEquivC : Prop :=
  ConservativeEquivC natSignature ∧ ConservativeEquivC listTwoSignature

/-- **Conservativity, the arrows** (target, proved in `CaseTyped.Naturals.Conservativity`:
`conservativeArrows_holds`; ledger G3.PM; IK report §1.9, l. 445: "M_c^gen is the
full subcategory of M_c^N on the finite types, with the same hom-sets, ≃_c and composition. So
M_c^gen ≃ FinSet_{≠∅} is unchanged"; IF report l. 426; VIK report l. 40): the members of `⊢ A^⊥, B`
and the case-defined arrows between generated types are the same in both signatures. With
`conservativeEquivC`, and composition, which no signature enters, `M_c^gen` is the full subcategory
of `M_c^N` on the finite types. -/
def conservativeArrows : Prop :=
  ConservativeArrows natSignature ∧ ConservativeArrows listTwoSignature

/-! ## Item 1: the base theorems at N, by instance

The base states these targets at the generated types (`genSignature`). Each is restated here over a
signature `S` (`…At S`), with its base statement the instance at `genSignature`, by `rfl`
(`…_eq_…At`), and the N-target the instance at `natSignature`. The base's targets stated for every
signature hold at N by instance with no restatement: `lemmaB`, `negativeTestRejection`, `exactness`
(with `finiteCtors_nat` and `basesInhabited_nat`), `dEqualsDc`, `polarGalois`, `pshSymm`,
`b18TestFamilies` and `arrowSequentTests` (with `basesInhabited_nat`). -/

/-- **IC2's statement over a signature** (support; ledger G3.IC): `copoints` with `S` for
`genSignature`. -/
def copointsAt (S : SortSignature) : Prop :=
  ∀ (τ : CaseSort S.Base) (o : StableSite) (T : RawConstellation signature),
    (coPoints τ o T ↔ TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
          DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G))) ∧
    (coPoints τ o T → EquivC (Location.single o τ) T (emptyConstellation signature) ∨
      EquivC (Location.single o τ) T (discardStar o))

/-- (support; ledger G3.IC) `copoints` is `copointsAt` at the generated types. -/
theorem copoints_eq_copointsAt : copoints = copointsAt genSignature := rfl

/-- **IC2 at N, the co-points** (target, proved in `CaseTyped.Naturals.InternalCompletenessAt`:
`copointsNat_holds`; ledger G3.IC; IK report §1.0, l. 137, at every type of
`M_c^N`: "The co-points are ∅, the total consumers and the exhaustive disjoint splits. A blank star
is impossible, because every guard has a closed instance"; IF report l. 82–83 and §1.2, ll.
152–154, at N: "∅ and the exhaustive splits D_m … Up to ≃_c there are two: ∅ and ε"; VIF report
l. 36): at every type of `M_c^N`, the co-points are `∅` and the nonempty exhaustive disjoint
families of consumers, up to pads, and each is `≃_c` to `∅` or to `ε`. The second clause at types
other than N is the base's argument, VH's η-ref, which holds at infinite sorts (VIK report l. 106:
"Step 4 grounds ψ(π) using Z2 only"). -/
def copointsNat : Prop := copointsAt natSignature

/-- **IC3's statement over a signature** (support; ledger G3.IC): `typeMembers` with `S`. -/
def typeMembersAt (S : SortSignature) : Prop :=
  ∀ (τ : CaseSort S.Base) (o : StableSite) (Φ : RawConstellation signature),
    caseType τ o Φ ↔ UniverseOne (Location.single o τ) Φ ∧
      ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t)

/-- (support; ledger G3.IC) `typeMembers` is `typeMembersAt` at the generated types. -/
theorem typeMembers_eq_typeMembersAt : typeMembers = typeMembersAt genSignature := rfl

/-- **IC1 and G1 at N, the members of a type** (target, proved in
`CaseTyped.Naturals.InternalCompletenessAt`: `typeMembersNat_holds`; ledger G3.IC; IK report §1.0,
l. 138, at
every type of `M_c^N`: "Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}"; IF report ll. 79–80 and l. 149, at N:
"Bas_N^⊥⊥ = T_N, with the generic and partial points. Every member of every non-empty X^⊥⊥ is a
single-star point"; IF report l. 382, at N × N, "with the correlated points"; VIF report l. 35):
the members of `⟦τ⟧` at every type of `M_c^N` are its points `[−o(t)]`, `t ∈ T_τ`, up to pads. -/
def typeMembersNat : Prop := typeMembersAt natSignature

/-- **IF's IC5, Terui's form, at every type of `M_c^N`** (target, proved in
`CaseTyped.Naturals.ClosedPoints`: `teruiClosedPoints_holds`; ledger G3.IC; IF report ll. 97–98
and §1.9, ll. 402–403: "For every set X of numerals, finite or infinite, ClosedPts(X^⊥⊥) = X …
More generally, ClosedPts(X^⊥⊥) = ClosedPts(X), up to ≃_c, for every set of points of every sort,
N × N included. Closed terms are linear, so the complement of {c} is realisable"; VIF report l. 37
and l. 214): a closed value is in `X^⊥⊥` iff some point of `X` has it as its only instance. "Up to
`≃_c`" is read by instance sets, the equality of points (IC4): `inl(x : 1)` is the closed point
`inl ⋆`. -/
def teruiClosedPoints : Prop :=
  ∀ (τ : CaseSort natSignature.Base) (o : StableSite)
    (X : SortCtx natSignature → Term signature → Prop),
    (∀ Γ x, X Γ x → InT natSignature Γ τ x) →
    ∀ (Γ : SortCtx natSignature) (v : Term signature), IsValue natSignature τ v →
      (pointClosure natSignature τ o X Γ v ↔
        ∃ Γ' x, X Γ' x ∧ ∀ w, InstanceSet natSignature Γ' x w ↔ w = v)

/-- **IC6's statement over a signature** (support; ledger G3.IC): `memberIffExhaustive` with `S`. -/
def memberIffExhaustiveAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f, RcAdmissible κ (arrowPlacement a b) f →
      (arrowSequent κ a b f ↔ ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f)

/-- (support; ledger G3.IC) `memberIffExhaustive` is `memberIffExhaustiveAt` at the generated
types. -/
theorem memberIffExhaustive_eq_memberIffExhaustiveAt :
    memberIffExhaustive = memberIffExhaustiveAt genSignature := rfl

/-- **IK's A1, member iff exhaustive, at N** (target, proved in
`CaseTyped.Naturals.InternalCompletenessAt`: `memberIffExhaustiveNat_holds`; ledger G3.IC; IK report
l. 44 and §1.1,
ll. 146–161: "For all types A and B of M_c^N, an admissible arrow is a member of ⊢ A^⊥, B iff it
is exhaustive … No step uses the size of V_A or V_B"; VIK report l. 23; IF report l. 386 at
N × N): IC6 at every pair of types of `M_c^N`. -/
def memberIffExhaustiveNat : Prop := memberIffExhaustiveAt natSignature

/-- **D1-a's statement over a signature** (support; ledger G3.PM): `arrowMembersRcShaped` with
`S`. -/
def arrowMembersRcShapedAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f, arrowSequent κ a b f →
      RcShaped κ (arrowPlacement a b) f ∧ ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f

/-- (support; ledger G3.PM) `arrowMembersRcShaped` is `arrowMembersRcShapedAt` at the generated
types. -/
theorem arrowMembersRcShaped_eq_arrowMembersRcShapedAt :
    arrowMembersRcShaped = arrowMembersRcShapedAt genSignature := rfl

/-- **DT's D1-a at N** (target, proved in `CaseTyped.Naturals.Members`:
`arrowMembersRcShapedNat_holds`; ledger G3.PM; IK report §1.3, ll. 221–222: "Where finiteness does
not enter: D1-a uses closed points against ∅ and ε"; VIK report §1.4, l. 138, "None uses the size of
a sort"): every member of `⊢ A^⊥, B` between types of `M_c^N` is R_c-shaped and exhaustive. -/
def arrowMembersRcShapedNat : Prop := arrowMembersRcShapedAt natSignature

/-- **D1-b's statement over a signature** (support; ledger G3.PM): `equivCIffRel` with `S`. -/
def equivCIffRelAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    κ a = some A → κ b = some B → ∀ f g, RcShaped κ (arrowPlacement a b) f →
      RcShaped κ (arrowPlacement a b) g → (∃ k, (f k).isSome) → (∃ k, (g k).isSome) →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)

/-- (support; ledger G3.PM) `equivCIffRel` is `equivCIffRelAt` at the generated types. -/
theorem equivCIffRel_eq_equivCIffRelAt : equivCIffRel = equivCIffRelAt genSignature := rfl

/-- **DT's D1-b at N** (target, proved in `CaseTyped.Naturals.Instances`: `equivCIffRelNat_holds`;
ledger G3.PM; IK report §1.3, ll. 223–227: "D1-b and D1-d. DT's normal form holds as stated …
Lemma 0 is A_N(ii)"; VIK report l. 27 and l. 138): on non-empty R_c-shaped candidates between types
of `M_c^N`, `≃_c` is equality of the relations. On the R_c-admissible arrows it is IK's Result S
(`separationNat`). -/
def equivCIffRelNat : Prop := equivCIffRelAt natSignature

/-- **D-4's statement over a signature** (support; ledger G3.PM): `copyLaw` with `S`. -/
def copyLawAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂) ↔
        ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') ∧
      ((∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
          EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0))) ↔
        ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f)

/-- (support; ledger G3.PM) `copyLaw` is `copyLawAt` at the generated types. -/
theorem copyLaw_eq_copyLawAt : copyLaw = copyLawAt genSignature := rfl

/-- **DT's copy and discard laws at N** (target, proved in `CaseTyped.Naturals.Instances`:
`copyLawNat_holds`; ledger G3.PM; IK report l. 57–62 and §1.3, ll. 217–219: "DT's D4 equivalences
hold up to ≃_c … D2 and D3: fibre sizes are ∏|V|, now possibly ℵ₀, and the one-value sorts are
still the products of 1"; VIK report l. 27 and ll. 142–146): at
types of `M_c^N`, copy holds up to `≃_c` iff every fibre of `R_f` has at most one element, and
discard iff `f` is exhaustive. -/
def copyLawNat : Prop := copyLawAt natSignature

/-- **The copy law's non-vacuity over a signature** (support; ledger G3.PM): `copyLawExecutions`
with `S`. -/
def copyLawExecutionsAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∃ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
          ∀ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              ((Location.single (leafSite 3 .left) B).union
                (Location.single (leafSite 3 .right) B))) E₁) ∧
      ((∃ E₂, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂) ∧
          ∀ E₂, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              ((Location.single (leafSite 3 .left) B).union
                (Location.single (leafSite 3 .right) B))) E₂) ∧
      ((∃ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E) ∧
          ∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
            MemberUniverse (Location.single (rootSite 0) A) E)

/-- (support; ledger G3.PM) `copyLawExecutions` is `copyLawExecutionsAt` at the generated types. -/
theorem copyLawExecutions_eq_copyLawExecutionsAt :
    copyLawExecutions = copyLawExecutionsAt genSignature := rfl

/-- **The copy law's executions at N exist and lie in the universe** (target, proved in
`CaseTyped.Naturals.Instances`: `copyLawExecutionsNat_holds`; ledger G3.PM; the
review of #474's rule that a law over executions comes with their existence, as `copyLawExecutions`
for `copyLaw`; IK report §1.3, ll. 246–248, the executed copies at N): `copyLawNat` cannot hold by
vacuity. -/
def copyLawExecutionsNat : Prop := copyLawExecutionsAt natSignature

/-- **D-3's non-vacuity over a signature** (support; ledger G3.PM): `compositionExecutions` with
`S`. -/
def compositionExecutionsAt (S : SortSignature) : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁) ∧
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
        ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
      ∀ E, CompositeExecution b f g E → MemberUniverse (arrowLocation κ a c) E

/-- (support; ledger G3.PM) `compositionExecutions` is `compositionExecutionsAt` at the generated
types. -/
theorem compositionExecutions_eq_compositionExecutionsAt :
    compositionExecutions = compositionExecutionsAt genSignature := rfl

/-- **Composites of arrows of `M_c^N` exist and lie in the universe** (target, proved in
`CaseTyped.Naturals.Composition`: `compositionExecutionsNat_holds`; ledger G3.PM; IK report §1.4,
ll. 266–270; VIK report l. 191 and §1.5): the non-vacuity of the laws below. -/
def compositionExecutionsNat : Prop := compositionExecutionsAt natSignature

/-- **Lemma A's statement over a signature** (support; ledger G3.PM): `compositionLemmaA` with `S`.
-/
def compositionLemmaAAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∀ E,
        WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
          IsExecution DualD (fun _ => False)
            (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E) ∧
      ∀ E, CompositeExecution b f g E → CaseArrow κ a c E ∧
        ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
            ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z

/-- (support; ledger G3.PM) `compositionLemmaA` is `compositionLemmaAAt` at the generated types. -/
theorem compositionLemmaA_eq_compositionLemmaAAt :
    compositionLemmaA = compositionLemmaAAt genSignature := rfl

/-- **IK's A4, Lemma A at N** (target, proved in `CaseTyped.Naturals.Composition`:
`compositionLemmaANat_holds`; ledger G3.PM; IK report §1.4, ll. 266–270: "For arrows f
and g of M_c^N, the executed wired cut g∘f is an arrow: typed, by A_N(iii); determinate, with
non-unifiable guards …; exhaustive, and it computes ḡ∘f̄; nothing is frozen"; VIK report l. 190;
IK's K1, l. 286): composition by execution keeps the arrows of `M_c^N`, and computes the composite
function. With `separationNat` (faithful) this is the functor of IK's K2 (`pmAdequacy`). -/
def compositionLemmaANat : Prop := compositionLemmaAAt natSignature

/-- **Congruence's statement over a signature** (support; ledger G3.PM): `compositionCongr` with
`S`. -/
def compositionCongrAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f f' g g', CaseArrow κ a b f → CaseArrow κ a b f' → CaseArrow κ b c g →
      CaseArrow κ b c g' → EquivC (arrowLocation κ a b) f f' →
      EquivC (arrowLocation κ b c) g g' →
      ∀ E E', CompositeExecution b f g E → CompositeExecution b f' g' E' →
        EquivC (arrowLocation κ a c) E E'

/-- (support; ledger G3.PM) `compositionCongr` is `compositionCongrAt` at the generated types. -/
theorem compositionCongr_eq_compositionCongrAt :
    compositionCongr = compositionCongrAt genSignature := rfl

/-- **`≃_c` is a congruence for composition at N** (target, proved in
`CaseTyped.Naturals.Composition`: `compositionCongrNat_holds`; ledger G3.PM; IK report l. 272:
"Congruence: f ≃_c f′ ⟹ f̄ = f̄′ ⟹ (g∘f)‾ = (g∘f′)‾ ⟹ g∘f ≃_c g∘f′, by S both times"). -/
def compositionCongrNat : Prop := compositionCongrAt natSignature

/-- **The unit laws' statement over a signature** (support; ledger G3.PM): `compositionUnits` with
`S`. -/
def compositionUnitsAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (A B : CaseSort S.Base), κ a = some A → κ b = some B →
    ∀ ι : RawConstellation signature,
      ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]] →
      CaseArrow κ a a ι ∧ ∀ f, CaseArrow κ a b f →
        (∀ E, CompositeExecution a ι f E → EquivC (arrowLocation κ a b) E f) ∧
        ∀ E, CompositeExecution b f ι E → EquivC (arrowLocation κ a b) E f

/-- (support; ledger G3.PM) `compositionUnits` is `compositionUnitsAt` at the generated types. -/
theorem compositionUnits_eq_compositionUnitsAt :
    compositionUnits = compositionUnitsAt genSignature := rfl

/-- **The identity is a unit at N** (target, proved in `CaseTyped.Naturals.Composition`:
`compositionUnitsNat_holds`; ledger G3.PM; IK report l. 271: "Laws: associativity
and units, with the single-star identity, hold up to ~ps"; only `≃_c` is claimed here). -/
def compositionUnitsNat : Prop := compositionUnitsAt natSignature

/-- **Associativity's statement over a signature** (support; ledger G3.PM): `compositionAssoc` with
`S`. -/
def compositionAssocAt (S : SortSignature) : Prop :=
  ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c d : Nat)
    (A B C D : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some D → ∀ f g h, CaseArrow κ a b f → CaseArrow κ b c g → CaseArrow κ c d h →
      ∀ E₁ E₂ E₃ E₄, CompositeExecution b f g E₁ → CompositeExecution c E₁ h E₂ →
        CompositeExecution c g h E₃ → CompositeExecution b f E₃ E₄ →
        EquivC (arrowLocation κ a d) E₂ E₄

/-- (support; ledger G3.PM) `compositionAssoc` is `compositionAssocAt` at the generated types. -/
theorem compositionAssoc_eq_compositionAssocAt :
    compositionAssoc = compositionAssocAt genSignature := rfl

/-- **Composition is associative at N** (target, proved in `CaseTyped.Naturals.Composition`:
`compositionAssocNat_holds`; ledger G3.PM; IK report l. 271; only `≃_c` is claimed, not `~ps`): with
`compositionUnitsNat`, IK's K1, "M_c^N is a category" (IK report l. 286). The laws are proved, on
representatives; the category is bundled from them, under `HMGU`, in `CaseTyped.Naturals.Category`
(the target `natArrowCategory` of `CaseTyped.Naturals.CategoryTargets`). -/
def compositionAssocNat : Prop := compositionAssocAt natSignature

/-! ## Item 2: exactness at N, N + N, 1 + N, 2 × N and lists over 2, and its failure at N × N -/

/-- **Theorem 2's formula holds at N, N + N, 1 + N, 2 × N and every finite type** (target, proved
in `CaseTyped.Naturals.ExactSorts`: `exactNaturalSorts_holds`; ledger
G3.exact; IF report §1.3, l. 191: "Exact: N, N + N, 1 + N, 2 × N, L2, and every finite sort"; IF
report ll. 157–166, Theorem 2_N; VIF report ll. 13–16 and l. 86; IF record 7238256438 §2): at
every site, for every set of points, finite or infinite, `X^⊥⊥` is given by instance sets. By the
base's `exactness` (proved), each case is condition (iii): no term of the type repeats a variable
of an infinite sort. -/
def exactNaturalSorts : Prop :=
  ∀ o : StableSite,
    theorem2Formula natSignature sortNat o ∧
      theorem2Formula natSignature (.sum sortNat sortNat) o ∧
      theorem2Formula natSignature (.sum .one sortNat) o ∧
      theorem2Formula natSignature (.prod sortTwo sortNat) o ∧
      ∀ τ : CaseSort natSignature.Base, FiniteSort natSignature τ → theorem2Formula natSignature τ o

/-- **Theorem 2's formula holds at lists over 2** (target, proved in
`CaseTyped.Naturals.ExactSorts`: `exactListsOverTwo_holds`; ledger G3.exact; IF report l. 191 and
§1.7, l. 330: "It is exact: each term has one L2-position, and only variables of sort 2 are
shared"; VIF report l. 86 and l. 238). -/
def exactListsOverTwo : Prop := ∀ o : StableSite, theorem2Formula listTwoSignature sortList o

/-- **Theorem 2's formula fails at N × N** (target, proved in `CaseTyped.Naturals.Exactness`:
`notExactNatPair_holds`; ledger G3.exact; IF report §1.3, l. 192: "Not
exact: N × N (pair(x, x))"; §1.8 (a), ll. 357–361, SC's counterexample; VIF report l. 31 and ll.
184–186; IF record §2): at every site there is a set of points of `N × N` whose biorthogonal is not
given by instance sets. SC's set is the fixture `Fixtures.fixtureDiagonalInClosure`. -/
def notExactNatPair : Prop :=
  ∀ o : StableSite, ¬ theorem2Formula natSignature (.prod sortNat sortNat) o

/-! ## Item 3: the split lemma, Lemma L and Result S -/

/-- **The split lemma** (target, proved in `CaseTyped.Naturals.SplitLemma`: `splitLemma_holds`;
ledger G3.PM; IK report §1.2, ll. 174–177, Lemma N1: "A finite set
of pairwise non-unifiable terms of T_N covers ℕ iff it is split_k = {sⁱ(0) : i < k} ∪ {s^k(y)}";
IF report l. 142, Lemma R_N: "A split is exhaustive iff it is some D_m"; VIK report l. 24 and
l. 128): a well-sorted family of pairwise non-unifiable guards of `N` is exhaustive iff it is, up
to order, the numerals below some `k` and one tail `s^k(y)`. -/
def splitLemma : Prop :=
  ∀ G : GuardFamily natSignature, WellSortedFamily natSignature sortNat G →
    DisjointFamily natSignature G →
    (ExhaustiveFamily natSignature sortNat G ↔
      ∃ k y, (G.map Prod.snd).Perm ((List.range k).map numeral ++ [succIter k (.var y)]))

/-- **The realisable sets of N** (target, proved in `CaseTyped.Naturals.SplitLemma`:
`realisableNat_holds`; ledger G3.IC; IF report l. 142, Lemma R_N: "The
realisable subsets of ℕ are exactly the non-empty finite and cofinite sets"; IF record 7238256438,
l. 11; VIF report l. 36): a set of values of `N` is `⟦G⟧` for a nonempty disjoint family of guards
iff it is nonempty and finite or cofinite. Its (⇐) needs excluded middle (`em_of_realisableNat`);
for a set whose numerals are decided it needs none (`realisable_nat_iff_decidable`). -/
def realisableNat : Prop :=
  ∀ Y : Term signature → Prop, Realisable natSignature sortNat Y ↔
    (∀ v, Y v → IsValue natSignature sortNat v) ∧ (∃ v, Y v) ∧
      ((∃ m, ∀ n, Y (numeral n) → n < m) ∨ ∃ m, ∀ n, m ≤ n → Y (numeral n))

/-- **Lemma L, linearisation** (target, proved in `CaseTyped.Naturals.Linearisation`:
`linearisation_holds`; ledger G3.PM; IK report §1.5, ll. 288–295: "In a finite
exhaustive family of pairwise non-unifiable patterns of τ, no pattern repeats a variable of infinite
sort"; VIK report l. 19 and §1.1, ll. 53–69, all five steps; IF report l. 193, "IK's Lemma L is a
corollary" of the exactness theorem): at every type of `M_c^N`. -/
def linearisation : Prop :=
  ∀ (τ : CaseSort natSignature.Base) (G : GuardFamily natSignature),
    WellSortedFamily natSignature τ G → DisjointFamily natSignature G →
    ExhaustiveFamily natSignature τ G → ∀ g ∈ G, ¬ RepeatsInfiniteVar natSignature g.1 g.2

/-- **Result S, separation at N** (target, proved in `CaseTyped.Naturals.Instances`:
`separationNat_holds`; ledger G3.PM; IK report §1.2, ll. 179–190: "For
determinate admissible f and g, possibly partial: f ≃_c g iff f̄ = ḡ as partial functions", with
TFb's probes for (⇒) and, for (⇐), η-refinement to common guards, expansion of the non-`N`
variables and the term lemma; VIK report l. 21 and §1.2, ll. 97–116): on R_c-admissible arrows
between types of `M_c^N`, exhaustive or not, `≃_c` is equality of the computed functions. It is
`equivCIffRelNat` on the admissible arrows, which is how it is proved; IK's proof is a different
route, through the term lemma (`termLemma`), which that proof does not use. -/
def separationNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B → ∀ f g, RcAdmissible κ (arrowPlacement a b) f →
      RcAdmissible κ (arrowPlacement a b) g →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)

/-- **The term lemma** (target, proved in `CaseTyped.Naturals.Linearisation`: `termLemma_holds`;
ledger G3.PM; IK report l. 188: "terms over N-sorted variables that
agree on every closed instance are equal. At N positions, s^a(x) and s^b(y) are separated by some
instance"; VIK report l. 104): two terms of one type, all of whose variables have sort `N`, with
the same closed instances under every closed sorted substitution, are equal. Result S and the
uniqueness of the canonical grid form rest on it. -/
def termLemma : Prop :=
  ∀ (Γ : SortCtx natSignature) (τ : CaseSort natSignature.Base) (t t' : Term signature),
    InT natSignature Γ τ t → InT natSignature Γ τ t' →
    (∀ x, t.HasVar x ∨ t'.HasVar x → Γ x = some sortNat) →
    (∀ σ, ClosedSorted natSignature Γ σ → Term.subst σ t = Term.subst σ t') → t = t'

/-! ## Semantic determinacy at N (the review of #506, its P1) -/

/-- **Semantic determinacy at N: a functional, exhaustive, R_c-shaped arrow is `≃_c` to a
case-defined arrow with its relation** (target, proved in `CaseTyped.Naturals.Normalisation`:
`semanticDeterminacyNat_holds`; ledger G3.PM; the review of #506,
issuecomment-7339544419, its P1: "explicitly state semantic determinacy normalization at N
(functional exhaustive RcShaped → freshNormal CaseArrow, same relation and EquivC). This is
essential for the no-member parity target, not just PM exclusion"; DT report §1.10, l. 324: "The
admissible partner: f° = f with every one-value fresh variable replaced by its value", and l. 327,
"Then R_{f°} = R_f, so f ≃_c f° by D1-b"; IK report §1.3, ll. 216–229, A3, "DT's D4 equivalences
hold up to ≃_c … the one-value sorts are still the products of 1"; VIK report l. 27 and l. 138):
between types of `M_c^N`, every R_c-shaped `f : A → B` that is exhaustive at its input and whose
relation `R_f` has fibres of at most one element is `≃_c` to a case-defined arrow `g` with
`R_g = R_f`.

*The witness* is DT's admissible partner `f°`: in each star, the fresh output variables of a
one-value type, the products of `1` (`N` having infinitely many values), replaced by their values.
At the generated types the base constructs it, `freshNormal` in `CaseTyped.FreshNormalisation`, and
proves this statement there (`equivC_caseArrow_iff`, its (⇐): `f°` R_c-admissible under the
fresh-variable criterion, with the relation of `f`, so exhaustive and a member by IC6, and
`≃_c` to `f` by D1-b). At N it is `CaseTyped.Naturals.Normalisation`'s `freshNormalNat`: the base's
normalisation over a sort signature (`freshNormalAt`) with N's sort oracle, its explicit
singleton-sort classifier (`1` and the products of singleton types; `N` itself is none) and its
filler.

*Why the arrow is quantified, not named* (a reading choice, which the review of #509 keeps, its
item 6 (i): "Keep semanticDeterminacyNat existential in Targets, with a named normalization in the
proof layer"). When this target was stated, the base's `freshNormal` took its output type in
`genSignature` (its one-value decision `unitLike` and its fill read the generated types through
their sort oracle), so it did not apply to a type with `N`; it is now proved over a sort signature,
but `Targets` imports no proof module. The statement keeps what the review asks of `f°`: a
case-defined arrow, the same relation, and `≃_c`. Its proof exhibits `f°` at N
(`caseArrow_freshNormalNat`).

*Its uses.* `parityNoMember`: a member of `⊢ N^⊥, 2` with parity's relation would be R_c-shaped
and exhaustive (D1-a at N, `arrowMembersRcShapedNat`), with a functional relation, so `≃_c` to a
case-defined arrow with parity's relation, which A2 (`arrowsOutOfNat`) refutes, its relation being
eventually constant; and `pmAdequacy`, whose image clause then covers the functional members. -/
def semanticDeterminacyNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B → ∀ f, RcShaped κ (arrowPlacement a b) f →
      ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) A f →
      (∀ x y y', ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') →
      ∃ g, CaseArrow κ a b g ∧
        (∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y ↔
          ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y) ∧
        EquivC (arrowLocation κ a b) f g

/-! ## Item 4: `M_c^N ≅ PM` -/

/-- **`R` is a function of `PM(A, B)`** (support; ledger G3.PM; IK report l. 79: "PM(A, B) is the
set of functions V_A → V_B given by a finite partition of V_A into instance sets of linear patterns,
with output terms over each pattern's variables"): finitely many cells, each a linear pattern of `A`
with an output term of `B` over its variables, the patterns pairwise non-unifiable and covering
`V_A`; `R` relates each instance of a pattern to the same instance of its output. -/
def IsPMFunction (A B : CaseSort natSignature.Base) (R : Term signature → Term signature → Prop) :
    Prop :=
  ∃ cells : List (SortCtx natSignature × Term signature × Term signature),
    (∀ c ∈ cells, InT natSignature c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT natSignature c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧
    DisjointFamily natSignature (cells.map fun c => (c.1, c.2.1)) ∧
    ExhaustiveFamily natSignature A (cells.map fun c => (c.1, c.2.1)) ∧
    ∀ x y, R x y ↔ ∃ c ∈ cells, ∃ σ, ClosedSorted natSignature c.1 σ ∧
      Term.subst σ c.2.1 = x ∧ Term.subst σ c.2.2 = y

/-- **K2, `M_c^N ≅ PM`** (target, the image and the objects, proved in `CaseTyped.Naturals.PM`:
`pmAdequacy_holds`; ledger G3.PM; IK report l. 78 and §1.5,
ll. 299–304: "Φ : M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is: a functor, by A4; faithful, by S; injective
on objects: V_τ determines τ. Its image is PM. Image ⊆ PM is Lemma L. PM ⊆ image holds because a PM
presentation is admissible and exhaustive, hence a member (A1). So M_c^N ≅ PM"; VIK report l. 18,
"confirmed", and ll. 89–95; IK record 7238107856 §1):
- *injective on objects*: two types of `M_c^N` with the same values are equal;
- *image ⊆ PM*: the relation of every case-defined arrow `A → B` is a function of `PM(A, B)`;
- *PM ⊆ image*: every function of `PM(A, B)` is the relation of a case-defined arrow.
With `separationNat` (faithful) and `compositionLemmaANat` (the functor), this is IK's isomorphism
of categories; on the bundled category it is the comparison `natArrowCategoryComparison`
(`CaseTyped.Naturals.CategoryTargets`). -/
def pmAdequacy : Prop :=
  (∀ τ τ' : CaseSort natSignature.Base,
      (∀ v, IsValue natSignature τ v ↔ IsValue natSignature τ' v) → τ = τ') ∧
    ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat)
      (A B : CaseSort natSignature.Base), κ a = some A → κ b = some B →
      (∀ f, CaseArrow κ a b f →
        IsPMFunction A B
          (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f)) ∧
      ∀ R, IsPMFunction A B R → ∃ f, CaseArrow κ a b f ∧
        ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔ R x y

/-- **IK's A2, the arrows out of N** (target, proved in `CaseTyped.Naturals.UnaryArrows`:
`arrowsOutOfNat_holds`; ledger G3.PM; IK report §1.2, ll. 192–199: "(a) Every
arrow is ~ps [sⁱ(0) ↦ b_i (i < k)] ⊎ [s^k(x) ↦ t(x)], with b_i ∈ V_B and vars(t) ⊆ {x}. This
follows from N1, determinacy and typing"; IK record §1, "a head of k constants followed by one tail
s^k(x) ↦ t(x)"; VIK report l. 24, "N1 and A2 … confirmed"): every case-defined arrow `N → B`
computes `k` constants followed by one tail `k + n ↦ t(n)`, `t` a term of `B` over one variable of
sort `N`. Stated on the relation, not up to `~ps`: a member may carry pads in its arrow stars, which
`~ps` counts (see the reading choices). B4's J1.6 and the hom-sets `M(N, F)` (eventually constant)
and `M(N, N)` (eventually constant or a translation) follow. -/
def arrowsOutOfNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (B : CaseSort natSignature.Base),
    κ a = some sortNat → κ b = some B → ∀ f, CaseArrow κ a b f →
      ∃ (k : Nat) (heads : Nat → Term signature) (Γ : SortCtx natSignature) (t : Term signature),
        (∀ i, i < k → IsValue natSignature B (heads i)) ∧ Γ 0 = some sortNat ∧
        InT natSignature Γ B t ∧ (∀ x, t.HasVar x → x = 0) ∧
        ∀ x z, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x z ↔
          (∃ i, i < k ∧ x = numeral i ∧ z = heads i) ∨
            ∃ n, x = numeral (k + n) ∧ z = Term.subst (fun _ => numeral n) t

/-! ## Item 5: Kleene's closed form -/

/-- **`v` lies in `U_X`**, the union of the instance sets of `X`'s points (support; ledger
G3.Kleene; IF report l. 19: "U_X := ⋃_{x∈X} ⟦x⟧"). -/
def CoversValue (S : SortSignature) (X : SortCtx S → Term signature → Prop) (v : Term signature) :
    Prop :=
  ∃ Γ x, X Γ x ∧ InstanceSet S Γ x v

/-- **φ's formula** (target; ledger G3.Kleene; IF report ll. 201–205: "For every W ⊆ T_N:
({z} ∪ s(W))^⊥⊥ = {z} ∪ s(W^⊥⊥) ∪ (Var iff U_W = ℕ)", by Theorem 2_N; IF report l. 30; VIF report
§1.2, ll. 91–94, confirmed): `φ(W)` holds `z`, the successors of `W^⊥⊥`, and the generic point
exactly when `W`'s instance sets cover every number. -/
def phiFormula : Prop :=
  ∀ (o : StableSite) (W : SortCtx natSignature → Term signature → Prop),
    (∀ Γ w, W Γ w → InT natSignature Γ sortNat w) →
    ∀ Γ t, InT natSignature Γ sortNat t →
      (phi o W Γ t ↔ t = zeroTerm ∨
        (∃ t', t = succTerm t' ∧ pointClosure natSignature sortNat o W Γ t') ∨
        ((∃ y, t = .var y) ∧ ∀ n, CoversValue natSignature W (numeral n)))

/-- **φ preserves non-empty joins** (target; ledger G3.Kleene; IF report l. 34 and l. 209: "φ(⊔D) =
⊔φ(D) for every non-empty family D in 𝔅_N", Pavaux's Prop 25 analogue; VIF report ll. 96–99, which
notes that it fails for the empty family): the join in `𝔅_N` is the closure of the union. -/
def phiContinuous : Prop :=
  ∀ (o : StableSite) (D : (SortCtx natSignature → Term signature → Prop) → Prop),
    (∃ X, D X) → (∀ X, D X → IsPointBehaviour natSignature sortNat o X) →
    ∀ Γ t, phi o (pointClosure natSignature sortNat o (fun Γ' w => ∃ X, D X ∧ X Γ' w)) Γ t ↔
      pointClosure natSignature sortNat o (fun Γ' w => ∃ X, D X ∧ phi o X Γ' w) Γ t

/-- **φ is TFa's sum `1 + X`, transported along `fold`** (target; ledger G3.Kleene; IF report l. 29
and ll. 196–198: "fold … maps instance sets to instance sets, and realisable sets onto realisable
sets … So fold transports point behaviours: φ(X) = fold((inl T_1 ∪ inr X)^⊥⊥), up to ≃_c"; VIF
report l. 95): a point of `N` is in `φ(X)` iff its instance set is the image under `fold` of the
instance set of a member of `(inl T_1 ∪ inr X)^⊥⊥` at `{o : 1 + N}`. "Up to `≃_c`" is read by
instance sets, the equality of points (IC4). -/
def phiFoldTransport : Prop :=
  ∀ (o : StableSite) (X : SortCtx natSignature → Term signature → Prop),
    (∀ Γ t, X Γ t → InT natSignature Γ sortNat t) →
    ∀ Γ t, InT natSignature Γ sortNat t →
      (phi o X Γ t ↔ ∃ Γ' u, pointClosure natSignature (.sum .one sortNat) o (inlOrInr X) Γ' u ∧
        ∀ v, InstanceSet natSignature Γ t v ↔ ∃ c, InstanceSet natSignature Γ' u c ∧ FoldsTo c v)

/-- **Kleene's stages from `∅`** (target; ledger G3.Kleene; IF report l. 35 and l. 212, Theorem K:
"φⁿ(∅) = {sᵏ(z) : k < n}"; VIF report l. 20 and ll. 100–102, computed for n ≤ 6): the `n`-th stage
is the numerals below `n`. -/
def kleeneStages : Prop :=
  ∀ (o : StableSite) (n : Nat) (Γ : SortCtx natSignature) (t : Term signature),
    phiIter o (fun _ _ => False) n Γ t ↔ ∃ k, k < n ∧ t = numeral k

/-- **Kleene's closed form** (target; ledger G3.Kleene; IF report l. 36 and ll. 212–213, Theorem K:
"(⋃φⁿ(∅))^⊥⊥ = T_N = lfp φ. The closure adds exactly {sⁿ(y) : n ≥ 0}"; IF record §1; VIF report
l. 20; P3 synthesis 7238924693 §1): the closure of the union of the stages is all of `T_N`, and
what it adds to the numerals is exactly the partial and generic points `sⁿ(y)`. -/
def kleeneClosure : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx natSignature) (t : Term signature),
    (pointClosure natSignature sortNat o
        (fun Γ' w => ∃ n, phiIter o (fun _ _ => False) n Γ' w) Γ t ↔
        InT natSignature Γ sortNat t) ∧
      ((pointClosure natSignature sortNat o
            (fun Γ' w => ∃ n, phiIter o (fun _ _ => False) n Γ' w) Γ t ∧
          ¬ ∃ n, phiIter o (fun _ _ => False) n Γ t) ↔
        ∃ n y, Γ y = some sortNat ∧ t = succIter n (.var y))

/-- **`T_N` is φ's only pre-fixed point** (target; ledger G3.Kleene; IF report l. 37 and l. 214: "If
φ(X) ⊆ X, then Bas_N ⊆ X, so T_N ⊆ X. Hence T_N is the only pre-fixed point and the only fixed
point"; F4, l. 64, "lfp = gfp = T_N in 𝔅_N"; VIF report l. 20 and l. 100): in the lattice `𝔅_N`
of point behaviours. So `T_N` is also the only fixed point, and `lfp φ = gfp φ = T_N` there. Not in
the lattice of all behaviours at `{o}` (IF report l. 315, with VIF's repair, l. 232). -/
def kleeneUniquePrefixedPoint : Prop :=
  ∀ (o : StableSite) (X : SortCtx natSignature → Term signature → Prop),
    IsPointBehaviour natSignature sortNat o X → (∀ Γ t, phi o X Γ t → X Γ t) →
      ∀ Γ t, X Γ t ↔ InT natSignature Γ sortNat t

/-- **From the generic seed, no closure is needed** (target; ledger G3.Kleene; IF report ll. 45–48
and ll. 242–245: "{v}^⊥⊥ = {t : ⟦t⟧ = ℕ} = {v}; φⁿ({v}) = {sᵏ(z) : k < n} ∪ {sᵏ(y) : k ≤ n}, and
each iterate is exhaustive; the union is T_N, the top"; VIF report l. 23 and l. 115): `{v}` is
closed, the stages from it are explicit, and their union is already `T_N`. This is where Pavaux's
Theorem 30 holds (IF report l. 45); from `∅` it fails (`kleeneClosure`). -/
def kleeneFromGeneric : Prop :=
  ∀ o : StableSite,
    (∀ Γ t, pointClosure natSignature sortNat o genericSeed Γ t ↔ genericSeed Γ t) ∧
      (∀ n Γ t, phiIter o genericSeed n Γ t ↔ (∃ k, k < n ∧ t = numeral k) ∨
        ∃ k y, k ≤ n ∧ Γ y = some sortNat ∧ t = succIter k (.var y)) ∧
      ∀ Γ t, InT natSignature Γ sortNat t → ∃ n, phiIter o genericSeed n Γ t

/-- **The tail criterion** (target; ledger G3.Kleene; IF report l. 49 and §1.5 (c), l. 252: "For
any increasing chain (A_n) in 𝔅_N, with A = ⋃A_n: A ∈ 𝔅_N iff, for every m with ↑m ⊆ U_A and some
member's instance set inside ↑m, ↑m ⊆ U_{A_n} for some n"; VIF report l. 24 and ll. 119–122, both
directions): the exact R_c⁺ replacement of Pavaux's Theorem 30 at N. -/
def tailCriterion : Prop :=
  ∀ (o : StableSite) (A : Nat → SortCtx natSignature → Term signature → Prop),
    (∀ n, IsPointBehaviour natSignature sortNat o (A n)) → (∀ n Γ t, A n Γ t → A (n + 1) Γ t) →
    (IsPointBehaviour natSignature sortNat o (fun Γ t => ∃ n, A n Γ t) ↔
      ∀ m, (∀ k, m ≤ k → ∃ n, CoversValue natSignature (A n) (numeral k)) →
        (∃ n Γ x, A n Γ x ∧ ∀ v, InstanceSet natSignature Γ x v → ∃ k, m ≤ k ∧ v = numeral k) →
        ∃ n, ∀ k, m ≤ k → CoversValue natSignature (A n) (numeral k))

/-- **A list spine** `cons(t₁, …, cons(t_k, e))` (support; ledger G3.Kleene; IF report l. 329). -/
def spine : List (Term signature) → Term signature → Term signature
  | [], e => e
  | a :: ts, e => consTerm a (spine ts e)

/-- **The generic seed `{w}` of lists** (support; ledger G3.Kleene; IF report l. 334). -/
def listGenericSeed : SortCtx listTwoSignature → Term signature → Prop :=
  fun Γ t => ∃ w, t = .var w ∧ Γ w = some sortList

/-- **Kleene's stages for lists over 2** (target; ledger G3.Kleene; IF report l. 72 and l. 331:
"φ_Lⁿ(∅) is the closed-spine terms of length < n, correlated ones included: x:x:[] enters at
n = 3"; VIF report l. 238, every stage checked for n ≤ 3): the `n`-th stage is the spines ending in
`nil` with fewer than `n` heads, the heads any terms of `T_2`, shared variables included. -/
def listsKleeneStages : Prop :=
  ∀ (o : StableSite) (n : Nat) (Γ : SortCtx listTwoSignature) (t : Term signature),
    phiListIter o (fun _ _ => False) n Γ t ↔
      ∃ ts : List (Term signature), ts.length < n ∧
        (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧ t = spine ts nilTerm

/-- **Kleene's closed form for lists over 2** (target; ledger G3.Kleene; IF report l. 73 and
ll. 332–333: "The union is the closed-spine terms. Its closure is T_{L2}: it adds exactly the
open-ended spines"): the closure of the stages' union is `T_{L2}`, and it adds exactly the spines
ending in a variable of sort `L2`, the analogue of Pavaux's ✠-ended lists. -/
def listsKleeneClosure : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx listTwoSignature) (t : Term signature),
    (pointClosure listTwoSignature sortList o
        (fun Γ' w => ∃ n, phiListIter o (fun _ _ => False) n Γ' w) Γ t ↔
      InT listTwoSignature Γ sortList t) ∧
    ((pointClosure listTwoSignature sortList o
          (fun Γ' w => ∃ n, phiListIter o (fun _ _ => False) n Γ' w) Γ t ∧
        ¬ ∃ n, phiListIter o (fun _ _ => False) n Γ t) ↔
      ∃ (ts : List (Term signature)) (w : Nat), (∀ a ∈ ts, InT listTwoSignature Γ sortTwo a) ∧
        Γ w = some sortList ∧ t = spine ts (.var w))

/-- **For lists over 2, from the generic seed no closure is needed** (target; ledger G3.Kleene; IF
report l. 74 and l. 334: "From {w}. φ_L({w}) = {w, [], a:w, b:w, x:w}, and the union is T_{L2} with
no closure needed"; VIF report l. 238): every term of `T_{L2}` is in some stage from `{w}`. -/
def listsKleeneFromGeneric : Prop :=
  ∀ (o : StableSite) (Γ : SortCtx listTwoSignature) (t : Term signature),
    InT listTwoSignature Γ sortList t → ∃ n, phiListIter o listGenericSeed n Γ t

/-- **TFa's sum formula at N + N** (target; ledger G3.IC; IF report l. 75 and §1.7, l. 342: "TFa's
sum formula holds for all G, H ∈ 𝔅_N: (inl G ∪ inr H)^⊥⊥ = inl G ∪ inr H ∪ (Var iff U_G = U_H =
ℕ)"; VIF report l. 41 and l. 239, 30 random pairs): for point behaviours `G` and `H` of `N` at
`{o}`, the closure of their injections at `{o : N + N}` adds only the generic point, and only when
both cover every number. -/
def sumFormulaNatNat : Prop :=
  ∀ (o : StableSite) (G H : SortCtx natSignature → Term signature → Prop),
    IsPointBehaviour natSignature sortNat o G → IsPointBehaviour natSignature sortNat o H →
    ∀ Γ t, pointClosure natSignature (.sum sortNat sortNat) o
        (fun Γ' u => (∃ g, G Γ' g ∧ u = inlTerm g) ∨ ∃ h, H Γ' h ∧ u = inrTerm h) Γ t ↔
      InT natSignature Γ (.sum sortNat sortNat) t ∧
        ((∃ g, G Γ g ∧ t = inlTerm g) ∨ (∃ h, H Γ h ∧ t = inrTerm h) ∨
          ((∃ y, t = .var y) ∧ (∀ n, CoversValue natSignature G (numeral n)) ∧
            ∀ n, CoversValue natSignature H (numeral n)))

/-! ## Item 6: the structure of `M_c^N` -/

/-- **`f : A → B` and `g : B → A` are inverse case-defined arrows, up to `≃_c`** (support; ledger
G3.PM; IK report l. 337–338, the composites of `[z, s]` and `u` against the identities): both are
case-defined, and every composite `g ∘ f` and every composite `f ∘ g` is `≃_c` to the identity
`[+i(x), −o(x)]` (`CaseTyped.Fixtures.idArrow`). The targets that use it assume `HMGU`, under which
the composites exist (`compositionExecutionsNat`). -/
def IsoArrows (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat)
    (f g : RawConstellation signature) : Prop :=
  CaseArrow κ a b f ∧ CaseArrow κ b a g ∧
    (∀ E, CompositeExecution b f g E → EquivC (arrowLocation κ a a) E CaseTyped.Fixtures.idArrow) ∧
    ∀ E, CompositeExecution a g f E → EquivC (arrowLocation κ b b) E CaseTyped.Fixtures.idArrow

/-- **`[z, s] : 1 + N → N` is an isomorphism, with inverse `u`** (target; ledger G3.PM; IK report
l. 89: "[z, s] : 1 + N → N is an isomorphism. Its inverse is u = [0 ↦ inl ⋆ | s(x) ↦ inr x], and
both composites are checked by execution"; ll. 336–338; VIK report l. 31 and l. 190; IK record
7238107856 §1, "This is Lambek's condition"). -/
def foldIsIso : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a n : Nat),
    κ a = some (.sum .one sortNat) → κ n = some sortNat →
      IsoArrows κ a n (foldArrow (rootSite 0) (rootSite 1)) (unfoldArrow (rootSite 0) (rootSite 1))

/-- **`F + N ≅ N` for every finite `F`, and `N × 2 ≅ N + N`** (target; ledger G3.PM; IK report
l. 83 and l. 319: "1 + N ≅ F + N ≅ N, and N × 2 ≅ N + N"; VIK report l. 191, executed for 1 + N,
3 + N and N × 2 ≅ N + N). -/
def isomorphicNatSums : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)),
    (∀ (a n : Nat) (F : CaseSort natSignature.Base), FiniteSort natSignature F →
      κ a = some (.sum F sortNat) → κ n = some sortNat → ∃ f g, IsoArrows κ a n f g) ∧
    ∀ a b : Nat, κ a = some (.prod sortNat sortTwo) → κ b = some (.sum sortNat sortNat) →
      ∃ f g, IsoArrows κ a b f g

/-- **`N + N ≇ N` and `N × N ≇ N`** (target; ledger G3.PM; IK report l. 83 and ll. 320–321: "N + N
≇ N: an injective PM map N → N has cofinite image, and two cofinite images meet; N × N ≇ N: the
image of N has O(M) points of size ≤ M"; VIK report ll. 93–94). -/
def notIsomorphicNat : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a n : Nat), κ n = some sortNat →
    (κ a = some (.sum sortNat sortNat) → ¬ ∃ f g, IsoArrows κ a n f g) ∧
      (κ a = some (.prod sortNat sortNat) → ¬ ∃ f g, IsoArrows κ a n f g)

/-- **Products** (target, proved in `CaseTyped.Naturals.ArrowQuotientUniversalInstances`:
`arrowQuotientUniversal_productsNat`; ledger G3.PM; IK report ll. 329–334: "A × B is a product, with
π_i and
⟨f, g⟩ the joint refinement … existence by membership (A1); β by execution …; uniqueness by S"; VIK
report l. 31 and l. 183; TFb's R7, the joint refinement, as `IsJointRefinement`): at every types
`A`, `B`, `C` of `M_c^N`, the projections `π₁ = [+i(pair(x, y)), −o(x)]` and `π₂` are case-defined;
for case-defined `f : C → A` and `g : C → B` a joint refinement `h = ⟨f, g⟩` exists, every one is a
case-defined arrow `C → A × B` with `π₁ ∘ h ≃_c f` and `π₂ ∘ h ≃_c g`, and every case-defined
`k : C → A × B` with some composites `π₁ ∘ k ≃_c f` and `π₂ ∘ k ≃_c g` is `≃_c` to `h`. -/
def productsNat : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b c p : Nat)
    (A B C : CaseSort natSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ p = some (.prod A B) →
    CaseArrow κ p a (projFirstStar (rootSite 0) (rootSite 1)) ∧
      CaseArrow κ p b (projSecondStar (rootSite 0) (rootSite 1)) ∧
      ∀ f g, CaseArrow κ c a f → CaseArrow κ c b g →
        (∃ h, IsJointRefinement (rootSite 0) (rootSite 1) (rootSite 1) (rootSite 1) f g h) ∧
        ∀ h, IsJointRefinement (rootSite 0) (rootSite 1) (rootSite 1) (rootSite 1) f g h →
          CaseArrow κ c p h ∧
          (∀ E, CompositeExecution p h (projFirstStar (rootSite 0) (rootSite 1)) E →
            EquivC (arrowLocation κ c a) E f) ∧
          (∀ E, CompositeExecution p h (projSecondStar (rootSite 0) (rootSite 1)) E →
            EquivC (arrowLocation κ c b) E g) ∧
          ∀ k, CaseArrow κ c p k →
            (∃ E, CompositeExecution p k (projFirstStar (rootSite 0) (rootSite 1)) E ∧
              EquivC (arrowLocation κ c a) E f) →
            (∃ E, CompositeExecution p k (projSecondStar (rootSite 0) (rootSite 1)) E ∧
              EquivC (arrowLocation κ c b) E g) →
            EquivC (arrowLocation κ c p) k h

/-- **Coproducts** (target, proved in `CaseTyped.Naturals.ArrowQuotientUniversalInstances`:
`arrowQuotientUniversal_coproductsNat`; ledger G3.PM; IK report l. 331 and l. 334: "A + B is a
coproduct, with
[f, g] … β by execution ([f, g]∘inl ~ps f …); uniqueness by S"; VIK report l. 183): the injections
`ι₁ = [+i(x), −o(inl x)]` and `ι₂`, written out, are case-defined, and for case-defined
`f : A → C` and `g : B → C` there is a case-defined `h : A + B → C` with `h ∘ ι₁ ≃_c f` and
`h ∘ ι₂ ≃_c g`, unique up to `≃_c`. The mediating arrow is quantified, not given as syntax:
copairing is P1's supplied syntax (S1.syntax), which the base does not define. -/
def coproductsNat : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b c s : Nat)
    (A B C : CaseSort natSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ s = some (.sum A B) → ∀ ι₁ ι₂ : RawConstellation signature,
    ι₁ = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (inlTerm X)]] →
    ι₂ = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (inrTerm X)]] →
    CaseArrow κ a s ι₁ ∧ CaseArrow κ b s ι₂ ∧
      ∀ f g, CaseArrow κ a c f → CaseArrow κ b c g →
        ∃ h, CaseArrow κ s c h ∧
          (∀ E, CompositeExecution s ι₁ h E → EquivC (arrowLocation κ a c) E f) ∧
          (∀ E, CompositeExecution s ι₂ h E → EquivC (arrowLocation κ b c) E g) ∧
          ∀ k, CaseArrow κ s c k →
            (∃ E, CompositeExecution s ι₁ k E ∧ EquivC (arrowLocation κ a c) E f) →
            (∃ E, CompositeExecution s ι₂ k E ∧ EquivC (arrowLocation κ b c) E g) →
            EquivC (arrowLocation κ s c) k h

/-- **`1` is terminal** (target, proved in `CaseTyped.Naturals.ArrowQuotientUniversalInstances`:
`arrowQuotientUniversal_terminalNat`; ledger G3.PM; IK report l. 88 and l. 332; VIK report l. 183;
DG
record 7283809000 §1.2, l. 66, "!_A = [+i(x), −o(⋆)] is a pad-free PM arrow"): `!_A`, written out,
is a case-defined arrow `A → 1`, and every case-defined arrow `A → 1` is `≃_c` to it. -/
def terminalNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a u : Nat) (A : CaseSort natSignature.Base),
    κ a = some A → κ u = some .one → ∀ bang : RawConstellation signature,
    bang = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm]] →
    CaseArrow κ a u bang ∧ ∀ f, CaseArrow κ a u f → EquivC (arrowLocation κ a u) f bang

/-- **`M_c^N` is distributive** (target, proved in
`CaseTyped.Naturals.ArrowQuotientDistributiveInstances`:
`arrowQuotientDistributive_distributiveNat`; ledger G3.PM; IK report l. 88 and l. 333, "the
category is distributive"; VIK report l. 184, "Distributivity: the inverse map is PM", and l. 191,
"N × (2 + N) ≅ N × 2 + N × N … checked exactly"): the canonical arrow `A × B + A × C → A × (B + C)`,
given by its relation, has a case-defined presentation with a case-defined inverse up to `≃_c`. -/
def distributiveNat : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (d e : Nat)
    (A B C : CaseSort natSignature.Base), κ d = some (.sum (.prod A B) (.prod A C)) →
    κ e = some (.prod A (.sum B C)) →
    ∃ f g, IsoArrows κ d e f g ∧
      ∀ x y, ArrowRel natSignature (arrowLocation κ d e) (rootSite 0) (rootSite 1) f x y ↔
        (∃ u v, IsValue natSignature A u ∧ IsValue natSignature B v ∧
          x = inlTerm (pairTerm u v) ∧ y = pairTerm u (inlTerm v)) ∨
        ∃ u w, IsValue natSignature A u ∧ IsValue natSignature C w ∧
          x = inrTerm (pairTerm u w) ∧ y = pairTerm u (inrTerm w)

/-- **`I` is an initial object of `M_c^N`** (support; ledger G3.noinit, the initial object, IK's
K3): from `I` to every type, at every assignment of atoms, there is a case-defined arrow, and it is
unique up to `≃_c`. An object, not an algebra: the initial algebra is K5's (`parityNoMember`). -/
def IsInitialType (I : CaseSort natSignature.Base) : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (i b : Nat) (B : CaseSort natSignature.Base),
    κ i = some I → κ b = some B →
      ∃ f, CaseArrow κ i b f ∧ ∀ g, CaseArrow κ i b g → EquivC (arrowLocation κ i b) g f

/-- **`M_c^N` has no initial object** (target, proved in `CaseTyped.Naturals.NoInitialObject`:
`noInitialObject_holds`; ledger G3.noinit, its first result, the initial
*object*, IK's K3; IK report l. 90: "Obstruction: there is no initial object"; l. 335: "Every type
has a closed value, and const a ≄_c const b : I → 2"; VIK report l. 185; the synthesis's §4,
7240184179 l. 74, "the absence of an initial object"). Not the initial algebra: that `[z, s] : 1 +
N → N` is no initial algebra is G3.noinit's second result, K5's, `parityNoMember`. -/
def noInitialObject : Prop := ∀ I : CaseSort natSignature.Base, ¬ IsInitialType I

/-- **`P` holds of at least `m` distinct terms** (support; ledger G3.PM), a fibre size in
`{0, 1, …, ℵ₀}` read by its finite lower bounds. -/
def HasAtLeast (m : Nat) (P : Term signature → Prop) : Prop :=
  ∃ l : List (Term signature), l.length = m ∧ l.Nodup ∧ ∀ v ∈ l, P v

/-- **Display maps over N have eventually constant fibres** (target; ledger G3.PM; IK report l. 98
and Proposition K4.4, ll. 380–382: "Every display map p : E → N has eventually constant fibre sizes,
in {0, 1, …, ℵ₀}"; VIK report l. 35, "Eventually constant fibre sizes: confirmed", with its repair
of the decomposition, ll. 258–263): for every case-defined arrow `p : E → N` there is `K` from
which every fibre has the size of the fibre over `K`. VIK's repaired decomposition `E ≅ E_{<K} + N ×
F`, with its empty cases, is not stated; nor its corollary that `Fin(n + 1)` and `Fin(2ⁿ)` have no
display map. -/
def displayFibresEventuallyConstant : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (e n : Nat) (E : CaseSort natSignature.Base),
    κ e = some E → κ n = some sortNat → ∀ p, CaseArrow κ e n p →
      ∃ K, ∀ k, K ≤ k → ∀ m,
        HasAtLeast m (fun v =>
          ArrowRel natSignature (arrowLocation κ e n) (rootSite 0) (rootSite 1) p v (numeral k)) ↔
        HasAtLeast m (fun v =>
          ArrowRel natSignature (arrowLocation κ e n) (rootSite 0) (rootSite 1) p v (numeral K))

/-- **(S-N2) is well defined** (target; ledger G3.PM; IK report l. 377: "It is unique up to ~ps, by
the term lemma"; VIK report ll. 205–207: "The least good depth is upward closed, and at depth ≥ C
every cell lies in one guard. So (S-N2) is well defined and depends only on f̄"): for case-defined
arrows of `M_c^N`,
- every arrow has a canonical depth-grid presentation;
- the good depths of an arrow are upward closed;
- `≃_c` arrows have the same canonical presentation, on the nose: the cells' variables are named by
  position (`gridCells`), so the term lemma leaves no renaming.
Strict comprehension, its use (IK's K4.3), waits for TS's Theorem 4 in the base. -/
def canonicalGridFormWellDefined : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B →
    (∀ f, CaseArrow κ a b f →
      ∃ Φ, IsCanonicalGridForm (arrowLocation κ a b) (rootSite 0) (rootSite 1) A B f Φ) ∧
    (∀ f d d', CaseArrow κ a b f →
      GoodDepth (arrowLocation κ a b) (rootSite 0) (rootSite 1) A B d f → d ≤ d' →
      GoodDepth (arrowLocation κ a b) (rootSite 0) (rootSite 1) A B d' f) ∧
    ∀ f g Φ Ψ, CaseArrow κ a b f → CaseArrow κ a b g → EquivC (arrowLocation κ a b) f g →
      IsCanonicalGridForm (arrowLocation κ a b) (rootSite 0) (rootSite 1) A B f Φ →
      IsCanonicalGridForm (arrowLocation κ a b) (rootSite 0) (rootSite 1) A B g Ψ → Φ = Ψ

/-! ## Item 7: parity is no fold -/

/-- **The closed value `a = inl ⋆` of `2`** (support; ledger G3.noinit, the initial algebra, IK's
K5; DG record 7283809000 l. 40, "2 := 1 + 1, whose closed values the records write a and b"). -/
def valueA : Term signature := inlTerm unitTerm

/-- **The closed value `b = inr ⋆` of `2`** (support; ledger G3.noinit, the initial algebra, IK's
K5). -/
def valueB : Term signature := inrTerm unitTerm

/-- **The graph of parity** `n ↦ a` for even `n`, `b` for odd `n` (support; ledger G3.noinit, the
initial algebra, IK's K5; IK report l. 103: "For (2, a, not), the mediating map would be
parity"). -/
def parityGraph (x y : Term signature) : Prop :=
  ∃ n, x = numeral n ∧ y = if n % 2 = 0 then valueA else valueB

/-- **Parity is no fold: no member of `⊢ N^⊥, 2` computes it** (target, proved in
`CaseTyped.Naturals.Parity`: `parityNoMember_holds`; ledger G3.noinit, its second
result, the initial *algebra*, IK's K5: `[z, s] : 1 + N → N` is no initial algebra, the mediating
map to `(2, a, not)` failing; not the initial object, which is K3's, `noInitialObject`; IK report
§1.8, K5.1, ll. 404–407: "Suppose h ∈ M_c^N(N, 2) and h∘[z, s] ≃_c [a, not]∘(1+h). By S, h̄(0) = a
and h̄(n+1) = not h̄(n), so h̄ is parity. But h̄ is eventually constant (A2). Contradiction"; ll.
409–412: "The failure persists among all members, read as relations … So no member is the mediator";
l. 232–235, D1-c's realisation clause, false at N; VIK report l. 37 and §1.7; SC's R8): the relation
of a member of `⊢ N^⊥, 2`, R_c-admissible or not, is never parity's graph. Stated on the relation:
the algebra equation `h ∘ [z, s] ≃_c [a, not] ∘ (1 + h)` needs the copairing and `1 + h` as syntax
(P1's S1.syntax), which the base does not define, and by Result S (`separationNat`) it says exactly
that `R_h` is parity's graph. Its route for every member, not only the case-defined ones, is
semantic determinacy at N (`semanticDeterminacyNat`, the review of #506, its P1): a member is
R_c-shaped and exhaustive (D1-a at N, `arrowMembersRcShapedNat`), parity's graph is functional, so
a member computing parity would be `≃_c` to a case-defined arrow computing it, whose relation A2
(`arrowsOutOfNat`) makes eventually constant. -/
def parityNoMember : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo → ∀ h, arrowSequent κ n t h →
      ¬ ∀ x y, ArrowRel natSignature (arrowLocation κ n t) (rootSite 0) (rootSite 1) h x y ↔
        parityGraph x y

/-! ## Item 8: `T_fix` and Theorem U's reduction, stated without C1's notions -/

/-- **IK's cyclic test `T_fix = [−i(x), +o(x)] ⊎ []`** (support; ledger G3.U; IK report l. 239), at
`i = (0, [])` and `o = (1, [])`. -/
def tFixTest : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay false (rootSite 0) X,
    LocalisedStellar.siteRay true (rootSite 1) X], blankStar]

/-- **`R` has a closed walk**, a periodic orbit when `R` is a function (support; ledger G3.U; IK
report l. 240; VIK report l. 151, "an n-sheet cover is correct iff c_{j+1} = f̄(c_j) closes"). -/
def HasClosedWalk (R : Term signature → Term signature → Prop) : Prop :=
  ∃ (n : Nat) (w : Nat → Term signature), 0 < n ∧ (∀ i, i < n → R (w i) (w (i + 1))) ∧ w n = w 0

/-- **`T_fix` passes exactly the arrows with no periodic orbit** (target; ledger G3.U; IK report
§1.3, ll. 239–243: "T_fix passes f iff f has no periodic orbit. succ and n+2 pass it. id, pred, a
constant and a 2-cycle fail it. On a finite type every endomap has a periodic orbit, so T_fix fails
them all. The verdict still depends only on the graph, as D1-b says"; VIK report l. 30 and §1.4,
ll. 148–152, re-derived): at `{i : N, o : N}`, for case-defined `f : N → N`. Stated with the base's
pole and relations only; its proof needs C1, the cyclic components (covers of the `f`–`X` 2-cycle,
H's (P1)), which are not on main. -/
def tFixVerdict : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a : Nat), κ a = some sortNat →
    ∀ f, CaseArrow κ a a f →
      (PSh (arrowLocation κ a a) f tFixTest ↔
        ¬ HasClosedWalk (ArrowRel natSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) f))

/-- **An instruction of a two-counter machine** (support; ledger G3.U; VIK report l. 163, "M is a
deterministic 2-counter machine"): increment a counter and go to `next`; or, if the counter is
`0`, go to `ifZero`, and otherwise decrement it and go to `ifPos`. `second` picks the counter. -/
inductive CounterInstr where
  /-- Increment the counter, then go to `next`. -/
  | inc (second : Bool) (next : Nat)
  /-- Test the counter: `ifZero` if it is `0`, else decrement and `ifPos`. -/
  | dec (second : Bool) (ifZero ifPos : Nat)

/-- **A deterministic two-counter machine** (support; ledger G3.U; VIK report l. 163): states
`0, …, halt`, `0` initial and `halt` halting, with an instruction at each other state. -/
structure CounterMachine where
  /-- The halting state; the states are `0, …, halt`. -/
  halt : Nat
  /-- The instruction of each state below `halt`. -/
  instr : Nat → CounterInstr

/-- **The machine's instructions name states** (support; ledger G3.U): every target is at most
`halt`. -/
def CounterMachine.WellFormed (M : CounterMachine) : Prop :=
  ∀ q, q < M.halt → match M.instr q with
    | .inc _ q' => q' ≤ M.halt
    | .dec _ q₀ q₁ => q₀ ≤ M.halt ∧ q₁ ≤ M.halt

/-- **One step of the machine** on a configuration `(state, first counter, second counter)`
(support; ledger G3.U); the halting state does not move. -/
def CounterMachine.step (M : CounterMachine) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if c.1 < M.halt then
    match M.instr c.1 with
    | .inc false q' => (q', c.2.1 + 1, c.2.2)
    | .inc true q' => (q', c.2.1, c.2.2 + 1)
    | .dec false q₀ q₁ => if c.2.1 = 0 then (q₀, c.2.1, c.2.2) else (q₁, c.2.1 - 1, c.2.2)
    | .dec true q₀ q₁ => if c.2.2 = 0 then (q₀, c.2.1, c.2.2) else (q₁, c.2.1, c.2.2 - 1)
  else c

/-- **The machine's run from `(0, 0, 0)`** (support; ledger G3.U). -/
def CounterMachine.run (M : CounterMachine) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | n + 1 => M.step (M.run n)

/-- **The machine halts from `(0, 0, 0)`** (support; ledger G3.U; VIK report l. 168). -/
def CounterMachine.Halts (M : CounterMachine) : Prop := ∃ n, (M.run n).1 = M.halt

/-- **`Q̂`, the states `0, …, h` as a type**, a sum of `h + 1` copies of `1` (support; ledger G3.U;
VIK report l. 163, "Q̂ a finite sum of copies of 1"). -/
def stateSort : Nat → CaseSort natSignature.Base
  | 0 => .one
  | h + 1 => .sum .one (stateSort h)

/-- **The closed value of state `q` in `stateSort h`** (support; ledger G3.U). -/
def stateTerm : Nat → Nat → Term signature
  | 0, _ => unitTerm
  | _ + 1, 0 => inlTerm unitTerm
  | h + 1, q + 1 => inrTerm (stateTerm h q)

/-- **VIK's type `τ = Q̂ × (N × (N × N))`** (support; ledger G3.U; VIK report l. 163): a state, the
two counters and a time counter. -/
def machineSort (h : Nat) : CaseSort natSignature.Base :=
  .prod (stateSort h) (.prod sortNat (.prod sortNat sortNat))

/-- **A configuration term** `pair(q̂, pair(c₁, pair(c₂, t)))` (support; ledger G3.U). -/
def configTerm (h q : Nat) (c₁ c₂ t : Term signature) : Term signature :=
  pairTerm (stateTerm h q) (pairTerm c₁ (pairTerm c₂ t))

/-- **The star `[+i(π), −o(t)]`** (support; ledger G3.U). -/
def twoRayStar (i o : StableSite) (π t : Term signature) : RawStar signature :=
  listStar [LocalisedStellar.siteRay true i π, LocalisedStellar.siteRay false o t]

/-- **The stars of `f_M` at state `q`** (support; ledger G3.U; VIK report l. 164: "f_M performs M's
step and increments a time counter t"): one star for an increment, two for a test (the counter
`0`, or `s(x)`), each adding `s` to the time counter; at the halting state the configuration
stays, the time counter still rising. -/
def machineStars (M : CounterMachine) (i o : StableSite) (q : Nat) : List (RawStar signature) :=
  let h := M.halt
  let x : Term signature := .var 0
  let y : Term signature := .var 1
  let t : Term signature := .var 2
  if q < h then
    match M.instr q with
    | .inc false q' =>
        [twoRayStar i o (configTerm h q x y t) (configTerm h q' (succTerm x) y (succTerm t))]
    | .inc true q' =>
        [twoRayStar i o (configTerm h q x y t) (configTerm h q' x (succTerm y) (succTerm t))]
    | .dec false q₀ q₁ =>
        [twoRayStar i o (configTerm h q zeroTerm y t) (configTerm h q₀ zeroTerm y (succTerm t)),
          twoRayStar i o (configTerm h q (succTerm x) y t) (configTerm h q₁ x y (succTerm t))]
    | .dec true q₀ q₁ =>
        [twoRayStar i o (configTerm h q x zeroTerm t) (configTerm h q₀ x zeroTerm (succTerm t)),
          twoRayStar i o (configTerm h q x (succTerm y) t) (configTerm h q₁ x y (succTerm t))]
  else [twoRayStar i o (configTerm h q x y t) (configTerm h q x y (succTerm t))]

/-- **VIK's arrow `f_M : τ → τ`** (support; ledger G3.U; VIK report l. 164: "It is exhaustive,
disjoint, linear and determinate, so it is an arrow of M_c^N"): the stars of every state. -/
def machineArrow (M : CounterMachine) (i o : StableSite) : RawConstellation signature :=
  RawConstellation.ofList ((List.range (M.halt + 1)).flatMap (machineStars M i o))

/-- **VIK's test `T_M = X_M ⊎ []`** (support; ledger G3.U; VIK report ll. 165–167: "X_M is a test
split at o: the identity alternative [+o(pair(q̂, w)), −i(pair(q̂, w))] for each non-halting q; the
reset alternative [+o(pair(ĥ, w′)), −i(c₀)], with c₀ = (q₀, 0, 0, 0)"), `w` of sort
`N × (N × N)`. -/
def machineTest (M : CounterMachine) (i o : StableSite) : RawConstellation signature :=
  RawConstellation.ofList (((List.range M.halt).map fun q =>
      listStar [LocalisedStellar.siteRay true o (pairTerm (stateTerm M.halt q) X),
        LocalisedStellar.siteRay false i (pairTerm (stateTerm M.halt q) X)]) ++
    [listStar [LocalisedStellar.siteRay true o (pairTerm (stateTerm M.halt M.halt) X),
        LocalisedStellar.siteRay false i (configTerm M.halt 0 zeroTerm zeroTerm zeroTerm)],
      blankStar])

/-- **Theorem U's reduction** (target; ledger G3.U; VIK report l. 11, l. 44 and §1.4, ll. 162–176:
"f_M ⊥_c T_M ⟺ M does not halt from (q₀, 0, 0)", by "a reduction from 2-counter machines"; VIK
record 7238822093 §2; P3 synthesis 7238924693 §1): for every well-formed two-counter machine `M`,
`f_M` is a case-defined arrow `τ → τ`, and it passes `T_M` iff `M` does not halt. "Undecidable" is
not claimed: there is no computability library (plan §6); the reduction is the formalised content.
Stated with the base's pole only; its proof needs C1, as `tFixVerdict`'s does. -/
def counterMachineReduction : Prop :=
  ∀ M : CounterMachine, M.WellFormed →
    ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a : Nat), κ a = some (machineSort M.halt) →
      CaseArrow κ a a (machineArrow M (rootSite 0) (rootSite 1)) ∧
        (PSh (arrowLocation κ a a) (machineArrow M (rootSite 0) (rootSite 1))
            (machineTest M (rootSite 0) (rootSite 1)) ↔ ¬ M.Halts)

/-! ## Item 10: the exponentials of PM (Proposition S) -/

/-- **`h` is a transpose of `g` through `ev`** (support; ledger G3.PM; DG record 7283809000 §1.4,
l. 113, "ev ∘ (λg × id_N) = g"): for every value `z` with `h(z) = e`, and every value `x` of `X`,
`ev(pair(e, x)) = g(pair(z, x))`. -/
def IsPMTranspose (X : CaseSort natSignature.Base)
    (ev g h : Term signature → Term signature → Prop) :
    Prop :=
  ∀ z e x y, h z e → IsValue natSignature X x → (ev (pairTerm e x) y ↔ g (pairTerm z x) y)

/-- **`(E, ev)` is an exponential `Y^X` in PM** (support; ledger G3.PM; DG record §1.4, l. 113,
"the standard notion"): `ev : E × X → Y` is in PM, and every `g : Z × X → Y` of PM has a unique
transpose `h : Z → E` in PM. By `pmAdequacy` with `separationNat`, this is the exponential of
`M_c^N`. -/
def IsPMExponential (X Y E : CaseSort natSignature.Base)
    (ev : Term signature → Term signature → Prop) : Prop :=
  IsPMFunction (.prod E X) Y ev ∧
    ∀ (Z : CaseSort natSignature.Base) (g : Term signature → Term signature → Prop),
      IsPMFunction (.prod Z X) Y g →
      ∃ h, IsPMFunction Z E h ∧ IsPMTranspose X ev g h ∧
        ∀ h', IsPMFunction Z E h' → IsPMTranspose X ev g h' → ∀ z e, h' z e ↔ h z e

/-- **`Y^X` exists in PM** (support; ledger G3.PM). -/
def HasPMExponential (X Y : CaseSort natSignature.Base) : Prop :=
  ∃ E ev, IsPMExponential X Y E ev

/-- **Proposition S: PM's evaluations miss a late change** (target; ledger G3.PM; DG record
7283809000 §4, ll. 297–300: "Let ev : E × N → Y be a PM arrow … For n ≥ K, the clause that pair(p,
n) matches does not depend on n … So on [K, ∞), ev(p, −) is constant … or injective … Take the PM
arrow with value y₀ up to K and y₁ after K. On [K, ∞) it is neither constant nor injective, so
ev(p, −) differs from it for every p"; VDG record 7284614656 §6, ll. 133–143, "stands", 600 random
families): for every PM function `ev : E × N → Y`, `Y` with two values, some PM function `d : N → Y`
is no row `ev(p, −)` of it. -/
def pmEvaluationMisses : Prop :=
  ∀ (E Y : CaseSort natSignature.Base) (ev : Term signature → Term signature → Prop),
    IsPMFunction (.prod E sortNat) Y ev →
    (∃ y₀ y₁, IsValue natSignature Y y₀ ∧ IsValue natSignature Y y₁ ∧ y₀ ≠ y₁) →
    ∃ d, IsPMFunction sortNat Y d ∧ ∀ p, IsValue natSignature E p →
      ∃ n y, ev (pairTerm p (numeral n)) y ∧ ¬ d (numeral n) y

/-- **The exponentials of PM** (target, a headline result; ledger G3.PM; DG record 7283809000 §4,
l. 301: "With Corollary D′'s retract and PM's products: in PM, Y^X exists iff X is finite or Y has
one closed value", and l. 307: "This settles IK's open problem 7"; VDG record 7284614656 §6,
ll. 145–147, "stands … So PM is not cartesian closed"; plan §3, P3's item 10; IK report l. 497,
open problem 7): `Y^X` exists in PM iff `X` has finitely many values or `Y` has exactly one. -/
def pmExponentials : Prop :=
  ∀ X Y : CaseSort natSignature.Base, HasPMExponential X Y ↔
    FiniteSort natSignature X ∨
      ∃ y, IsValue natSignature Y y ∧ ∀ y', IsValue natSignature Y y' → y' = y

/-! ## The fixtures: the sources' computed cases at N, and L′ as a calibration only

Each fixture is a `Prop` that restates a verdict of the sources' computations or hand cases; its
constellations are calibration data (ledger kind calibration). None is proved in this module:
`fixtureNotPM` is proved in `CaseTyped.Naturals.PMCalibration`, and the others stay stated. -/

namespace Fixtures

/-- **SC's set at N × N**, the closed off-diagonal points and the generic point `pair(x, y)`
(calibration; ledger G3.exact; IF report l. 357). -/
def offDiagonalOrGeneric : SortCtx natSignature → Term signature → Prop :=
  fun Γ t => (∃ p q, p ≠ q ∧ t = pairTerm (numeral p) (numeral q)) ∨
    (t = pairTerm (.var 0) (.var 1) ∧ Γ 0 = some sortNat ∧ Γ 1 = some sortNat)

/-- **The context of the correlated point `pair(v, v)`** (calibration; ledger G3.exact). -/
def diagonalCtx : SortCtx natSignature := fun x => if x = 0 then some sortNat else none

/-- **SC's counterexample: `pair(v, v)` is in the closure, though no member's instance set lies in
the diagonal** (fixture; ledger G3.exact; IF report §1.8 (a), ll. 357–361: "Take X = {closed (p, q)
: p ≠ q} ∪ {pair(x, y)} and t = pair(v, v). U = ℕ², and no ⟦x⟧ lies inside D(0, 0) … Hence every
realisable Y ⊇ ℕ² ∖ D(0, 0) meets D(0, 0), so t ∈ X^⊥⊥"; VIF report l. 31 and ll. 184–186): the
witness of `notExactNatPair`. -/
def fixtureDiagonalInClosure : Prop :=
  ∀ o : StableSite,
    pointClosure natSignature (.prod sortNat sortNat) o offDiagonalOrGeneric diagonalCtx
        (pairTerm (.var 0) (.var 0)) ∧
      ¬ ∃ Γ x, offDiagonalOrGeneric Γ x ∧ ∀ v, InstanceSet natSignature Γ x v →
        InstanceSet natSignature diagonalCtx (pairTerm (.var 0) (.var 0)) v

/-- **The graph of doubling** `n ↦ 2n` (calibration; ledger G3.PM; IK report l. 82). -/
def doublingGraph (x y : Term signature) : Prop := ∃ n, x = numeral n ∧ y = numeral (2 * n)

/-- **The graph of halving** `n ↦ ⌊n/2⌋` (calibration; ledger G3.PM; IK report l. 82). -/
def halvingGraph (x y : Term signature) : Prop := ∃ n, x = numeral n ∧ y = numeral (n / 2)

/-- **The graph of addition** `(m, n) ↦ m + n` (calibration; ledger G3.PM; IK report l. 82). -/
def additionGraph (x y : Term signature) : Prop :=
  ∃ m n, x = pairTerm (numeral m) (numeral n) ∧ y = numeral (m + n)

/-- **PM is not full in Set** (fixture, proved in `CaseTyped.Naturals.PMCalibration`:
`Fixtures.fixtureNotPM_holds`; ledger G3.PM; IK report l. 82 and l. 307: "Parity, 2n,
⌊n/2⌋ and m + n are not in it"; IK report §1.5, k2_adequacy, and the folds of k5_recursion (2),
"none of the folds is finitely patterned on [0, 300]"; VIK report l. 220): parity, doubling, halving
and addition are no functions of PM. The first three by A2's shape on PM; addition by the tail of a
function of `PM(N × N, N)` on a far quadrant (`CaseTyped.Naturals.PMQuadrant`), read on the cells
of a presentation. -/
def fixtureNotPM : Prop :=
  ¬ IsPMFunction sortNat sortTwo parityGraph ∧ ¬ IsPMFunction sortNat sortNat doublingGraph ∧
    ¬ IsPMFunction sortNat sortNat halvingGraph ∧
    ¬ IsPMFunction (.prod sortNat sortNat) sortNat additionGraph

/-- **`succ = [+i(x), −o(s(x))]`** (calibration; ledger G3.U). -/
def succArrow : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
    LocalisedStellar.siteRay false (rootSite 1) (succTerm X)]]

/-- **`pred = [+i(0), −o(0)] ⊎ [+i(s(x)), −o(x)]`** at N's own signature (calibration; ledger G3.U;
H brief l. 132, as the base's `Fixtures.pred` writes it at B4's `N`). -/
def predArrow : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true (rootSite 0) zeroTerm,
        LocalisedStellar.siteRay false (rootSite 1) zeroTerm],
      listStar [LocalisedStellar.siteRay true (rootSite 0) (succTerm X),
        LocalisedStellar.siteRay false (rootSite 1) X]]

/-- **`T_fix` against `succ` and `pred`** (fixture; ledger G3.U; IK report l. 241: "succ and n+2
pass it. id, pred, a constant and a 2-cycle fail it"; IK report l. 256–257, computed, with the hand
verdict for succ; VIK report l. 155, the named cases on VIK's exact oracle): `succ` passes and
`pred` fails, at `{i : N, o : N}`. -/
def fixtureTFix : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a : Nat), κ a = some sortNat →
    PSh (arrowLocation κ a a) succArrow tFixTest ∧ ¬ PSh (arrowLocation κ a a) predArrow tFixTest

/-- **`T_fix` fails every endomap of a finite type** (fixture; ledger G3.U; IK report l. 242: "On a
finite type every endomap has a periodic orbit, so T_fix fails them all"; VIK report l. 160, "all 1,
4, 27 and 256 endomaps fail"). -/
def fixtureTFixFinite : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a : Nat) (F : CaseSort natSignature.Base),
    κ a = some F → FiniteSort natSignature F → ∀ f, CaseArrow κ a a f →
      ¬ PSh (arrowLocation κ a a) f tFixTest

/-- **`[x ↦ w]`, `w : N` fresh** (calibration; ledger G3.PM; IK report l. 273). -/
def freshArrow : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
    LocalisedStellar.siteRay false (rootSite 1) (.var 1)]]

/-- **A fresh output followed by `pred` leaves `𝒰_c`** (fixture; ledger G3.PM; IK report l. 273:
"[x ↦ w], with w : N fresh, followed by pred executes to [x ↦ 0] + [x ↦ w′]. These are two
alternatives with one guard, so the composite fails every test by H3_c"; IK report l. 283,
computed on both executors): composites exist under `HMGU`, and every one fails every test at
`{i : N, o : N}`. -/
def fixtureFreshThenPred : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b c : Nat), κ a = some sortNat →
    κ b = some sortNat → κ c = some sortNat →
    (HMGU → ∃ E, CompositeExecution b freshArrow predArrow E) ∧
      ∀ E, CompositeExecution b freshArrow predArrow E → ∀ T, ¬ PSh (arrowLocation κ a c) E T

/-- **IF's sparse operator `ψ(X) = ({z} ∪ s²(X))^⊥⊥`, iterated from `∅`** (calibration; ledger
G3.Kleene; IF report l. 255). -/
def sparseIter (o : StableSite) : Nat → SortCtx natSignature → Term signature → Prop
  | 0 => fun _ _ => False
  | n + 1 => pointClosure natSignature sortNat o
      (fun Γ t => t = zeroTerm ∨ ∃ t', sparseIter o n Γ t' ∧ t = succTerm (succTerm t'))

/-- **ψ needs no closure from `∅`** (fixture; ledger G3.Kleene; IF report l. 255: "ψ(X) = ({z} ∪
s²(X))^⊥⊥ needs no closure from ∅, because the evens contain no tail [computed: c2(e)]"; VIF report
l. 103, "ψ from ∅ … 0 mismatches"): the union of ψ's stages is the even numerals, and it is already
a point behaviour, as the tail criterion predicts. -/
def fixtureSparseOperator : Prop :=
  ∀ o : StableSite,
    IsPointBehaviour natSignature sortNat o (fun Γ t => ∃ n, sparseIter o n Γ t) ∧
      ∀ Γ t, (∃ n, sparseIter o n Γ t) ↔ ∃ k, t = numeral (2 * k)

/-- **IF's location `L′ = {ℓ : N, q : 2, q′ : 2}`** (calibration; ledger G3.Kleene; IF report
l. 285), at `ℓ = (0, [])`, `q = (1, [])` and `q′ = (2, [])`: a location outside the interface
convention, a calibration only (plan §1.3, the row E-N). -/
def locLPrime : Location natSignature :=
  (Location.single (rootSite 0) sortNat).union
    ((Location.single (rootSite 1) sortTwo).union (Location.single (rootSite 2) sortTwo))

/-- **The two-guard cyclic test at `L′`** (calibration; ledger G3.Kleene; IF report l. 287 for
`T_m`; VIF report l. 161 for `C(c₁, c₂)`): `[+ℓ(g₁), −q(a), −q′(b)] + [+ℓ(g₂), −q(b), −q′(a)] +
[+q(x), +q′(x)] + []`. -/
def chatterTestOf (g₁ g₂ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true (rootSite 0) g₁,
        LocalisedStellar.siteRay false (rootSite 1) valueA,
        LocalisedStellar.siteRay false (rootSite 2) valueB],
      listStar [LocalisedStellar.siteRay true (rootSite 0) g₂,
        LocalisedStellar.siteRay false (rootSite 1) valueB,
        LocalisedStellar.siteRay false (rootSite 2) valueA],
      listStar [LocalisedStellar.siteRay true (rootSite 1) X,
        LocalisedStellar.siteRay true (rootSite 2) X],
      blankStar]

/-- **IF's `T_m`**, with the guards `sᵐ(z)` and `s^{m+1}(y)` (calibration; ledger G3.Kleene; IF
report l. 287). -/
def chatterTest (m : Nat) : RawConstellation signature :=
  chatterTestOf (numeral m) (succIter (m + 1) X)

/-- **`T_m` at `L′`: closed numerals pass, and `sʲ(y)` fails iff `j ≤ m`** (fixture; ledger
G3.Kleene; IF report §1.5 (f), ll. 290–292: "A closed n passes … sʲ(y) with j ≤ m fails … sʲ(y) with
j > m passes", computed on three executors; VIF report l. 28 and ll. 150–155, "exact necklace
analysis by hand", 0 mismatches): among the points `[−ℓ(t)]` at `L′`, the closure of the numerals
adds no partial point. A failure has infinitely many classes (H's (P1)), so the proof needs C1. -/
def fixtureChatter : Prop :=
  ∀ m : Nat, (∀ n, PSh locLPrime (point (rootSite 0) (numeral n)) (chatterTest m)) ∧
    ∀ j, (PSh locLPrime (point (rootSite 0) (succIter j X)) (chatterTest m) ↔ m < j)

/-- **VIF's `C(0, 1)` at `L′`: every closed point passes, the generic point fails** (fixture; ledger
G3.IC; VIF report §1.4, ll. 160–163: "The test C(c₁, c₂) … passes every closed point and rejects
every point that meets both c₁ and c₂ … So among points, Bas_τ^⊥⊥ = Bas_τ"; VIF record 7238905935
§2): G1 fails at `L′`, at N with `c₁ = 0` and `c₂ = 1`. -/
def fixtureGenericFailsAtLPrime : Prop :=
  (∀ n, PSh locLPrime (point (rootSite 0) (numeral n)) (chatterTestOf (numeral 0) (numeral 1))) ∧
    ¬ PSh locLPrime (point (rootSite 0) X) (chatterTestOf (numeral 0) (numeral 1))

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped.Naturals
