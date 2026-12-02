import Experiments.CaseTyped.Behaviours
import Experiments.CaseTyped.Execution

/-!
# R_c⁺: Gate 0's target statements and the sources' computed cases

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the targets of
the plan's Gate 0 and the sources' computed cases as fixtures (plan issuecomment-7284732686, §3,
"Gate 0"; the user's decision of 30 November 2026). Every target and every fixture is a
`def … : Prop`: **nothing is proved here, and nothing here is a hypothesis of any definition.**
Internal completeness, determinacy, D1-b, the copy law and `D = D_c` are theorems to come, never
parts of the definitions (the decision's requirements 1 and 5).

**The targets** (§3's Gate 0), each with its ledger item and the record it comes from.
- `lemmaB` (IC1, Lemma B; G0.lemmaB; TFa record 7230024791 §1, as corrected on 30 November 2026
  after the review of #474, issuecomment-7288615250): a typed interface test with no `−` ray at the
  site (`NoMinusRayAt`), against a point, is, up to pads, a disjoint family `G` of one-ray consumers
  and `k` blank stars, and the shadow classes number `[G = ∅ or t unifies with a guard] + k`. For
  every test of the universe the statement is false (`Fixtures.fixtureNegativeSingleton`). Proved
  in wave 2, in `CaseTyped.ConsumerTests` (`lemmaB_holds`).
- `negativeTestRejection` (IC1's other branch; G0.lemmaB; the same correction): at `{o : τ}`, a test
  with a `−` ray at `o` has no `+` ray there, and every point fails it, with at least two shadow
  classes.
- `copoints` (IC2, G2′; G0.copoints; TFa record §1): the co-points of a generated type are `∅` and
  the exhaustive disjoint families of consumers, and up to `≃_c` only `∅` and `ε` remain. Proved in
  wave 2, in `CaseTyped.CoPoints` (`copoints_holds`).
- `typeMembers` (IC3 with G1 and IC5; G0.members; TFa record §3): the members of `⟦τ⟧` are the
  points of `T_τ`, generic, partial and correlated ones included, up to pads. Proved in wave 2, in
  `CaseTyped.InternalCompleteness` (`typeMembers_holds`).
- `biorthogonalFormula` (IC5, Theorem 2; G0.biorth; TFa record §3): `X^⊥⊥` by instance sets. Proved
  in wave 2, in `CaseTyped.PointBiorthogonals` (`biorthogonalFormula_holds`).
- `memberIffExhaustive` (IC6, (TS-H4) = (J-H6); G0.exhaustive; TFa record §1): an R_c-admissible
  arrow is a member of `⊢ A^⊥, B` iff it is exhaustive. Proved in wave 2, in
  `CaseTyped.InternalCompleteness` (`memberIffExhaustive_holds`).
- `arrowMembersRcShaped` (J1, DT's D1-a; G1.rel; DT/GC record 7236434619 §1, DT report §1.4,
  VDT report claim 2): every member of `⊢ A^⊥, B` between generated types is R_c-shaped and
  exhaustive at its input, on the nose: no presentation is needed, since `RcShaped` admits pads
  inside the arrow stars and a member has no other pad. With IC6 on R_c-shaped arrows it is DT's
  D1-a in full, the members being exactly the exhaustive R_c-shaped arrows. Proved in wave 4, in
  `CaseTyped.Members` (`arrowMembersRcShaped_holds`).
- `exactness` (IC7; G3.exact; IF record 7238256438 §2, IF report §1.3, confirmed by VIF, report
  l. 13): Theorem 2's formula for every set ⟺ every complement empty or realisable ⟺ no repeated
  variable of an infinite sort. Proved in wave 3, in `CaseTyped.Exactness` (`exactness_holds`),
  over finite signatures with inhabited bases, the statement's scope.
- `equivCIffRel` (D-2, D1-b; G1.eqc; DT/GC record 7236434619 §1): on non-empty R_c-shaped
  candidates, `≃_c` is equality of the relations `R_f`. Proved in wave 3, in
  `CaseTyped.ArrowRelations` (`equivCIffRel_holds`).
- `partialMapsRealised` (D1-c, its second half; G1.rel; DT report §1.5, ll. 221–222, Corollary
  D1-c; the review of #488, §3): every nonempty partial map from `V_A` to `Real⁺(B)`, presented by
  a nonempty list of distinct closed values of `A` with a term of `T_B` at each, is the relation
  `R_f` of a non-empty R_c-shaped candidate. Stated in wave 4, with a nonempty domain, before its
  proof, as the review asks; proved in wave 4, in `CaseTyped.Realisation`
  (`partialMapsRealised_holds`), by DT's ground split.
- `copyLaw` (D-4; G1.D4; DT/GC record §1, as VDT corrects it, 7238091634): copy, in `⅋` form, up to
  `≃_c` iff every fibre of `R_f` has at most one element; discard iff exhaustive. Proved in wave 3,
  in `CaseTyped.CopyLaw` (`copyLaw_holds`), for every execution of each cut.
- `copyLawExecutions` (G1.D4; the review of #474): on `copyLaw`'s domain, each of its cuts has an
  execution, and every execution lies in the members' universe where `copyLaw` compares it, so the
  law cannot hold by vacuity. Proved in wave 2, in `CaseTyped.CopyLawExecutions`
  (`copyLawExecutions_holds`).
- D-5's targets (plan §3: "D4 in × form; VDT's literal form; DT's counterexample P"), stated
  after the review of #492 ("D5's statement-first specification (including VDT's pad condition)"),
  all four proved:
  - `copyLawProduct` (G1.D4; DT report l. 58, l. 273, l. 285): copy in `×` form, `Diag_B ∘ f ≃_c
    (f × f) ∘ Diag_A` at `{i : A, (3, []) : B × B}`, iff every fibre of `R_f` has at most one
    element, for every execution and every `f × f` (`ProdTwice`). Proved in wave 4, in
    `CaseTyped.ProductCopyLaw` (`copyLawProduct_holds`);
  - `copyLawProductExecutions` (G1.D4; the review of #474): its non-vacuity target, as
    `copyLawExecutions` is `copyLaw`'s. Proved in wave 4, in `CaseTyped.ProductExecutions`
    (`copyLawProductExecutions_holds`);
  - `copyLawLiteral` (G1.D4; VDT report l. 292, R2): the pad-free admissible arrows are exactly the
    pad-free non-empty candidates satisfying copy on the nose (`~ps`) and discard up to `≃_c`.
    Proved in wave 4, in `CaseTyped.LiteralCopyLaw` (`copyLawLiteral_holds`);
  - `copyLawLiteralErased` (G1.D4; VDT report l. 291, R1; an addition to the brief's list, after
    the reviews of #490 and #492): each copy pair, in `⅋` and in `×` form, is `~ps` iff `f` is
    pad-free and literally determinate, and `~E` iff it is literally determinate. Its `⅋` pair is
    proved in wave 4, per pair of executions, in `CaseTyped.LiteralCopyLaw`
    (`parPair_plainSiteEquivalent_iff`, `parPair_erasedEquivalent_iff`), and its `×` pair, per pair
    of executions and for every `f × f`, in `CaseTyped.ProductLiteralCopyLaw`
    (`prodPair_plainSiteEquivalent_iff`, `prodPair_erasedEquivalent_iff`), which proves the target
    (`copyLawLiteralErased_holds`).
- `dEqualsDc` (G0.DDc, an addition: the decision's requirement 5; H report l. 189; VH report §1.2
  (a); plan §1.5, item 11): on the cut unions of R_c-admissible arrows, ES2022's `D` and the typed
  `D_c` link the same rays. No definition assumes it: execution uses `D` (`WiredCutExecution`).
- `compositionExecutions` (D-3, its non-vacuity; G1.comp; the review of #492): with principal
  unifiers, case-defined arrows `f : A → B` and `g : B → C` have a composite by execution
  (`CompositeExecution`: the wired cut of `f`, its output moved to `(2, [])`, against `g`, its input
  moved to `(3, [])`, with `CompositeRelocations`), for every choice of the relocations, and every
  composite lies in the members' universe at `⊢ A^⊥, C`. Proved in D-3, in `CaseTyped.Composition`
  (`compositionExecutions_holds`).
- `compositionLemmaA` (D-3, Lemma A, H's T3; G1.comp; H report ll. 258–289; VH report §1.2; TFb
  report §1.10; VDT report l. 214 and repair R6, l. 296): nothing is frozen, and every composite of
  case-defined arrows is a case-defined arrow `A → C` whose relation is `R_g ∘ R_f`. No principal
  unifiers are assumed. Proved in D-3, in `CaseTyped.Composition` (`compositionLemmaA_holds`).
- `compositionCongr`, `compositionUnits` and `compositionAssoc` (composition on classes; G1.comp;
  DT report l. 332): for case-defined arrows, every composite against every composite, `≃_c` is a
  congruence for composition, the identity `[+i(x), −o(x)]` is a unit up to `≃_c` on both sides,
  and composition is associative up to `≃_c`. Proved in D-3, in `CaseTyped.Composition`
  (`compositionCongr_holds`, `compositionUnits_holds`, `compositionAssoc_holds`), from Lemma A and
  D1-b.
- `arrowCategoryEquivFinSet` (`M_c^gen ≃ FinSet_{≠∅}`, the plan's base follow-up; G1.cmor, the
  synthesis's "the comonoid morphisms as the functions"; TS record 7229504670, l. 73; TFb record
  7230026267 §3, l. 103; review 32, 7235747978, l. 11; the review of #496): the category of
  case-defined arrows between generated types, at the typing that `arrowTyping` fixes (immaterial:
  every other gives the same location and the same arrows), its arrows the `≃_c`-classes, its
  composition the operational `CompositeExecution`, which exists under `HMGU`, and its identities
  `[+i(x), −o(x)]`; and its comparison with the finite nonempty sets, the oracle
  (`EnumeratesValues`, `ValueFunction`): `A ↦ V_A` and `[f] ↦ R_f`, a functor that is faithful,
  full and essentially surjective. Stated after the review of #496, before its proof; proved in
  `CaseTyped.ArrowCategory` (`arrowCategoryEquivFinSet_holds`). The bundled interface that the
  review of #498 asks for is there too, beside this property-level statement: the quotient
  hom-types, with identities and composition under explicit `HMGU`, and the comparison as a map on
  them (`CaseHom`, `CaseHom.comp`, `CaseHom.toFun`).

**The role swaps** (G0.roles, an addition: the review of #474, its P1 gate requirement), stated
before any proof wave relies on the transported sequent convention: `polarGalois`, the negations by
role as a Galois connection with their own codomains; `pshSymm`, the symmetry of `P_sh`;
`b18TestFamilies`, the role swap of `posLiteral` and B18's test families, the points and the
co-points; `interpDualC` and `testsDualC`, R00's `interp_dual` and `tests_dual` transported, at the
formula's location; and `arrowSequentTests`, the tests of `⊢ A^⊥, B` as points ⊙ co-points.
`polarGalois`, `b18TestFamilies` and `arrowSequentTests` are proved in `CaseTyped.Roles`, B18's
families by the route of the re-review of #477 (issuecomment-7290506708, §2), and `pshSymm` in
`CaseTyped.Symmetry`. `interpDualC` and `testsDualC` stay open research targets (the same review,
P2): their content at compound formulas needs a probing lemma of its own, and no proof uses them.

**The fixtures** (§3's Gate 0, and the decision's requirement 3), in `CaseTyped.Fixtures`, each a
`Prop` with the script verdict it pins: E1 and E2 against `pred` (H report ll. 16–17, with B4's `N`
as a signature instance); the copycat against `η_B` and `id_B` (H report l. 180); VH's A1, A1b, A2
and A3 (VH report ll. 59–70); Lemma B's counts and verdicts (tfsorts `predict`, ll. 299–304); the
negative singleton, the review's counterexample to the unrestricted Lemma B (the review of #474,
issuecomment-7288615250, P1); `[] ⊎ []` (VET record 7238094827 §2); `id_U ≃_c const û` (VH report
l. 169; H report l. 452); VH's t7 (c2) (VH report l. 253; `VH-t7_common.py` ll. 75–83, and its
output, ll. 7–10); two rays at one `(site, sign)` counting as two; and, added in wave 4 with
`partialMapsRealised`, the anti-diagonal of `2 × 2`, the instance set of no term (DT report §1.5,
l. 225; the review of #488, §3).
D-5 adds two: DT's `P = [+i(x), −o(⋆), −o(⋆)]`, which satisfies both laws on the nose and is no
member (DT report l. 83, ll. 335–340; VDT report ll. 217–223), `Fixtures.fixtureP`; and VDT's
padded identity `[+i(x), −o(x), l]`, an admissible, exhaustive member whose copy composites are
`≃_c` and `~E` but not `~ps` (VDT report ll. 198–205), `Fixtures.fixturePaddedIdentity`, which
calibrates `copyLawLiteral`'s pad-freeness and the joint refinement's reading of pads; both proved
in `CaseTyped.LiteralCalibration`.

**The audit of IC2–IC6 after the correction of Lemma B** (the review of #474). The unrestricted
Lemma B was false, so each target that its record derives from it was re-read: `copoints`,
`typeMembers`, `biorthogonalFormula` with `theorem2Formula`, `memberIffExhaustive` and `exactness`.
Each statement stands, with the reason in its docstring: these targets apply Lemma B only to tests
that some point passes (a co-point, or a test of a non-empty set of points), and such a test has no
`−` ray at the site (`negativeTestRejection`), so the corrected `lemmaB` covers it. None of them was
restated.

**What the multiplicity fixture shows, and why at the level of shadows.** Under H3_c, two rays of
one alternative at one `(site, sign)` can both be linked to one vertex only by two parallel edges,
which form a cycle; a correct saturated diagram with a cycle has covers of every size, with pairwise
distinct shadows (H's (P1), H report ll. 481–484; VH report l. 155). So in a pair with finitely many
classes no such diagram is correct and saturated, and keeping or dropping the multiplicity changes
no verdict there. `Fixtures.fixtureTwoRaysCountTwice` pins it where it acts: two correct saturated
diagrams of one pair, one with the two parallel edges and one with one, which a reading by sets of
labelled edges would identify, lie in different shadow classes; the pair fails, by finiteness.

**Choices made here, where the sources leave them open.**
- *Executions are quantified universally* in `copyLaw` ("every execution of the cut"): executions
  are unique up to presentation, a theorem to come, and `HMGU` gives one. That one exists, and lies
  in the universe, is the separate target `copyLawExecutions`, so that the universal quantifier is
  not vacuous (the review of #474).
- *`≃_c` between tests* (in `copoints`) is `EquivC`, B20's one `≃_c`: the co-point stands in the
  member's slot and the interface tests observe it. The sources compare co-points this way (IF
  report l. 154: "∅ ≄_c ε: the observer [] separates them"), which the symmetry of P_sh (VH report
  l. 255), the target `pshSymm`, proved in `CaseTyped.Symmetry`, makes the same as observing them by
  members.
- *Sites.* The arrows' input is `(0, [])` and their output `(1, [])`, R00's root placement of
  `⊢ A^⊥, B`; the fixtures use the same, and `(2, [])` for an R00 site or a second case-typed site.
  The `×` form adds `(3, [])`, the output of `Diag_B ∘ f` and of `f × f`, of sort `B × B`;
  `(4, [])`, `Diag_A`'s output; `(5, [])`, the input of `f × f` and of the projections; and
  `(6, [])`, the projections' output, cut against `f`'s input.
- *D-5's quantifiers* are `copyLaw`'s: every execution, and every `f × f` (`ProdTwice`, a relation
  like an execution), with existence and adequacy in `copyLawProductExecutions`. `copyLawLiteral`
  reads `copyLaw`'s cuts, so `copyLawExecutions` (proved) already makes its quantifiers
  non-vacuous; `copyLawLiteralErased` reads them for its `⅋` pair, and `copyLawProduct`'s, with
  `copyLawProductExecutions`, for its `×` pair.
- *The cut at `A × A`* (`Diag_A` against `f × f`) is written with the atom `a`: R00's wiring reads
  only the cut formula's leaves (`LocalisedStellar.cutWirePairs`), one here, and the wire's
  variable takes the site's sort, so no atom of sort `A × A` is needed.
- *"The admissible arrows"* of VDT's R2 are read as its R7, the exhaustive admissible arrows (VDT
  report l. 297): `RcAdmissible` and `ExhaustiveAt`. Gate 0's `RcAdmissible` alone has no
  exhaustiveness clause, and R2 is false with it, at a partial determinate arrow (see
  `copyLawLiteral`); the definition is not changed (the review of #492).
- *Copy on the nose* is read in `⅋` form in R2 (`copyLawLiteral`), `copyLaw`'s, as VDT computes it
  for `P` and for the padded identity (VDT report l. 200, l. 218), with R00's
  `PlainSiteEquivalent` for `~ps` (VDT report l. 10: "with pads counted, as R00's
  PlainSiteEquivalent counts them"). R1 (`copyLawLiteralErased`) states each copy pair, the `⅋`
  pair and the `×` pair, as DT's D2(e) and VDT's R1 do. Its `×` pair does not turn on the joint
  refinement's reading of pads: by VDT's report (l. 201), `Diag_B ∘ f` keeps a pad once, while
  `(f × f) ∘ Diag_A` drops it, or doubles it if pads are kept, so a padded arrow fails `~ps` either
  way. Its proof will use the reading taken (`CaseTyped.Execution`).
- *The composite's sites* (D-3). The composite of two arrows at the arrows' placement is taken at
  the arrows' placement too, by relocating its factors as R00's root composition does (`rootOut`,
  `rootIn`): `f`'s output to `(2, [])` and `g`'s input to `(3, [])`, the cut, and the composite's
  input and output staying at `(0, [])` and `(1, [])` (`CompositeRelocations`). The alternative,
  leaving the composite at `(0, [])` and `(3, [])` and relocating it back, would put a third
  relocation in every statement; generalising D1-b and `CaseArrow` to other locations would change
  proved statements. Any relocations that move the two roots so will do (`CompositeExecution` takes
  some), and non-vacuity is for all of them.
- *"Nothing is frozen"* (D-3) is read as: the executions frozen at the cut sites are exactly the
  executions with no freezing (`IsExecution` at the empty set of sites).
- *Principal unifiers* (D-3) are a hypothesis of existence only (`compositionExecutions`); Lemma A
  and the laws on classes hold of every execution that there is, each with its own principal
  solutions.
- *The typing of `M_c^gen`'s arrows* (`arrowCategoryEquivFinSet`; the review of #496: "account for
  the fixed typing assignment/indexing"). An arrow `A → B` lives at `arrowPlacement a b` under any
  `κ` with `κ a = some A` and `κ b = some B`. The target fixes one, `arrowTyping A B` with `a = 0`
  and `b = 1`, so that a hom-set depends on `A` and `B` alone, and it also proves the choice
  immaterial (its first clause), since the sequent reads `κ` at its two atoms only. A composite
  cuts at the atom `1`, `B`'s in `f`'s typing; the atom of a cut is immaterial too (its second
  clause).
- *FinSet_{≠∅}, the comparison's oracle* (`arrowCategoryEquivFinSet`; TFb record 7230026267 §3,
  l. 103: "with FinSet as an oracle only"), without Mathlib: a finite nonempty set is one in
  bijection with some `Fin n`, `n > 0` (`EnumeratesValues`); a function `V_A → V_B` is given by its
  graph (`ValueFunction`), so it composes as a relation, and the identity of `V_A` is the diagonal.
  `V_A` is the predicate `IsValue genSignature A`; no enumeration of it enters the statement.

**Scope of each target.** As in its record: generated finite types (`genSignature`) for TFa's, DT's
and GC's results; any sort signature for Lemma B, for IF's exactness theorem (with its hypotheses: a
finite signature and inhabited sorts, with Z2 built into `InT`) and for `D = D_c`. Single-leaf
stages only: the `×` form of the copy law is stated at the single-leaf product `B × B`
(`copyLawProduct`), and `⅋`-stages are later (plan §3, "⅋-stages").
Conservativity over R00 (plan §1.2 (f)) is a later target too, to be stated on the fragment common
to R00 and R_c⁺, the payloads with no reserved constructor symbol (`NoGenCtor`), not from the
numbering of the symbols (the review of #474).

**What is not claimed here.** That any target or fixture holds: they are statements for review. The
fixtures restate script verdicts; that the definitions reproduce them is what the proofs will check
(plan §5, "Risks": "A spec fixture may disagree with a script verdict"). Gate 0 proves three of
them, elsewhere: `negativeTestRejection` and `Fixtures.fixtureNegativeSingleton` in
`CaseTyped.PointTests`, and `polarGalois` in `CaseTyped.Roles`, which also proves what the other
role swaps get from the definitions alone. Wave 1 proves `pshSymm`, in `CaseTyped.Symmetry`, and
`b18TestFamilies` and `arrowSequentTests`, in `CaseTyped.Roles`; and the fixtures
`Fixtures.fixtureBlankPair`, in `CaseTyped.Examples`, `Fixtures.fixtureA1b`, in
`CaseTyped.RefinementCounterexamples`, `Fixtures.fixtureA1`, `fixtureA2`, `fixtureA3` and
`fixtureTwoRaysCountTwice`, in `CaseTyped.TreeCalibration`, and `Fixtures.fixtureIdU` and
`fixtureT7c2`, in `CaseTyped.ErasureCalibration`. Wave 2 proves `lemmaB`, in
`CaseTyped.ConsumerTests`, `copoints`, in `CaseTyped.CoPoints`, with the fixtures
`fixtureLemmaBCounts` and `fixtureLemmaBVerdicts`, and `copyLawExecutions`, in
`CaseTyped.CopyLawExecutions`; then `typeMembers` and `memberIffExhaustive`, in
`CaseTyped.InternalCompleteness`, and `biorthogonalFormula`, in `CaseTyped.PointBiorthogonals`, at
the generated types, the statements' scope. Wave 3 proves `equivCIffRel`, in
`CaseTyped.ArrowRelations`, and `copyLaw`, in `CaseTyped.CopyLaw`, at the generated types, and
`exactness`, in `CaseTyped.Exactness`, over finite signatures with inhabited bases, its statement's
scope. Wave 4 proves `arrowMembersRcShaped`, in `CaseTyped.Members`, at the generated types,
and `partialMapsRealised`, in `CaseTyped.Realisation`, at the generated types, the statement's
scope, with the fixture `Fixtures.fixtureAntiDiagonal`, there too.
D-3 proves the five composition targets, `compositionExecutions`, `compositionLemmaA`,
`compositionCongr`, `compositionUnits` and `compositionAssoc`, in `CaseTyped.Composition`, at the
generated types, the statements' scope.
Wave 4 also proves D-5's `copyLawProductExecutions`, in `CaseTyped.ProductExecutions`,
`copyLawProduct`, in `CaseTyped.ProductCopyLaw`, and `copyLawLiteral`, in
`CaseTyped.LiteralCopyLaw`, at the generated types. D-5's open part proves `copyLawLiteralErased`,
its `×` pair in `CaseTyped.ProductLiteralCopyLaw` with its `⅋` pair from `CaseTyped.LiteralCopyLaw`,
and the fixtures `Fixtures.fixturePaddedIdentity` and `Fixtures.fixtureP`, in
`CaseTyped.LiteralCalibration`, at the generated types; `P`'s copy and discard laws on the nose
through a direct classification of its diagrams, as spiders. `arrowCategoryEquivFinSet`, the base
follow-up `M_c^gen ≃ FinSet_{≠∅}`, is stated after the review of #496 and proved in
`CaseTyped.ArrowCategory`, at the generated types, the statement's scope. Not claimed: DT's counting
form of the criterion (every fresh variable of a one-value sort, DT report l. 286), the `×` form
beyond R_c shape, VDT's minimality of `P` (an enumeration), or `Adm(A, B)` as a definition of its
own.

**Choice.** D-5's statements mention `WiredCutExecution` (through `LinkDiagram.outputStar` and R00's
`freezeRay`), `parTwice` (through `SiteRelocation.relocate`) or R00's `PlainSiteEquivalent` and
`ErasedEquivalent` (through `forgetSite`), which use `Classical.choice`; `PadFree` and the
fixtures' constellations use none. `arrowCategoryEquivFinSet` mentions `CompositeExecution`, which
uses it through `WiredCutExecution` and `SiteRelocation.relocate`; `arrowTyping`,
`EnumeratesValues` and `ValueFunction` use none.

**Ledger** (plan §4). Scope: base. Targets (kind target; lean target, or proved where
`CaseTyped.PointTests`, `CaseTyped.Roles`, `CaseTyped.Symmetry`, `CaseTyped.ConsumerTests`,
`CaseTyped.CoPoints`, `CaseTyped.CopyLawExecutions`, `CaseTyped.InternalCompleteness`,
`CaseTyped.PointBiorthogonals`, `CaseTyped.ArrowRelations`, `CaseTyped.Exactness`,
`CaseTyped.CopyLaw`, `CaseTyped.Members`, `CaseTyped.Realisation`, `CaseTyped.Composition`,
`CaseTyped.ArrowCategory`, `CaseTyped.ProductExecutions`, `CaseTyped.ProductCopyLaw`,
`CaseTyped.LiteralCopyLaw` or `CaseTyped.ProductLiteralCopyLaw` proves them): `lemmaB` and
`negativeTestRejection` (G0.lemmaB, both proved), `copoints` (G0.copoints, proved), `typeMembers`
(G0.members, proved), `biorthogonalFormula` (G0.biorth, proved), `memberIffExhaustive`
(G0.exhaustive, proved), `exactness` (G3.exact, stated at the base, proved), `equivCIffRel` (G1.eqc,
proved), `partialMapsRealised` and `arrowMembersRcShaped` (G1.rel, both proved), `copyLaw` and
`copyLawExecutions` (G1.D4, both proved), `copyLawProduct`, `copyLawProductExecutions`,
`copyLawLiteral` and `copyLawLiteralErased` (G1.D4, D-5, proved), `dEqualsDc` (G0.DDc),
`compositionExecutions`, `compositionLemmaA`, `compositionCongr`, `compositionUnits` and
`compositionAssoc` (G1.comp, all proved), `arrowCategoryEquivFinSet` (G1.cmor, proved), and
`polarGalois`, `pshSymm`, `b18TestFamilies` and `arrowSequentTests` (proved), `interpDualC` and
`testsDualC` (G0.roles). Calibrations: the fixtures and their constellations,
`fixtureNegativeSingleton`, `fixtureBlankPair`, `fixtureA1`, `fixtureA1b`, `fixtureA2`, `fixtureA3`,
`fixtureIdU`, `fixtureT7c2`, `fixtureTwoRaysCountTwice`, `fixtureLemmaBCounts`,
`fixtureLemmaBVerdicts` and `fixtureAntiDiagonal` (G1.rel) proved; D-5's `fixturePaddedIdentity` and
`fixtureP` (G1.D4) proved, with `starP`, `pointDiscardTest` and `idArrowPadded`. Support:
`rootSite`, `leafSite`, `theorem2Formula` and `PadFree` (G1.D4); `CompositeRelocations` and
`CompositeExecution` (S0.exec), the composite's relocations and its executions; `arrowTyping`
(S0.sequent), the typing fixed for `M_c^gen`'s arrows; `EnumeratesValues` and `ValueFunction`
(G1.cmor), FinSet's finite nonempty sets and functions, the comparison's oracle. Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.Behaviours` (types, co-points, `≃_c`, sequents, arrows) and
`CaseTyped.Execution` (the wired cut, the cut union, `IsExecution`, `HMGU`, `copyStar`,
`discardStar`, `diagStar`, `parTwice`, and D-5's `ProdTwice`, with the projections and the joint
refinement).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Helpers for the statements -/

/-- **The site at the root of conclusion `n`** (ledger S0.sequent), `address (n, [])` (support):
R00's root placement puts the `n`-th formula there. -/
def rootSite (n : Nat) : StableSite := .address (n, [])

/-- **The site at a child of the root of conclusion `n`** (ledger S0.sequent), `address (n, [b])`
(support). -/
def leafSite (n : Nat) (b : Branch) : StableSite := .address (n, [b])

/-- **Theorem 2's formula at `τ`, at the site `o`** (support; ledger G0.biorth; TFa record
7230024791 §3; IF report ll. 157–159, Theorem 2_N): for every set `X` of points of `τ`, a point
`[−o(t)]`, `t ∈ T_τ`, is a member of `X^⊥⊥` iff `⟦t⟧` contains some `⟦x⟧`, `x ∈ X`, and lies inside
their union.

*Audited after the correction of Lemma B* (the review of #474, issuecomment-7288615250): the
statement stands, and did not rest on the unrestricted Lemma B. For `X` empty both sides are false:
every interface test is a test of `X`, and no point passes `[] ⊎ []`. For `X` non-empty, a test of
`X` passes a point, so it has no `−` ray at `o` (`negativeTestRejection`), and the corrected
`lemmaB` gives its shape and its count, which is all the proof reads (TFa record §3). -/
def theorem2Formula (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite) : Prop :=
  ∀ X : SortCtx S → Term signature → Prop, (∀ Γ x, X Γ x → InT S Γ τ x) →
    ∀ Γ t, InT S Γ τ t →
      (membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t) ↔
        (∃ Γ' x, X Γ' x ∧ ∀ v, InstanceSet S Γ' x v → InstanceSet S Γ t v) ∧
          ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v)

/-- **`Φ` is pad-free** (support; ledger G1.D4; VDT report §2, l. 292, R2: "The pad-free admissible
arrows are exactly the pad-free non-empty candidates satisfying copy (~ps) and discard (≃_c)"): no
ray of `Φ` is plain. A pad is a plain ray, an R00 position (B6; plan §1.4, A7), and the plain rays
are what `~E` erases (`LocalisedStellar.erasePlain`) and what `~ps` counts. -/
def PadFree (Φ : RawConstellation signature) : Prop :=
  ∀ k p r, Φ.rayRef k p = some r → ¬ PlainTerm r

/-! ## The targets (plan §3, Gate 0) -/

/-- **IC1, Lemma B, for the tests with no `−` ray at the site** (target, proved in
`CaseTyped.ConsumerTests`: `lemmaB_holds`; ledger G0.lemmaB; TFa record 7230024791 §1, "Why
(Lemma B, checked)", as corrected on 30 November 2026 after the review of #474,
issuecomment-7288615250; TFb's §1.7): against a point `[−o(t)]`, `t ∈ T_τ`, a typed interface
test at `{o : τ}` with no `−` ray at `o` (`NoMinusRayAt`), the pair in `𝒰_c` (typing and H3_c), is,
up to pads and renaming, a family `G` of one-ray consumers with pairwise non-unifiable guards
together with `k` blank stars, and the pair has `[G = ∅, or t unifies with a guard of G] + k`
shadow classes. In this branch every site ray of the test is a `+` ray at `o`, a partner of the
point's ray: H3_c rules out two of them in one star (clause (iii)) and asks the guards of a split to
be disjoint (clause (i)), which give the normal form and the count.

The statement for every test of the universe is false, and so was its source: a test with a `−` ray
at `o` is no such family, since `~E` keeps the sign of a site ray, and every point fails it. That is
the other branch, `negativeTestRejection`, and the review's counterexample is
`Fixtures.fixtureNegativeSingleton`. -/
def lemmaB : Prop :=
  ∀ (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite) (Γ : SortCtx S) (t : Term signature),
    InT S Γ τ t → ∀ T, TestUniverse (Location.single o τ) T → NoMinusRayAt o T →
      PairUniverseCore (Location.single o τ) (point o t) T →
      ∃ (G : GuardFamily S) (k : Nat), WellSortedFamily S τ G ∧ DisjointFamily S G ∧
        LocalisedStellar.ErasedEquivalent T ((familyConsumers o G).disjointUnion (blanks k)) ∧
        (((G = [] ∨ ∃ g ∈ G, LocalisedStellar.Unifiable t g.2) ∧
            ShadowClassCount (Location.single o τ) (point o t) T (1 + k)) ∨
          (¬ (G = [] ∨ ∃ g ∈ G, LocalisedStellar.Unifiable t g.2) ∧
            ShadowClassCount (Location.single o τ) (point o t) T k))

/-- **IC1's other branch: the negative-test rejection** (target; ledger G0.lemmaB; TFa record
7230024791 §1, as corrected on 30 November 2026 after the review of #474,
issuecomment-7288615250, P1): at the single case-typed site `{o : τ}`, a test of the universe with a
`−` ray at `o`
- has no `+` ray at `o`: at a case-typed site any two site rays of opposite signs are dual under
  `D_c` (typed duality), and a test has no internal links (`NoInternalLinks`);
- is failed by every point `[−o(t)]`, `t ∈ T_τ`: the pair has at least two shadow classes, so not
  exactly one. No ray of `[−o(t)] ⊎ T` has a partner, since every site ray of either side is a `−`
  ray at `o`; so its correct saturated diagrams are its stars, standing apart, the point's and at
  least one of the test's.

"At least two" is the lower bound: every count of the shadow classes is at least `2`. With finite
support the classes are exactly the stars of `[−o(t)] ⊎ T`, so a count exists; this target claims
only the bound. -/
def negativeTestRejection : Prop :=
  ∀ (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite) (T : RawConstellation signature),
    TestUniverse (Location.single o τ) T → LocalisedStellar.HasSiteRay T false o →
      ¬ LocalisedStellar.HasSiteRay T true o ∧
        ∀ (Γ : SortCtx S) (t : Term signature), InT S Γ τ t →
          (∀ n, ShadowClassCount (Location.single o τ) (point o t) T n → 2 ≤ n) ∧
            ¬ PSh (Location.single o τ) (point o t) T

/-- **IC2, G2′, the co-points** (target, proved in `CaseTyped.CoPoints`: `copoints_holds`; ledger
G0.copoints; TFa record 7230024791 §1): at a generated type `τ` at its own site `o`, the tests that
every member of `⟦τ⟧` passes are, up to pads and renaming, `∅` and the nonempty exhaustive disjoint
families of consumers (the total single consumers, `ε` among them, and the exhaustive splits); and
each is `≃_c` to `∅` or to `ε` (by η-ref).

*Audited after the correction of Lemma B* (the review of #474, issuecomment-7288615250): the
statement stands. Its proof applies Lemma B to co-points only, and a co-point passes every point of
`⟦τ⟧`, the closed points among them (the generated types are inhabited); so it has no `−` ray at `o`
(`negativeTestRejection`), and the corrected `lemmaB` applies. TFa's classification already excludes
the tests with a `−` ray (record 7230024791 §1: "No test with a blank star, a − ray, … is a
co-point"). -/
def copoints : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite) (T : RawConstellation signature),
    (coPoints τ o T ↔ TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily genSignature, G ≠ [] ∧ WellSortedFamily genSignature τ G ∧
          DisjointFamily genSignature G ∧ ExhaustiveFamily genSignature τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G))) ∧
    (coPoints τ o T → EquivC (Location.single o τ) T (emptyConstellation signature) ∨
      EquivC (Location.single o τ) T (discardStar o))

/-- **IC3, G1 and IC5, the members of a type** (target, proved in `CaseTyped.InternalCompleteness`:
`typeMembers_holds`; ledger G0.members; TFa record 7230024791 §3): the members of
`⟦τ⟧ = Bas_τ^⊥⊥` at `{o : τ}`, in the typed universe, are exactly the constellations of the universe
that are, up to pads and renaming, a point `[−o(t)]` with `t ∈ T_τ`: generic, partial and
correlated points included.

*Audited after the correction of Lemma B* (the review of #474, issuecomment-7288615250): the
statement stands. Its (⇒) half rests on a member passing `∅` and `ε`, which forces one star with one
`−` ray (TFa record §3), and on `ε` being a test of the closed points, a case of the corrected
`lemmaB` (`ε` has no `−` ray). Its (⇐) half is that every point passes every co-point, through
`copoints`, audited above. -/
def typeMembers : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite) (Φ : RawConstellation signature),
    caseType τ o Φ ↔ UniverseOne (Location.single o τ) Φ ∧
      ∃ Γ t, InT genSignature Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t)

/-- **IC5, Theorem 2, the biorthogonal formula** (target, proved in `CaseTyped.PointBiorthogonals`:
`biorthogonalFormula_holds`; ledger G0.biorth; TFa record 7230024791 §3): at every generated type,
`X^⊥⊥` is given by instance sets, for every set `X` of points.

*Audited after the correction of Lemma B*: the statement stands; see `theorem2Formula`, which reads
Lemma B only for the tests of a non-empty set of points, and those have no `−` ray at `o`. -/
def biorthogonalFormula : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite), theorem2Formula genSignature τ o

/-- **IC6, member iff exhaustive**, (TS-H4) = (J-H6) (target, proved in
`CaseTyped.InternalCompleteness`: `memberIffExhaustive_holds`; ledger G0.exhaustive; TFa record
7230024791 §1): an R_c-admissible arrow `A → B` between generated types is a member of `⊢ A^⊥, B`
exactly when it is exhaustive at its input. `RcAdmissible` excludes `∅` at the arrows' placement
(`exists_occurs_of_rcShaped`), so the (⇒) test needs no separate case for it.

*Audited after the correction of Lemma B* (the review of #474, issuecomment-7288615250): the
statement stands. Lemma B enters only through the co-points (`copoints`, audited above). TFa's proof
reads the sequent's tests as the points at the input with the co-points at the output (B18); its
(⇒) test, a point that no guard covers with `∅`, is one of them. That reading is the role swap of
the transported sequent convention, which this proof now needs as targets of their own:
`arrowSequentTests`, which follows from `b18TestFamilies`; both are proved, in `CaseTyped.Roles`. -/
def memberIffExhaustive : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, RcAdmissible κ (arrowPlacement a b) f →
      (arrowSequent κ a b f ↔ ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f)

/-- **J1, DT's D1-a: every member of `⊢ A^⊥, B` is an exhaustive R_c-shaped arrow** (target,
proved in `CaseTyped.Members`: `arrowMembersRcShaped_holds`; ledger G1.rel, the synthesis's
"members as total relations with realisable fibres", of which this is the syntactic half; DT
report §1.4, ll. 168–191: "a typed Φ located at {i, o} is a member iff,
after removing pads, Φ = {[+i(π_k), −o(t_k)]}, K ≠ ∅, with pairwise non-unifiable guards covering
V_A" (l. 173), and §0, ll. 41–45; VDT report l. 19 and claim 2, ll. 113–135, which re-derives
(⇒) and finds no counterexample in its search, from l. 130; DT/GC record 7236434619 §1, "Members
(D1-a) [checked in outline]"; VDT record 7238091634 §1): between generated types, at any
assignment `κ` of sorts to atoms, every member `f` of `⊢ A^⊥, B` (`arrowSequent`, whose members
lie in the members' universe `MemberUniverse`: typed at `{i : A, o : B}`, with finite support) is
R_c-shaped at the arrows' placement and exhaustive at its input `i = (0, [])`.

*Presentation: none.* DT removes pads first. `RcShaped` admits them inside the arrow stars (R00's
`AdmissibleShaped`, branch by branch, allows plain rays, and the typing makes them R00 payloads),
and a member carries no other pad: no blank star, no star of pads alone, no bystander star, since
every star of an R_c-shaped arrow at this placement holds a `+` ray at the input
(`RcShaped.oneInput`). So the statement holds on the nose, with no erasure (`~E`) and no change of
presentation. DT's "No member has a bystander star, a blank star, two rays at one site, or both
signs at a site" (DT report l. 44) is part of it: `RcShaped` excludes each.

*Its proof follows DT's (⇒)* (DT report ll. 175–184; VDT report ll. 117–126): only the tests
`[−i(c)] ⊎ ∅` and `[−i(c)] ⊎ ε` of the sequent (`arrowSequentTests`), `c` closed, by H3_c and the
class counts. The converse is IC6 on R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`, the review
of #492), so with it this target gives DT's D1-a as stated, an iff: the members of `⊢ A^⊥, B` are
exactly its exhaustive R_c-shaped arrows (`arrowSequent_iff_rcShaped_exhaustiveAt`, in
`CaseTyped.Members`).

*Scope, and what is not claimed.* Single-leaf generated types (`genSignature`), every `κ` with
`κ a = some A` and `κ b = some B`, `a = b` included. Not other sort signatures: the tests above
need a closed value of `A`, which an empty sort lacks. Not `⅋`-codomains or
`⅋`-domains (DT's D1 at a `⅋`-stage, DT §3), and not non-located constellations. Nothing about
`≃_c`: that the member classes are the total maps `V_A → Real⁺(B)` is D1-b with D1-c. -/
def arrowMembersRcShaped : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, arrowSequent κ a b f →
      RcShaped κ (arrowPlacement a b) f ∧
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f

/-- **IC7, IF's exactness theorem** (target, proved in `CaseTyped.Exactness`: `exactness_holds`;
ledger G3.exact; IF report §1.3, ll. 168–171; IF record 7238256438 §2; VIF report l. 13): over a
finite sort signature with every base sort inhabited, and Z2 (built into `InT`), at every sort `τ`:
(i) Theorem 2's formula holds for every set of points ⟺ (ii) for every `t ∈ T_τ`, `V_τ ∖ ⟦t⟧` is
empty or realisable ⟺ (iii) no `t ∈ T_τ` repeats a variable of an infinite sort.

*Audited after the correction of Lemma B* (the review of #474, issuecomment-7288615250): the
statement stands. Its (i) is `theorem2Formula`, whose audit carries over to every sort signature:
Lemma B is read only for the tests of a non-empty set of points, which have no `−` ray at `o`; (ii)
and (iii) are about patterns alone. -/
def exactness : Prop :=
  ∀ (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite), FiniteCtors S → BasesInhabited S →
    (theorem2Formula S τ o ↔ ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t) ∧
      ((∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t) ↔
        ∀ Γ t, InT S Γ τ t → ¬ RepeatsInfiniteVar S Γ t)

/-- **D-2, D1-b: `≃_c` is equality of the relations** (target, proved in
`CaseTyped.ArrowRelations`: `equivCIffRel_holds`; ledger G1.eqc; DT/GC record 7236434619 §1; DT
report §1.5, ll. 193–219): two non-empty R_c-shaped candidates at `{i : A, o : B}`, between
generated types, are `≃_c` exactly when their closed-point relations `R_f` are equal. -/
def equivCIffRel : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f g, RcShaped κ (arrowPlacement a b) f →
      RcShaped κ (arrowPlacement a b) g → (∃ k, (f k).isSome) → (∃ k, (g k).isSome) →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)

/-- **D1-c, its second half: every nonempty partial map `V_A ⇀ Real⁺(B)` is the relation of a
candidate** (target, proved in `CaseTyped.Realisation`: `partialMapsRealised_holds`, by DT's ground
split; ledger G1.rel; DT report l. 16, "Real⁺(B) = {⟦t⟧ : t ∈ T_B}", and §1.5, ll. 221–222,
Corollary D1-c: "Member classes correspond to total maps V_A → Real⁺(B), realised by ground splits
with t_c chosen so that ⟦t_c⟧ = φ(c). Candidate classes correspond to partial maps";
DT/GC record 7236434619 §1; VDT report, claim 3, ll. 152–182; the review of #488, §3, "P2 /
next-target correction"): between generated types, at `{i : A, o : B}`, every nonempty partial map
from `V_A` to DT's `Real⁺(B)` is the relation `R_f` of a non-empty R_c-shaped candidate `f`.

*The partial map, presented.* Its domain is the list `dom` of closed values of `A`, nonempty and
with no repetition, and its value at `c ∈ dom` is the instance set `⟦u c⟧` of the term `u c` of
`T_B` under the sort context `Γ c`; outside `dom`, `Γ` and `u` are not read. `R_f` is to relate
`x` to `y` exactly when `x ∈ dom` and `y ∈ ⟦u x⟧`. Every nonempty partial map `V_A ⇀ Real⁺(B)` has
such a presentation: `V_A` is finite at the generated types, so the domain is a finite list, and
each value, an element of `Real⁺(B)`, is the instance set of some term of `T_B`. `Real⁺(B)` is
extensional: two terms with one instance set present the same map.

*The domain is nonempty* (the review of #488: "the planned second half should say every nonempty
partial map V_A ⇀ Real⁺(B)"). A non-empty R_c-shaped candidate has a nonempty relation
(`exists_arrowRel_of_rcShaped`, in `CaseTyped.Realisation`), so the empty partial map is the
relation of no candidate of this domain: no empty arrow is added, and `RcShaped` is not weakened.
For total maps the distinction disappears, every generated type being inhabited.

*What is not claimed.* That the candidates' classes are the hom-sets of `M_c^gen`, fullness, or
composition (the review of #488, §3): which constellations are the members of `⊢ A^⊥, B` is D1-a
(`arrowMembersRcShaped`), and IC6 was stated on `RcAdmissible` (`memberIffExhaustive`), as the
review of #488 found it; #492 has since extended it to R_c-shaped arrows
(`arrowSequent_iff_exhaustiveAt`). With D1-b (`equivCIffRel`) and D1-c's first half, this makes
`f ↦ R_f` a one-to-one correspondence of candidate classes with the nonempty partial maps
(`candidateClasses_correspond`, in `CaseTyped.Realisation`), not of the arrows; with D1-a, the
member classes correspond to the total maps (`memberClasses_correspond`, in `CaseTyped.Members`).
Nor that `Real⁺(B)` is every nonempty set of closed values of `B`: it is not
(`Fixtures.fixtureAntiDiagonal`). -/
def partialMapsRealised : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B →
    ∀ (dom : List (Term signature)) (Γ : Term signature → SortCtx genSignature)
      (u : Term signature → Term signature), dom ≠ [] → dom.Nodup →
      (∀ c ∈ dom, IsValue genSignature A c ∧ InT genSignature (Γ c) B (u c)) →
      ∃ f, RcShaped κ (arrowPlacement a b) f ∧ (∃ k, (f k).isSome) ∧
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          x ∈ dom ∧ InstanceSet genSignature (Γ x) (u x) y

/-- **D-4, the copy and discard laws** (target, proved in `CaseTyped.CopyLaw`: `copyLaw_holds`;
ledger G1.D4; DT/GC record 7236434619 §1; DT report §§1.8–1.9, D2 and D3, as VDT corrects them,
7238091634 §3): with principal unifiers, for a non-empty
R_c-shaped candidate `f : A → B` between generated types, at `i = (0, [])` and `o = (1, [])`:
- *copy*, in `⅋` form: `δ_B ∘ f ≃_c (f ⅋ f) ∘ δ_A` at `{i : A, (3, [l]) : B, (3, [r]) : B}` iff
  every fibre of `R_f` has at most one element. `δ_B` is `copyStar` from `(2, [])` to `(3, [l])` and
  `(3, [r])`, cut against `f` at `B` (`(1, [])` against `(2, [])`); `δ_A` is `copyStar` from `i` to
  `(4, [l])` and `(4, [r])`, cut at `A ⅋ A` (`(4, [])` against `(5, [])`) against `f ⅋ f`, the
  copies of `f` relocated by `ρ₀` (to `(5, [l])` and `(3, [l])`) and `ρ₁` (to `(5, [r])` and
  `(3, [r])`);
- *discard*: `ε_B ∘ f ≃_c ε_A` at `{i : A}` iff `f` is exhaustive; `ε_B` is `discardStar (2, [])`,
  cut at `B` as above, and `ε_A` is `discardStar i`.

The executions are quantified universally, for independence of the representative; that they exist
on this domain and lie in the universe, so that neither side holds by vacuity, is the separate
target `copyLawExecutions` (the review of #474). -/
def copyLaw : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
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
        ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') ∧
      ((∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
          EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0))) ↔
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f)

/-- **`copyLaw`'s executions exist and are adequate** (target; ledger G1.D4; the review of #474,
issuecomment-7288615250: "add a separate execution existence/adequacy target on its domain so the
law cannot be certified by vacuity"): with principal unifiers, on `copyLaw`'s domain (the same
hypotheses), each of its three cuts, `δ_B ∘ f`, `(f ⅋ f) ∘ δ_A` and `ε_B ∘ f`, has an execution in
the sense of `IsExecution` (`WiredCutExecution`: one star for each diagram class of the cut union, a
variant of the frozen actualisation of a representative); and every execution of each lies in the
members' universe at the location where `copyLaw` compares it, typed and with finite support.

Without the first clause, `copyLaw`'s quantification over executions would hold because there is
none; without the second, its `≃_c` would hold because both sides fail every test. Both are expected
on this domain: an R_c-shaped `f` has one input and one output ray in each star, so every cut ray
meets a wire, each diagram class is one star of `f` (two, one from each copy, for `f ⅋ f`) with its
wires and the copy or the discard, nothing is frozen, and the actualised payloads keep their
sorts.

Proved in wave 2: `copyLawExecutions_holds`, in `CaseTyped.CopyLawExecutions`, for every
representative and every principal solution that `IsExecution` admits. Under `D`, not `D_c`, the
classes are as expected; for `f ⅋ f` the two copies carry the same star of `f`, since the split
shape that `RcShaped` asks keeps the input guards of two stars from unifying. -/
def copyLawExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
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

/-! ## D-5: the `×` form, the literal form and the erased form of the copy law (plan §3, D-5) -/

/-- **D-5, the copy law in `×` form** (target, proved in `CaseTyped.ProductCopyLaw`:
`copyLawProduct_holds`; ledger G1.D4; DT report §0, l. 58: "Diag_B∘f and
(f×f)∘Diag_A are analogous, with outputs pair(t_k, t_k) and pair(t_k, t̃_k)"; §1.8, ll. 268–286,
with l. 273, "f×f is the joint refinement of the executed f∘π₁ and f∘π₂ (TFb R7), which is
supplied", and l. 285, "Location and equality: {i, o0, o1}, or {i, o: B×B}; ≃_c"; DT/GC record
7236434619 §1; VDT report l. 24, claim 4b confirmed): with principal unifiers, for a non-empty
R_c-shaped candidate `f : A → B` between generated types, at `i = (0, [])` and `o = (1, [])`,
every execution of `Diag_B ∘ f` is `≃_c` to every execution of `(f × f) ∘ Diag_A`, for every
`f × f`, at `{i : A, (3, []) : B × B}`, iff every fibre of `R_f` has at most one element.
- `Diag_B` is `diagStar` from `(2, [])` to `(3, [])`, cut against `f` at `B` (`(1, [])` against
  `(2, [])`), as `copyLaw`'s `δ_B` is.
- `f × f` is `ProdTwice` from `(5, [])` to `(3, [])`: a joint refinement of executions of `f ∘ π₁`
  and `f ∘ π₂`, the projections from `(5, [])` to `(6, [])`, each cut against `f`'s input at `A`
  (`(6, [])` against `(0, [])`). `f` keeps its sites, so no relocation enters, unlike `copyLaw`'s
  `f ⅋ f`.
- `Diag_A` is `diagStar` from `i` to `(4, [])`, cut against `f × f` at `A × A` (`(4, [])` against
  `(5, [])`). That cut is written with the atom `a`: R00's wiring reads only the cut formula's
  leaves (`LocalisedStellar.cutWirePairs`), one here, and the wire's variable takes the site's
  sort, sorts being per star; no atom of sort `A × A` is needed.

The criterion is `copyLaw`'s, read at `B × B`: `R_{Diag∘f}(c)` is the diagonal `{pair(d, d) : d ∈
R_f(c)}` and `R_{(f×f)∘Diag}(c)` the square `{pair(d, d') : d, d' ∈ R_f(c)}` (DT report l. 282, in
`⅋` form). As in `copyLaw`, the executions are quantified universally, and so is `f × f`, a relation
like an execution; that they exist on this domain and lie in the universe, so that neither side
holds by vacuity, is the separate target `copyLawProductExecutions`. There is no discard clause:
`ε` has no `×` form. Not claimed: the `×` form beyond R_c shape (for DT's `P` it is undefined,
`Fixtures.fixtureP`). On the nose and up to erasure, the `×` form is R1's `×` pair, in
`copyLawLiteralErased`, which `Fixtures.fixturePaddedIdentity` calibrates. -/
def copyLawProduct : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
      ((∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (diagStar (rootSite 2) (rootSite 3)) E₁ →
          ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
          WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
          EquivC ((Location.single (rootSite 0) A).union (Location.single (rootSite 3) (.prod B B)))
            E₁ E₂) ↔
        ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')

/-- **`copyLawProduct`'s constructions exist and are adequate** (target, proved in
`CaseTyped.ProductExecutions`: `copyLawProductExecutions_holds`; ledger G1.D4; the review of
#474, issuecomment-7288615250: "add a separate execution existence/adequacy target on its domain so
the law cannot be certified by vacuity", as `copyLawExecutions` is for `copyLaw`): with principal
unifiers, on `copyLawProduct`'s domain (the same hypotheses), `Diag_B ∘ f` has an execution, and
every execution of it lies in the members' universe at `{i : A, (3, []) : B × B}`, typed and with
finite support; `f × f` exists (`ProdTwice`); and for every `f × f`, `(f × f) ∘ Diag_A` has an
execution, every one in the same universe.

Without the existence clauses `copyLawProduct`'s quantifiers could hold because there is nothing to
quantify over; without the universe clauses its `≃_c` could hold because both sides fail every
test. All are expected on this domain: `Diag_B ∘ f` is `copyLaw`'s `δ_B ∘ f` with one output, so
its stars are `[+i(π_k), −(3, [])(pair(t_k, t_k))]` with `f`'s pads; `f ∘ π₁` and `f ∘ π₂` are one
chain per star of `f`, `[+(5, [])(pair(π_k, y)), −o(t_k)]` and `[+(5, [])(pair(x, π_l)),
−o(t_l)]`, arrow stars, so that `HMGU` gives their joint refinement, whose guards
`pair(π_k, π'_l)` are pairwise apart; and a correct diagram of `(f × f) ∘ Diag_A` unifies
`pair(x, x)` with `pair(π_k, π'_l)`, so `k = l`, by B10's disjoint guards. -/
def copyLawProductExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
      ((∃ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
          ∀ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (diagStar (rootSite 2) (rootSite 3)) E₁ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              (Location.single (rootSite 3) (.prod B B))) E₁) ∧
      (∃ F, ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) ∧
      ∀ F, ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        (∃ E₂, WiredCutExecution (.negAtom a) (4, []) (5, [])
            (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
          ∀ E₂, WiredCutExecution (.negAtom a) (4, []) (5, [])
            (diagStar (rootSite 0) (rootSite 4)) F E₂ →
            MemberUniverse ((Location.single (rootSite 0) A).union
              (Location.single (rootSite 3) (.prod B B))) E₂

/-- **VDT's R2, D4 on the nose** (target, proved in `CaseTyped.LiteralCopyLaw`:
`copyLawLiteral_holds`; ledger G1.D4; VDT report §2, l. 292: "R2, D4 on the nose.
'The pad-free admissible arrows are exactly the pad-free non-empty candidates satisfying copy (~ps)
and discard (≃_c)'"; DT report §1.10, l. 333, the statement R2 repairs; VDT report l. 25, claim 4c,
and ll. 198–205, its counterexample, `Fixtures.fixturePaddedIdentity`): with principal unifiers,
for a non-empty, pad-free R_c-shaped candidate `f : A → B` between generated types, `f` is
R_c-admissible and exhaustive iff every execution of `δ_B ∘ f` is `~ps` to every execution of
`(f ⅋ f) ∘ δ_A` (R00's `PlainSiteEquivalent`, which counts pads, as VDT's scope, l. 10, reads
`~ps`) and every execution of `ε_B ∘ f` is `≃_c` to `ε_A` at `{i : A}`. The cuts, sites and
relocations are `copyLaw`'s, and `copyLawExecutions` makes the quantifiers non-vacuous.

*The admissible arrows* are read as VDT's R7 (l. 297, "Define Adm(A, B) as the exhaustive
admissible arrows"): R_c-admissible and exhaustive, which `memberIffExhaustive` (proved) makes the
R_c-admissible members, `CaseArrow`. Gate 0's `RcAdmissible` alone has no exhaustiveness clause,
and with it the statement is false: a partial determinate arrow, as `[+i(inl ⋆), −o(⋆)]` at
`1 + 1 → 1`, is pad-free, R_c-admissible and literally determinate, so it satisfies copy on the
nose, but it fails discard. *Copy on the nose* is read in `⅋` form, `copyLaw`'s, as VDT computes
it for `P` (l. 218) and for the padded identity (l. 200). On the nose it is literal determinacy:
with no pad, a variable permutation matching the two composites matches star `k` with star `k`
(the guards are apart), and cannot both share and separate a fresh output variable (DT report
l. 294); without the pad-freeness the statement is false (`Fixtures.fixturePaddedIdentity`:
`δ ∘ f` carries the pad once, `(f ⅋ f) ∘ δ` twice). -/
def copyLawLiteral : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) → PadFree f →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((RcAdmissible κ (arrowPlacement a b) f ∧
          ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f) ↔
        (∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
              (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
            WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
              (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
            LocalisedStellar.PlainSiteEquivalent E₁ E₂) ∧
          ∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
            EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0)))

/-- **VDT's R1, each copy pair on the nose and up to erasure** (target, proved in
`CaseTyped.ProductLiteralCopyLaw`: `copyLawLiteralErased_holds`, with its `⅋` pair from
`CaseTyped.LiteralCopyLaw`; ledger G1.D4; VDT report
§2, l. 291: "R1, D2(e). For f ≠ ∅, each pair is ~ps iff f is pad-free and no output has a fresh
variable. Each pair is ~E iff no output has a fresh variable."; DT report §1.8 (e), ll. 292–294,
the statement R1 repairs; VDT report ll. 198–205): with principal unifiers, for a non-empty
R_c-shaped candidate `f : A → B` between generated types, pads allowed, each copy pair is `~ps`
iff `f` is pad-free and literally determinate (`Determinate`: every case-typed variable of a star
occurs in its input payload, so no output has a fresh variable), and `~E` (R00's
`ErasedEquivalent`, pads erased) iff `f` is literally determinate. A pair is `~ps`, or `~E`, when
every execution of its first composite is so to every execution of its second.
- *The `⅋` pair*, `δ_B ∘ f` and `(f ⅋ f) ∘ δ_A`, at `copyLaw`'s cuts, sites and relocations;
  `copyLawExecutions` makes its quantifiers non-vacuous.
- *The `×` pair*, `Diag_B ∘ f` and `(f × f) ∘ Diag_A`, for every `f × f`, at `copyLawProduct`'s
  cuts and sites; `copyLawProductExecutions` makes its quantifiers non-vacuous.

*Each pair* is DT's: the `⅋` pair at `{i, o0, o1}` and the `×` pair at `{i, o: B×B}` (DT report
l. 58 and l. 285). TFb computed the `×` pair on the nose for determinate arrows without pads (TFb
report l. 314: "(f×f)∘Diag ~ps Diag∘f: 80/80"). For a padded arrow it fails `~ps` under either
reading of the joint refinement's pads: `Diag_B ∘ f` keeps the pad once, while `(f × f) ∘ Diag_A`
drops it, as `jointStar` reads DT's rule, or doubles it, if pads are kept (VDT report l. 201).

An addition to the brief's list of D-5's targets: the reviews of #490 ("The literal/erasure laws
need the pad-multiplicity condition from VDT") and of #492 (open: "D5 (product/literal/erasure and
P)") name the erased law beside the literal one, and R1 states the two together. The `~E` half
needs no pad condition: erasure drops the pads, one copy in `δ ∘ f` and two in `(f ⅋ f) ∘ δ`, one
in `Diag ∘ f` and none in `(f × f) ∘ Diag`. -/
def copyLawLiteralErased : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
    (∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          LocalisedStellar.PlainSiteEquivalent E₁ E₂) ↔
        PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f) ∧
      ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          LocalisedStellar.ErasedEquivalent E₁ E₂) ↔
        Determinate (arrowLocation κ a b) (arrowPlacement a b) f)) ∧
    ((∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        LocalisedStellar.PlainSiteEquivalent E₁ E₂) ↔
      PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f) ∧
    ((∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        LocalisedStellar.ErasedEquivalent E₁ E₂) ↔
      Determinate (arrowLocation κ a b) (arrowPlacement a b) f)

/-- **`D = D_c` on the admissible wired-cut domain** (target; ledger G0.DDc, an addition: the
decision's requirement 5; H's T3 setting, H report ll. 257–289; H report l. 189 and VH report §1.2
(a), ll. 95–97: "the wiring's payloads are variables"): for R_c-admissible `f`, with `A` at `w`, and
`g`, with `A^⊥` at `w'`, at apart addresses, any two rays of the cut union `f ⊎ K ⊎ g` are linked by
ES2022's `D` exactly when they are linked by the typed `D_c` at the union of the two placements'
locations. No definition assumes it: execution uses `D`. -/
def dEqualsDc : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (A : Formula) (w w' : SequentVertex)
    (Θf Θg : Placement) (f g : RawConstellation signature),
    PlacedApart ((A, w) :: (A.dual, w') :: (Θf ++ Θg)) →
    RcAdmissible κ ((A, w) :: Θf) f → RcAdmissible κ ((A.dual, w') :: Θg) g →
    ∀ k p j q x y, (cutUnion A w w' f g).rayRef k p = some x →
      (cutUnion A w w' f g).rayRef j q = some y →
      (DualD x y ↔ DualC ((placedLocation κ ((A, w) :: Θf)).union
        (placedLocation κ ((A.dual, w') :: Θg))) x y)

/-! ## Composition of case-defined arrows (D-3; the review of #492)

`M_c^gen`'s arrows `A → B` are the case-defined arrows (`CaseArrow`, B23), and two of them compose
by B21: the wired cut of `f : A → B` against `g : B → C`, executed under ES2022's `D`, leftovers
frozen. Both stand at the arrows' placement, so the cut first moves `f`'s output and `g`'s input
apart, as R00's root composition does (`LocalisedStellar.AdmissibleCategory`'s `rootComp`, with
`rootOut` and `rootIn`): the composite is then at the arrows' placement of `⊢ A^⊥, C`, where D1-b
(`equivCIffRel`) and `CaseArrow` are stated, and it can be cut again. Lemma A (H's T3) is stated for
every execution, with its non-vacuity apart; the laws on classes follow it. -/

/-- **The relocations of a composite** (support; ledger S0.exec; R00's `rootOut` and `rootIn`,
`LocalisedStellar.AdmissibleCategory`): `ρ₀` keeps the root `0` and moves the root `1` to the root
`2`; `ρ₁` moves the root `0` to the root `3` and keeps the root `1`. Relocated by them, `f`'s output
and `g`'s input are the cut, `B` at `(2, [])` against `B^⊥` at `(3, [])`, apart from the composite's
input and output, which stay at `(0, [])` and `(1, [])`. The relocations are otherwise free: an
arrow's rays are at its two roots or plain, so only these four values act on it. -/
def CompositeRelocations (ρ₀ ρ₁ : SiteRelocation) : Prop :=
  ρ₀.map (rootSite 0) = rootSite 0 ∧ ρ₀.map (rootSite 1) = rootSite 2 ∧
    ρ₁.map (rootSite 0) = rootSite 3 ∧ ρ₁.map (rootSite 1) = rootSite 1

/-- **`E` is a composite `g ∘ f` by execution** (support; ledger S0.exec; B21, H report ll. 187–189;
VH report §1.2, ll. 94–105): for some relocations of the composite (`CompositeRelocations`), `E`
executes, under ES2022's `D`, the wired cut of `f`, relocated by `ρ₀`, against `g`, relocated by
`ρ₁`, cut at `B` (the atom `b`), `(2, [])` against `(3, [])`, its leftovers frozen at the cut sites
(`WiredCutExecution`). For `f : A → B` and `g : B → C` at the arrows' placement, the composite is
at the arrows' placement of `⊢ A^⊥, C`. -/
def CompositeExecution (b : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ ∧
    WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E

/-- **D-3, non-vacuity: the composites of case-defined arrows exist and lie in the universe**
(target, proved in `CaseTyped.Composition`: `compositionExecutions_holds`; ledger G1.comp; the
review of #492, "Proceed with … composition", and the review of #474's rule that a law over
executions be paired with their existence, as `copyLawExecutions` is with `copyLaw`): with
principal unifiers, for case-defined `f : A → B` and `g : B → C` (`CaseArrow`)
between generated types,
- relocations of the composite exist (`CompositeRelocations`);
- for every choice of them the wired cut has an execution (`WiredCutExecution`);
- every composite (`CompositeExecution`) is in the members' universe at `⊢ A^⊥, C`: typed, with
  finite support.
So `compositionLemmaA` and the laws on classes, which quantify over every composite, cannot hold by
vacuity. -/
def compositionExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁) ∧
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
        ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
      ∀ E, CompositeExecution b f g E → MemberUniverse (arrowLocation κ a c) E

/-- **D-3, Lemma A for case-defined arrows** (target, proved in `CaseTyped.Composition`:
`compositionLemmaA_holds`; ledger G1.comp; H's T3, H report ll. 258–271, with its calibrations,
ll. 273–289; VH report §1.2, ll. 94–131; TFb report §1.10, ll. 376–379, TS's Lemma A; VDT report
l. 214, and its repair R6, l. 296; DT report l. 332): for case-defined
`f : A → B` and `g : B → C` between generated types,
- *nothing is frozen*: for every choice of relocations of the composite, the executions of the
  wired cut, frozen at the cut sites as B21 asks, are exactly its executions with no freezing (H
  report l. 189; VH report l. 105; TFb report l. 377, "0 frozen rays");
- every composite `E` is a case-defined arrow `A → C` at the arrows' placement: R_c-admissible, so
  typed, with pairwise disjoint guards and determinate (T3 (b)), and a member of `⊢ A^⊥, C`, so
  exhaustive (T3 (c));
- its relation is the composite relation, `R_E = R_g ∘ R_f` (DT report l. 332; T3 (c): "every
  ground input matches exactly one composite alternative, which outputs g(f(v))").

The guards are disjoint in VDT's per-input wording (R6): "For each closed input, the output instance
meets at most one guard". DT's wording, that an output with only one-value fresh variables meets at
most one guard, is false as worded (VDT report l. 215: id_2's output x meets both guards of η_2),
and is not claimed; nor is T3 (a)'s count of saturated diagrams, (d) up to `~ps`, or anything for
candidates that are not determinate (TFb report l. 379: "disjointness needs a determinate first
factor") or at generic points (DT report ll. 403–405). Principal unifiers are not assumed: each
execution brings its own principal solutions (`IsExecution`), and existence is
`compositionExecutions`. -/
def compositionLemmaA : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∀ E,
        WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
          IsExecution DualD (fun _ => False)
            (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E) ∧
      ∀ E, CompositeExecution b f g E → CaseArrow κ a c E ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
            ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z

/-- **Composition on classes: `≃_c` is a congruence** (target, proved in `CaseTyped.Composition`:
`compositionCongr_holds`; ledger G1.comp; DT report §1.10, l. 332: "Composition by execution is
well defined on these classes"; GC's C3 (a), DT/GC record
7236434619 §2, "≃ is a congruence", here for case-defined arrows under plain execution): for
case-defined `f, f' : A → B` and `g, g' : B → C` between generated types with `f ≃_c f'` and
`g ≃_c g'`, every composite of `f` and `g` is `≃_c` to every composite of `f'` and `g'`, at
`⊢ A^⊥, C`. With `f = f'` and `g = g'`, any two executions of one composite are `≃_c`. -/
def compositionCongr : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f f' g g', CaseArrow κ a b f → CaseArrow κ a b f' → CaseArrow κ b c g →
      CaseArrow κ b c g' → EquivC (arrowLocation κ a b) f f' →
      EquivC (arrowLocation κ b c) g g' →
      ∀ E E', CompositeExecution b f g E → CompositeExecution b f' g' E' →
        EquivC (arrowLocation κ a c) E E'

/-- **Composition on classes: the identity is a unit up to `≃_c`** (target, proved in
`CaseTyped.Composition`: `compositionUnits_holds`; ledger G1.comp; DT report l. 332; TFb report
l. 379: "The units are ~ps for the single-star identity only; the η-split
identity is only ≃_c"): the identity `ι = [+i(x), −o(x)]`, written out (it is `Fixtures.idArrow`,
which the fixtures below define), is a case-defined arrow `A → A`, and for a case-defined
`f : A → B` every composite `f ∘ id_A` and every composite `id_B ∘ f` is `≃_c` to `f`. Only `≃_c`
is claimed, not TFb's `~ps`. -/
def compositionUnits : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ ι : RawConstellation signature,
      ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]] →
      CaseArrow κ a a ι ∧ ∀ f, CaseArrow κ a b f →
        (∀ E, CompositeExecution a ι f E → EquivC (arrowLocation κ a b) E f) ∧
        ∀ E, CompositeExecution b f ι E → EquivC (arrowLocation κ a b) E f

/-- **Composition on classes: associativity up to `≃_c`** (target, proved in
`CaseTyped.Composition`: `compositionAssoc_holds`; ledger G1.comp; DT report l. 332; H's T3 (d), H
report l. 271, and VH report l. 129, both up to `~ps`; TFb report l. 377):
for case-defined `f : A → B`, `g : B → C` and `h : C → D` between generated types, every composite
`h ∘ (g ∘ f)` is `≃_c` to every composite `(h ∘ g) ∘ f`, at `⊢ A^⊥, D`. Only `≃_c` is claimed, not
T3 (d)'s `~ps`. -/
def compositionAssoc : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C D : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some D → ∀ f g h, CaseArrow κ a b f → CaseArrow κ b c g → CaseArrow κ c d h →
      ∀ E₁ E₂ E₃ E₄, CompositeExecution b f g E₁ → CompositeExecution c E₁ h E₂ →
        CompositeExecution c g h E₃ → CompositeExecution b f E₃ E₄ →
        EquivC (arrowLocation κ a d) E₂ E₄

/-! ## The category of case-defined arrows, and `M_c^gen ≃ FinSet_{≠∅}` (the review of #496)

The plan's base follow-up `M_c^gen ≃ FinSet_{≠∅}` (plan §3, "Base follow-ups"), bundled as the
review of #496 asks: "bundle the quotient category and full/faithful/essentially-surjective
comparison to finite nonempty sets using #495 plus #492. Keep HMGU explicit; do not replace
operational composition with relational composition. Distinguish generated object types from
arbitrary finite nonempty sets and account for the fixed typing assignment/indexing." One target,
with its support: the typing that fixes the hom-sets (`arrowTyping`), and FinSet's finite nonempty
sets (`EnumeratesValues`) and functions (`ValueFunction`), the comparison's oracle. -/

/-- **The typing of `⊢ A^⊥, B` fixed for the arrows `A → B`** (support; ledger S0.sequent; the
review of #496: "account for the fixed typing assignment/indexing"): the atom `0` of sort `A`, the
atom `1` of sort `B`, and no other atom typed. A case-defined arrow `A → B` lives at
`arrowPlacement a b` under some assignment `κ` with `κ a = some A` and `κ b = some B`
(`CaseArrow`); this one, with `a = 0` and `b = 1`, makes a hom-set depend on `A` and `B` alone. It
is immaterial: at every such `κ`, `a` and `b`, the location and the case-defined arrows are this
typing's (`arrowCategoryEquivFinSet`, its first clause). -/
def arrowTyping (A B : CaseSort genSignature.Base) : Nat → Option (CaseSort genSignature.Base)
  | 0 => some A
  | 1 => some B
  | _ => none

/-- **`e` lists the closed values of `A`, each once** (support; ledger G1.cmor): a bijection from
`Fin n` onto `V_A`. FinSet_{≠∅}, the comparison's oracle, enters through it: a finite nonempty set
is one in bijection with some `Fin n`, `n > 0`, and `V_A` is one when some `e` lists it with
`n > 0`. -/
def EnumeratesValues (A : CaseSort genSignature.Base) {n : Nat} (e : Fin n → Term signature) :
    Prop :=
  (∀ i, IsValue genSignature A (e i)) ∧ (∀ i j, e i = e j → i = j) ∧
    ∀ v, IsValue genSignature A v → ∃ i, e i = v

/-- **`R` is a function from `V_A` to `V_B`, given by its graph** (support; ledger G1.cmor): it
relates closed values of `A` to closed values of `B`, every value of `A` to some value of `B`, and
to one only. These are FinSet's arrows `V_A → V_B`, the comparison's oracle: on graphs their
composition is relational composition, and the identity of `V_A` is the diagonal. -/
def ValueFunction (A B : CaseSort genSignature.Base)
    (R : Term signature → Term signature → Prop) : Prop :=
  (∀ x y, R x y → IsValue genSignature A x ∧ IsValue genSignature B y) ∧
    (∀ x, IsValue genSignature A x → ∃ y, R x y) ∧ ∀ x y y', R x y → R x y' → y = y'

/-- **`M_c^gen ≃ FinSet_{≠∅}`: the category of case-defined arrows, and its comparison with the
finite nonempty sets** (target, proved in `CaseTyped.ArrowCategory`:
`arrowCategoryEquivFinSet_holds`; ledger G1.cmor, the synthesis's "the comonoid morphisms as the
functions" (7240184179 §4, l. 72), which the DT/GC record states as "The comonoid morphisms are
exactly the functions, and they form M_c^gen" (7236434619 §2, l. 86); TS record 7229504670,
l. 73: "The comparison functor to FinSet is
faithful (by separation) and full (by full splits). Every nonempty size is generated, so M_c^gen ≃
FinSet_{≠∅}"; TFb record 7230026267 §3, l. 103: "uniqueness, terminality and M_c^gen ≃
FinSet_{≠∅}, by separation, with FinSet as an oracle only"; TFb report §1.1, l. 127; review 32,
7235747978, l. 11; IK report l. 84 and l. 113; DT report §1.10, ll. 330–332; the review of #496),
between generated types (`genSignature`), single leaves.

*The category `M_c^gen`.* Its objects are the generated types. Its arrows `A → B` are the
`≃_c`-classes of the case-defined arrows `A → B` (`CaseArrow`) at the typing `arrowTyping A B`. A
composite of `f : A → B` and `g : B → C` is every `E` with `CompositeExecution 1 f g E`: the
execution of their wired cut, not a relational composite. Its identities are
`[+i(x), −o(x)]` (`Fixtures.idArrow`, written out here as in `compositionUnits`).
1. *The typing is immaterial*: at every `κ` with `κ a = some A` and `κ b = some B`, the location of
   `⊢ A^⊥, B` and its case-defined arrows are those of `arrowTyping A B`, so `≃_c` and `R_f`, which
   read the location only, are too.
2. *So is the atom of a cut*: the composites `CompositeExecution b` are the same for every `b`.
3. *Composites exist*, with principal unifiers: `HMGU`, explicit, enters this clause only.
4. *Every composite is a case-defined arrow* `A → C`.
5. *`≃_c` is a congruence*: the composites of `≃_c` factors are `≃_c`. With 3 and 4, composition
   is a total operation on the classes.
6. *The identity* is a case-defined arrow `A → A`, and a unit on both sides, up to `≃_c`.
7. *Composition is associative*, up to `≃_c`.
`≃_c` is an equivalence relation (`EquivC.symm`, `EquivC.trans`, and `Iff.rfl`), so 3–7 make the
classes the arrows of a category.

*The comparison with FinSet_{≠∅}*, sending `A` to its closed values `V_A` and `f` to its relation
`R_f`. FinSet_{≠∅} is supplied, as an oracle: a finite nonempty set is in bijection with some
`Fin n`, `n > 0` (`EnumeratesValues`), and a function is given by its graph (`ValueFunction`).
8. *Objects*: each `V_A` is a finite nonempty set.
9. *Arrows*: each `R_f` is a function `V_A → V_B`.
10. *Well defined, and faithful*: two case-defined arrows are `≃_c` exactly when their functions
    are equal (D1-b).
11. *Identities*: the identity's function is the diagonal, the identity of `V_A`.
12. *Composition*: every composite's function is the composite of its factors' functions (Lemma
    A), though composition itself is execution.
13. *Full*: every function `V_A → V_B` is the function of a case-defined arrow (#495's ground split,
    with closed outputs).
14. *Essentially surjective*: every finite nonempty set is in bijection with some `V_A`, every size
    `n > 0` being generated, `N_1 = 1` and `N_n = 1 + N_{n−1}`.
So `A ↦ V_A`, `[f] ↦ R_f` is an equivalence `M_c^gen ≃ FinSet_{≠∅}`, by the usual argument from
8–14.

*The bundled interface* (the review of #498, item 1) is built in `CaseTyped.ArrowCategory`, beside
this statement, which stays the property-level one: the quotient hom-types `CaseHom` of the
case-defined representatives under `≃_c`, the identity classes, and composition on the classes,
`CaseHom.comp`, which takes `HMGU` and composes by a chosen execution, every actual cut computing
the same class; the unit and associativity equations in the quotient; and the comparison as a map
on the hom-types, `CaseHom.toFun`, into the functions between the value types, keeping identities
and composition, injective and surjective.

*Generated and supplied.* Generated: the hom-sets as classes of case-defined arrows, composition
by execution, the identity's membership, the laws, and the comparison's properties 8–14. Supplied:
the regime (S0.*), the wiring (S1.wire), principal unifiers for existence (L.hMGU), the typing
`arrowTyping`, and FinSet_{≠∅} as an oracle only.

*What is not claimed.*
- That the arrows are the classes of all the members of `⊢ A^⊥, B`: they are those of the
  case-defined arrows, though every member satisfying the copy law is `≃_c` to one
  (`CaseTyped.Members`).
- Finite nonempty sets as objects: the objects are generated types, syntax, and two distinct
  types with as many values, such as `(1 + 1) + 1` and `1 + (1 + 1)`, are two objects, isomorphic.
  The comparison is an equivalence, through its essential surjectivity; no isomorphism of
  categories is asserted. Against the skeletal `FinSet_{≠∅}`, whose objects are the sizes `Fin n`,
  it is not injective on objects; against an arbitrary presentation of the finite nonempty sets
  nothing beyond the equivalence is claimed.
- Limits and comprehension (the review of #498, item 4). `FinSet_{≠∅}` has no initial object, and
  not all pullbacks: the two point inclusions `1 → 2` have no cone from a nonempty object. So the
  equivalence implies neither arbitrary comprehension nor all finite limits. Products and
  coproducts with their universal properties (TFb's R7), stable inhabited comprehension, the zero
  type and the repair of empty fibres, generic and relational terms, and the higher identities of
  the H and HD tracks stay separate targets.
- Anything unconditional or univalent: clause 3, and with it the equivalence, is conditional on
  `HMGU`, and nothing here is a HoTT or univalence result.
- `⅋`-stages and generic points. -/
def arrowCategoryEquivFinSet : Prop :=
  (∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
      (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    arrowLocation κ a b = arrowLocation (arrowTyping A B) 0 1 ∧
      ∀ f, CaseArrow κ a b f ↔ CaseArrow (arrowTyping A B) 0 1 f) ∧
  (∀ (b b' : Nat) (f g E : RawConstellation signature),
    CompositeExecution b f g E ↔ CompositeExecution b' f g E) ∧
  (HMGU → ∀ (A B C : CaseSort genSignature.Base) (f g : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping B C) 0 1 g →
      ∃ E, CompositeExecution 1 f g E) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f g E : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping B C) 0 1 g →
      CompositeExecution 1 f g E → CaseArrow (arrowTyping A C) 0 1 E) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f f' g g' E E' : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping A B) 0 1 f' →
    CaseArrow (arrowTyping B C) 0 1 g → CaseArrow (arrowTyping B C) 0 1 g' →
    EquivC (arrowLocation (arrowTyping A B) 0 1) f f' →
    EquivC (arrowLocation (arrowTyping B C) 0 1) g g' →
    CompositeExecution 1 f g E → CompositeExecution 1 f' g' E' →
      EquivC (arrowLocation (arrowTyping A C) 0 1) E E') ∧
  (∀ ι : RawConstellation signature,
    ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]] →
    ∀ A : CaseSort genSignature.Base, CaseArrow (arrowTyping A A) 0 1 ι ∧
      ∀ (B : CaseSort genSignature.Base) (f : RawConstellation signature),
        CaseArrow (arrowTyping A B) 0 1 f →
        (∀ E, CompositeExecution 1 ι f E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
        ∀ E, CompositeExecution 1 f ι E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
  (∀ (A B C D : CaseSort genSignature.Base) (f g h E₁ E₂ E₃ E₄ : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping B C) 0 1 g →
    CaseArrow (arrowTyping C D) 0 1 h → CompositeExecution 1 f g E₁ →
    CompositeExecution 1 E₁ h E₂ → CompositeExecution 1 g h E₃ →
    CompositeExecution 1 f E₃ E₄ → EquivC (arrowLocation (arrowTyping A D) 0 1) E₂ E₄) ∧
  (∀ A : CaseSort genSignature.Base,
    ∃ (n : Nat) (e : Fin n → Term signature), 0 < n ∧ EnumeratesValues A e) ∧
  (∀ (A B : CaseSort genSignature.Base) (f : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → ValueFunction A B
      (ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f)) ∧
  (∀ (A B : CaseSort genSignature.Base) (f g : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping A B) 0 1 g →
    (EquivC (arrowLocation (arrowTyping A B) 0 1) f g ↔ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f x y ↔
        ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) g
          x y)) ∧
  (∀ ι : RawConstellation signature,
    ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]] →
    ∀ (A : CaseSort genSignature.Base) (x y : Term signature),
      ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0) (rootSite 1) ι x y ↔
        x = y ∧ IsValue genSignature A x) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f g E : RawConstellation signature),
    CaseArrow (arrowTyping A B) 0 1 f → CaseArrow (arrowTyping B C) 0 1 g →
    CompositeExecution 1 f g E → ∀ x z,
      ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
            f x y ∧
          ArrowRel genSignature (arrowLocation (arrowTyping B C) 0 1) (rootSite 0) (rootSite 1)
            g y z) ∧
  (∀ (A B : CaseSort genSignature.Base) (R : Term signature → Term signature → Prop),
    ValueFunction A B R → ∃ f, CaseArrow (arrowTyping A B) 0 1 f ∧ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f x y ↔
        R x y) ∧
  ∀ n : Nat, 0 < n →
    ∃ (A : CaseSort genSignature.Base) (e : Fin n → Term signature), EnumeratesValues A e

/-! ## The role swaps (the review of #474, its P1 gate requirement)

The negations by role have different codomains: `testsOf L` returns interface tests, which have no
internal links (`TestUniverse`), and `membersOf L` returns members, which may have some
(`MemberUniverse`). So the symmetry of `P_sh` alone does not make them one operation. R00's sequent
convention, transported (`CaseTyped.Behaviours`), swaps roles in three places: `posLiteral` takes
`membersOf` of a type, a set of members standing as tests; `negLiteral`'s R00 branch takes
`membersOf` of `posLiteral`, again members standing as tests; and `parC` closes a second time. The
targets below state what those uses need, as R00 proves it for its own interpretation: the polar
Galois connection by role, the symmetry of `P_sh`, B18's test families, `interp_dual` and
`tests_dual`, and the sequent's tests. No definition changes to make them hold. The Galois
connection is proved in `CaseTyped.Roles` (`polarGalois_holds`), the symmetry of `P_sh` in
`CaseTyped.Symmetry` (`pshSymm_holds`), and B18's test families and the sequent's tests in
`CaseTyped.Roles` (`b18TestFamilies_holds`, `arrowSequentTests_holds`). `interpDualC` and
`testsDualC` are open research targets, which no proof uses (see `interpDualC`). -/

/-- **The negations by role form a Galois connection, with their own codomains** (target, proved in
`CaseTyped.Roles`; ledger G0.roles, an addition: the review of #474, issuecomment-7288615250, its P1
gate requirement): at every location `L`,
- `testsOf L` returns tests of `TestUniverse L`, and `membersOf L` members of `MemberUniverse L`;
- for members `A` and tests `B` in those universes, `A ⊆ membersOf L B` iff `B ⊆ testsOf L A`;
- each closure is idempotent on its own side: `testsOf ∘ membersOf ∘ testsOf` is `testsOf` on sets
  of members, and `membersOf ∘ testsOf ∘ membersOf` is `membersOf` on sets of tests.
No symmetry of `P_sh` is used, and the two negations are not identified. The side conditions are the
codomains: a set with a constellation outside the members' universe has no test at all. -/
def polarGalois : Prop :=
  ∀ (S : SortSignature) (L : Location S),
    (∀ (A : PreBehaviour signature) T, testsOf L A T → TestUniverse L T) ∧
    (∀ (B : PreBehaviour signature) M, membersOf L B M → MemberUniverse L M) ∧
    (∀ A B : PreBehaviour signature, (∀ M, A M → MemberUniverse L M) →
      (∀ T, B T → TestUniverse L T) →
      ((∀ M, A M → membersOf L B M) ↔ (∀ T, B T → testsOf L A T))) ∧
    (∀ A : PreBehaviour signature, (∀ M, A M → MemberUniverse L M) →
      ∀ T, testsOf L (membersOf L (testsOf L A)) T ↔ testsOf L A T) ∧
    (∀ B : PreBehaviour signature, (∀ T, B T → TestUniverse L T) →
      ∀ M, membersOf L (testsOf L (membersOf L B)) M ↔ membersOf L B M)

/-- **`P_sh` is symmetric** (target, proved in `CaseTyped.Symmetry`: `pshSymm_holds`; ledger
G0.roles; plan §1.1, B15: "Swapping sides keeps it symmetric"; VH report l. 255): swapping the
member and the test keeps the verdict, at every location. `PSh` puts the member first, as vh's
`verdict` does, and nothing in its definition depends on the order but the indices of the union and
the sides of the splits, which a swap exchanges. The proof relabels the stars of each diagram by the
swap of `2i` and `2i + 1`, flips the side of each split in the vertex labels and the skeleton keys,
keeps the partners and the edge-end labels, and carries the class count across
(`ClassCount.transfer`). The role swaps below rest on it; by itself it does not identify `testsOf`
with `membersOf`. -/
def pshSymm : Prop :=
  ∀ (S : SortSignature) (L : Location S) (M T : RawConstellation signature), PSh L M T ↔ PSh L T M

/-- **B18's test families are the intended points and co-points** (target, proved in
`CaseTyped.Roles`: `b18TestFamilies_holds`; ledger G0.roles; plan §1.1, B18: "The sequent's tests
are points ⊙ co-points"; TFa record 7230024791 §1): at a case-typed literal `i` of sort `τ` at the
address `w`, over a signature whose base sorts are inhabited,
- the positive literal `Xᵢ` (`posLiteral`, the members orthogonal to every member of `⟦τ⟧`, these
  standing as tests) is the set of co-points of `τ`, as members: the role swap of `posLiteral`;
- the tests of `Xᵢ` are the members of `⟦τ⟧`, the points (`typeMembers`), standing as tests;
- the tests of `Xᵢ^⊥` are the co-points of `τ` (by the definitions, once the formula's location is
  `{w : τ}`: `testsC_negAtom_iff`, proved in `CaseTyped.Roles`).
The first two need the symmetry of `P_sh` (`pshSymm`), and that no member of `⟦τ⟧` and no member of
`posLiteral` has an internal link: such a member fails `ε`, or a closed point, since a ray of it
would have two partners in two skeleton keys (H3_c (ii); VTb (d), plan §1.4, A1 (c)). Inhabited
sorts give the closed points that probe `posLiteral`. The location is the literal's own,
`formulaLocation κ (.atom i) w = {w : τ}`, as R00's `tests` takes each formula at its own sites.

The proof follows the re-review of #477 (issuecomment-7290506708, §2): the closed points are
members of `⟦τ⟧`, by the Galois connection; `ε` passes every point of `T_τ` (a one-edge
calibration), so it is a test of the basis and, by the triple-polar identity, a co-point; a member
of `⟦τ⟧` with an internal link fails H3_c (ii) against `ε`, and a member of `posLiteral` with one
fails it against a closed point, since the ray of the other sign has two partners whose skeleton
keys lie on the two sides; then the symmetry of `P_sh` gives the first clause, and the Galois
identity the second. -/
def b18TestFamilies : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (i : Nat) (τ : CaseSort S.Base)
    (w : SequentVertex), BasesInhabited S → κ i = some τ →
    (∀ Φ, posLiteral κ i (.address w) Φ ↔ coPoints τ (.address w) Φ) ∧
    (∀ T, testsC κ (.atom i) w T ↔ caseType τ (.address w) T) ∧
    (∀ T, testsC κ (.negAtom i) w T ↔ coPoints τ (.address w) T)

/-- **`⟦C^⊥⟧ = ¬⟦C⟧`: R00's `interp_dual`, transported** (target, an open research target; ledger
G0.roles; R00's `LocalisedStellar.interp_dual`; the review of #474, its P1 gate requirement; the
re-review of #477, issuecomment-7290506708, §2, P2): over a signature whose base sorts are
inhabited, for every assignment `κ` of sorts to atoms (case-typed or R00 ones), every formula `C`
and every address `w`, the members of `C^⊥` are the tests of `C`.
- *Location*: both sides live at the formula's own location, since `C` and `C^⊥` have one
  (`formulaLocation_dual`, proved in `CaseTyped.Roles`).
- *Disjointness*: none is assumed. The operands of a connective sit at the two children of `w`,
  whose sites are apart (R00's `formulaSites_apart`), so a union of their tests has no link across
  and is a test at the union: the hypothesis under which `parC`'s second closure changes nothing
  (`parC_iff`, proved in `CaseTyped.Roles`), which a proof of this target discharges. Apartness
  justifies this union hypothesis for well-formed formula locations; it does not give the probes
  below.
- *Content, not proved*: an equality of members of `MemberUniverse` with tests of `TestUniverse`,
  so it also claims that no member of any interpretation has an internal link. Neither the Galois
  connection nor the apartness of the children establishes that, and the reading that every site
  is probed by a test with a ray there is a heuristic, not a result. A proof needs, at compound
  formulas, a separate lemma that no member has an internal link, proved without this target (a
  probing lemma), ideally by simultaneous induction with the construction of the canonical probes.
  At an R00 site, a test with a ray at the site does not suffice: the probe's ray must be dual to
  the member's ray, for instance through a generic variable payload. At a case-typed site, sign and
  site suffice; at a case-typed literal the content is `b18TestFamilies`, proved. No proof uses this
  target, or builds a probe from it. If it fails, the outcome is a scoped obstruction, reported,
  with the role universes kept as supplied. -/
def interpDualC : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)), BasesInhabited S →
    ∀ (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature),
      interpC κ C.dual w Φ ↔ testsC κ C w Φ

/-- **The tests of `C^⊥` are the members of `C`: R00's `tests_dual`, transported** (target, an open
research target with `interpDualC`; ledger G0.roles; R00's `LocalisedStellar.tests_dual`), with
`interpDualC`'s hypotheses. It is `interpDualC` at `C^⊥`, read through `C^⊥⊥ = C`: the dual
instance, not independent evidence for `interpDualC` (the re-review of #477,
issuecomment-7290506708, §2, P2). -/
def testsDualC : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)), BasesInhabited S →
    ∀ (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature),
      testsC κ C.dual w Φ ↔ interpC κ C w Φ

/-- **The sequent-test characterisation of B18** (target, proved in `CaseTyped.Roles`:
`arrowSequentTests_holds`; ledger G0.roles; plan §1.1, B18; TFa record 7230024791 §1: "the
sequent's tests are exactly VH's and TS's family S, together with the total consumers"): the tests
of `⊢ A^⊥, B` at its root placement, `A` and `B` the sorts of the case-typed atoms `a` and `b`, are
the unions `P ⊎ (Q ⊎ ∅)` of a member `P` of `⟦A⟧` at the input `(0, [])`, a point
(`typeMembers`), and a co-point `Q` of `B` at the output `(1, [])` (`copoints`). The two
conclusions sit at the apart roots `(0, [])` and `(1, [])`, and each factor is taken at its own
formula's location, as in R00's `placedTests`. It follows from `b18TestFamilies`
(`arrowSequentTests_of_b18TestFamilies`, proved in `CaseTyped.Roles`), and so holds. -/
def arrowSequentTests : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
    BasesInhabited S → κ a = some A → κ b = some B →
    ∀ T, placedTestsC κ (arrowPlacement a b) T ↔
      ∃ P Q, caseType A (rootSite 0) P ∧ coPoints B (rootSite 1) Q ∧
        T = P.disjointUnion (Q.disjointUnion (emptyConstellation signature))

/-! ## The fixtures (plan §3, Gate 0; the decision's requirement 3)

Each fixture is a `Prop` that restates a verdict of the sources' computations; its constellations
are calibration data (ledger kind calibration).
-/

namespace Fixtures

/-- `+ℓ(t)` (calibration, no ledger item). -/
abbrev plusRay (ℓ : StableSite) (t : Term signature) : Term signature :=
  LocalisedStellar.siteRay true ℓ t

/-- `−ℓ(t)` (calibration, no ledger item). -/
abbrev minusRay (ℓ : StableSite) (t : Term signature) : Term signature :=
  LocalisedStellar.siteRay false ℓ t

/-- **A constellation from a list of stars, each a list of rays** (calibration, no ledger item). -/
def stars (l : List (List (Term signature))) : RawConstellation signature :=
  RawConstellation.ofList (l.map listStar)

/-- The variable `y`, the second variable of a star; `X` is the first (calibration, no ledger item).
-/
def varY : Term signature := .var 1

/-- The R00 constant `l` (calibration, no ledger item). -/
def lTerm : Term signature := branchTerm .left

/-- The R00 constant `r` (calibration, no ledger item). -/
def rTerm : Term signature := branchTerm .right

/-- **B4's `0`** (calibration; ledger L.encoding; H report l. 143), encoded as `h_0(l)`. -/
def zeroN : Term signature := baseTerm b4Signature B4Ctor.zero Fin.elim0

/-- **B4's `s(t)`** (calibration; ledger L.encoding; H report l. 143), encoded as `h_s(t)`. -/
def succN (t : Term signature) : Term signature := baseTerm b4Signature B4Ctor.succ fun _ => t

/-- **B4's `â`** (calibration; ledger L.encoding), encoded as `h_a(l)`. -/
def hatA : Term signature := baseTerm b4Signature B4Ctor.a Fin.elim0

/-- **B4's `b̂`** (calibration; ledger L.encoding), encoded as `h_b(l)`. -/
def hatB : Term signature := baseTerm b4Signature B4Ctor.b Fin.elim0

/-- **B4's `û`** (calibration; ledger L.encoding), encoded as `h_u(l)`. -/
def hatU : Term signature := baseTerm b4Signature B4Ctor.u Fin.elim0

/-- B4's sort `N` (calibration; ledger S0.sorts). -/
def sortN : CaseSort b4Signature.Base := .base B4Sort.N

/-- B4's sort `B` (calibration; ledger S0.sorts). -/
def sortB : CaseSort b4Signature.Base := .base B4Sort.B

/-- B4's sort `U` (calibration; ledger S0.sorts). -/
def sortU : CaseSort b4Signature.Base := .base B4Sort.U

/-- The generated type `2 = 1 + 1` (calibration; ledger S0.sorts; TFa brief l. 89). -/
def two : CaseSort genSignature.Base := .sum .one .one

/-- **The interface location `{(0, []) : A, (1, []) : B}`** of an arrow (calibration; ledger
S0.interface). -/
def locIO {S : SortSignature} (A B : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 0) A).union (Location.single (rootSite 1) B)

/-- **The location `{(0, []) : B, (1, [])}`**, with `(1, [])` an R00 site (calibration; ledger
S0.interface): VH's A2, A3 and t7 (c2), whose `i` is B-typed and `y` an R00 site. -/
def locBR00 : Location b4Signature :=
  (Location.single (rootSite 0) sortB).union (Location.r00 (rootSite 1))

/-! ### E1 and E2 against `pred` (H report ll. 16–17) -/

/-- **`pred = [+p(0), −o(0)] ⊎ [+p(s(x)), −o(x)] : N → N`** (calibration; ledger S0.duality; H brief
l. 132), with `p = (0, [])` and `o = (1, [])`. -/
def pred : RawConstellation signature :=
  stars [[plusRay (rootSite 0) zeroN, minusRay (rootSite 1) zeroN],
    [plusRay (rootSite 0) (succN X), minusRay (rootSite 1) X]]

/-- **`E1 = [−p(0)] ⊎ [+o(w)]`** (calibration; ledger S0.duality; H report l. 16). -/
def testE1 : RawConstellation signature :=
  stars [[minusRay (rootSite 0) zeroN], [plusRay (rootSite 1) X]]

/-- **`E2 = [−p(0)] ⊎ [+o(s(w))]`** (calibration; ledger S0.duality; H report l. 17). -/
def testE2 : RawConstellation signature :=
  stars [[minusRay (rootSite 0) zeroN], [plusRay (rootSite 1) (succN X)]]

/-- **E1 passes `pred`** (fixture; ledger S0.duality; H report l. 16, "must pass"; H report §1.2,
"Why", ll. 164–166: one correct saturated diagram under `D_c`). -/
def fixtureE1 : Prop := PSh (locIO sortN sortN) pred testE1

/-- **E2 fails `pred`** (fixture; ledger S0.duality; H report l. 17, "must fail": no correct
saturated diagram). -/
def fixtureE2 : Prop := ¬ PSh (locIO sortN sortN) pred testE2

/-! ### The copycat against `η_B` and `id_B` (H report l. 180) -/

/-- **`id = [+i(x), −o(x)]`** (calibration; ledger S0.H3c), at `i = (0, [])` and `o = (1, [])`. -/
def idArrow : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) X]]

/-- **`η_B = [+i(â), −o(â)] ⊎ [+i(b̂), −o(b̂)]`**, the split of `id_B` (calibration; ledger S0.H3c).
-/
def etaB : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, minusRay (rootSite 1) hatA],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 1) hatB]]

/-- **The copycat `[−i(â), −i(b̂)] ⊎ [+o(w)]`** (calibration; ledger S0.H3c; H report l. 180). -/
def copycat : RawConstellation signature :=
  stars [[minusRay (rootSite 0) hatA, minusRay (rootSite 0) hatB], [plusRay (rootSite 1) X]]

/-- **Under H3_c the copycat fails both `id_B` and `η_B`, by H3_c** (fixture; ledger S0.H3c; H
report l. 180: without the bundle half it "makes η_B pass, while id_B fails it by H3"; VH report
l. 223, the row "H3 kept for non-alternative rays, no bundle clause"): `id_B`'s `+i` ray meets two
rays of one test star, and so does each guard of `η_B`. -/
def fixtureCopycat : Prop :=
  (¬ PSh (locIO sortB sortB) idArrow copycat ∧ ¬ H3c (locIO sortB sortB) idArrow copycat) ∧
    (¬ PSh (locIO sortB sortB) etaB copycat ∧ ¬ H3c (locIO sortB sortB) etaB copycat)

/-! ### VH's A1–A3 (VH report ll. 59–70) -/

/-- **A1's star `[+d1(u), +d2(u)]`** (calibration; ledger S0.H3c), `d1 = (0, [])` and `d2 = (1, [])`
of sort `B`. -/
def a1Star : RawConstellation signature := stars [[plusRay (rootSite 0) X, plusRay (rootSite 1) X]]

/-- **A1's test `[−d1(â)] ⊎ [−d2(â)]`** (calibration; ledger S0.H3c). -/
def a1Test : RawConstellation signature :=
  stars [[minusRay (rootSite 0) hatA], [minusRay (rootSite 1) hatA]]

/-- **A1's refinement** `{[+d1(â), +d2(â)], [+d1(b̂), +d2(b̂)]}` (calibration; ledger S0.H3c): each
star an alternative of two splits. -/
def a1Refined : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, plusRay (rootSite 1) hatA],
    [plusRay (rootSite 0) hatB, plusRay (rootSite 1) hatB]]

/-- **A1** (fixture, proved in `CaseTyped.TreeCalibration`: `Fixtures.fixtureA1_holds`; ledger
S0.H3c; VH report ll. 60–62): `σ` passes `T`, with one class, and its refinement fails it, since
each copy is an alternative of two splits. -/
def fixtureA1 : Prop :=
  PSh (locIO sortB sortB) a1Star a1Test ∧ ¬ PSh (locIO sortB sortB) a1Refined a1Test

/-- **A1b's refinement** `{[+d1(â), +d2(v)], [+d1(b̂), +d2(v)]}` of `[+d1(u), +d2(v)]` at `u`
(calibration; ledger S0.H3c). -/
def a1bRefined : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, plusRay (rootSite 1) varY],
    [plusRay (rootSite 0) hatB, plusRay (rootSite 1) varY]]

/-- **A1b** (fixture, proved in `CaseTyped.RefinementCounterexamples`: `Fixtures.fixtureA1b_holds`;
ledger S0.H3c; VH report l. 63): the refinement has a split at `d2` with unifiable guards, so it
fails every test. -/
def fixtureA1b : Prop := ∀ T, ¬ PSh (locIO sortB sortB) a1bRefined T

/-- **A2's star `[+i(u), −y(l), −y(r)]`** (calibration; ledger S0.H3c), `i = (0, [])` of sort `B`
and `y = (1, [])` an R00 site. -/
def a2Star : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm]]

/-- **A2's test `[−i(â)] ⊎ [+y(l)] ⊎ [+y(r)]`** (calibration; ledger S0.H3c). -/
def a2Test : RawConstellation signature :=
  stars [[minusRay (rootSite 0) hatA], [plusRay (rootSite 1) lTerm], [plusRay (rootSite 1) rTerm]]

/-- **A2's refinement** `{[+i(â), −y(l), −y(r)], [+i(b̂), −y(l), −y(r)]}` (calibration; ledger
S0.H3c). -/
def a2Refined : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm]]

/-- **A2** (fixture, proved in `CaseTyped.TreeCalibration`: `Fixtures.fixtureA2_holds`; ledger
S0.H3c; VH report ll. 64–66): `σ` passes `T`; in the refinement both `−y` rays fall into one bundle
with two skeleton partners, so H3_c fails. -/
def fixtureA2 : Prop := PSh locBR00 a2Star a2Test ∧ ¬ PSh locBR00 a2Refined a2Test

/-- **A3's ill-sorted star `[+i(u), −y(u)]`** (calibration; ledger S0.universe). -/
def a3Star : RawConstellation signature := stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) X]]

/-- **A3's refinement** `{[+i(â), −y(â)], [+i(b̂), −y(b̂)]}` (calibration; ledger S0.universe); `â`
is a base constructor, allowed at an R00 site (only generated constructors are kept out: plan §1.4).
-/
def a3Refined : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, minusRay (rootSite 1) hatA],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 1) hatB]]

/-- **A3's test `[−i(â)] ⊎ [+y(q)]`** (calibration; ledger S0.universe). -/
def a3Test : RawConstellation signature :=
  stars [[minusRay (rootSite 0) hatA], [plusRay (rootSite 1) X]]

/-- **A3** (fixture, proved in `CaseTyped.TreeCalibration`: `Fixtures.fixtureA3_holds`; ledger
S0.universe; VH report ll. 67–70): the ill-sorted `σ` fails every test, and its refinement passes
`[−i(â)] ⊎ [+y(q)]`; so `≃_c` needs `Φ` typed. -/
def fixtureA3 : Prop := (∀ T, ¬ PSh locBR00 a3Star T) ∧ PSh locBR00 a3Refined a3Test

/-! ### Lemma B's counts (tfsorts `predict`, ll. 299–304) -/

/-- **The point `[−o(inl(⋆))]`** of `2 = 1 + 1`, at `o = (1, [])` (calibration; ledger G0.lemmaB).
-/
def pointInl : RawConstellation signature := point (rootSite 1) (inlTerm unitTerm)

/-- **Lemma B's counts** (fixture, proved in `CaseTyped.CoPoints`:
`Fixtures.fixtureLemmaBCounts_holds`; ledger G0.lemmaB; TFa record 7230024791 §1; tfsorts
`predict`, ll. 299–304): against `[−o(inl ⋆)]` at `{o : 2}`, the shadow classes number
`[G = ∅ or the point meets a guard] + k`: `1` for `(G, k) = ({inl ⋆}, 0)`, `0` for `({inr ⋆}, 0)`,
`1` for `({inr ⋆}, 1)`, `2` for `(∅, 1)`, `1` for `(∅, 0)`, and `1` for the split
`({inl ⋆, inr ⋆}, 0)`. -/
def fixtureLemmaBCounts : Prop :=
  ShadowClassCount (Location.single (rootSite 1) two) pointInl
      (consumers (rootSite 1) [inlTerm unitTerm]) 1 ∧
    ShadowClassCount (Location.single (rootSite 1) two) pointInl
      (consumers (rootSite 1) [inrTerm unitTerm]) 0 ∧
    ShadowClassCount (Location.single (rootSite 1) two) pointInl
      ((consumers (rootSite 1) [inrTerm unitTerm]).disjointUnion (blanks 1)) 1 ∧
    ShadowClassCount (Location.single (rootSite 1) two) pointInl (blanks 1) 2 ∧
    ShadowClassCount (Location.single (rootSite 1) two) pointInl (emptyConstellation signature) 1 ∧
    ShadowClassCount (Location.single (rootSite 1) two) pointInl
      (consumers (rootSite 1) [inlTerm unitTerm, inrTerm unitTerm]) 1

/-- **Lemma B's verdicts** (fixture, proved in `CaseTyped.CoPoints`:
`Fixtures.fixtureLemmaBVerdicts_holds`; ledger G0.lemmaB; tfsorts `predict`, ll. 299–304: with
`G = ∅` pass iff `k = 0`, otherwise pass iff (the point meets `G` and `k = 0`) or (it does not and
`k = 1`)), on the tests of `fixtureLemmaBCounts`: pass, fail, pass, fail, pass, pass. -/
def fixtureLemmaBVerdicts : Prop :=
  PSh (Location.single (rootSite 1) two) pointInl (consumers (rootSite 1) [inlTerm unitTerm]) ∧
    ¬ PSh (Location.single (rootSite 1) two) pointInl (consumers (rootSite 1) [inrTerm unitTerm]) ∧
    PSh (Location.single (rootSite 1) two) pointInl
      ((consumers (rootSite 1) [inrTerm unitTerm]).disjointUnion (blanks 1)) ∧
    ¬ PSh (Location.single (rootSite 1) two) pointInl (blanks 1) ∧
    PSh (Location.single (rootSite 1) two) pointInl (emptyConstellation signature) ∧
    PSh (Location.single (rootSite 1) two) pointInl
      (consumers (rootSite 1) [inlTerm unitTerm, inrTerm unitTerm])

/-! ### The negative singleton (the review of #474, issuecomment-7288615250, P1) -/

/-- **The location `{o : 1}`**, `o = (1, [])`, over the generated types (calibration; ledger
S0.interface). -/
def locUnit : Location genSignature := Location.single (rootSite 1) .one

/-- **The point `[−o(⋆)]`** of `1`, at `o = (1, [])` (calibration; ledger G0.lemmaB): the member of
the negative singleton and, unchanged, its test. -/
def pointUnit : RawConstellation signature := point (rootSite 1) unitTerm

/-- **The negative singleton: the test `[−o(⋆)]` against the point `[−o(⋆)]` at `{o : 1}`**
(fixture; ledger G0.lemmaB; the review of #474, issuecomment-7288615250, P1, a hand derivation
against these definitions; TFa record 7230024791 §1, its correction of 30 November 2026). The test
is an interface test, since no two of its rays are dual, and the pair is in `PairUniverseCore`: no
ray has a partner, so H3_c holds vacuously. The two stars stand apart, so there are two shadow
classes. And the test is `~E` to no family of consumers with blank stars: `~E` keeps the sign of a
site ray, and those families have no `−` ray. So the pair meets every hypothesis of the unrestricted
Lemma B (with `t = ⋆ ∈ T_1`) and its conclusion fails: the counterexample that restricts `lemmaB` to
the tests with no `−` ray at the site, an instance of `negativeTestRejection`. -/
def fixtureNegativeSingleton : Prop :=
  TestUniverse locUnit pointUnit ∧ PairUniverseCore locUnit pointUnit pointUnit ∧
    ShadowClassCount locUnit pointUnit pointUnit 2 ∧
    ∀ (G : GuardFamily genSignature) (k : Nat), ¬ LocalisedStellar.ErasedEquivalent pointUnit
      ((familyConsumers (rootSite 1) G).disjointUnion (blanks k))

/-! ### `[] ⊎ []` (VET record 7238094827 §2) -/

/-- **`[] ⊎ []` fails every test** (fixture, proved in `CaseTyped.Examples`:
`Fixtures.fixtureBlankPair_holds`; ledger S0.psh; VET record 7238094827 §2, ll. 37–40: "Take
e = [] ⊎ [], two blank stars … Both sides contain the two blank stars, so both always fail"; plan
§1.2 (c)): its two blank stars keep their identity, so they give two shadow classes, at every
location. -/
def fixtureBlankPair : Prop :=
  ∀ (S : SortSignature) (L : Location S) (T : RawConstellation signature), ¬ PSh L (blanks 2) T

/-! ### `id_U ≃_c const û` (VH report l. 169) -/

/-- **`const û = [+i(x), −o(û)]`** (calibration; ledger S0.interface). -/
def constU : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) hatU]]

/-- **`id_U ≃_c const û`, which are not `~E`** (fixture, proved in
`CaseTyped.ErasureCalibration`: `Fixtures.fixtureIdU_holds`; ledger S0.interface; H report l. 452;
VH report l. 169, (J-H3c), "Refine both guards by u ↦ û (m = 1)"), at `{i : U, o : U}`. -/
def fixtureIdU : Prop :=
  EquivC (locIO sortU sortU) idArrow constU ∧ ¬ LocalisedStellar.ErasedEquivalent idArrow constU

/-! ### VH's t7 (c2) (VH report l. 253; `VH-t7_common.py`, ll. 75–83) -/

/-- **t7's first alternative `[+i(â), −y(l), −y(r)]`** (calibration; ledger S0.psh; `A1`,
`VH-t7_common.py` l. 77), `i = (0, [])` of sort `B`, `y = (1, [])` an R00 site. -/
def t7Alt1 : List (Term signature) :=
  [plusRay (rootSite 0) hatA, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm]

/-- **t7's second alternative `[+i(b̂), −y(l), −y(r)]`** (calibration; ledger S0.psh; `A2`, l. 78).
-/
def t7Alt2 : List (Term signature) :=
  [plusRay (rootSite 0) hatB, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm]

/-- **The second alternative in the other ray order, `[+i(b̂), −y(r), −y(l)]`** (calibration; ledger
S0.psh; `A2r`, l. 79). -/
def t7Alt2r : List (Term signature) :=
  [plusRay (rootSite 0) hatB, minusRay (rootSite 1) rTerm, minusRay (rootSite 1) lTerm]

/-- **t7's test `[−i(v)] ⊎ [+y(l)]`** (calibration; ledger S0.psh; l. 80). -/
def t7Test : RawConstellation signature :=
  stars [[minusRay (rootSite 0) X], [plusRay (rootSite 1) lTerm]]

/-- **VH's t7 (c2): two `~E`-equal splits get the same verdict** (fixture, proved in
`CaseTyped.ErasureCalibration`: `Fixtures.fixtureT7c2_holds`; ledger S0.psh; the decision's
requirement 3; VH report l. 253 and repair 7, l. 282). The two presentations differ only
in the order of the second alternative's rays; under the scripts' rank labels they got 1 and 2
classes (`VH-t7_common.out` ll. 8–10: "~E-equivalent members: True", aligned order 1 class,
misaligned order 2). Under bundle labels both pass. -/
def fixtureT7c2 : Prop :=
  LocalisedStellar.ErasedEquivalent (stars [t7Alt1, t7Alt2]) (stars [t7Alt1, t7Alt2r]) ∧
    (PSh locBR00 (stars [t7Alt1, t7Alt2]) t7Test ↔ PSh locBR00 (stars [t7Alt1, t7Alt2r]) t7Test) ∧
    PSh locBR00 (stars [t7Alt1, t7Alt2]) t7Test

/-! ### Two rays at one `(site, sign)` count as two (the decision's requirement 3) -/

/-- **The location `{i : B, d : B, y}`** (calibration; ledger S0.psh): `i = (0, [])`, `d = (1, [])`,
and `y = (2, [])` an R00 site. -/
def locMult : Location b4Signature :=
  (Location.single (rootSite 0) sortB).union
    ((Location.single (rootSite 1) sortB).union (Location.r00 (rootSite 2)))

/-- **The member** `[+i(â), −y(l), −y(r)] ⊎ [+i(b̂), −y(l·l), −y(r·r)] ⊎ [−d(w)]` (calibration;
ledger S0.psh): a split at `i` whose first alternative has two rays at `(y, −)`, both linkable, and
whose second has one linkable. -/
def multMember : RawConstellation signature :=
  stars [[plusRay (rootSite 0) hatA, minusRay (rootSite 2) lTerm, minusRay (rootSite 2) rTerm],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 2) (dot lTerm lTerm),
      minusRay (rootSite 2) (dot rTerm rTerm)],
    [minusRay (rootSite 1) X]]

/-- **The test** `[−i(v)] ⊎ [+d(â), +y(l), +y(r)] ⊎ [+d(b̂), +y(l·l), +y(l·r)]` (calibration; ledger
S0.psh): a split at `d` whose alternatives face the member's alternatives ray for ray. -/
def multTest : RawConstellation signature :=
  stars [[minusRay (rootSite 0) X],
    [plusRay (rootSite 1) hatA, plusRay (rootSite 2) lTerm, plusRay (rootSite 2) rTerm],
    [plusRay (rootSite 1) hatB, plusRay (rootSite 2) (dot lTerm lTerm),
      plusRay (rootSite 2) (dot lTerm rTerm)]]

/-- **Two rays at one `(site, sign)` count as two** (fixture, proved in `CaseTyped.TreeCalibration`:
`Fixtures.fixtureTwoRaysCountTwice_holds`; ledger S0.psh; the decision's requirement 3, in the
coordinator's reading: "every ray is its own edge end"). The pair is in H3_c.
Its correct saturated diagrams include `[−i(v)]`–`A`–`B`–`[−d(w)]`, with two parallel edges between
the first alternatives `A` and `B`, both labelled `(y, −)`–`(y, +)`, and
`[−i(v)]`–`A′`–`B′`–`[−d(w)]`, with one: the same labelled vertices, the same set of labelled edges,
and one edge fewer. Every ray is its own edge end, so they lie in different shadow classes; a
reading by sets of labelled edges would identify them. The pair fails, because the two parallel
edges form a cycle (H's (P1)): finitely many classes fail, whatever the reading. -/
def fixtureTwoRaysCountTwice : Prop :=
  H3c locMult multMember multTest ∧
    (∃ δ₁ δ₂ : PairDiagram locMult multMember multTest, δ₁.CorrectSaturated ∧ δ₂.CorrectSaturated ∧
      δ₁.graph.vertexCount = 4 ∧ δ₂.graph.vertexCount = 4 ∧ δ₁.graph.edgeCount = 4 ∧
      δ₂.graph.edgeCount = 3 ∧ ¬ ShadowEquiv locMult multMember multTest δ₁ δ₂) ∧
    ¬ PSh locMult multMember multTest

/-! ### D-5: DT's `P` and VDT's padded identity (DT report l. 83, ll. 335–340; VDT report
ll. 198–223) -/

/-- **DT's `P = [+i(x), −o(⋆), −o(⋆)]`** (calibration; ledger G1.D4; DT report l. 83: "Minimal
counterexample: P = [+i(x), −o(⋆), −o(⋆)] at 1 → 1"; VDT report l. 28), at `i = (0, [])` and
`o = (1, [])` of sort `1`: one star, with two `−` rays at `o`. -/
def starP : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) unitTerm, minusRay (rootSite 1) unitTerm]]

/-- **The sequent test `[−i(⋆)] ⊎ ε`** (calibration; ledger G1.D4; VDT report l. 28 and l. 219), at
`i = (0, [])` and `o = (1, [])`: the point `[−i(⋆)]` and the generic consumer `ε = [+o(w)]`, in
B18's shape `P ⊎ (Q ⊎ ∅)` (`arrowSequentTests`). -/
def pointDiscardTest : RawConstellation signature :=
  (point (rootSite 0) unitTerm).disjointUnion
    ((discardStar (rootSite 1)).disjointUnion (emptyConstellation signature))

/-- **VDT's padded identity `[+i(x), −o(x), l]`** (calibration; ledger G1.D4; VDT report l. 25 and
l. 199: "f = [+i(x), −o(x), pad(l)] at {i: 2, o: 2}"), at `i = (0, [])` and `o = (1, [])` of sort
`2`: `idArrow` with the pad `l`, an R00 constant, as `CaseTyped.ErasureCalibration`'s pads are. -/
def idArrowPadded : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) X, lTerm]]

/-- **DT's `P` satisfies both laws on the nose and is no member** (fixture, proved in
`CaseTyped.LiteralCalibration`: `Fixtures.fixtureP_holds`; ledger G1.D4; DT report l. 83, "It
satisfies both laws on the nose and is not a member", and ll. 335–340, "discard cannot replace
membership"; VDT report l. 28 and ll. 217–223, claim 4f, confirmed: "δ∘P ~ps (P⅋P)∘δ, and
ε∘P ~ps ε_1. Against [−i(⋆)]⊎ε, the consumer's ray has two partners, so H3_c fails. The × form is
undefined for P: the joint refinement needs one output per star"): at `{i : 1, o : 1}`,
- `P` is typed with finite support, but not R_c-shaped, with two rays at `o`: it lies beyond the
  domain of `copyLaw` (DT report l. 335, "Beyond R_c shape");
- the copy law holds on the nose, in `⅋` form, at `copyLaw`'s cuts, sites and relocations: with
  principal unifiers, `δ_1 ∘ P` and `(P ⅋ P) ∘ δ_1` have executions, and every two are `~ps`, both
  being `[+i(x), −o₀(⋆), −o₁(⋆), −o₀(⋆), −o₁(⋆)]` up to the order of the rays;
- the discard law holds on the nose: `ε_1 ∘ P` has an execution, and every one is `~ps` to
  `ε_1 = [+i(w)]`;
- `P` fails the sequent test `[−i(⋆)] ⊎ ε` by H3_c, the consumer's one ray facing two rays of `P`'s
  one star, so `P` is no member of `⊢ 1^⊥, 1`;
- the `×` form is undefined: there is no `P × P` (`ProdTwice`), since `P ∘ π₁` has two outputs in
  its star, which no joint refinement admits.
So copy and discard, on the nose, do not characterise membership beyond R_c shape. Not stated: VDT's
minimality (l. 222: of the 2,056 typed constellations at `{i : 1, o : 1}` with at most 3 rays,
exactly 10 non-members satisfy both laws), an enumeration, which stays computed evidence (plan
§6). -/
def fixtureP : Prop :=
  UniverseOne (locIO (S := genSignature) .one .one) starP ∧
    (∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some .one →
      κ b = some .one → ¬ RcShaped κ (arrowPlacement a b) starP ∧
        placedTestsC κ (arrowPlacement a b) pointDiscardTest ∧ ¬ arrowSequent κ a b starP) ∧
    ¬ H3c (locIO (S := genSignature) .one .one) starP pointDiscardTest ∧
    ¬ PSh (locIO (S := genSignature) .one .one) starP pointDiscardTest ∧
    (HMGU → ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) starP
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
        (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
            (parTwice ρ₀ ρ₁ starP) E₂) ∧
        ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) starP
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
            (parTwice ρ₀ ρ₁ starP) E₂ →
          LocalisedStellar.PlainSiteEquivalent E₁ E₂) ∧
      (∃ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) starP (discardStar (rootSite 2)) E) ∧
      ∀ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) starP (discardStar (rootSite 2)) E →
        LocalisedStellar.PlainSiteEquivalent E (discardStar (rootSite 0))) ∧
    ∀ F, ¬ ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) starP F

/-- **VDT's padded identity: an admissible, exhaustive member whose copy composites are `≃_c` and
`~E`, but not `~ps`** (fixture, proved in `CaseTyped.LiteralCalibration`:
`Fixtures.fixturePaddedIdentity_holds`; ledger G1.D4; VDT report l. 25, claim 4c, "refuted as
stated; true for pad-free f", and ll. 198–205: "f = [+i(x), −o(x), pad(l)] at {i: 2, o: 2}. It is
a typed, determinate, exhaustive member"; "(f⅋f)∘δ carries pad(l) twice, δ∘f once"; "Diag∘f keeps
the pad, while DT's f×f drops it (or doubles it, if pads are kept)"; "The two sides are not ~ps.
They are equal up to ~E and ≃_c"): at `{i : 2, o : 2}`,
- `f` has a pad, and is R_c-admissible, exhaustive, and a member of `⊢ 2^⊥, 2`, at every assignment
  `κ` of `2` to the arrow's atoms;
- in `⅋` form, at `copyLaw`'s cuts, sites and relocations, with principal unifiers: both composites
  have executions, and every execution of `δ_2 ∘ f` is `≃_c` at `{i : 2, (3, [l]) : 2,
  (3, [r]) : 2}` and `~E` to every execution of `(f ⅋ f) ∘ δ_2`, but not `~ps`;
- in `×` form, at `copyLawProduct`'s cuts and sites: `Diag_2 ∘ f` has an execution, and some
  `f × f` has one of `(f × f) ∘ Diag_2`; every execution of `Diag_2 ∘ f` is `≃_c` at
  `{i : 2, (3, []) : 2 × 2}` and `~E` to every execution of `(f × f) ∘ Diag_2`, for every `f × f`,
  but not `~ps`: the first keeps the pad, and the second is pad-free.
So `copyLawLiteral` needs its pad-freeness: `f` is admissible and exhaustive, and fails its copy
clause. The `×` clause pins this spec's reading of the joint refinement's pads, VDT's "DT's f×f
drops it" (`jointStar`); under the other reading `(f × f) ∘ Diag_2` would carry the pad twice, and
be no `~ps` either. -/
def fixturePaddedIdentity : Prop :=
  ¬ PadFree idArrowPadded ∧
    (∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some two →
      κ b = some two → RcAdmissible κ (arrowPlacement a b) idArrowPadded ∧
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) two idArrowPadded ∧
        arrowSequent κ a b idArrowPadded) ∧
    (HMGU → ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) idArrowPadded
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ idArrowPadded) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) idArrowPadded
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ idArrowPadded) E₂ →
        EquivC ((Location.single (rootSite 0) two).union
            ((Location.single (leafSite 3 .left) two).union
              (Location.single (leafSite 3 .right) two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂) ∧
    (HMGU →
      (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) idArrowPadded
          (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
      (∃ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          idArrowPadded F ∧
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
      ∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) idArrowPadded
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          idArrowPadded F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC ((Location.single (rootSite 0) two).union
            (Location.single (rootSite 3) (.prod two two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ ∧ ¬ PadFree E₁ ∧ PadFree E₂)

/-! ### The anti-diagonal of `2 × 2` (DT report §1.5, l. 225) -/

/-- **The anti-diagonal of `2 × 2` is the instance set of no term** (fixture, proved in
`CaseTyped.Realisation`: `Fixtures.fixtureAntiDiagonal_holds`; ledger G1.rel; DT report §1.5,
ll. 223–225, "Real⁺(B) can be smaller than P⁺(V_B): … at 2×2, the anti-diagonal is not
realisable"; VDT report l. 174, "Real⁺(2×2) has 10 of the 15 nonempty subsets"; DT/GC record
7236434619 §1; the review of #488, §3: "Real⁺ is extensional instance sets (nonempty), not all
subsets of V_B; the anti-diagonal example remains a useful calibration"): no term `u` of
`T_{2×2}`, under any sort context, has `{pair(inl ⋆, inr ⋆), pair(inr ⋆, inl ⋆)}` as its instance
set. So `Real⁺(2 × 2)` is not every nonempty set of closed values of `2 × 2`, and
`partialMapsRealised`'s maps, valued in `Real⁺(B)`, are not every partial map to nonempty sets of
closed values. DT's second case, `{x̂, ẑ}` at `3` (l. 224), is not stated. -/
def fixtureAntiDiagonal : Prop :=
  ¬ ∃ (Γ : SortCtx genSignature) (u : Term signature), InT genSignature Γ (.prod two two) u ∧
    ∀ v, InstanceSet genSignature Γ u v ↔
      v = pairTerm (inlTerm unitTerm) (inrTerm unitTerm) ∨
        v = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
