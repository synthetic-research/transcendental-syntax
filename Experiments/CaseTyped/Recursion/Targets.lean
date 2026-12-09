import Experiments.CaseTyped.Recursion.Universe
import Experiments.CaseTyped.Recursion.ParityDoubling
import Experiments.CaseTyped.Naturals.DoublingObstruction

/-!
# E-rec: the slice's target statements, parity and doubling by interaction, statement first

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module states, for
review before any proof, the targets of agent FS's recursion slice (#58 record 7411227784; FS's
spec §9.5, items 1–11, `evidence/recursion-FS/spec.md` on the evidence branch at 63c0243b), in the
extension E-rec, P4 of the R_c⁺ Lean plan (issuecomment-7284732686, the row E-rec, l. 136). Every
target is a `def … : Prop`: **nothing is proved here**, and nothing here is a hypothesis of any
definition. FS's evidence is a script for `n ≤ 12` and a hand proof for every `n`; the targets are
what Lean is to prove. Revised after the review of #585 (porter P4R, wave 6), whose verdict is to
merge this as an experimental target specification, not as a recursion result: no target is
proved, and a green build proves none of them.

**What the targets test.** In the base, case analysis cannot recurse: no case-defined arrow, class
or member computes parity (`Naturals.parityNoMember`, proved in `CaseTyped.Naturals.Parity`) or
doubling (`Naturals.DoublingObstruction.doublingNoMember`, #576). FS found that recursion arises
from interaction with one private internal site: PAR and DBL (`CaseTyped.Recursion.ParityDoubling`)
are finite constellations of two-ray stars with a private case-typed site `k`. The hypothesis is
that in E-rec, R_c⁺ with private internal sites and two waivers, they are members whose actual
executions compute parity and doubling on every numeral, with exactly one run on each input, no
spurious execution and no divergence reachable from a fixed closed input, and that they compose
with the case-defined arrows. The targets meet the bar that #576's review sets ("construct a finite
interaction object with private sites, prove its actual executions realize precisely doubling (and
parity) for all numeral inputs, account for saturation, uniqueness/multiplicity and absence of
spurious/divergent executions …, then test whether the iterator is a member and composes in the
intended category. Supplying the graph as a relation or checking 0–12 is not that theorem"): the
object is supplied (item 1's members), the runs are for every `n` (item 2), saturation,
multiplicity and the absence of spurious diagrams are the census (item 3) with no solvable member
cycle (item 2), membership and the observed relation are read off the pole (items 4–5), the
executions are actual ones (item 6), and composition and congruence are items 8–9. The absence of
divergence is read as the review of #585 (item 1) settles it: no infinite run and a bound on every
step sequence reachable from a fixed closed input (`parityMemberTerminates`,
`doublingMemberTerminates`, on the operational successor `RunStep`, in
`CaseTyped.Recursion.Contracts`), not global normalisation, which is not claimed: a member of the
run class may diverge from a state that no closed input reaches (the boundary example there), and
the bound grows with the input. If they are proved, recursion is derived from interaction relative
to supplied private sites, and P3's obstruction belongs to the base's lack of internal sites; if one
fails, the private-site discipline does not give recursion as recorded, at that target. The
novelty is not that stellar interaction can recurse, which Eng and Seiller's recursive addition
(ES2022, Example 2.9 and Figure 11) and their universality show, but whether this case-typed
judgment and observation discipline admits recursive members, with two internal-site waivers,
without losing its tested substitutability (the review of #585).

**What it proves.** Nothing: every target is a statement, for review before its proof.

**Supplied and derived.** Supplied (`CaseTyped.Recursion.Locations`, `Class`, `Universe`,
`ParityDoubling`; the shared `CaseTyped.InputEquality`): the internal sites, `B_rec` and the two
waivers (S4.int); convention (b) and `≃_in` (S4.convB, with S2.in); the cut-union, the base's
`cutUnion` with its cut sites internal (S4.comp, with S1.wire); and the members' stars (S4.folds).
To be derived, by the proofs of these targets: the runs, the census, membership, the observed
relation, composition and congruence (G4.runs, G4.CIR).

**The targets, in FS's order (§9.5).** Each is at N's signature `natSignature`, E-rec's (RE report
l. 4), for every typing `κ` of the atoms.
1. *The members' shape* (`parityMemberShape`, `doublingMemberShape`): `B_rec`, (S3), exhaustive at
   the input and at `k`, one output key.
2. *Their runs, for every `n`* (`parityMemberRuns`, `doublingMemberRuns`): from `sⁿ(z)` at the
   input to `parity(n)`, respectively `s²ⁿ(z)`; *no solvable member cycle*
   (`parityMemberNoCycle`, `doublingMemberNoCycle`), FS's occurs check (§4.2); and their
   *membership of the run class*, with those outputs (`parityMemberRunClass`,
   `doublingMemberRunClass`). Their termination from a fixed closed input is stated on forward
   interaction in `CaseTyped.Recursion.Contracts` (`parityMemberTerminates`,
   `doublingMemberTerminates`).
3. *The closed-point census* (`closedPointCensus`, G4.CIR; FS's §4.1): on the run class, against a
   closed point at the input beside a test `T` at the output, in the universe's H3_c, every correct
   saturated diagram passes through the point or is a lone partnerless star of `T`; those through
   the point are one trace-shadow class, present exactly when the run's output meets `T`
   (`OutputMeets`); so the class count is that, plus the number of partnerless stars
   (`ClosedPointCensusAt`). Its two intermediate targets (the review of #585, item 2): (a) on the
   run class, the tests of (b) and the closed graph probes are in its domain (`CensusDomain`,
   `runClassTestsAdmitted`); (b) the correct saturated path through the point is the run, with its
   exact output, in one diagram class (`RunPathAt`, `runClassPath`).
4. *Membership and the observed relation on the run class* (`runClassMember`, `runClassRel`): a
   run-class member is a member under (b), and its observed relation is the graph of its outputs.
5. *Parity and doubling by interaction* (`parityByInteraction`, `doublingByInteraction`): PAR and
   DBL are members, with the observed relations `parityGraph` and `Naturals.Fixtures.doublingGraph`.
6. *The actual executions* (`parityExecution`, `doublingExecution`; the §61.3 form): the member
   beside a closed point executes, under the typed duality, nothing frozen, to the point `[−o(v)]`
   of its output.
7. *`≃_in` on the run class is equality of outputs* (`equivInRecIffOutputs`); and DBL is `≃_in` to
   FS's second doubling DBL2 (`Fixtures.fixtureDoublingEquivIn`), DBL2 being in the run class with
   doubling's outputs (`Fixtures.doublingMember₂RunClass`), so that the fixture follows from the run
   class and `equivInRecIffOutputs`.
8. *Composition with case-defined arrows, on either side only* (`cutUnionPre`, `cutUnionPost`): the
   cut-union stays in the run class, with the composite outputs. No closure for two arbitrary
   members of E-rec, no category, no general fold and no natural numbers object follows. The
   location contract they rest on is `CaseTyped.Recursion.Contracts`' (`recPoleAtRecLocation`,
   `recPoleRelocate`).
9. *Congruence* (`cutUnionCongr`): the cuts keep `≃_in` of run-class members, and a case-defined
   arrow before a member may be replaced by a `≃_c` one; for these cuts only.
10. *The overlap with the base, at no internal site* (calibrations): `recConservative` (on `B_rec`
    members and interface tests, E-rec's pole is `P_sh`) and, on R_c-shaped candidates,
    `recMemberIffMember` (the members under (b) are the base's) and `recRelEqArrowRel` (the
    observed relation is `ArrowRel`).
11. *The calibrations*: P3's obstructions stand for the base and fail for E-rec
    (`parityObstructionBaseNotRec`, `doublingObstructionBaseNotRec`, with E-rec's analogues
    `parityNoMemberRec` and `doublingNoMemberRec`); PAR fails a generic test
    (`parityMemberFailsGeneric`), and DBL fails FS's separating test (`doublingMemberFailsSep`),
    which DBL2 passes [hand; script], so `≃_c` separates two presentations of doubling that `≃_in`
    identifies. The two failures are of different kinds (the review of #585, item 2): PAR's is a
    rejection by the universe's finiteness clause, a correct saturated path for every run length
    (`parityMemberGenericRejected`); DBL's is an admitted pair with two classes
    (`doublingMemberSepAdmitted`).

**The proof order** (the review of #585, "Proof order and scope"), for the proof tranche:
1. the concrete run, termination and cycle facts for PAR and DBL: `parityMemberRuns`,
   `doublingMemberRuns`, `parityMemberTerminates`, `doublingMemberTerminates`,
   `parityMemberNoCycle`, `doublingMemberNoCycle`, with the shapes and the run-class memberships;
2. the all-diagram census, including that no nontrivial correct saturated diagram is free of the
   input, from the case sites' structural linkability under `D_c` and no solvable cycle:
   `closedPointCensus` with its domain and its path (`runClassTestsAdmitted`, `runClassPath`), and
   `runClassTerminates`;
3. diagram-isomorphism uniqueness and principal actualisation for the two `IsExecution` targets,
   `parityExecution` and `doublingExecution`;
4. then membership and the probes (`runClassMember`, `runClassRel`, `parityByInteraction`,
   `doublingByInteraction`), the equality (`equivInRecIffOutputs`, the DBL/DBL2 fixture through the
   run class), and, after the location contract (`recPoleAtRecLocation`, `recPoleRelocate`), the
   cut-unions and their congruence (`cutUnionPre`, `cutUnionPost`, `cutUnionCongr`).
Ground principality is to be proved for the actual run diagrams, not inferred from an existential
substitution or one shadow class, and `HMGU` kept out (FS's D12). The general census may give way
to the concrete results if it proves too broad.

**FS's decisions, as the review of #585 accepts them** (FS's spec §9.7).
- D1, D3–D5, D7 and D9–D14 are provisional research choices, with their documented restrictions:
  PAR as the parity member; convention (b) with E-rec's pole; the probes `RecRel` as the observed
  relation, with the §61.3 execution beside them; `≃_in` as the shared `EquivInBy`; (S2) up to
  pads; the cut-union as the composite, with no partial execution; the closed-point census; `D_c`
  for the execution; no `HMGU`; the base's doubling obstruction (#576); `RunFrom` as support only.
- D2's two waivers are a candidate supplied universe, not a derived law or a minimality theorem.
- D6 (no SCT) takes the termination scope of the review's item 1: termination reachable from a
  fixed closed input, as targets (`CaseTyped.Recursion.Contracts`); global normalisation is not
  claimed.
- D8 (the internal sites and relocations) takes the location contract of the review's item 3:
  `OffInterface` and `DeclaredOnce` for every member, `InternalApart` for initial allocations and
  relocations only, with `recPoleAtRecLocation` and `recPoleRelocate`.
- D15 (the `≃_c` calibration) takes the review's item 2 classification of the negative tests:
  `parityMemberGenericRejected`, a universe rejection by finiteness, and
  `doublingMemberSepAdmitted`, an admitted pair with two classes; DBL2's pass stays [hand] and
  [script].

**Source contract.**
- The review of #585: its items 1–3 (the termination scope, the census's proof domain, the location
  contract), its proof order, and its disposition of FS's decisions; Eng and Seiller 2022 (Example
  2.9, Figure 11, §§3.1 and 3.4), which the review cites for recursion by repeated stars.
- FS's spec: §0, §2 (the members), §3 (their executions, by script, `n ≤ 12`), §4 (termination and
  correctness for every `n`, by hand: the census §4.1, no correct member cycle §4.2, the induction
  §4.3), §5 (composition: §5.3 for every case-defined arrow, §5.4 the cut-union needed and the
  pruned partial execution not), §6 (congruence: §6.2 `≃_in` as output equality, §6.3 the cuts,
  §6.4 the separating test), §7 (conservativity §7.1, the obstructions §7.2–7.3), §9.1 (what is not
  claimed), §9.5 (these targets) and §9.7 (the decisions).
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761): ll. 126–137 (L1–L4), l. 206
  (the cut-union), ll. 183–187 (the folds as syntax), l. 265 (the arrows of M^rec). RJ's report,
  l. 155 (convention (b)). ET's report, l. 161 (R5, `≃_in`). VR's record (issuecomment-7240128805)
  §2, item 1 (`≃_c` separates presentations of one function).
- The review 7242246783: "Retain (b)+≃_in provisionally, cut-union, (ii) research"; #576's review
  (the bar quoted above) and #577's review (`≃_in` a relation, no quotient).
- IK's report (`reports/IK-final-report.md` in the Gate 0 notes), §1.8, K5.1, ll. 404–412, for
  parity in the base, and l. 418, for doubling.

**What is not claimed** (FS's spec §9.1). No general fold, no fold equation
`h ∘ [z, s] ≃_in [c₀, step] ∘ (1 + h)`, no initiality, no natural numbers object, no `N + N ≅ N`,
no reading (ii), no closure principle in block form, and no closure of any gate (P4's items 2, 4,
5, 7 beyond the run class, and 8–11 of the plan's order are not stated); no closure of #58's
question I or of C3. No SCT (FS's D6) and no global normalisation: termination is from a fixed
closed input only. No pruned partial execution (D9), no quotient by `≃_in` and no category M^rec.
No composite of two members of E-rec: composition is with case-defined arrows on either side.
That `≃_c` is a congruence for these cuts is not stated (RE's open problem 3). DBL2's pass of the
separating test needs a census at a generic point (Lemma G's territory) and stays [hand] and
[script] (FS's D15). That a failure of H3_c, or of the universe's finiteness, is an observed
negative result of execution: such a pair is outside the universe, and the two negative
calibrations say which kind each is.

**Reading choices.**
- *The general targets are at N's signature*, E-rec's (RE report l. 4: "R_c⁺ as fixed in TFa's
  brief, with (S-N1)"); the definitions are over every sort signature.
- *The census* (`ClosedPointCensusAt`) states §4.1's shapes by what a diagram contains: a vertex at
  the point, the star at index `1` of `M ⊎ ([−i(c)] ⊎ T)`, or one vertex, no edge, at a star with no
  partner (`Partnerless`); "the path is the run" is stated by its observable consequences, one
  class through the point, present exactly when the run's output `e c` meets `T` (`OutputMeets`: `T`
  has no `+` ray at the output, or one of its guards there matches `e c`). Its hypothesis is the
  universe's H3_c with the two waivers, the one clause of the universe not given by the run class
  and the test; finiteness is in its conclusion. Which path it is, with its exact output and its
  diagram class, is `runClassPath`'s (`RunPathAt`): a path's member vertex is read, under a solution
  of its equations (`LinkDiagram.Solves`), at the state of forward interaction that its head's
  payload makes, and a diagram class is one of diagram isomorphism (`LinkDiagram.IsoRel`).
- *The census's domain* (`CensusDomain`) is the census's hypotheses with the test clause of E-rec's
  universe; that the tests of (b) and the closed graph probes lie in it on the run class is a target
  (`runClassTestsAdmitted`), so that membership and the observed relation do not inherit it.
- *The run class's outputs* are stated on the numerals (`parityMemberRunClass`,
  `doublingMemberRunClass`, `Fixtures.doublingMember₂RunClass`): `e` is any function that sends the
  numeral `j` to the expected output, N's closed values being the numerals.
- *The negative calibrations' kinds*: a universe rejection is stated as every clause of
  `RecPairUniverse` but finiteness, with no finite class count (`parityMemberGenericRejected`); an
  admitted pair as `RecPairUniverse` with its class count (`doublingMemberSepAdmitted`).
- *The census's test* is an interface test at `{o : B}`, the tests `≃_in` reads (ET's R5), and its
  observer is the shared `inputObserver`.
- *A case arrow's function* `h̄` is any function that computes its relation on the closed values
  (`ArrowRel`), not one chosen by `Classical.choice`: `caseArrow_functional_at` (IC6) makes every
  such function agree on the closed values.
- *The composites* are the base's `cutUnion` of the relocated factors, cut at the middle atom from
  `(2, [])` to `(3, [])` (FS's D9), at the composite's internal sites (`compositeSites`), with the
  relocations of `RecCompositeRelocations` (FS's D8), each composite with its own relocations.
- *The obstruction calibrations* pair the base's statement with the negation of E-rec's analogue,
  as FS's §7.2 states them ("P3's obstruction stands for the base, and fails for E-rec"), reading
  the base's doubling obstruction from `CaseTyped.Naturals.DoublingObstruction` (#576), as the
  brief settles FS's D13. E-rec's analogues ask the internal sites to be `InternalApart`, as FS
  wrote them.
- *FS's names* `equivInRec_iff`, `recMember_iff_member` and `recRel_eq_arrowRel` are written
  `equivInRecIffOutputs`, `recMemberIffMember` and `recRelEqArrowRel`, as the base names its target
  statements.

**Choice.** By the axiom probe, `OutputMeets`, `Partnerless`, `ClosedPointCensusAt`,
`CensusDomain`, `RunPathAt`, the fixtures and the statements of items 1–5, 7, 10 and 11, those that
the review of #585 added included, use no `Classical.choice` (`propext` and `Quot.sound` only).
Five statements use it: `parityExecution` and `doublingExecution` mention
`IsExecution`, whose output stars freeze with R00's `freezeRay`, which decides by excluded middle;
`cutUnionPre`, `cutUnionPost` and `cutUnionCongr` relocate their factors
(`SiteRelocation.relocate`), which renames colours by choice.

**Ledger** (plan §4). Scope: recursion. Targets (generated, lean target until their proofs):
`parityMemberShape`, `doublingMemberShape`, `parityMemberRuns`, `doublingMemberRuns`,
`parityMemberNoCycle`, `doublingMemberNoCycle`, `parityMemberRunClass`, `doublingMemberRunClass`,
`parityByInteraction`, `doublingByInteraction`, `parityExecution`, `doublingExecution`,
`cutUnionPre`, `cutUnionPost` and `cutUnionCongr` (G4.runs); `closedPointCensus`,
`runClassTestsAdmitted`, `runClassPath`, `runClassMember`, `runClassRel` and `equivInRecIffOutputs`
(G4.CIR). Each row's `given` is the supplied items its statement reads. Calibrations (lean target):
`recConservative`, `recMemberIffMember`, `recRelEqArrowRel`, `parityMemberFailsGeneric`,
`doublingMemberFailsSep`, `parityMemberGenericRejected`, `doublingMemberSepAdmitted` and the
fixtures, `Fixtures.doublingMember₂RunClass` among them (G4.CIR); `parityNoMemberRec`,
`doublingNoMemberRec`, `parityObstructionBaseNotRec` and `doublingObstructionBaseNotRec` (G4.runs).
Support (lean target): `OutputMeets`, `Partnerless`, `ClosedPointCensusAt`, `CensusDomain` and
`RunPathAt` (G4.CIR). Supplied here: nothing.

**Imports.** `CaseTyped.Recursion.Universe`, for E-rec's universe, pole, convention (b), `RecRel`
and `EquivInRec`, and through it the run class and the internal sites; the base's `cutUnion`,
`IsExecution`, `CaseArrow`, `arrowSequent`, `RcShaped`, `ArrowRel`, `PSh`, `EquivC` and its
diagrams; `CaseTyped.Recursion.ParityDoubling`, for the members, and through it parity's graph and
obstruction (`CaseTyped.Naturals.Targets`); `CaseTyped.Naturals.DoublingObstruction`, for the base's
doubling obstruction. No calibration module, and no proofs module of the base.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar
open Naturals

variable {S : SortSignature}

/-! ## Support: the census's shapes -/

/-- **The output `v` meets the test `T` at the output** (support; ledger G4.CIR; FS's spec §4.1,
(a): "extended by the unique T_o star whose +o guard matches e_c. It is absent when T_o has a +o
ray and none matches"): `T` has no `+` ray at `(1, [])`, or one of its `+` rays there has a guard
that a substitution sends to `v`. No choice. -/
def OutputMeets (T : RawConstellation signature) (v : Term signature) : Prop :=
  ¬ LocalisedStellar.HasSiteRay T true (rootSite 1) ∨
    ∃ k p g σ, T.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 1) g) ∧
      Term.subst σ g = v

/-- **A star of `X` with no partner** (support; ledger G4.CIR; FS's spec §4.1, (b): "each
partnerless star of T_o (blank stars, −o points), alone"): it occurs, and none of its rays has a
partner in `X` under the typed duality at `L`. No choice. -/
def Partnerless (L : Location S) (X : RawConstellation signature) (k : Nat) : Prop :=
  Occurs X k ∧ ∀ p, ¬ HasPartner L X k p

/-- **§4.1's census of the pair `(M, [−i(c)] ⊎ T)` at `L`, for the run's output `v`** (support;
ledger G4.CIR; FS's spec §4.1): every correct saturated diagram passes through the point `[−i(c)]`,
the star at index `1` of the union, or is one vertex, with no edge, at a star with no partner; the
correct saturated diagrams through the point are one trace-shadow class, present exactly when `v`
meets `T`; and the number of classes is that, plus the number `m` of stars with no partner.
Partners are under `D_c` (`DualC`), which at a case-typed site links rays whatever their payloads:
a star of `T` with a `+` ray at the output has a partner whenever `M` has a `−` ray there, so the
stars with no partner are the blank stars and the points of `T`, and a consumer whose guard does
not match `v` is linked, its diagram then incorrect. No choice. -/
structure ClosedPointCensusAt (L : Location S) (M : RawConstellation signature)
    (c v : Term signature) (T : RawConstellation signature) : Prop where
  /-- (a) or (b): through the point, or a lone star with no partner. -/
  pathOrLone : ∀ δ : PairDiagram L M (inputObserver (rootSite 0) c T), δ.CorrectSaturated →
    (∃ w, δ.map.vertex w = 1) ∨
      (δ.graph.edgeCount = 0 ∧
        ∀ w, Partnerless L (pairUnion M (inputObserver (rootSite 0) c T)) (δ.map.vertex w))
  /-- (a) is one trace-shadow class. -/
  onePath : ∀ δ δ' : PairDiagram L M (inputObserver (rootSite 0) c T), δ.CorrectSaturated →
    δ'.CorrectSaturated → (∃ w, δ.map.vertex w = 1) → (∃ w, δ'.map.vertex w = 1) →
      ShadowEquiv L M (inputObserver (rootSite 0) c T) δ δ'
  /-- (a) is present exactly when the output meets the test. -/
  pathIff : (∃ δ : PairDiagram L M (inputObserver (rootSite 0) c T),
    δ.CorrectSaturated ∧ ∃ w, δ.map.vertex w = 1) ↔ OutputMeets T v
  /-- The count: `[(a)] + #(b)`. -/
  count : ∃ m, ClassCount (Partnerless L (pairUnion M (inputObserver (rootSite 0) c T))) Eq m ∧
    ∀ n, ShadowClassCount L M (inputObserver (rootSite 0) c T) n ↔
      (OutputMeets T v ∧ n = m + 1) ∨ (¬ OutputMeets T v ∧ n = m)

/-- **The census's domain at the closed input `c` and the output test `T`** (support; ledger
G4.CIR; FS's spec §4.1, its setting: "c a closed value of A; T_o a typed test at {o} with no
internal links; (M, T) in the universe"; the review of #585, item 2 (a)): `c` is a closed value of
`A`, `T` an interface test at `{o : B}`, the observer `[−i(c)] ⊎ T` an interface test at
`{i : A, o : B}`, and the pair `(M, [−i(c)] ⊎ T)` satisfies H3_c with the two waivers at
`{i : A, o : B; K}`: the hypotheses of `closedPointCensus` and `runClassPath`, with the test clause
of E-rec's universe. No choice. -/
def CensusDomain (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base)
    (K : InternalSites S) (M : RawConstellation signature) (c : Term signature)
    (T : RawConstellation signature) : Prop :=
  IsValue S A c ∧ TestUniverse (Location.single (rootSite 1) B) T ∧
    TestUniverse (arrowLocation κ a b) (inputObserver (rootSite 0) c T) ∧
      H3cRec (recLocation κ a b K) K M (inputObserver (rootSite 0) c T)

/-- **§4.1's path is the run, with its output and its class** (support; ledger G4.CIR; FS's spec
§4.1, step 4, "The path is the run … By induction the path is the run from c. It ends exactly when a
tail reaches o"; the review of #585, item 2 (b): "the correct saturated path corresponds to the
supplied run with the exact output and appropriate class identity"): for the pair
`(M, [−i(c)] ⊎ T)` at `L` and the output `v`, the correct saturated diagrams through the point
1. *follow the run*: under every solution, the head's payload of each member vertex is a state that
   the input `(rootSite 0, c)` reaches by forward interaction (`RunSteps`), and from which a run
   reaches `v` (`RunFrom`);
2. *carry the exact output*: under every solution, a member vertex whose tail is at the output has
   the payload `v` there, not merely a payload that meets `T`;
3. *are one diagram class*: any two are isomorphic (`LinkDiagram.IsoRel`), the classes that
   execution counts, finer than the trace-shadow classes that the pole counts.

Under `D_c` (`DualC`) a tail at a case-typed site is linked to every head there, whatever the
payloads: the links to the wrong guards are in the dependency graph, and correctness, the joint
solution, not local matching, excludes them. No choice. -/
structure RunPathAt (L : Location S) (M : RawConstellation signature) (c v : Term signature)
    (T : RawConstellation signature) : Prop where
  /-- (1) Each member vertex of the path is at a state of the run. -/
  onRun : ∀ δ : PairDiagram L M (inputObserver (rootSite 0) c T), δ.CorrectSaturated →
    (∃ w, δ.map.vertex w = 1) → ∀ ξ, δ.Solves ξ → ∀ w k s ℓ ℓ' π t, δ.map.vertex w = 2 * k →
      M k = some s → IsArrowStar ℓ ℓ' s π t →
        (∃ m, RunSteps M m (rootSite 0, c) (ℓ, Term.subst (ξ w) π)) ∧
          RunFrom M ℓ (Term.subst (ξ w) π) v
  /-- (2) The exact output. -/
  output : ∀ δ : PairDiagram L M (inputObserver (rootSite 0) c T), δ.CorrectSaturated →
    (∃ w, δ.map.vertex w = 1) → ∀ ξ, δ.Solves ξ → ∀ w k s ℓ π t, δ.map.vertex w = 2 * k →
      M k = some s → IsArrowStar ℓ (rootSite 1) s π t → Term.subst (ξ w) t = v
  /-- (3) One diagram class. -/
  oneClass : ∀ δ δ' : PairDiagram L M (inputObserver (rootSite 0) c T), δ.CorrectSaturated →
    δ'.CorrectSaturated → (∃ w, δ.map.vertex w = 1) → (∃ w, δ'.map.vertex w = 1) → δ.IsoRel δ'

/-! ## 1. The members' shape -/

/-- **The statement: PAR is in `B_rec`, determinate, exhaustive and has one output key** (target;
ledger G4.runs, given S0.*, S3.N, S4.int and S4.folds; FS's spec §2.3 and §9.5, item 1): at every
typing with `N` at the input and `2` at the output, PAR, at the roots and at `loopSite`, is in
`B_rec` at `{i : N, o : 2; k : N × 2}`, satisfies (S3), is exhaustive at the input and at `k`, and
has one output key. Not proved here. -/
def parityMemberShape : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo →
      BRec κ n t (parityInternalSites loopSite) (parityMember (rootSite 0) (rootSite 1) loopSite) ∧
      RecDeterminate (parityMember (rootSite 0) (rootSite 1) loopSite) ∧
      ExhaustiveAtSites κ n t (parityInternalSites loopSite)
        (parityMember (rootSite 0) (rootSite 1) loopSite) ∧
      OneOutputKey (recLocation κ n t (parityInternalSites loopSite))
        (parityMember (rootSite 0) (rootSite 1) loopSite)

/-- **The statement: DBL is in `B_rec`, determinate, exhaustive and has one output key** (target;
ledger G4.runs, given S0.*, S3.N, S4.int and S4.folds; FS's spec §2.3 and §9.5, item 1): as
`parityMemberShape`, for DBL at `{i : N, o : N; k : N × N}`. Not proved here. -/
def doublingMemberShape : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat →
      BRec κ n m (doublingInternalSites loopSite)
        (doublingMember (rootSite 0) (rootSite 1) loopSite) ∧
      RecDeterminate (doublingMember (rootSite 0) (rootSite 1) loopSite) ∧
      ExhaustiveAtSites κ n m (doublingInternalSites loopSite)
        (doublingMember (rootSite 0) (rootSite 1) loopSite) ∧
      OneOutputKey (recLocation κ n m (doublingInternalSites loopSite))
        (doublingMember (rootSite 0) (rootSite 1) loopSite)

/-! ## 2. The runs, for every numeral, and no solvable member cycle -/

/-- **The statement: PAR runs from `sⁿ(z)` to `parity(n)`, for every `n`** (target; ledger G4.runs,
given S0.*, S3.N and S4.folds; FS's spec §4.3, "Run lemma, PAR", and §9.5, item 2): a run of PAR
from the numeral `n` at the input reaches `a` at the output for even `n`, `b` for odd `n`. Not
proved here. -/
def parityMemberRuns : Prop :=
  ∀ n : Nat, RunFrom (parityMember (rootSite 0) (rootSite 1) loopSite) (rootSite 0) (numeral n)
    (if n % 2 = 0 then valueA else valueB)

/-- **The statement: DBL runs from `sⁿ(z)` to `s²ⁿ(z)`, for every `n`** (target; ledger G4.runs,
given S0.*, S3.N and S4.folds; FS's spec §4.3, "Run lemma, DBL", and §9.5, item 2). Not proved
here. -/
def doublingMemberRuns : Prop :=
  ∀ n : Nat, RunFrom (doublingMember (rootSite 0) (rootSite 1) loopSite) (rootSite 0) (numeral n)
    (numeral (2 * n))

/-- **The statement: PAR has no solvable member cycle** (target; ledger G4.runs, given S0.*, S3.N
and S4.folds; FS's spec §4.2: around a cycle of steps, "y_0 = s^m(y_0), which no term solves: occurs
check"; §9.5, item 2). Not proved here. -/
def parityMemberNoCycle : Prop := ¬ SolvableCycle (parityMember (rootSite 0) (rootSite 1) loopSite)

/-- **The statement: DBL has no solvable member cycle** (target; ledger G4.runs, given S0.*, S3.N
and S4.folds; FS's spec §4.2 and §9.5, item 2). Not proved here. -/
def doublingMemberNoCycle : Prop :=
  ¬ SolvableCycle (doublingMember (rootSite 0) (rootSite 1) loopSite)

/-- **The statement: PAR is in the run class, its outputs parity** (target; ledger G4.runs, given
S0.*, S3.N, S4.int and S4.folds; FS's spec §§4.1–4.3 and §9.4, the run class; the review of #585,
item 2: membership is to be established, not inherited): at every typing with `N` at the input and
`2` at the output, PAR at `{i : N, o : 2; k : N × 2}` is in the run class, with outputs that send
the numeral `j` to `parity(j)`. With the shape, the runs and no cycle, it asks B10 with the first
waiver, which `parityMemberShape` does not; with `runClassMember` and `runClassRel` it gives
`parityByInteraction`. Not proved here. -/
def parityMemberRunClass : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo → ∃ e : Term signature → Term signature,
      RunClass κ n t (parityInternalSites loopSite)
          (parityMember (rootSite 0) (rootSite 1) loopSite) e ∧
        ∀ j, e (numeral j) = if j % 2 = 0 then valueA else valueB

/-- **The statement: DBL is in the run class, its outputs doubling** (target; ledger G4.runs, given
S0.*, S3.N, S4.int and S4.folds; FS's spec §§4.1–4.3 and §9.4; the review of #585, item 2): as
`parityMemberRunClass`, for DBL at `{i : N, o : N; k : N × N}`, with outputs that send the numeral
`j` to `2j`. With `Fixtures.doublingMember₂RunClass` and `equivInRecIffOutputs` it gives the
fixture `Fixtures.fixtureDoublingEquivIn`. Not proved here. -/
def doublingMemberRunClass : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat → ∃ e : Term signature → Term signature,
      RunClass κ n m (doublingInternalSites loopSite)
          (doublingMember (rootSite 0) (rootSite 1) loopSite) e ∧
        ∀ j, e (numeral j) = numeral (2 * j)

/-! ## 3. The closed-point census -/

/-- **The statement: the closed-point census on the run class** (target; ledger G4.CIR, given S0.*,
S2.in, S3.N and S4.int; FS's spec §4.1, the lemma and its proof, and §9.5, item 3; RE report
ll. 126–137, (L1)–(L3); FS's D10, "the closed-point census, ET's S5 test shape (one closed point at
i, the rest at {o})"): for a member of the run class at `{i : A, o : B; K}` with the outputs `e`, a
closed value `c` of `A` and an interface test `T` at `{o : B}` such that the pair
`(M, [−i(c)] ⊎ T)` satisfies the universe's H3_c with the two waivers, §4.1's census holds for the
output `e c` (`ClosedPointCensusAt`): every correct saturated diagram passes through the point, as
the run's path does, or is a lone star with no partner; those through the point are one class,
present exactly when `e c` meets `T`; and the class count is that plus the number of stars with no
partner.

*Its domain.* It assumes H3_c with the two waivers of the pair: `runClassMember` and `runClassRel`
must establish it for the tests they read (`runClassTestsAdmitted`), not inherit it, and a pair
outside H3_c is outside E-rec's universe, a rejection, not an observed result of execution (the
review of #585, item 2). *Its use of `D_c`.* At a case-typed site `DualC` links a tail to every
head, whatever the payloads, so the census cannot read the path off local matches: the proof is to
show that joint correctness, with (S3) and (S4), excludes every wrong guard (FS's step 4). Not
proved here. -/
def closedPointCensus : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → κ b = some B → RunClass κ a b K M e →
    ∀ c, IsValue natSignature A c → ∀ T, TestUniverse (Location.single (rootSite 1) B) T →
      H3cRec (recLocation κ a b K) K M (inputObserver (rootSite 0) c T) →
        ClosedPointCensusAt (recLocation κ a b K) M c (e c) T

/-- **The statement: on the run class, the tests of (b) and the closed graph probes are in the
census's domain** (target; ledger G4.CIR, given S0.*, S2.in, S3.N, S4.int and S4.convB; the review
of #585, item 2 (a): "every convention-(b) test and closed graph probe lies in the intended test
universe and satisfies H3cRec under RunClass"; FS's spec §4.1, "Membership under (b)" and "The
probe"): for a member of the run class at `{i : A, o : B; K}`, every test of (b) is a closed point
`[−i(c)]` beside an interface test at `{o : B}`, in the census's domain (`CensusDomain`), and so is
every closed graph probe `[−i(x)] ⊎ [+o(y)]`: in E-rec's test universe, with H3_c and its two
waivers on the pair. So `runClassMember` and `runClassRel` establish the census's hypotheses, and
do not inherit them. Not proved here. -/
def runClassTestsAdmitted : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → κ b = some B → RunClass κ a b K M e →
      (∀ T', closedArrowTests κ a b T' → ∃ c T, T' = inputObserver (rootSite 0) c T ∧
        CensusDomain κ a b A B K M c T) ∧
      ∀ x y, IsValue natSignature A x → IsValue natSignature B y →
        CensusDomain κ a b A B K M x (consumers (rootSite 1) [y])

/-- **The statement: on the run class, the correct saturated path is the run** (target; ledger
G4.CIR, given S0.*, S2.in, S3.N and S4.int; the review of #585, item 2 (b); FS's spec §4.1, step 4):
with `closedPointCensus`'s hypotheses, the correct saturated diagrams of `(M, [−i(c)] ⊎ T)` through
the point follow the run from `c`, carry exactly its output `e c` at the output, and are one
diagram class (`RunPathAt`). The census states the path by its observable consequences; this states
which path it is. Its proof is to use that under `D_c` the links to the wrong guards exist and that
correctness excludes them. Not proved here. -/
def runClassPath : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → κ b = some B → RunClass κ a b K M e →
    ∀ c, IsValue natSignature A c → ∀ T, TestUniverse (Location.single (rootSite 1) B) T →
      H3cRec (recLocation κ a b K) K M (inputObserver (rootSite 0) c T) →
        RunPathAt (recLocation κ a b K) M c (e c) T

/-! ## 4. Membership and the observed relation on the run class -/

/-- **The statement: a run-class member is a member under convention (b)** (target; ledger G4.CIR,
given S0.*, S3.N, S4.int and S4.convB; FS's spec §4.1, "Membership under (b)", and §9.5, item 4):
it passes every test of (b), a closed point beside a co-point of the output's sort, under E-rec's
pole. The route: each test of (b) is in the census's domain (`runClassTestsAdmitted`), which this
target establishes and does not assume, and then the census counts one class. Not proved here. -/
def runClassMember : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → κ b = some B → RunClass κ a b K M e →
      RecArrowMember κ a b K M

/-- **The statement: on the run class, the observed relation is the graph of the outputs** (target;
ledger G4.CIR, given S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec §4.1, "The probe … passes iff
d = e_c. So the observed relation is the graph of c ↦ e_c", and §9.5, item 4). The route: each
closed graph probe is in the census's domain (`runClassTestsAdmitted`), and the path is the run,
with the exact output (`runClassPath`). Not proved here. -/
def runClassRel : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → κ b = some B → RunClass κ a b K M e →
      ∀ x y, RecRel κ a b K M x y ↔ IsValue natSignature A x ∧ y = e x

/-! ## 5. Parity and doubling by interaction -/

/-- **The statement: parity by interaction** (target; ledger G4.runs, given S0.*, S2.in, S3.N,
S4.int, S4.convB and S4.folds; FS's spec §4, §7.2 and §9.5, item 5): at every typing with `N` at the
input and `2` at the output, PAR is a member under convention (b), and its observed relation is
parity's graph (`parityGraph`), the relation of no member of the base (`parityNoMember`). Not
proved here. -/
def parityByInteraction : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo →
      RecArrowMember κ n t (parityInternalSites loopSite)
          (parityMember (rootSite 0) (rootSite 1) loopSite) ∧
        ∀ x y, RecRel κ n t (parityInternalSites loopSite)
          (parityMember (rootSite 0) (rootSite 1) loopSite) x y ↔ parityGraph x y

/-- **The statement: doubling by interaction** (target; ledger G4.runs, given S0.*, S2.in, S3.N,
S4.int, S4.convB and S4.folds; FS's spec §4, §7.3 and §9.5, item 5): at every typing with `N` at
both atoms, DBL is a member under convention (b), and its observed relation is doubling's graph
(`Naturals.Fixtures.doublingGraph`), the relation of no member of the base
(`Naturals.DoublingObstruction.doublingNoMember`). Not proved here. -/
def doublingByInteraction : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat →
      RecArrowMember κ n m (doublingInternalSites loopSite)
          (doublingMember (rootSite 0) (rootSite 1) loopSite) ∧
        ∀ x y, RecRel κ n m (doublingInternalSites loopSite)
          (doublingMember (rootSite 0) (rootSite 1) loopSite) x y ↔
            Naturals.Fixtures.doublingGraph x y

/-! ## 6. The actual executions, the §61.3 form -/

/-- **The statement: PAR beside the point `[−i(sᵐ(z))]` executes to `[−o(parity(m))]`** (target;
ledger G4.runs, given S0.*, S3.N, S4.int and S4.folds; FS's spec §4.1, "The §61.3 form. M ⊎ [−i(c)]
has one correct saturated diagram, whose actualisation is [−o(e_c)]", §9.5, item 6, and D11, the
typed duality `D_c`; the synthesis 7240184179, §3, "(b) is the thesis's own notion of computation
(§61.3)"): at every typing with `N` at the input and `2` at the output, for every `m`, the base's
`IsExecution` under `D_c` at `{i : N, o : 2; k : N × 2}`, nothing frozen, relates PAR beside the
point to the one point of its output. `IsExecution` counts diagram classes, not trace shadows: the
proof is diagram-isomorphism uniqueness of the run diagram and its principal actualisation, the
principal solution of the actual run diagram, which every variable of it is forced to, with no
`HMGU`. Under `D_c` each tail at `k` is linked to all three heads at `k`, and correctness, not
local matching, excludes the wrong ones. Not proved here. -/
def parityExecution : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo → ∀ m : Nat,
      IsExecution (DualC (recLocation κ n t (parityInternalSites loopSite))) (fun _ => False)
        ((parityMember (rootSite 0) (rootSite 1) loopSite).disjointUnion
          (point (rootSite 0) (numeral m)))
        (point (rootSite 1) (if m % 2 = 0 then valueA else valueB))

/-- **The statement: DBL beside the point `[−i(sᵐ(z))]` executes to `[−o(s²ᵐ(z))]`** (target;
ledger G4.runs, given S0.*, S3.N, S4.int and S4.folds; FS's spec §4.1, §9.5, item 6, and D11): as
`parityExecution`, for DBL, whose tails at `k` are linked under `D_c` to both heads at `k`. Not
proved here. -/
def doublingExecution : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m' : Nat), κ n = some sortNat →
    κ m' = some sortNat → ∀ m : Nat,
      IsExecution (DualC (recLocation κ n m' (doublingInternalSites loopSite))) (fun _ => False)
        ((doublingMember (rootSite 0) (rootSite 1) loopSite).disjointUnion
          (point (rootSite 0) (numeral m)))
        (point (rootSite 1) (numeral (2 * m)))

/-! ## 7. `≃_in` on the run class -/

/-- **The statement: on the run class, `≃_in` is equality of the outputs** (target; ledger G4.CIR,
given S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec §6.2, "On the run class, ≃_in is equality of
outputs", and §9.5, item 7, FS's `equivInRec_iff`): two run-class members at `{i : A, o : B; K}` and
`{i : A, o : B; K'}`, with the outputs `e` and `e'`, are `≃_in` exactly when `e` and `e'` agree on
every closed value of `A`. Not proved here. -/
def equivInRecIffOutputs : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base)
    (K K' : InternalSites natSignature) (M M' : RawConstellation signature)
    (e e' : Term signature → Term signature), κ a = some A → κ b = some B →
    RunClass κ a b K M e → RunClass κ a b K' M' e' →
      (EquivInRec κ a b K K' M M' ↔ ∀ c, IsValue natSignature A c → e c = e' c)

/-! ## 8. Composition with case-defined arrows, on either side

Composition here is with case-defined arrows on either side only (the review of #585, item 3): no
target composes two arbitrary members of E-rec, and no closure of E-rec under composition, no
category M^rec, no general fold and no natural numbers object follows from these. The composites'
internal sites are the location contract's: the factors' relocated sites `InternalApart`
(`RecCompositeRelocations`), so the composite's are declared once and off the interface, as
`B_rec` asks. -/

/-- **The statement: a case-defined arrow before a run-class member** (target; ledger G4.runs, given
S0.*, S1.wire, S3.N, S4.int and S4.comp; FS's spec §5.3 and §9.5, item 8; RE report l. 206): for a
case-defined `h : A → C` computing `h̄` on the closed values and a run-class member `M : C → B` with
the outputs `e`, at relocations of a composite that keep `M`'s internal sites apart and off the
roots `0` to `3`, the cut-union `M ·_K h`, from `(2, [])` to `(3, [])`, is in the run class at its
internal sites (`compositeSites`), with the outputs `e ∘ h̄`. A case-defined arrow before a member
only: not a composite of two members of E-rec. Not proved here. -/
def cutUnionPre : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a n b : Nat)
    (A C B : CaseSort natSignature.Base) (K : InternalSites natSignature)
    (h M : RawConstellation signature) (e hbar : Term signature → Term signature)
    (ρ₀ ρ₁ : SiteRelocation), κ a = some A → κ n = some C → κ b = some B → CaseArrow κ a n h →
    (∀ x, IsValue natSignature A x →
      ArrowRel natSignature (arrowLocation κ a n) (rootSite 0) (rootSite 1) h x (hbar x)) →
    RunClass κ n b K M e → RecCompositeRelocations ρ₀ ρ₁ [] K →
      RunClass κ a b (compositeSites ρ₀ ρ₁ [] K C)
        (cutUnion (.negAtom n) (2, []) (3, []) (ρ₀.relocate h) (ρ₁.relocate M)) (e ∘ hbar)

/-- **The statement: a case-defined arrow after a run-class member** (target; ledger G4.runs, given
S0.*, S1.wire, S3.N, S4.int and S4.comp; FS's spec §5.3 and §9.5, item 8; RE report l. 206): for a
run-class member `M : A → B` with the outputs `e` and a case-defined `g : B → C` computing `ḡ` on
the closed values, at relocations of a composite that keep `M`'s internal sites apart and off the
roots `0` to `3`, the cut-union `g ·_K M` is in the run class at its internal sites, with the
outputs `ḡ ∘ e`. A case-defined arrow after a member only: not a composite of two members of
E-rec. Not proved here. -/
def cutUnionPost : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b c : Nat)
    (A B C : CaseSort natSignature.Base) (K : InternalSites natSignature)
    (M g : RawConstellation signature) (e gbar : Term signature → Term signature)
    (ρ₀ ρ₁ : SiteRelocation), κ a = some A → κ b = some B → κ c = some C →
    RunClass κ a b K M e → CaseArrow κ b c g →
    (∀ y, IsValue natSignature B y →
      ArrowRel natSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y (gbar y)) →
    RecCompositeRelocations ρ₀ ρ₁ K [] →
      RunClass κ a c (compositeSites ρ₀ ρ₁ K [] B)
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate M) (ρ₁.relocate g)) (gbar ∘ e)

/-! ## 9. Congruence -/

/-- **The statement: the cuts keep `≃_in` on the run class** (target; ledger G4.runs, given S0.*,
S1.wire, S2.in, S3.N, S4.int, S4.convB and S4.comp; FS's spec §6.3 and §9.5, item 9): each composite
at its own relocations, as `cutUnionPre` and `cutUnionPost` take them,
1. *a case-defined arrow `g` after the members*: `M ≃_in M'` gives `g ·_K M ≃_in g ·_K M'`;
2. *a case-defined arrow `h` before the members*: `M ≃_in M'` gives `M ·_K h ≃_in M' ·_K h`;
3. *`≃_c` case-defined arrows before a member*: `h ≃_c h'` gives `M ·_K h ≃_in M ·_K h'` (D1-b,
   FS's §6.3).
Congruence for composition with case-defined arrows only, as item 8's targets are: not for a cut
between two members of E-rec, and no quotient or category follows. Not proved here. -/
def cutUnionCongr : Prop :=
  (∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b c : Nat)
      (A B C : CaseSort natSignature.Base) (K K' : InternalSites natSignature)
      (M M' g : RawConstellation signature) (e e' : Term signature → Term signature)
      (ρ₀ ρ₁ ρ₀' ρ₁' : SiteRelocation), κ a = some A → κ b = some B → κ c = some C →
      RunClass κ a b K M e → RunClass κ a b K' M' e' → CaseArrow κ b c g →
      RecCompositeRelocations ρ₀ ρ₁ K [] → RecCompositeRelocations ρ₀' ρ₁' K' [] →
      EquivInRec κ a b K K' M M' →
        EquivInRec κ a c (compositeSites ρ₀ ρ₁ K [] B) (compositeSites ρ₀' ρ₁' K' [] B)
          (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate M) (ρ₁.relocate g))
          (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀'.relocate M') (ρ₁'.relocate g))) ∧
  (∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a n b : Nat)
      (A C B : CaseSort natSignature.Base) (K K' : InternalSites natSignature)
      (h M M' : RawConstellation signature) (e e' : Term signature → Term signature)
      (ρ₀ ρ₁ ρ₀' ρ₁' : SiteRelocation), κ a = some A → κ n = some C → κ b = some B →
      CaseArrow κ a n h → RunClass κ n b K M e → RunClass κ n b K' M' e' →
      RecCompositeRelocations ρ₀ ρ₁ [] K → RecCompositeRelocations ρ₀' ρ₁' [] K' →
      EquivInRec κ n b K K' M M' →
        EquivInRec κ a b (compositeSites ρ₀ ρ₁ [] K C) (compositeSites ρ₀' ρ₁' [] K' C)
          (cutUnion (.negAtom n) (2, []) (3, []) (ρ₀.relocate h) (ρ₁.relocate M))
          (cutUnion (.negAtom n) (2, []) (3, []) (ρ₀'.relocate h) (ρ₁'.relocate M'))) ∧
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a n b : Nat)
    (A C B : CaseSort natSignature.Base) (K : InternalSites natSignature)
    (h h' M : RawConstellation signature) (e : Term signature → Term signature)
    (ρ₀ ρ₁ ρ₀' ρ₁' : SiteRelocation), κ a = some A → κ n = some C → κ b = some B →
    CaseArrow κ a n h → CaseArrow κ a n h' → EquivC (arrowLocation κ a n) h h' →
    RunClass κ n b K M e → RecCompositeRelocations ρ₀ ρ₁ [] K →
    RecCompositeRelocations ρ₀' ρ₁' [] K →
      EquivInRec κ a b (compositeSites ρ₀ ρ₁ [] K C) (compositeSites ρ₀' ρ₁' [] K C)
        (cutUnion (.negAtom n) (2, []) (3, []) (ρ₀.relocate h) (ρ₁.relocate M))
        (cutUnion (.negAtom n) (2, []) (3, []) (ρ₀'.relocate h') (ρ₁'.relocate M))

/-! ## 10. The overlap with the base, at no internal site (calibrations) -/

/-- **The calibration: at no internal site, E-rec's pole is `P_sh`** (calibration; ledger G4.CIR,
given S0.*, S3.N and S4.int; FS's spec §7.1 (a), "With no internal site, the two waivers never
apply", and §9.5, item 10): for a `B_rec` member at `{i : A, o : B}` and an interface test there,
`PShRec` with no internal site is the base's `PSh` at the arrows' location. Not proved here. -/
def recConservative : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat)
    (M T : RawConstellation signature), BRec κ a b [] M → TestUniverse (arrowLocation κ a b) T →
      (PShRec κ a b [] M T ↔ PSh (arrowLocation κ a b) M T)

/-- **The calibration: on R_c-shaped candidates, the members under (b) at no internal site are the
base's members** (calibration; ledger G4.CIR, given S0.*, S3.N, S4.int and S4.convB; FS's spec §7.1
(b): "On R_c-shaped candidates, the members under (b) are the exhaustive ones … These are the base's
members", by D1-a and IC6 at N; §9.5, item 10, FS's `recMember_iff_member`). Not proved here. -/
def recMemberIffMember : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B → ∀ M, RcShaped κ (arrowPlacement a b) M →
      (RecArrowMember κ a b [] M ↔ arrowSequent κ a b M)

/-- **The calibration: on R_c-shaped candidates, the observed relation at no internal site is
`ArrowRel`** (calibration; ledger G4.CIR, given S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec
§7.1 (d), by the base's D-1 probes, `psh_graphProbe_iff`; §9.5, item 10, FS's
`recRel_eq_arrowRel`). Not proved here. -/
def recRelEqArrowRel : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A B : CaseSort natSignature.Base),
    κ a = some A → κ b = some B → ∀ M, RcShaped κ (arrowPlacement a b) M →
      ∀ x y, RecRel κ a b [] M x y ↔
        ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M x y

/-! ## 11. The calibrations: the obstructions, a generic test and the separating test -/

/-- **E-rec's analogue of `parityNoMember`, false** (calibration; ledger G4.runs, given S0.*, S2.in,
S3.N, S4.int and S4.convB; FS's spec §7.2, "E-rec's analogue of parityNoMember, which is false
(witness parityMember at K = [(k, N × 2)])"): no member under convention (b) at
`{i : N, o : 2; K}`, with internal sites apart, has parity's graph as its observed relation. Stated
with `RecRel`, the probe relation: `ArrowRel` is empty on PAR. -/
def parityNoMemberRec : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat) (K : InternalSites natSignature),
    κ n = some sortNat → κ t = some sortTwo → InternalApart K →
      ∀ h, RecArrowMember κ n t K h → ¬ ∀ x y, RecRel κ n t K h x y ↔ parityGraph x y

/-- **E-rec's analogue of the doubling obstruction, false** (calibration; ledger G4.runs, given
S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec §7.3, "E-rec: ¬ doublingNoMemberRec, witnessed by
DBL"): no member under convention (b) at `{i : N, o : N; K}`, with internal sites apart, has
doubling's graph as its observed relation. -/
def doublingNoMemberRec : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat) (K : InternalSites natSignature),
    κ n = some sortNat → κ m = some sortNat → InternalApart K →
      ∀ h, RecArrowMember κ n m K h →
        ¬ ∀ x y, RecRel κ n m K h x y ↔ Naturals.Fixtures.doublingGraph x y

/-- **The calibration: parity's obstruction stands for the base and fails for E-rec** (calibration;
ledger G4.runs, given S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec §7.2, "P3's obstruction
stands for the base, and fails for E-rec"; §9.5, item 11): `parityNoMember` (proved, in
`CaseTyped.Naturals.Parity`), and not `parityNoMemberRec`. The two statements differ by the
private internal site: on the overlap `RecRel` is `ArrowRel` (`recRelEqArrowRel`). Not proved
here. -/
def parityObstructionBaseNotRec : Prop := parityNoMember ∧ ¬ parityNoMemberRec

/-- **The calibration: the doubling obstruction stands for the base and fails for E-rec**
(calibration; ledger G4.runs, given S0.*, S2.in, S3.N, S4.int and S4.convB; FS's spec §7.3; §9.5,
item 11): the base's doubling obstruction (`DoublingObstruction.doublingNoMember`, #576, proved in
`CaseTyped.Naturals.DoublingObstructionProofs`), and not `doublingNoMemberRec`. Not proved here. -/
def doublingObstructionBaseNotRec : Prop :=
  DoublingObstruction.doublingNoMember ∧ ¬ doublingNoMemberRec

namespace Fixtures

/-- **The generic test `[−i(x)] ⊎ [+o(w)]`** (calibration; ledger G4.CIR; FS's spec §9.5, item 11,
"point (rootSite 0) (.var 0) ⊎ consumer (rootSite 1) (.var 1)"): a generic point at the input
beside the generic consumer at the output, as an input observer. -/
def genericTest : RawConstellation signature :=
  inputObserver (rootSite 0) (.var 0) (consumer (rootSite 1) (.var 1))

/-- **FS's separating test `[−i(v)] ⊎ ([+o(0)] + [+o(2)])`** (calibration; ledger G4.CIR; FS's spec
§6.4, `T_sep`, and D15): a generic point at the input beside the split of the closed values `0`
and `2` at the output. -/
def separatingTest : RawConstellation signature :=
  inputObserver (rootSite 0) (.var 0) (consumers (rootSite 1) [numeral 0, numeral 2])

/-- **DBL2's second internal site `m`**, `(5, [])` (calibration; ledger G4.CIR; FS's spec §6.2). -/
def caseSite : StableSite := .address (5, [])

/-- **DBL2, a second doubling** (calibration; ledger G4.CIR; FS's spec §6.2: "DBL2 = [+i(y), −m(y)]
+ [+m(0), −k(pair(0,0))] + [+m(1), −k(pair(0,2))] + [+m(ss y), −k(pair(y,4))] + DBL's d2 and d3. It
is a second doubling inside the slice's universe: its m-split is even, and there is one −o
bundle"): at `{i : N, o : N; m : N, k : N × N}`. -/
def doublingMember₂ (i o m k : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [twoRayStar i m (.var 0) (.var 0),
     twoRayStar m k zeroTerm (pairTerm zeroTerm zeroTerm),
     twoRayStar m k (numeral 1) (pairTerm zeroTerm (numeral 2)),
     twoRayStar m k (succTerm (succTerm (.var 0))) (pairTerm (.var 0) (numeral 4)),
     twoRayStar k o (pairTerm zeroTerm (.var 0)) (.var 0),
     twoRayStar k k (pairTerm (succTerm (.var 0)) (.var 1))
       (pairTerm (.var 0) (succTerm (succTerm (.var 1))))]

/-- **DBL2's internal sites**, `[(m, N), (k, N × N)]` (calibration; ledger G4.CIR; FS's spec
§6.2). -/
def doublingInternalSites₂ (m k : StableSite) : InternalSites natSignature :=
  [(m, sortNat), (k, .prod sortNat sortNat)]

/-- **The fixture: DBL2 is in the run class, its outputs doubling** (calibration; ledger G4.CIR,
given S0.*, S3.N, S4.int and S4.folds; the review of #585, item 2: "For DBL/DBL2, prove the fixture
via RunClass and the shared equality theorem"; FS's spec §6.2, "It is a second doubling inside the
slice's universe: its m-split is even, and there is one −o bundle"): at every typing with `N` at
both atoms, DBL2 at `{i : N, o : N; m : N, k : N × N}` is in the run class, with outputs that send
the numeral `j` to `2j`: the entry, the `m`-alternative of `0`, `1` or `ss y`, then DBL's steps and
exit. Not proved here. -/
def doublingMember₂RunClass : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat → ∃ e : Term signature → Term signature,
      RunClass κ n m (doublingInternalSites₂ caseSite loopSite)
          (doublingMember₂ (rootSite 0) (rootSite 1) caseSite loopSite) e ∧
        ∀ j, e (numeral j) = numeral (2 * j)

/-- **The fixture: DBL is `≃_in` to DBL2** (calibration; ledger G4.CIR, given S0.*, S2.in, S3.N,
S4.int, S4.convB and S4.folds; FS's spec §6.2, "DBL ≃_in DBL2: 182 tests, 0 disagreements", §9.5,
item 7, and D15, "the ≃_in equality"): at every typing with `N` at both atoms, the two doublings,
at their own internal sites, are `≃_in`. Its route (the review of #585, item 2): both doublings are
in the run class, with outputs that agree on the numerals, N's closed values
(`doublingMemberRunClass`, `doublingMember₂RunClass`), and on the run class `≃_in` is equality of
outputs (`equivInRecIffOutputs`); not a generic-test rejection, and not the script's 182 tests.
Not proved here. -/
def fixtureDoublingEquivIn : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat →
      EquivInRec κ n m (doublingInternalSites loopSite) (doublingInternalSites₂ caseSite loopSite)
        (doublingMember (rootSite 0) (rootSite 1) loopSite)
        (doublingMember₂ (rootSite 0) (rootSite 1) caseSite loopSite)

end Fixtures

/-- **The calibration: PAR fails the generic test** (calibration; ledger G4.CIR, given S0.*, S2.in,
S3.N, S4.int and S4.folds; FS's spec §7.2, "it fails the base's sequent tests at the generic and
partial points", J1 at PAR, and §9.5, item 11, "with two diagrams of different vertex counts"): at
every typing with `N` at the input and `2` at the output, PAR does not pass the generic test under
E-rec's pole: the paths from the generic point through `n` steps, for two values of `n`, are
correct and saturated with different numbers of vertices. The kind of failure (the review of #585,
item 2) is `parityMemberGenericRejected`'s: a rejection by the universe's finiteness clause, there
being such a path for every `n`, not an admitted pair with two classes. Not proved here. -/
def parityMemberFailsGeneric : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo →
      ¬ PShRec κ n t (parityInternalSites loopSite)
        (parityMember (rootSite 0) (rootSite 1) loopSite) Fixtures.genericTest

/-- **The calibration: DBL fails the separating test** (calibration; ledger G4.CIR, given S0.*,
S2.in, S3.N, S4.int and S4.folds; FS's spec §6.4, "DBL fails it, with 2 classes … Its diagrams for
inputs 0 and 1 have 4 and 5 vertices", and D15, "the failing half"): at every typing with `N` at
both atoms, DBL does not pass FS's separating test under E-rec's pole. DBL2 passes it [hand;
script], so `≃_c` separates the two doublings that `fixtureDoublingEquivIn` makes `≃_in`. The kind
of failure (the review of #585, item 2) is `doublingMemberSepAdmitted`'s: an admitted pair, with
two classes. Not proved here. -/
def doublingMemberFailsSep : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat →
      ¬ PShRec κ n m (doublingInternalSites loopSite)
        (doublingMember (rootSite 0) (rootSite 1) loopSite) Fixtures.separatingTest

/-- **The calibration: PAR's failure of the generic test is a rejection by the universe's
finiteness clause** (calibration; ledger G4.CIR, given S0.*, S2.in, S3.N, S4.int and S4.folds; the
review of #585, item 2: "report separately whether failure is a universe rejection or an admitted
pair with a non-one class count"; FS's spec §7.2, with 5 and 9 classes at the bounds 8 and 12): at
every typing with `N` at the input and `2` at the output, PAR and the generic test satisfy every
clause of E-rec's universe but finiteness (`B_rec`, the interface test, H3_c with the two waivers),
and have no finite number of trace-shadow classes: from the generic point there is a correct
saturated path through `n` steps for every `n`, of `n + 4` vertices, one class each. So the
failure is a universe rejection, by the finiteness clause, whose cause is an observation of
execution: neither an admitted pair with a class count other than one, nor a failure of H3_c. Not
proved here. -/
def parityMemberGenericRejected : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortTwo →
      BRec κ n t (parityInternalSites loopSite) (parityMember (rootSite 0) (rootSite 1) loopSite) ∧
      TestUniverse (arrowLocation κ n t) Fixtures.genericTest ∧
      H3cRec (recLocation κ n t (parityInternalSites loopSite)) (parityInternalSites loopSite)
        (parityMember (rootSite 0) (rootSite 1) loopSite) Fixtures.genericTest ∧
      ¬ ∃ j, ShadowClassCount (recLocation κ n t (parityInternalSites loopSite))
        (parityMember (rootSite 0) (rootSite 1) loopSite) Fixtures.genericTest j

/-- **The calibration: DBL's failure of the separating test is an admitted pair with two classes**
(calibration; ledger G4.CIR, given S0.*, S2.in, S3.N, S4.int and S4.folds; the review of #585,
item 2; FS's spec §6.4, "DBL fails it, with 2 classes, exactly"): at every typing with `N` at both
atoms, DBL and FS's separating test are in E-rec's universe, and have exactly two trace-shadow
classes, the paths from the generic point at the inputs `0` and `1`, of 4 and 5 vertices, whose
outputs `0` and `2` meet the two consumers. So the failure is an observed result of execution, a
class count other than one, not a rejection by the universe. Not proved here. -/
def doublingMemberSepAdmitted : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n m : Nat), κ n = some sortNat →
    κ m = some sortNat →
      RecPairUniverse κ n m (doublingInternalSites loopSite)
          (doublingMember (rootSite 0) (rootSite 1) loopSite) Fixtures.separatingTest ∧
        ShadowClassCount (recLocation κ n m (doublingInternalSites loopSite))
          (doublingMember (rootSite 0) (rootSite 1) loopSite) Fixtures.separatingTest 2

end TranscendentalSyntax.MLL.CaseTyped.Recursion
