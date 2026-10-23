# Module and API ownership blueprint

**Current research orientation and module-role ledger.** This document records the source-qualified proof scope, diagram-domain choices, and module ownership. The detailed declaration-by-declaration crosswalk and the history of renames have been relocated *without deleting them* to make the live guide navigable.

- [Detailed source-to-Lean declaration inventory](source-declaration-inventory.md): source statements, exact hypotheses, current Lean declarations and evidence limitations (formerly the long tables in §2).
- [Module migration and retirement history](module-migration-history.md): PR-by-PR renames, previous declaration names, superseded constructions and retention decisions (formerly §§5–6).
- [Module role manifest](module-roles.tsv): CI-checked P/S/C/X classifications and root imports. **Role P means theory/result ownership, not a sealed or minimal public API.**
- [Research direction and exit criteria #58](https://github.com/synthetic-research/transcendental-syntax/issues/58); [repository maintainability gate #248](https://github.com/synthetic-research/transcendental-syntax/issues/248); [source fidelity and errata #30](https://github.com/synthetic-research/transcendental-syntax/issues/30).

**Interpretation:** A Lean-checked theorem in a restricted calculus does not establish the unrestricted printed claim; consult the individual source inventory entry. Historical PR notes are evidence of decisions made at that time, not an alternative source of current status.

## 1. Roles

Every module gets one of four roles:

- **P, public theory.** The sources' notions as this repository reads them, and theorems about those notions that other results or #58's targets cite. §2 names the canonical declarations. Renaming one needs an old→new entry in this document.
- **S, supporting proof lemma.** Constructions and lemmas that exist to prove public theorems: index and position bookkeeping, decoders, carriers, transport, intermediate constellations. They stay checked. A batch may merge or rename them, provided no public statement changes.
- **C, source calibration.** Tests of the sources' own definitions and claims: worked examples, counterexamples to a reading of a printed definition, and reproductions of printed examples.
- **X, experimental alternative.** Operations, semantics or premises that the sources do not define, and results stated in terms of them, including counterexamples to them.

P and S modules belong in the main library, C modules in `Calibration` and X modules in `Experiments`, the libraries created in #91. The bridge is a deliberate exception. Since #97 it is a family of five modules, `BinaryUnifier*`: `BinaryUnifierCorrespondence` (formerly `Correspondence`, P) states the results, and four S modules hold the stages. The family stays outside the root library, so that the source theory never depends on the legacy binary solver. CI typechecks it and audits its axioms separately.

Since #92, the root `TranscendentalSyntax.lean` imports exactly the P modules of the main library, as a curated index. It is not an export boundary: importing it still brings in every S declaration. Until #96 it also listed `FusionFreeRayNaturality` and `FusionSourceRayBridge`, two S modules that no public module imported. They merged into `ContractionCarrierFreeRays`, which other modules import, so the root now lists only P modules. Every other S module is reached through imports, and CI checks that every module of each library stays reachable from its aggregate.

Since #93, [`module-roles.tsv`](module-roles.tsv) holds every module's role in machine-readable form, together with whether the root imports it. CI checks the root, both aggregates and each module's library against it, so the root cannot drift from the roles. §4 below stays the readable mapping from old to new names.

**Preservation.** Following #82 §5 and the first review of #81:
- **Theorems.** A theorem is removed only if a named surviving theorem implies it.
- **Constructions and interfaces.** A definition, structure or construction is retired only on purpose, with the construction that now does its job named. Retiring it does not claim that the two agree.

Having no users is not a reason. A counterexample to a reading of the sources is a finding, and it stays.

**Explicit scope exception — retired finite model (#132, 20 October 2026).**
The preservation rule above governs the **active source-first libraries**
(primary theory, supporting proofs, Calibration and Experiments). Issue
[#132](https://github.com/synthetic-research/transcendental-syntax/issues/132)
separately authorised retiring the **out-of-scope legacy** finite-model
operational development, rather than asserting that each of its results is
implied by a surviving source-level theorem. This is an intentional exception,
not an application of the theorem-implication rule and not a precedent for
removing independent source-calculus findings merely because they lack importers.

At [the last complete checkpoint `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel),
the retirement inventory was **82 modules, 8,956 lines, 372 Lean theorems**:

- **Study 20 diagram generation:** 47 modules, 5,484 lines. The checked
  [`Study20Completeness.finite_connected_diagram_generates`](https://github.com/synthetic-research/transcendental-syntax/blob/9308316/TranscendentalSyntax/FiniteModel/Study20Completeness.lean)
  is a distinct historical result, **not** replaced by a source-level
  `DiagramOver` proof of thesis §50.7: it concerns connected,
  ray-injective diagrams with links between distinct occurrences and
  excludes self-links. The source-level obligation remains open in
  [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30).
- **Study 21 residuals, renaming and solving order:** 26 modules,
  2,904 lines, in the old finite-model representation. Related
  source-level results exist, but equivalence to all retired statements
  is **not claimed**.
- **Examples and runtime samples:** 9 modules, 568 lines.

Only the **18 certified binary-unification dependency modules** were
retained in `TranscendentalSyntax/FiniteModel/`, because the separately
built `BinaryUnifierCorrespondence` bridge needs them for general
source-scoped MGU existence. The historical commit is the archival
checkpoint; no new archival tag is required for this decision. Deleting
legacy code from the active tree does **not** preserve those 372 theorems
as currently checked declarations.


Totals at `902a59b`: 46 P, 62 S, 17 C and 9 X, for 134 modules. Batch 1 added `PrincipalUnification` and #86 added `ContractionStep`, both P, giving 136 modules and 48 P. #89 then deleted `CertifiedResidualTwoGates` (S), giving 135 modules and 61 S. #91 deleted `CanonicalPortTraceInjectivity` and `FusionConstellation` (S) and split `ExternalOpenPairFixture` (C) out of `ExternalOpenPairObservations`, giving 134 modules: 48 P, 59 S, 18 C and 9 X. #94 merged 17 modules into 6, giving 123, and #95 merged 12 into 4, giving 115, and #96 merged 17 into 4, giving 102. The main library went from 107 modules to 75. #97 split the bridge into five modules, giving 106, and #98 added `ContractionDirect` (P), giving 107. #104 retired the occurrence-expanded residual diagram: it deleted ten supporting modules and folded `ContractionDirect` into `ContractionResidual`, giving 96, and #111 added `ContractionThesisUpdate` (P), giving 97, and #119 added the calibration `ThesisUpdateRepeatedPath` (C), giving 98. #130, part 2 of batch 4, merged, split or renamed eight supporting modules, so there are now 93: 43 P, 22 S, 19 C and 9 X, with 65 in the main library. #136 added `Execution` (P), giving 94: 44 P, 22 S, 19 C and 9 X, with 66 in the main library. #138 added the calibration `ExecutionMultiplicity` (C), giving 95. #139 added `ContractionActualisation` (P) and `ContractionScopes` (S), giving 97: 45 P, 23 S, 20 C and 9 X, with 68 in the main library. #140 added `ContractionSequence` (P) and the calibration `ContractionRun` (C), giving 99: 46 P, 23 S, 21 C and 9 X, with 69 in the main library. #141 added the calibration `TwoPlusTwo` (C), giving 100: 46 P, 23 S, 22 C and 9 X. #144 added the calibration `TemplateSimpleCensus` (C), giving 101: 46 P, 23 S, 23 C and 9 X. Since then each PR's role row in §4 records what it adds. At #224 (`c913931`), `docs/module-roles.tsv` lists 194 modules: 97 P, 23 S, 64 C and 10 X, with 120 in the main library, outside `FiniteModel`.

## 2. From the sources to Lean

**Detailed source claims, hypotheses, declaration lists and evidence classifications are in the [unabridged source-to-Lean inventory](source-declaration-inventory.md).** This index is intentionally compact; the original research data was preserved rather than summarised away.

### Syntax and identity

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#syntax-and-identity)
### Rays and diagrams

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#rays-and-diagrams)
### Equations, correctness and actualisation

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#equations-correctness-and-actualisation)
### Unification

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#unification)
### Fusion and contraction

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#fusion-and-contraction)
### Observations

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#observations)
### Execution

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#execution)
### Proofs (ES2022 §4)

[Complete source-to-Lean declarations and evidence](source-declaration-inventory.md#proofs-es2022-4)

The following outstanding-claims table stays in the main blueprint because it is the quickest source-oriented companion to the live gate list in [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58).

### Not yet formalised

| Source | Status |
| --- | --- |
| ES2022 Defs 2.28–2.29; thesis §§49.43–49.46, 49.52 (concealing, noise filtering, hyperexecution) | Not formalised (#135). `Calibration` reproduces parts of the example in thesis §§49.50–49.53. The execution as a constellation is formalised: gate 4's row above (#171). |
| ES2022 Lemma 3.17, Thm 3.18 (partial pre-execution, confluence), in general | Not formalised. Both fail as printed (#175, #180). What holds is in the gate-5 rows above: no link for `B` remains in `Ex_B(Φ)`, the case `A ⊆ B` of Lemma 3.17 with `Φ′ = ∅`, and, for disjoint selections, Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 as sets of entries, in #184's fragment under semantic separation (H1′) and normalisation (#191, #197). With multiplicities, Lemma 3.17 and Thm 3.18 fail even under those hypotheses (#192), and hold when moreover every component for `B` is a tree with unique partners and renaming links (#220). Lemma 3.17 with `Φ′ ≠ ∅` holds as sets when no ray of `Φ′` has a colour in `B` (#195). Not formalised: Lemma 3.17 when `Φ′` has rays coloured in `B`, the case Lemma 5.2 uses, where Def 3.15's condition is not enough: the lemma fails even for `A = B` when the shared ray has no variable (#194). |
| ES2022 §3 (logic programs, Turing machines, tile systems) | Not formalised. |
| ES2022 §4: the sequent calculus and its translation (Figure 24), Lemma 4.18 and Thm 4.19 (simulation of cut elimination), §4.3's stellar correctness and Thm 4.31 | Not formalised, except Lemma 4.18 and Thm 4.19, and Lemma 4.28, Thm 4.31 and Cor 4.32, with and without cuts (#237, #240, #243), above: Lemma 4.18's ax/cut case holds as sets of entries (#212) and its ⊗/⅋ case as an equivalence of presentations (#213), and Thm 4.19 holds as sets of entries, for any reduction to a cut-free structure, with no typing (#214). A first slice, from #65, is above (#159), and so are Def 4.27's tests (#198). The recolouring transport that the plan on #135 uses for Lemma 4.18's per-cut colouring is in the Execution rows (#205), and so is the split of a star for its ⊗/⅋ case (#210); the colouring itself, `Φ^comp_S` coloured per cut with the same execution, is above (#208). Lemma 4.28 holds for well-formed cut-free structures, as the equivalence of the acyclicity and of the connectivity of the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` with those of `S^ϕ`, and through it the criterion reads on the tests (#234). Thm 4.31 and Cor 4.32 hold for well-formed, well-typed, cut-free structures in both readings of `\|Ex\|`, except Cor 4.32's first point on sets of entries, whose converse fails without cuts (#240). With cuts, Lemma 4.28, Thm 4.31 and Cor 4.32 hold counting classes, and on sets given a conclusion (#243). Thms 4.25 and 4.26, which ES2022 cites, are not formalised, nor is the sequent calculus with its translation (Figure 24). |
| ES2022 §§5–6 (orthogonality Def 5.1, behaviours Defs 5.10–5.11, Thms 5.20, 5.21, 6.7, 6.11, 6.12) | Not formalised (#58 B1, C3), except Def 5.1, defined in two readings of `|Ex|` with `Roots` as printed (#204, rows above), and Defs 5.10–5.11, Prop 5.13 and Lemma 5.12 for `⊥^fin` and `⊥^1` on sets, Lemma 5.12 under Lemma 5.2's identity, which as printed fails (#218, rows above). `⊥^R` is symmetric, with behaviours and Prop 5.13 for it, kept on presentations, so its behaviours distinguish equivalent presentations; Lemma 5.12 for `⊥^R` is not formalised (#223, rows above). Lemma 5.2 (invariance of orthogonality under execution) fails for ⊥₁ under Def 3.15's condition, read on the sets of entries (#194). Its identity holds, as sets, for a cut-free proof-structure's test against `+t.Φ^ax_S` given H2 for the test, the instance of Prop 5.9's proof (#201), and without that hypothesis for well-formed cut-free proof-structures, whose tests are normalising (#203); with it, Lemma 5.2 holds for `⊥^fin` and `⊥^1` on sets for those tests against their vehicles (#204). Def 5.4's tests of a sequent and Def 5.6's adapters are defined, with the canonical naming of positions (#216, rows above). Prop 5.7 holds up to the renaming of roots, and Lemma 5.2 holds for `⊥^fin` and `⊥^1` on sets in Prop 5.9's instance (i), a sequent's test beside the adapters against the vehicle, which is orthogonal to it exactly when the structure's test is (#217, rows above), through #215's recolouring up to a renaming of the heads of unlinkable rays (Execution rows). For well-typed cut-free structures the tests, adapters and vehicle exist, so Prop 5.7 holds with the source's existential witnesses, restricted to that domain (#222, rows above). Counting classes, as the thesis's §69.4 and Lemma 69.8 read them, Lemma 5.2 holds for those tests against their vehicles, and Lemma 5.12 for the vehicle's behaviour, the tests' components being trees, and the sequent's test with its adapters is orthogonal to the vehicle exactly when the structure's test is (#224, rows above). In Prop 5.9's instance (i), counting classes, Lemma 5.2's identity holds as equivalent executions for the sequent's test with its adapters against the vehicle, the renamed test being acyclic, with `⊥^fin` and `⊥^1` either way round and Lemma 5.12 for the vehicle's behaviour; these and #224's results hold with the test, the adapters and the vehicle shown to exist, for well-formed, well-typed, cut-free structures (#228, rows above). Def 5.8's typing and Prop 5.9 hold with the structure's own sequent and adapters, for `⊥^1`, `⊥^R` and `⊥^fin` in both readings, and fail read literally, with any sequent and adapters (new in #244, rows above). |

## 3. Diagram domain

There are three readings of which ray links a diagram may have:

| Reading | Declarations (module) | Source | Assumed by |
| --- | --- | --- | --- |
| Occurrence-simple | `SimpleRayLinks`, built into `PresentedDiagram` and so into every `DiagramOver` (`Diagrams`) | ES2022 Def 2.16, with ray ports taken per occurrence. No link joins a port to itself, and no two links join the same two ports, but one port may carry several links. | Every definition |
| Template-simple | `TemplateSimpleRayLinks`, `SourceDiagram.templateSimple`, `templateSimple_iso_iff` (`DiagramAdmissibility`) | ES2022 Def 2.16 read literally: its IdRays(δ) = {(δ(x), j)} takes ports per star template. | Calibration only: on the template-simple domain, thesis §52.3's constellation has one correct saturated class, the fan, against two on the execution's ray-injective domain. The count is of classes; outputs are not yet reified (`Calibration.TemplateSimpleCensus`, #144, from #67) |
| Ray-injective | `DiagramRayInjective`, `RayInjectiveDiagram`, `SourceDiagram.rayInjective` (`DiagramAdmissibility`); `DiagramOver.IncidencePortInjective` (`DiagramAdmissibility`) | ES2020 Def 18; thesis §49.16. Each ray port carries at most one link end. | Every contraction result in §2 (`hi`), and the execution |

The contraction results also assume `DiagramOver.ObjectivePrefixOnly` (`ho`): every link joins two rays that each have a coloured head and uncoloured arguments. Both sources restrict to this:
- ES2022 p. 9: "only rays with colours as prefix will be used";
- the thesis: the objective fragment of §48.7.

Proved relations:

- **Template-simple implies occurrence-simple:** `templateSimple_implies_occurrenceSimple`.
- **The converse fails:** `SaturationExamples.extended_not_template_simple` is occurrence-simple but not template-simple.
- **The two forms of ray-injectivity agree:** `DiagramOver.rayInjective_iff_incidencePortInjective`. Read literally, the condition of thesis §49.16 is contradictory for a self-loop, so the incidence form counts the two ends of an edge separately.
- **Without ray-injectivity, saturation degenerates.** Under occurrence-simple links, no diagram with an edge is saturated (`not_structurallySaturated_of_edge`). A closed ray-injective diagram, by contrast, is saturated (`rayInjective_closed_implies_saturated`), and a saturated one uses every port that some link could use (`not_rayInjectiveSaturated_of_linkable`). Conversely, one with no linkable free port is saturated, so saturation among ray-injective diagrams is exactly the absence of a linkable free port (`DiagramOver.Linkable`, `rayInjectiveSaturated_of_not_linkable`, `rayInjectiveSaturated_iff_not_linkable`, with `FreePort` `rayInjectiveSaturated_iff_freePort_not_linkable`, #185; calibrated by `InfiniteAcyclic.single_saturated_of_not_linkable`).
- **Without ray-injectivity, contraction can lose track of ports.** `SaturationExamples.distinctTemplateFan_robust_fusion_obstruction` gives a correct, template-simple diagram in which contracting one edge leaves no trace of its ports.
- **Free rays must be counted per occurrence.** `RepeatedOccurrenceFreeRays` has a ray-injective, template-simple diagram that uses one star twice. Two distinct free occurrences share a template ray but actualise to different values.
- **The editions' notions of correctness differ:** `correct2020_implies_correct2022`. A closed solvable diagram is correct in the 2022 sense only (`closed_solvable_separates_correctness`).

Not settled:
- whether ES2022 intends its printed, template-simple domain (#30). Its own reasoning uses ray-injective diagrams: in Example 3.10(3), `−c(X)` "leads to the formation of two diagrams", and in the proof of Lemma 3.11, rays "must be uniquely connected". The execution takes the ray-injective domain for this reason (#135);
- the template-level saturation results beyond thesis §52.3's example. For that example, #144 proves #67's census symbolically: one class on the template-simple domain, against the two of the ray-injective domain, which the thesis prints;
- a minimal diagram presentation kept apart from these admissibility predicates, which #82 C asks for. The predicates above already keep the readings apart, so this needs no new class hierarchy.

## 4. Module ownership

There is one row per module, grouped by responsibility.
- The role is one of P, S, C and X (§1).
- "Proposed" gives the new name, with the batch of §5 in brackets.
- "Merge into" names the module that a batch-3 consolidation would fold the module into.
- A dash means no change.

### Syntax and identity

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Syntax` | P | main | — | ES2022 §2.2 |
| `AlphaCounterexamples` | C | `Calibration` | — |  |
| `ConstellationRenaming` | P | main | merge into `ConstellationIdentity` (3) |  |
| `ConstellationQuotient` | P | main | merge into `ConstellationIdentity` (3) |  |
| `ConstellationUnion` | P | — | — | new in #174: ES2022's disjoint union of constellations (Notation 2.10), moved from `ProofStructureVehicle` (#159's review), with its laws up to equivalence |
| `ConstellationLists` | P | — | — | new in #227: general helpers on constellations given by lists of stars and on `mapM` in `Option`, extracted from `ProofStructureTests` (#198), `ProofStructureAxiomCut` (#212) and `ProofStructureTensorPar` (#213), as the reviews of #212, #213, #217 and #221 asked, with names and statements unchanged |
| `Indexing` | S | main | — |  |
| `PolaritySubstitution` | P | main | — |  |

### Rays and diagrams

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Duality` | P | main | `RayDuality` (1) | ray duality, not linear negation |
| `Diagrams` | P | main | — | ES2022 Defs 2.14, 2.16 |
| `DiagramRenaming` | P | main | merge into `DiagramIdentity` (3) |  |
| `DiagramIsomorphism` | P | main | merge into `DiagramIdentity` (3) |  |
| `DiagramQuotient` | P | main | — | defines `DiagramOver` and `SourceDiagram` |
| `DiagramClassRenaming` | P | main | merge into `DiagramIdentity` (3) |  |
| `RayLinkInterpretations` | P | main | merge into `DiagramAdmissibility` (3) |  |
| `RayInjectivity` | P | main | merge into `DiagramAdmissibility` (3) |  |
| `DiagramIncidence` | P | main | merge into `DiagramAdmissibility` (3) |  |
| `FreeRays` | P | main | — |  |
| `Extension` | P | main | `DiagramExtension` (2) |  |
| `PermissiveSaturation` | P | main | — |  |
| `RayInjectiveSaturation` | P | main | — | #185: saturation is the absence of a linkable free port |
| `AcyclicConstellation` | P | — | — | new in #151: ES2022 Def 3.9's acyclicity and the first step of Lemma 3.11, from #124 |

### Equations, correctness and actualisation

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `UnderlyingEquations` | P | main | — |  |
| `EquationRenaming` | S | main | merge into `EquationInvariance` (3) |  |
| `EquationTransport` | S | main | merge into `EquationInvariance` (3) |  |
| `EquationInvariance` | P | main | — |  |
| `Correctness` | P | main | `DiagramCorrectness` (1) | diagram correctness, not proof-net correctness |
| `Actualisation` | P | main | — |  |
| `ActualisationTransport` | S | main | merge into `ActualisationInvariance` (3) |  |
| `PrincipalSolutionTransport` | P | main | merge into `ActualisationInvariance` (3) |  |
| `SourceJointActualisationBehaviour` | P | main | `PrincipalActualisationObservations` (1) | "Behaviour" is reserved for ES2022 §5 |
| `ExternalGroundJointObservation` | P | main | — |  |
| `ExternalOpenPairObservations` | P | main | — | #91 split off its fixture as `Calibration.ExternalOpenPairFixture` |
| `Execution` | P | — | — | new in #136: ES2022 Def 2.27 on the ray-injective domain |

### Unification

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Fusion` | P | main | `EquationReduction` (1) | equation reduction only; its principal-unifier definitions move to `PrincipalUnification` |
| `PrincipalUnification` | P | — | — | new in batch 1 (#85): `ScopedEquation.PrincipalUnifier`, `ScopedEquation.PrincipalFamilySolution` |
| `ScopedElementaryUnification` | P | main | — |  |
| `ScopedGroundUnification` | P | main | — |  |
| `NullaryPrincipalUnification` | P | main | — |  |
| `FinitePrincipalMGUExistence` | P | main | — |  |
| `PlainPrincipalUnifiers` | P | main | merge into `ObjectiveFragment` (3) | added to the family by the dry run (§5) |
| `PrincipalOutsideRenaming` | P | main | — |  |
| `ScopedReification` | S | main | — |  |
| `ScopedUnifierReification` | S | main | — |  |
| `EquationOrderConfluence` | P | main | `EquationOrderIndependence` (1) | order independence of equation solving, not ES2022 Thm 3.18 confluence |
| `Correspondence` | P | main | `BinaryUnifierCorrespondence` (1) | separate bridge to FiniteModel; audited in §5, batch 1; split by stage in #97 |
| `BinaryUnifierEncoding` | S | — | — | new in #97: stages 1–3 of the bridge, encoding, substitution and transfer |
| `BinaryUnifierDecoding` | S | — | — | new in #97: stage 4, decoding (Study 56) |
| `BinaryUnifierReflection` | S | — | — | new in #97: stage 5, reflection (Study 57) |
| `BinaryUnifierGrammar` | S | — | — | new in #97: stages 6–7, closure and sorted derivations |

### Objective fragment

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `PrefixOnlyDuality` | P | main | `ObjectiveFragment` (1) | receives `DiagramOver.ObjectivePrefixOnly` |
| `PrincipalPrefixSourcePreservation` | S | main | merge into `ObjectiveFragment` (3) |  |
| `ScopedPrefixFusionDual` | S | main | merge into `ObjectiveFragment` (3) |  |

### Star fusion

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `FusionPositions` | S | main | — |  |
| `FusionFinPositions` | S | main | — |  |
| `FusionStar` | P | main | — | thesis §49.30 |
| `FusionLoop` | P | main | — | self-loop case of thesis §49.33 |
| `FusionRawStar` | S | main | — |  |
| `FusionCanonical` | S | main | — |  |

### Contraction graph

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `ContractionCarrier` | S | main | merge into `ContractionGraph` (3) |  |
| `ContractionReindex` | S | main | merge into `ContractionGraph` (3) |  |
| `ContractionFinIndexTotal` | S | main | merge into `ContractionGraph` (3) |  |
| `ContractionIncidence` | S | main | merge into `ContractionGraph` (3) |  |
| `ContractionRayPorts` | S | main | merge into `ContractionGraph` (3) |  |
| `FusionPorts` | S | main | merge into `ContractionGraph` (3) | about the diagram step, not star fusion |

### Contraction step over Φ+φ

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Paper2022FusionEmbedding` | P | main | `ContractionConstellation` (2) | defines Φ+φ (`DiagramOver.paper2022FusionRaw`) |
| `ContractionFreshIndex` | S | main | merge into `ContractionConstellation` (3) |  |
| `Paper2022DirectInstanceDescent` | P | main | `ContractionResidual` (2) | the step itself |
| `Paper2022ResidualCoherence` | P | main | `ContractionCorrectness` (2) |  |
| `CoherentInstanceCorrectness` | S | main | merge into `ContractionCorrectness` (3) | `PresentedDiagram.InstanceRelabelling.correct2022_of_coherent` retired in #134 |
| `Paper2022ResidualIncidence` | P | main | `ContractionRayInjectivity` (2) |  |
| `Paper2022ObjectiveFusionReady` | P | main | `ContractionIteration` (2) |  |
| `Paper2022PrefixPreservation` | S | main | merge into `ContractionIteration` (3) | `PresentedDiagram.InstanceRelabelling.objectivePrefixOnly` retired in #134 |
| `Paper2022RealFreePortIso` | P | main | `ContractionFreePorts` (2) |  |
| `Paper2022PrincipalResidual` | P | main | `ContractionPrincipalSolution` (2) |  |
| `Paper2022TwoStepOrder` | P | main | `ContractionTwoStep` (2) |  |
| `Paper2022GroundValueConfluence` | P | main | `ContractionGroundValues` (2) |  |
| `ContractionStep` | P | — | — | new in #86: `DiagramOver.ContractionStep` |
| `ContractionThesisUpdate` | P | — | — | new in #111: thesis §49.33's update, and where it agrees with the step (§2) |
| `ContractionDirect` | P | — | — | new in #98; folded into `ContractionResidual` in #104, which builds `contractEdge` directly (§5) |

### Descent to Φ+φ

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Paper2022InstanceEndpoints` | S | main | merge into `ContractionDescent` (3) |  |
| `Paper2022StrictDescent` | S | main | merge into `ContractionDescent` (3) | keeps #45's descent criterion; its restricted construction retired in #89 |
| `Paper2022LinkedPortObstruction` | S | main | merge into `ContractionDescent` (3) | keeps #45's obstruction theorems |
| `SourceInstancePortBridge` | S | main | merge into `ContractionDescent` (3) |  |
| `SourceInstanceDiagramTransport` | S | main | merge into `ContractionDescent` (3) | its instance relabelling retired in #134 |
| `SourceDualDescent` | S | main | merge into `ContractionDescent` (3) |  |

### Port decoding

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `CanonicalPortDecoder` | S | main | — | stays separate; merging it would create a cycle (§5) |
| `Paper2022AvailablePortDecode` | S | main | merge into `ContractionPortDecoder` (3) |  |
| `Paper2022DecoderPortSafety` | S | main | merge into `ContractionPortDecoder` (3) |  |
| `Paper2022PortDecoderUnique` | S | main | merge into `ContractionPortDecoder` (3) |  |
| `CanonicalPortTraceInjectivity` | S | deleted | — | deleted in #91 |

### Free rays and values across a step

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `ContractionStarTerms` | S | main | merge into `ContractionCarrierFreeRays` (3) | family split by the dry run (§5) |
| `FusionFreePositionBridge` | S | main | merge into `ContractionCarrierFreeRays` (3) | family split by the dry run (§5) |
| `FusionFreeRayNaturality` | S | main | merge into `ContractionCarrierFreeRays` (3) | family split by the dry run (§5) |
| `FusionFreeRayValues` | S | main | merge into `ContractionCarrierFreeRays` (3) | family split by the dry run (§5) |
| `FusionSourceRayBridge` | S | main | merge into `ContractionCarrierFreeRays` (3) | family split by the dry run (§5) |
| `Paper2022FusedFreePort` | S | main | merge into `ContractionFreePorts` (3) | family split by the dry run (§5) |
| `Paper2022UntouchedFreePorts` | S | main | merge into `ContractionFreePorts` (3) | family split by the dry run (§5) |
| `Paper2022FusedFreeActualisation` | S | main | `ContractionFreePorts` (4) | family dropped in batch 3; merged into its only importer in #130 |
| `Paper2022ActualisationValueBridge` | S | main | `ContractionFreePortValues` (4) | family dropped in batch 3; renamed in #130, since a merge would create a cycle |
| `ContractionScopes` | S | — | — | new in #139: the step's forward and back maps, and its ray transports, from #68 |
| `ContractionActualisation` | P | — | — | new in #139: §49.37's invariance for ES2022's nondeleting step, from #68 |
| `ContractionSequence` | P | — | — | new in #140: ES2022 Thm 2.25 and thesis §49.38 for the step, from #107 |
| `ContractionVariableForm` | P | — | — | new in #149: the step keeps bare-variable free rays under variable-valued unifiers, from #77 |
| `ExactConstellations` | P | — | — | new in #150: ES2022 Def 3.9's exactness, and Lemma 3.13's content (every diagram correct) |
| `PresentationTransport` | P | — | — | new in #160: #135 gate 2, transporting diagrams across equivalent presentations |
| `PresentationActualisation` | P | — | — | new in #163: #135 gate 2, actualisation across equivalent presentations |
| `PresentationSaturation` | P | — | — | new in #164: #135 gate 2, classes of diagrams, extension and saturation across equivalent presentations |
| `PresentationExecution` | P | — | — | new in #166: #135 gate 3, the execution across equivalent presentations |
| `DiagramCodes` | P | — | — | new in #167: #135 gate 4, codes for diagrams, and countability of their classes |
| `ExecutionConstellation` | P | — | — | new in #171: #135 gate 4, the execution as a constellation, independent of its choices; #195: a class presented on the raw constellation, moved here from `PartialExecutionClasses` |
| `ExecutedColours` | P | — | — | new in #176: #135 gate 5, the execution for `B` has no link for `B` |
| `ExecutionIdempotence` | P | — | — | new in #179: #135 gate 5, executing again changes nothing #207: a class of the one-vertex diagram has its star as its entry even when other stars are linked (`rayInjectiveExecution_of_single`). |
| `PartialExecutionFragment` | P | — | — | new in #184: #135 gate 5 core part 4a, the fragment (objective rays, selections closed under `op`) and the hypotheses H1 and H2 of the repaired partial execution; #197: semantic separation H1′, which the repaired partial execution uses |
| `PartialExecutionExpansion` | P | — | — | new in #186: #135 gate 5 core part 4b, expanding a diagram over `Ex_B(Φ)` into a correct saturated diagram over `Φ` |
| `PartialExecutionContraction` | P | — | — | new in #187: #135 gate 5 core part 4c, contracting a correct saturated diagram over `Φ` for `A ∪ B` into one over `Ex_B(Φ)`; #190: the ports at a part numbered through an isomorphism from its class's aligned diagram, as the expansion numbers them |
| `PartialExecutionEntries` | P | — | — | new in #188: #135 gate 5 core part 4d, a diagram over `Ex_B(Φ)` and its expansion have equal entries |
| `PartialExecutionClasses` | P | — | — | new in #189: #135 gate 5 core part 4d, isomorphism invariance of the gluing and the expansion, and the expansion on classes |
| `PartialExecutionRoundTrip` | P | — | — | new in #190: #135 gate 5 core part 4d, expanding the contraction gives the diagram back, and every correct saturated class is an expansion |
| `PartialExecutionSets` | P | — | — | new in #191: #135 gate 5, ES2022 Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 as sets of entries, in the fragment under H1′ and H2; selections giving the same links give equivalent executions |
| `ExecutionUnion` | P | — | — | new in #195: #135 gate 5, executing a union with no link across it executes each side |
| `PartialExecutionUnion` | P | — | — | new in #195: #135 gate 5, ES2022 Lemma 3.17 with `Φ′` that has no ray coloured in `B`, as sets of entries; #227: the lemmas on unions of selections, from `ProofStructureAxiomCut` |
| `PartialExecutionRenaming` | P | — | — | new in #199: #135 gate 5, a local sufficient condition for semantic separation (H1′): renaming links for `B`, and at most one variable per ray with a colour in `A` |
| `PartialExecutionNormalisation` | P | — | — | new in #202: #135 gate 5, a sufficient condition for normalisation (H2): bounded support, unique partners and renaming links give each star the correct saturated class of its component; #236: the general statement takes correct diagrams (`RawConstellation.DiagramsCorrect`) |
| `PartialExecutionAbsorption` | P | — | — | new in #236: #135, T5, absorbed links, a local condition weaker than renaming links that covers a cut star's links: every diagram correct, H1′ and H2 |
| `PartialExecutionTreeComponents` | P | — | — | new in #207: #135, the plan for Thm 4.19: a tree component is the only correct saturated class at its stars, so when every component is a tree the execution has one star for each component (the census of `Ex_B(Ψ_R)` in Lemma 4.18's axiom–cut case); #236: the component's class when every diagram is correct (`RawConstellation.componentClassOf`); #243: the census for `RawConstellation.componentClassOf` (`RawConstellation.exists_eq_componentClassOf`, `RawConstellation.componentClassOf_eq_iff`) |
| `PartialExecutionTrees` | P | — | — | new in #220: #135 gate 5, partial execution keeps multiplicities over tree components: the expansion on classes is injective, so Lemma 3.17 and the step of Thm 3.18 hold counting classes; #236: the `…_of_diagramsCorrect` versions, for correct diagrams instead of renaming links |
| `ExecutionRecolouring` | P | — | — | new in #205: #135 Thm 4.19, executions along a recolouring that keeps the links, for ES2022 Lemma 4.18's per-cut colouring |
| `ExecutionSplitting` | P | — | — | new in #210: #135 Thm 4.19 step 4, executions along the split of a star whose links force the shape of its variable, and ground contexts replaced on both sides of a link, for ES2022 Lemma 4.18's ⊗/⅋ case |
| `ExecutionHeadRenaming` | P | — | — | new in #215: #135, the plan for ES2022 Prop 5.7, executions along a recolouring up to an injective renaming of the heads of unlinkable rays, whose entries then correspond by the renaming |
| `ExecutionOneVariable` | P | — | — | new in #209: #135 Thm 4.19 step 3, the entry of a class whose rays have one variable and whose links join equal colour-erased terms is the star of its free rays; the free ports of #202's component diagrams; #233: the entry of a class whose free rays are ground |
| `CyclicCovers` | P | — | — | new in #231: #135, the proofs of ES2022 Thm 4.31 and Cor 4.32: a correct saturated diagram with an edge on a cycle has cyclic covers with any number of levels, infinitely many correct saturated classes, and, through a free ray, infinitely many entries, so `⊥^fin` fails in both readings |
| `ExecutionMatching` | P | — | — | new in #232: #135 T5, the entry of a class whose rays have one variable and whose links an assignment of terms solves, by a principal solution that needs no tree; matchings, and links through cut stars, where the entry is the star of the free rays |
| `DependencyCycles` | P | — | — | new in #238: #135, ES2022 Cor 4.32's first point and Thm 4.31's (⇐) half from the dependency graph: under #202's conditions a closed walk of `D[Φ; B]` that does not go back gives an edge on a cycle in its component's diagram, so infinitely many classes by #231, and `Φ` has finitely many classes exactly when `D[Φ; B]` is acyclic; #243: each result when every diagram is correct (`…_of_diagramsCorrect`), as for tests with cuts beside their vehicles |
| `Orthogonality` | P | — | — | new in #204: #135, ES2022 Def 5.1 and thesis §69.4, the orthogonality relations `⊥^fin`, `⊥^1` and `⊥^R` in two readings of `|Ex|`, symmetry, and `Roots` as printed |
| `Behaviours` | P | — | — | new in #218: #135, ES2022 Defs 5.10–5.11, Prop 5.13 and Lemma 5.12 for `⊥^fin` and `⊥^1` on sets: pre-behaviours, orthogonals and behaviours for a symmetric relation, the bi-orthogonal closure, and Lemma 5.12 under Lemma 5.2's identity, with #195's sufficient conditions |
| `RootsOrthogonality` | P | — | — | new in #223: #135, ES2022 Def 5.1's `⊥^R` as printed, on presentations: symmetric, through the roots of a commuted union, with #218's behaviours and Prop 5.13 for it |
| `DiagramGluing` | P | — | — | new in #182: #135 gate 5 core, gluing diagrams along free ports |
| `DiagramDecomposition` | P | — | — | new in #183: #135 gate 5 core, decomposing a diagram into its parts for a smaller selection |

### Occurrence-expanded residual

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `ContractionOccurrenceStars` | S | main | — |  |
| `ContractionResidualEdges` | S | main | — |  |
| `ObjectiveFusionSolvability` | S | main | `ContractionRemainder` (4) | merged in #130 |
| `ColouredResidualCompatibility` | S | main | — |  |
| `PrefixResidualRealisation` | S | main | — | deleted in #104 |
| `PrincipalPrefixResidualCarrier` | S | main | — | deleted in #104 |
| `PrincipalRayErasureProvenance` | S | main | `ContractionRemainder` (4) | merged in #130 |
| `CanonicalSourceRayMembership` | S | main | `ContractionFusedRays` (4) | merged in #130 |
| `RetainedEdgeFusionMembership` | S | main | `ContractionFusedRays` (4) | merged in #130 |
| `CanonicalRetainedEdgeRouting` | S | main | `CanonicalResidualVertexLabels` (3) | routers retired and module renamed in #89; deleted in #104, `DiagramOver.retainedEdge_newVertex_eq` moved to `ContractionGraph` |
| `RetainedEdgeOldRayValues` | S | main | `ContractionDescent` (4) | receives `DiagramOver.oldEdgeSideScopedTerm_eq` in #104; merged into its only importer in #130 |
| `RetainedEdgeCertifiedValues` | S | main | — | deleted in #104; `DiagramOver.expandedOldEdgeSideRay_value` moved to `ContractionDescent` |
| `TracedRetainedSourceRays` | S | main | — | deleted in #104 |
| `CanonicalTracedRetainedRays` | S | main | — | deleted in #104; `IndexedRay.exists_sourceIndex_transport` moved to `ContractionDescent` |
| `CanonicalRayErasedProvenance` | S | main | — | imported by `CertifiedObjectivePrefixReduction` since #89; deleted in #104, `DiagramOver.oldEdgeSideScopedTerm_eq` moved to `RetainedEdgeOldRayValues` |
| `CanonicalResidualDiagramObligations` | S | main | `CanonicalResidualConstellation` (3) | interface retired and module renamed in #89; split in #130: `fusedRawStar` to `FusionCanonical`, `fusedOccurrenceExpandedConstellation` to `ContractionDescent` |
| `CertifiedResidualTwoGates` | S | main | — | deleted in #89 |
| `CertifiedObjectivePrefixReduction` | S | main | — | interface retired in #89; `DiagramOver.ObjectivePrefixOnly` moved out in batch 1; deleted in #104 |
| `ObjectiveCanonicalResidualDiagram` | S | main | — | deleted in #104 |
| `CanonicalResidualCorrectness` | S | main | — | deleted in #104; `ScopedTerm.subst_fromTerm_constant` moved to `ContractionCorrectness` |
| `FusionConstellation` | S | deleted | — | deleted in #91 |

### Proofs

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `ProofStructures` | P | — | — | new in #159: ES2022 §4.1's MLL formulas, proof-structures and cut elimination, and the Danos–Regnier criterion, from #65 |
| `ProofStructureVehicle` | P | — | — | new in #159: ES2022 Defs 4.9 and 4.17, the addresses and the vehicle, from #65; #198: §4.3's colour `t` and constant `g`, and the vehicle with either colour; #208: a colour for each cut key, with `p_v` moved to the even symbols |
| `ProofStructureReduction` | P | — | — | new in #165: what ES2022's cut elimination keeps of a proof-structure, from the review of #159 |
| `ProofStructureTests` | P | — | — | new in #198: ES2022 Def 4.27, the tests of a proof-structure, and the vehicle `+t.Φ^ax_S` they face, with their objective rays and links (#135); #227: `RawConstellation.ofList_ray` and `List.exists_of_mapM_eq_some` moved to `ConstellationLists` |
| `ProofStructureTestExecution` | P | — | — | new in #201: #135, H1′ for cut-free tests through renaming links, complete switchings, and Lemma 5.2's identity, as sets, for a cut-free test against `+t.Φ^ax_S` given H2 for the test (ES2022 Prop 5.9's instance) |
| `ProofStructureTestNormalisation` | P | — | — | new in #203: #135, H2 for the tests of well-formed cut-free proof-structures (unique partners, by counting keys), and so Lemma 5.2's identity for Prop 5.9's instance without that hypothesis; with cuts in #236 (`ProofStructureTestCuts`) |
| `ProofStructureTestTrees` | P | — | — | new in #221: #135, the components of a test are trees: a criterion for acyclicity by orienting the links, and its instance for the tests of well-formed cut-free proof-structures; #227: uses `ProofStructure.parent?_eq_some` and `List.mapM_some_of_mem` in place of its private copies; with cuts in #236 (`ProofStructureTestCuts`) |
| `ProofStructureTestClasses` | P | — | — | new in #224: #135, ES2022 Lemma 5.2 and Lemma 5.12 counting classes for the tests of well-formed cut-free proof-structures, from #220's partial execution over tree components and #221's trees, and instance (i) against instance (ii) counting classes; instance (ii) with cuts in #236 (`ProofStructureTestCuts`) |
| `ProofStructureOrthogonality` | P | — | — | new in #204: #135, ES2022 Lemma 5.2 for `⊥^fin` and `⊥^1` on sets of entries, for the tests of well-formed cut-free proof-structures against their vehicles; with cuts in #236 (`ProofStructureTestCuts`) |
| `ProofStructureCoverage` | P | — | — | new in #208: #135 Thm 4.19, every root of a well-formed proof-structure, such as a cut premise, has atoms above it along any route, so #208's coverage hypothesis is dropped; #227: `ProofStructure.parent?_eq_some`, from `SequentTests`, the one copy of that lemma |
| `ProofStructureTestCuts` | P | — | — | new in #236: #135, T5, the tests of proof-structures with cuts: unique partners counting a cut star's keys, absorbed links and so H1′ and H2, tree components, and Lemma 5.2's instance (ii) as sets and counting classes |
| `ProofStructurePerCut` | P | — | — | new in #208: #135 Thm 4.19, ES2022 Lemma 4.18's colouring by cuts: `Φ^comp_S` coloured per cut is a recolouring of it, so the two execute alike |
| `ProofStructureTensorPar` | P | — | — | new in #213: #135 Thm 4.19 step 4, ES2022 Lemma 4.18's ⊗/⅋ case: the tensor/par cut step keeps the execution of the computational content, by moving the redex's cut star, splitting it and relocating the atoms; #227: its general list helpers moved to `ConstellationLists`, and `ProofStructure.parent?_spec` restated through `ProofStructure.parent?_eq_some` |
| `SequentTests` | P | — | — | new in #216: #135, ES2022 Defs 5.4 and 5.6, the tests of a sequent named canonically by formula index and route, adapters, and the names of a cut-free structure's positions as a one-to-one correspondence with the vertices of its sequent's syntax hypergraph; #227: `ProofStructure.parent?_eq_some` moved to `ProofStructureCoverage` |
| `SequentTestCorrespondence` | P | — | — | new in #217: #135, ES2022 Prop 5.7 up to the renaming of roots, and Prop 5.9's instance (i) of Lemma 5.2 for `⊥^fin` and `⊥^1` on sets, with the passage to instance (ii) beside the vehicle |
| `ProofStructureTestExistence` | P | — | — | new in #222: #135, the test, the adapters, the vehicles and the computational content of a well-formed, well-typed structure are constructed, every switching comes from one of the sequent, and #217's Prop 5.7 and instance (i) hold with nothing assumed constructed |
| `SequentTestClasses` | P | — | — | new in #228: #135, ES2022 Lemma 5.2 and Lemma 5.12 counting classes in Prop 5.9's instance (i), the sequent's test with its adapters against the vehicle, through the renamed test's acyclicity, and #224's results with nothing assumed constructed |
| `ProofStructureAxiomCut` | P | — | — | new in #212: #135 Thm 4.19 step 3, ES2022 Lemma 4.18's ax/cut case as sets of entries: executing the cut's colour contracts the axiom–cut–axiom triple into the new axiom; #227: its general list helpers moved to `ConstellationLists`, and its lemmas on unions of selections to `PartialExecutionUnion` |
| `ProofStructureTestUnion` | P | — | — | new in #237: #135's T2, ES2022 Thm 4.31 (⇒) and Cor 4.32's implications from an acyclic dependency graph, for a test beside its vehicle: unique partners, equal links and one variable for `{±c} ∪ {±t}`, the conclusions' roots as the free rays and as `Roots`, one class per tree component, and one class with the roots as entry when one star reaches every star |
| `StellarCorrectness` | P | — | — | new in #240: #135's T4, ES2022 Thm 4.31 and Cor 4.32 for well-formed cut-free proof-structures, counting classes and on sets of entries, from Lemma 4.28 (#234), the union's classes (#237) and its cycles (#231, #238); on sets, finitely many entries exactly when every component that is not a tree is closed |
| `StellarCorrectnessMix` | P | — | — | new in #242: #135's T4, the MLL+MIX criterion on sets of entries over all switchings: a switching that keeps the chain below a cycle's vertex of largest label reattaches the cycle to a conclusion, so `CorrectMIX` exactly when every test has finitely many entries |
| `LogicalCorrectness` | P | — | — | new in #244: #135's T6, ES2022 Def 5.8's typing and Prop 5.9 with the structure's own sequent and adapters, for `⊥^1`, `⊥^R` and `⊥^fin`, counting classes and on sets of entries, with the roots of a sequent's test computed; read literally, with any sequent and adapters, Prop 5.9's (⇐) fails |
| `ProofStructureCutElimination` | P | — | — | new in #214: #135 Thm 4.19 step 5, ES2022 Thm 4.19 as sets of entries: a reduction to a cut-free structure keeps the entries of the computational content's execution, which are then the stars of the normal form's vehicle |
| `SwitchingGraphWalks` | P | — | — | new in #234: #135, the Danos–Regnier checks of `ProofStructures` in terms of walks: `forest` is acyclicity, `connected` is reachability, `tree` is a connected forest, and so `CorrectMIX` and `CorrectMLL` as ES2022 Thms 4.25 and 4.26 state their conditions |
| `CorrectionGraphs` | P | — | — | new in #234: #135, ES2022 Lemma 4.28 for well-formed cut-free proof-structures: the dependency graph of a test beside its vehicle is acyclic, or connected, exactly when the switching graph is, a cycle of `S^ϕ` lifting to a closed non-backtracking walk; and `CorrectMIX` and `CorrectMLL` through the tests |
| `CorrectionGraphsCuts` | P | — | — | new in #243: #135, T5, ES2022 Lemma 4.28 for well-formed proof-structures with cuts: a cut's edge passes through its cut star, and the dependency graph of a test beside its vehicle is acyclic, or connected, exactly when the switching graph is, read off the union with `g·X` in the cut stars, which has the same links; and `CorrectMIX` and `CorrectMLL` through the tests |
| `ProofStructureTestUnionCuts` | P | — | — | new in #243: #135, T5, ES2022 Thm 4.31 and Cor 4.32 with cuts, for a test beside its vehicle: unique partners, one variable and #232's matchings into the cut stars, so correct diagrams; the conclusions' roots as the free rays; Thm 4.31 counting classes, and on sets of entries for a structure with a conclusion; without a conclusion every class's entry is `[]`, so the set reading fails |

### Calibration

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Examples` | C | `Calibration` | — |  |
| `DualitySubstitutionCounterexample` | C | `Calibration` | — |  |
| `PrincipalDualityCounterexample` | C | `Calibration` | — |  |
| `RepeatedOccurrenceFreeRays` | C | `Calibration` | — |  |
| `RepeatedLeafVariableForm` | C | — | — | new in #149, from #77's fixture: on `RepeatedOccurrenceFreeRays`' diagram both free rays stay bare variables, whichever edge is contracted first (#152) and along every run (#156) |
| `SaturationExamples` | C | `Calibration` | — |  |
| `MatchableVsExecutable` | C | `Calibration` | — |  |
| `OneEdgeSubjectiveDiagram` | C | `Calibration` | — | thesis §49.50 |
| `StageTwoResidual` | C | `Calibration` | — | under a proposed repair of thesis §49.52 |
| `ReinsertedChainDiagram` | C | `Calibration` | — | thesis §49.51 |
| `DerivedStageDiagram` | C | `Calibration` | — | thesis §51.18 |
| `HyperexecutionSelectionGate` | C | `Calibration` | — | thesis §49.52 |
| `SpaceToSpacePair` | C | `Calibration` | — | thesis §51.18 |
| `ContractionSourceLabels` | C | `Calibration` | — | thesis §49.33's deletion policy |
| `ThesisUpdateRepeatedPath` | C | `Calibration` | — | new in #119: thesis §49.33's printed update can take no step on a path of three occurrences of one template |
| `OpenVariablePrincipalRepresentativeFixture` | C | `Calibration` | — |  |
| `TwoStepRepeatedFixture` | C | `Calibration` | — | renamed from `Paper2022TwoStepRepeatedFixture` in #229, matching its namespace (#135's exit criteria) |
| `ExternalOpenPairFixture` | C | `Calibration` | — | new in #91, split from `ExternalOpenPairObservations` |
| `ExactPresentations` | C | — | — | new in #158: literal exactness depends on the presentation; skeleton-exactness does not, and does not give an exact presentation |
| `ExecutionMultiplicity` | C | — | — | new in #138: thesis §52.3's printed example, adapted from #67 |
| `ConstellationPresentations` | C | — | — | new in #155: equivalent presentations of a constellation (#135, gate 1) |
| `ContractionRun` | C | — | — | new in #140: both steps of a three-vertex diagram, with a selected unifier that is not the identity (review of #139) |
| `TwoPlusTwo` | C | — | — | new in #141: ES2022 Example 2.9, 2 + 2 = 4, from #113 and #126; its census and whole execution in #161 |
| `TemplateSimpleCensus` | C | — | — | new in #144: thesis §52.3 on the template-simple domain, one saturated class, from #67 and #120's method |
| `ForestImmersion` | C | — | — | new in #151: the forest lemma on a forest, and why it needs both ray-injectivity and acyclicity |
| `ContextualSharingCensus` | C | — | — | new in #154: a shared variable decides the execution against a context, from #69 |
| `ProofStructureExamples` | C | — | — | new in #159: ES2022 Examples 4.20 and 4.21; an untypable structure whose ⊗/⅋ reduct is not well formed in #165 |
| `ProofStructureTestExamples` | C | — | — | new in #198: the tests of ES2022 Figure 29 and of Example 4.20 for both switchings, as Def 4.27 gives them |
| `ProofStructureTestExecutionExamples` | C | — | — | new in #201: `⊢ X⊥ ⅋ X`, its left-switched test and vehicle computed by `rfl`, H1′ for its tests, and Lemma 5.2's identity for them given H2 |
| `ProofStructureTestNormalisationExamples` | C | — | — | new in #203: `⊢ X⊥ ⅋ X` is well formed, its tests are normalising, and Lemma 5.2's identity holds for them with no hypothesis left |
| `ProofStructureTestTreesExamples` | C | — | — | new in #221: `⊢ X⊥ ⅋ X`'s tests are acyclic; a tensor above a tensor, whose test links two stars with three `c`-rays each, fails #207's leaf-end criterion but meets the oriented one (#135); a well-formed structure with a parent cycle, which has no test (new in #235) |
| `OrientedTreeExamples` | C | — | — | new in #230: the oriented criterion outside tests: a claw `[+a(X)] + [+b(X)] + [−a(X), −b(X), +c(X)] + [−c(X), +d(X)] + [−d(X)]` fails #207's leaf-end criterion but meets the oriented one, which reversed fails; #202's loop meets every hypothesis but the last and is not acyclic (#135, #221's review) |
| `ProofStructureTestClassesExamples` | C | — | — | new in #224: for `⊢ X⊥ ⅋ X`, Lemma 5.2's instance (ii) as equivalent executions, the class-counting orthogonality transfers, Lemma 5.12 counting classes, and instance (i) against instance (ii) counting classes (#135); instance (ii) and the comparison of the instances for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, a tensor under a par (#230) |
| `ProofStructureTestCutsExamples` | C | — | — | new in #236: the ax/cut redex, axioms `(0, 1)` and `(2, 3)` with the cut `(1, 2)`: its test is computed, not renaming-linked but absorbed-linked, with unique partners, H1′, H2, tree components and Lemma 5.2's instance (ii) in both readings; and Example 4.20's instance (ii) counting classes (#135) |
| `OrthogonalityExamples` | C | — | — | new in #204: Lemma 5.2 for `⊢ X⊥ ⅋ X`'s tests with no hypothesis left; #194's example in Def 5.1's terms; `Roots` as printed depends on the presentation |
| `BehavioursExamples` | C | — | — | new in #218: ES2022's Lemma 5.12 fails for `⊥^1` on sets of entries, the behaviour `{[−c]}^⊥` containing #194's `[+c] + [−c]` but not its execution; for `⊢ X⊥ ⅋ X`'s tests against the behaviour of their vehicle, the two memberships are equivalent (#135) |
| `RootsOrthogonalityExamples` | C | — | — | new in #223: the behaviour `{[−d(X), −e(X)]}^⊥` for `⊥^R` contains `[a(X), +d(X)] + [+e(X), f(X)]` but not `[a(X), +d(X)] + [+e(Y), f(Y)]`, two presentations of one constellation, while `⊥^1` relates both to the test (#135); the same counting classes (#230) |
| `TestMembershipExamples` | C | — | — | new in #225: the test of `⊢ X⊥ ⅋ X` passes against its vehicle, for either switching: their union is a path with one class, whose entry is the union's one uncoloured ray `[p₂(X)]`, so `⊥^R`, `⊥^1` and `⊥^fin` hold in both readings; the behaviour of the vehicle for `⊥^fin` or `⊥^1` contains the test and its execution, on sets of entries and, by #224's transfers, counting classes (#135) |
| `ProofStructureTestUnionExamples` | C | — | — | new in #237: `ProofStructureTestUnion`'s theorems re-derive #225's computation for `⊢ X⊥ ⅋ X` from #225's acyclicity and reach alone: the local facts, the one entry `[p₂(X)]`, `Roots`, the orthogonality relations and the memberships; and two axioms side by side, whose union is acyclic (by #221's criterion) with two components, so `⊥^fin` holds and neither `⊥^1` nor `⊥^R`, in both readings (#135); new in #241: `⊢ (X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)`, where a switched par detaches a component with no conclusion and the empty star as its entry (#237's review) |
| `StellarCorrectnessExamples` | C | — | — | new in #240: `⊢ X⊥ ⅋ X` and `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` pass Thm 4.31's test, Figure 29 and two axioms side by side fail it; `⊢ Y⊥, Y ⅋ (X ⊗ X⊥)`, switched to detach its cycle, has infinitely many classes but finitely many entries, so, in the ray-injective reconstruction, Cor 4.32's first point fails on sets without cuts |
| `StellarCorrectnessMixExamples` | C | — | — | new in #242: `⊢ Y⊥, Y ⅋ (X ⊗ X⊥)`, switched to keep `4`, keeps its cycle joined to the conclusion `5`, so its test has infinitely many entries; it fails the MLL+MIX criterion on sets |
| `LogicalCorrectnessExamples` | C | — | — | new in #244: `⊢ X⊥ ⅋ X` and `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` are typed by their sequents and adapters, Figure 29 is not, and `mix` only for `⊥^fin`; Figure 29 and its twin with a par share their vehicle and adapters, so Figure 29's vehicle has the type `⊢ X⊥ ⅋ X` though Figure 29 is not MLL-correct |
| `ProofStructurePerCutExamples` | C | — | — | new in #208: ES2022 Example 4.20 coloured per cut, its translation by `rfl` and the recolouring instantiated; the remaining cut keeps its colour across the first two cut steps (#135, Thm 4.19) |
| `ProofStructureTensorParExamples` | C | — | — | new in #213: the ⊗/⅋ steps of ES2022 Example 4.20, whose cut is stored with the par's conclusion first, and of `untypable`, whose reduct cuts two tensor conclusions, keep the execution (#135, Thm 4.19) |
| `SequentTestsExamples` | C | — | — | new in #216: `⊢ X⊥ ⅋ X`'s and Figure 31's sequent tests, `parAxiom`'s adapters and names, and `⊢ X⊥, X`'s test, which keeps its conclusion stars (#135) |
| `SequentTestsLiteralExamples` | C | — | — | new in #219: Def 5.4 read literally, removing `v☀` whole at atomic vertices: `⊢ X⊥, X`'s test is empty, its axiom's adapters link to nothing, and Prop 5.7 fails even up to a renaming of heads (#135, #216's review) |
| `SequentTestCorrespondenceExamples` | C | — | — | new in #217: `parAxiom`'s renaming `μ`, Prop 5.7 for `⊢ X⊥ ⅋ X` up to it, and both instance results, for its two switchings (#135) |
| `ProofStructureTestExistenceExamples` | C | — | — | new in #222: `⊢ X⊥ ⅋ X`'s constellations constructed from its well-formedness and typing alone, its switchings from its sequent's, and Prop 5.7 and instance (i) for it with nothing computed (#135); the same for `⊢ X⊥, X` under #216's reading and for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` (#230) |
| `SequentTestClassesExamples` | C | — | — | new in #228: for `⊢ X⊥ ⅋ X`, both switchings, the renamed test's acyclicity, Lemma 5.2's instance (i) as equivalent executions, the class-counting orthogonality transfers and Lemma 5.12 in instance (i), and #224's results and these with nothing assumed constructed (#135); new in #239: the sequent's test and its execution pass against the vehicle, from #225's census (#228's review), and `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`'s instance (i) counting classes, its four constellations agreeing (#230's review) |
| `TwoParsExamples` | C | — | — | new in #239: `⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`, with three conclusions, two pars switched independently, a tensor above a par and a repeated label, correct for MLL+MIX but not for MLL: its constellations exist, and Prop 5.7's existential form, Lemma 5.2's instance (i) on sets and counting classes, and instance (ii) counting classes hold for every switching (#217's and #222's reviews) |
| `ProofStructureAxiomCutExamples` | C | — | — | new in #212: Example 4.20's two ax/cut steps keep the entries of the execution; unique partners fail for the colour of its ⊗/⅋ cut (#135, Thm 4.19) |
| `ProofStructureCutEliminationExamples` | C | — | — | new in #214: Example 4.20's whole reduction, one ⊗/⅋ step and two ax/cut steps, gives an execution with the single distinct entry `[+c.p₃(X), +c.p₆(X)]`, as a set (#135, Thm 4.19); in zero steps, a structure with two axioms has exactly its two distinct axiom stars as entries (#219), its content computed by `rfl` so that no hypothesis is left (#225); a repeated axiom's two equal stars are one entry in zero steps (new in #235); two classes behind that one entry, by #179's census (new in #241, #235's review) |
| `CutStepExamples` | C | — | — | new in #235: a typed structure with a ⊗/⅋ cut and a cut between atoms, whose atoms lie up to two links below a cut; an ax/cut step at a nonempty address and a ⊗/⅋ step with nested relocation, each beside a cut that survives, keep the entries, and six steps reach three axioms whose stars are the entries (Thm 4.19) |
| `CorrectionGraphsExamples` | C | — | — | new in #234: `⊢ X⊥ ⅋ X` is MLL-correct and its tests' dependency graphs are acyclic and connected, by Lemma 4.28 and from `CorrectMLL` alone; Figure 29's switching graph has a cycle, which Lemma 4.28 lifts to a closed walk of its test's dependency graph, connected but not acyclic (#135); new in #241: for `⊢ X⊥ ⅋ X`, a census of the union's links from #225's classification, matched with the switching graph without Lemma 4.28 (#234's review) |
| `ProofStructureTestUnionCutsExamples` | C | — | — | new in #243: Lemma 4.28 with cuts on the ax/cut redex and the vicious circle; the ax/cut redex and Example 4.20 pass their tests; the vicious circle (the axiom `(0, 1)` cut against itself) and Example 4.21 pass each test on sets of entries though not MLL-correct, and fail counting classes; a proof-net beside a vicious circle fails on sets (#135) |
| `PresentationClasses` | C | — | — | new in #164: transporting classes depends on the equivalence; repeated stars keep their classes apart |
| `InfiniteAcyclic` | C | — | — | new in #169: an acyclic constellation with infinitely many correct saturated classes, so Lemma 3.11 needs finite support |
| `ConfluenceCounterexample` | C | — | — | new in #175: ES2022 Thm 3.18 fails as printed, on rays with internal colours, by a link that is neither an `A`-link nor a `B`-link (#135, gate 5); #178: for any two such one-ray stars, and on prefix rays with signed selections not closed under `op` |
| `PreExecutionCounterexample` | C | — | — | new in #180: ES2022 Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 fail inside the head-coloured fragment, with name selections (#135, gate 5) |
| `PartialExpansionExamples` | C | — | — | new in #186: the expansion with nothing executed first, on #180's constellation (#135, gate 5); its equal entries in #188 |
| `PartialContractionExamples` | C | — | — | new in #187: the contraction with nothing executed first, on #180's constellation, and of a path with a part of two stars (#135, gate 5); #190: expanding the path's contraction gives the path back |
| `PartialConfluenceExamples` | C | — | — | new in #191: Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 as sets of entries on #187's path constellation, whose hypotheses hold, with the empty star an entry of both orders of execution (#135, gate 5) |
| `PartialEntriesExamples` | C | — | — | new in #193: entries with free rays that share a variable through a part for `B`, on `[+b(X), c(X)] + [−b(Y), d(Y), +a(W)] + [−a(V), e(V)]`: the path's entry `[c(X), d(X), e(Z)]`, kept by its contraction over `Ex_B(Φ)` and an entry of both orders of execution (#135, gate 5); #196: the first stage computed directly, the stars of `Ex_B(Φ)` at its two classes |
| `SharedRayCounterexample` | C | — | — | new in #194: ES2022 Figure 20 without its variable, `[+c] + [−c]` with `[−c]`: Def 3.15's condition holds, read as printed, yet Lemma 3.17 with `A = B` fails as sets of entries, and Lemma 5.2 for ⊥₁; the ray `+c` is shared in thesis §64.7's sense (#135, gate 5) |
| `RenamingSeparationExamples` | C | — | — | new in #199: `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` is not separated, yet meets H1′ through renaming links and H2, so the repaired Lemma 3.17 and Thm 3.18 as sets apply (#135, gate 5) #202: H2 for both selections again, from unique partners (`normalising_of_uniquePartners`). #207: `shared_ray_cases` and `not_selected_a_b` are public, for `TreeComponentsExamples`. |
| `UniquePartnersExamples` | C | — | — | new in #202: `[+b(X), −b(X)]`, whose two rays are each other's partners, is normalising for `{±b}`; its component's diagram is one vertex with a loop (#135, gate 5) |
| `TreeComponentsExamples` | C | — | — | new in #207: the census for `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` with `{±b}`, a path and a lone star; and in `[+b(X), −b(X)]`, whose component is a loop, a second correct saturated class, so without the tree uniqueness can fail (#135, the plan for Thm 4.19); #211: two paths with no link between them, with two classes, and a tree whose middle link has no leaf end, acyclic by a direct argument, with one class; #233: their entries, `[0]`, `[1]` and `[0, 1]`, by the lemma for ground free rays |
| `CyclicCoversExamples` | C | — | — | new in #231: #207's loop lies in infinitely many classes but has the single entry `[]`; ES2022 Figure 29's test against its vehicle fails `⊥^fin` and `⊥^1`; the constructed cover with two levels, which corresponds to Figure 30's unfolding, has the entry `[p₃(X), p₃(X)]`, not a variant of the caption's `[p₃(X₉), p₃(X₁₀)]` (#135) |
| `PartialExecutionTreesExamples` | C | — | — | new in #220: Lemma 3.17 counting classes for `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, whose components are trees; in #192's constellation the component of `[+b(x), −b(x), +a(y)]` is a loop, and the theorem's hypotheses cannot all hold (#135, gate 5); its other hypotheses hold there, so the tree is the one that fails (#230) |
| `DependencyCyclesExamples` | C | — | — | new in #238: #207's loop and ES2022 Figure 29 lie in infinitely many classes from their dependency graphs alone; for Figure 29's test beside its vehicle, #202's conditions hold, checked by hand, and `⊥^fin` fails in both readings (#135); new in #241: two parallel links make a cycle, so `[+a(X), +b(X)] + [−a(X), −b(X)]` lies in infinitely many classes (#238's review) |
| `RecolouringExamples` | C | — | — | new in #205: `[+c(X), d(X)] + [−c(Y)]` and `[+e(X), d(X)] + [−e(Y)]` are related by a recolouring, so their executions are equivalent; `[+c(X)]` and `[+e(X)]` correspond link for link, but their corresponding classes have different entries, so the linkability clause cannot be dropped (#135, Thm 4.19); #211: a path of two links with one recoloured, and a change of colour arity that keeps shape, links and linkability but not the link's solutions, so no link correspondence |
| `SplittingExamples` | C | — | — | new in #210: `[−c(X), −d(X)]` splits in `[+c(l·X), a(X)] + [+d(l·X), e(X)] + [+c(r·X), a(X)] + [+d(r·X), e(X)] + [−c(X), −d(X)]`, so its executions are equivalent to the split's; the link of `−c(X)` with `+c(Y)` forces no branch (#135, Lemma 4.18's ⊗/⅋ case); #233: the split again beside unrelated free rays with no colour |
| `HeadRenamingExamples` | C | — | — | new in #215: renaming the unlinked ray `r(X)` of `[+c(X), r(X)] + [−c(Y)]` to `r′(X)` renames the entries, which #205's recolouring does not cover (#135, Prop 5.7); the entries computed, `[r(X)]` and `[r′(X)]`, by #209's lemma and #207's census (#219), and the transported and the computed entries side by side (#225) |
| `OneVariableExamples` | C | — | — | new in #209: thesis §52.3's entries `[X]` again, by the general lemma; the path `[a(X), +d(X)] + [−d(X), −e(X)] + [+e(X), f(X)]` has the entry `[a(X), f(X)]` (#135, Thm 4.19); two free rays with one value give the entry `[a(X), a(X)]`, not `[a(X)]` (new in #235) |
| `MatchingExamples` | C | — | — | new in #232: #209's `[+c(f(X)), d(X)] + [−c(Y), e(Y)]` has the entry `[d(X), e(f(X))]`, not the star of its free rays; the cut-star path `[a(X), +c(p(g(X)))] + [−c(p(X)), −c(q(X))] + [+c(q(g(X))), b(X)]` has the entry `[a(X), b(X)]`; with `f` and `g` on its two sides, a tree with matching links, no assignment solves the links (#135, T5) |
| `PrincipalStages` | C | — | — | new in #181: solving equations in stages, `X = f(Y)` then `Y = c`, and a clash found at the second stage (#135, gate 5) |
| `MultiplicityCounterexample` | C | — | — | new in #192: ES2022 Lemma 3.17 with `Φ′ = ∅` and thesis Lemma 64.9 fail with multiplicities under separation and normalisation, and so does Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`; the expansion on classes is not injective (#135, gate 5) |
| `OccurrenceSpecialisationFixture` | C | `Experiments` | — | placed in `Calibration` by role in #91 (§6), as `Paper2022OccurrenceExperiment`; renamed in #229 (#135's exit criteria) |

### Experiments

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `DynamicPortExposure` | X | `Calibration` | — | placed in `Experiments` by role in #91 (§6) |
| `ActiveColourErasure` | X | `Experiments` | — |  |
| `SelectiveColourErasure` | X | `Experiments` | — |  |
| `PolarityOrientationExample` | X | `Experiments` | — |  |
| `SpaceToSpaceCandidate` | X | `Experiments` | — |  |
| `ContextualSharingCounterexample` | X | `Experiments` | — |  |
| `ColouredResidualRealisation` | X | `Experiments` | — |  |
| `Paper2022AlphaDescent` | X | `Experiments` | — | its two constructions over the residual retired in #104; its criterion theorems stay |
| `Paper2022AlphaExperiment` | X | `Experiments` | — |  |
| `PortwiseShape` | X | — | — | new in #154: #69's portwise interface, which cannot predict the execution; per-ray α-equivalence, which cannot either, in #157 |

## 5. Batches

**Historical record:** the complete batch-by-batch rename, declaration migration and source-meaning decisions are preserved in [module-migration-history.md, §5](module-migration-history.md#5-batches).

## 6. Declarations to retire, and a check of #81

**Historical record:** the complete retirement/retention rationale and #81 comparison are preserved in [module-migration-history.md, §6](module-migration-history.md#6-declarations-to-retire-and-a-check-of-81).

## 7. Scope of the inventory

The canonical table describes source-facing declarations and **module ownership**, not every private supporting-proof declaration or a sealed public export boundary. Supporting declarations remain in source files and in the compiled, axiom-audited dependency graph. Module role and root-reachability rules are checked separately in CI.

