# Historical module migrations and retirements

The migration/retirement material below was relocated **without changing its mathematical claims** from §§5–6 of [the ownership blueprint](module-ownership-blueprint.md). It records historical PRs, previous module and declaration names, superseded constructions, and the reasons they were kept or retired. **It is not the current module inventory.**

The original blueprint began with this 19 October 2026 snapshot note (retained here for provenance):

> 19 October 2026. Snapshot: `main` at `902a59b`, which has 134 primary modules, counting the `Correspondence` bridge. The "#81" column shows where open PR #81 (head `218f6aa`) would put each module. `FiniteModel` is out of scope.
> 
> This is the first deliverable that #82 (§5) asks for: which module and declaration owns what, with explicit old→new names. It also covers #82's two P0 items:
> - a map from the sources' notions and claims to canonical Lean declarations (§2);
> - a precise account of the diagram-domain variants (§3).
> 
> The document itself changed no Lean code. Renames, moves and retirements happen in the small batches of §5, each checked by building. Batch 1 was applied on 20 October 2026 (#84, #85, and #88 for the `Correspondence` rename), batch 2's renames the same day (#87), and batch 3's retirements in #89. #91 then created the three libraries by role, replacing #81, and #92 made the root aggregate import only the public-theory modules. Batch 3's family merges followed in #94, #95 and #96, and #97 split the bridge by stage. §2 and §3 use the new names. §4 keeps the old names in its first column, as the mapping, and adds rows for the modules created since: `PrincipalUnification` (batch 1) and `ContractionStep` (#86).

For current ownership, use the [blueprint §4](module-ownership-blueprint.md#4-module-ownership), [module-role manifest](module-roles.tsv), and [canonical research tracker #58](https://github.com/synthetic-research/transcendental-syntax/issues/58).

## 5. Batches

Each batch keeps every theorem statement, and the import and boundary checks guard each move. Whether a batch waits for the open PRs (#65, #67, #68, #69, #77) depends on what it renames:
- **Batch 1 changes module names and a small set of qualified declaration names, but does not change mathematical statements, so it did not wait.** Of the cited open PRs, #65 needs two import replacements (`Correctness` and `Duality`) and #67 needs one (`Correctness`). The qualified declaration migrations are listed below; consumers using those old names must update them.
- **Batch 2 renames declarations that #68 uses 81 times and #77 26 times. It did not wait either.** Those PRs apply the replacements below when they rebase.

The open PRs need rebasing to merge anyway, since they predate #79 and #80.

### Batch 1: names that collide with the sources' terms (#82 P1)

Applied on 20 October 2026: the headers in #84, the renames and moves in #85, and, after the audit below, the `Correspondence` rename in #88.

| Old | New | Why |
| --- | --- | --- |
| `Fusion` | `EquationReduction` | It reduces equation problems. ES2022's fusion is Def 2.22. |
| `Correctness` | `DiagramCorrectness` | Diagram correctness, not the proof-net correctness of ES2022 §4 |
| `Duality` | `RayDuality` | Ray duality, not linear negation |
| `SourceJointActualisationBehaviour` | `PrincipalActualisationObservations` | ES2022 Def 5.11 defines "behaviour". |
| `EquationOrderConfluence` | `EquationOrderIndependence` | Order independence of equation solving, not ES2022 Thm 3.18 |
| `PrefixOnlyDuality` | `ObjectiveFragment` | It defines the terms of the objective fragment (`PlainTerm`). |
| `Correspondence` | `BinaryUnifierCorrespondence` | Applied after the audit below |

Declarations that move in the same batch:
- `ScopedEquation.PrincipalUnifier`, `ScopedEquation.PrincipalFamilySolution` and `ScopedTerm.subst_comp` move from `Fusion` to a new module `PrincipalUnification`. `EquationReduction` and the unification modules import it.
- `DiagramOver.ObjectivePrefixOnly` moves from `CertifiedObjectivePrefixReduction` to `ObjectiveFragment`. It is part of #58's source contract, and 20 modules use it.
- `EquationOrderConfluence.DiagramOver.sourceEquationOrders_actualisations_coherent` leaves the `EquationOrderConfluence` namespace, which blocked dot notation on a diagram. The namespace itself is renamed `EquationOrderIndependence`, with the module.

#### Qualified declaration names affected by batch 1

The module moves above preserve the source-level mathematical *statements*, but
not every Lean **fully qualified declaration name**. The table below records
the public source-level name changes, relative to the common namespace
`TranscendentalSyntax.SourceStellar` (prefix it to both columns for a complete
Lean name). In particular, opening a module does **not** provide an alias for
the old nested namespace.

| Before #85 (relative qualified name) | After #85 (relative qualified name) |
| --- | --- |
| `EquationOrderConfluence.SelectedFirst` | `EquationOrderIndependence.SelectedFirst` |
| `EquationOrderConfluence.SelectedFirst.full` | `EquationOrderIndependence.SelectedFirst.full` |
| `EquationOrderConfluence.selectedFirst_exists` | `EquationOrderIndependence.selectedFirst_exists` |
| `EquationOrderConfluence.selectedFirst_mutual_factorization` | `EquationOrderIndependence.selectedFirst_mutual_factorization` |
| `EquationOrderConfluence.selectedFirst_allObservations_mutual_instances` | `EquationOrderIndependence.selectedFirst_allObservations_mutual_instances` |
| `EquationOrderConfluence.any_two_first_choices_coherent` | `EquationOrderIndependence.any_two_first_choices_coherent` |
| `EquationOrderConfluence.principal_representatives_can_differ` | `EquationOrderIndependence.principal_representatives_can_differ` |
| `EquationOrderConfluence.distinct_representatives_mutually_factor` | `EquationOrderIndependence.distinct_representatives_mutually_factor` |
| `EquationOrderConfluence.DiagramOver.sourceOrderPrincipal` | `DiagramOver.sourceOrderPrincipal` |
| `EquationOrderConfluence.DiagramOver.sourceEquationOrders_actualisations_coherent` | `DiagramOver.sourceEquationOrders_actualisations_coherent` |

The three moved `ScopedEquation.PrincipalUnifier`,
`ScopedEquation.PrincipalFamilySolution`, and `ScopedTerm.subst_comp`
declarations retain their **fully qualified names** under
`TranscendentalSyntax.SourceStellar`: only their source module changes
from `Fusion` to `PrincipalUnification`. The same is true of
`DiagramOver.ObjectivePrefixOnly`, moved from
`CertifiedObjectivePrefixReduction` to `ObjectiveFragment`.
No compatibility aliases are introduced by this batch. Consumers naming
`EquationOrderConfluence.*` directly must update those references.

Headers changed in the same batch:
- replace the scratch-file text in `PrincipalOutsideRenaming` and `SourceDualDescent`;
- give `PrefixOnlyDuality` a module docstring;
- drop the "Study 51–55" prefixes from 10 module titles.

No open PR edits these files, so the header changes went first (#84).

#### Audit of the `Correspondence` bridge (#82 P1)

**#132:** The bridge retains the 18 binary-unification dependencies; the other 82 legacy modules were retired under the explicit scope exception in §1 above (historical checkpoint `9308316`). CI checks bridge reachability.

The bridge connects the source calculus to the certified binary unifier of `FiniteModel`. It is the only module allowed to import `FiniteModel`, and no primary module may import it; the boundary check in CI enforces both. Its own imports are `FinitePrincipalMGUExistence`, `ScopedReification` and `FiniteModel.TotalExecutableUnifier`.

CI typechecks the bridge and, from #88 on, audits its axioms with `.github/scripts/CheckAxioms.lean`. At #88 all 88 of its declarations, and everything they use, depend only on `propext`, `Classical.choice` and `Quot.sound`.

Its 1,300 lines run in eight stages, which cover the five responsibilities #82 asks for:

| Stage | #82 responsibility | Main declarations | What it proves |
| --- | --- | --- | --- |
| 1. Encoding | Encoding | `ScopedTerm.encodeBinary`, `ScopedTerm.encodeBinaryArgs` | Each scoped source term compiles to a tagged head, which keeps colour and polarity, and an exact-length argument list with a distinct terminator. Variables go through an injective `ScopeCode`. |
| 2. Substitution | Substitution compatibility | `ScopedTerm.encodeBinarySubstitution`, `ScopedTerm.encodeBinary_subst` | Substitution commutes with encoding. |
| 3. Transfer | Solver reflection | `ScopedEquation.binaryEncoding_solved`, `ScopedEquation.binarySolver_noFalseRefutation`, `ScopedEquation.binaryPrincipal_factors_all_scoped` | A source solution solves the encoded equation. The solver never refutes a solvable source equation, and every scoped solution factors through its unifier. |
| 4. Decoding (Study 56) | Representability | `ScopedTerm.encodeBinary_injective`, `ScopedTerm.decodeBinary`, `ScopedEquation.sourceSolvable_iff_representableBinarySolvable`, `ScopedEquation.binarySolution_not_necessarily_representable` | Encoding is injective, with a partial inverse on the source grammar. A source equation is solvable exactly when a representable binary substitution solves its encoding. An arbitrary binary solution need not be representable. |
| 5. Reflection (Study 57) | Solver reflection, principality | `ScopedEquation.principalOfRepresentableBinary`, `ScopedEquation.CertifiedBinaryMGURespectsSourceGrammar`, `ScopedEquation.singleMGUExists_of_binarySolverGrammar` | A representable binary MGU reflects to a source principal unifier, so existence follows from the grammar invariant. |
| 6. Closure (Study 58) | Grammar closure | `ScopedTerm.binaryRepresentable_subst`, `ScopedTerm.binaryRepresentable_compose`, `ScopedTerm.binaryRepresentable_single` | A substitution whose values on coded source variables are representable keeps encoded terms in the source grammar. So do compositions of such substitutions and single assignments. |
| 7. Sorted derivations | Grammar closure | `ScopedTerm.AlignedBinarySystem`, `ScopedTerm.alignedDerivation_preserves_source`, `ScopedEquation.certifiedBinaryMGU_grammar` | Every successful certified derivation from an encoded source equation stays aligned with the source grammar. So the invariant holds for the certified solver on solvable source equations. |
| 8. Results | Principality | `ScopedEquation.singleMGUExists_fromCertifiedBinary`, `ScopedEquation.principalFamily_exists_certified`, `DiagramOver.principalProblemSolution_exists_certified` | Principal unifiers exist, for any signature, for every solvable equation, every finite solvable family and every correct diagram. |

The public results are stage 8 and stage 4's equivalence with its negative result; the rest supports them.

**Decision.** The module was renamed `BinaryUnifierCorrespondence` (#88). #97 then split it by stage, and the boundary check now treats the `BinaryUnifier*` family as the bridge:

| Module | Stages |
| --- | --- |
| `BinaryUnifierEncoding` | 1–3: encoding, substitution, transfer |
| `BinaryUnifierDecoding` | 4: decoding (Study 56) |
| `BinaryUnifierReflection` | 5: reflection (Study 57) |
| `BinaryUnifierGrammar` | 6–7: closure and sorted derivations |
| `BinaryUnifierCorrespondence` | 8: the public results |

### Batch 2: the public contraction API (#82 P1)

Applied on 20 October 2026 in #87, without waiting for #68 or #77. No statement changes, so A2 can state its results in the new names. The step record below landed separately, in #86.

The names follow the thesis: contraction for the step on a diagram, fusion for the merge of two stars. This was proposed on #82 ([comment](https://github.com/synthetic-research/transcendental-syntax/issues/82#issuecomment-6275174142)) and agreed in the review of this document.

The glossary gains one line: ES2022's fusion (Def 2.22) is the thesis's diagram contraction (§49.33). That line identifies the notion, not the definitions. ES2022's step lands in the nondeleting Φ+φ, whereas the thesis prints a deleting update (`ContractionSourceLabels`; #30).

| Old | New |
| --- | --- |
| module `Paper2022FusionEmbedding` | `ContractionConstellation` |
| module `Paper2022DirectInstanceDescent` | `ContractionResidual` |
| module `Paper2022ResidualCoherence` | `ContractionCorrectness` |
| module `Paper2022ResidualIncidence` | `ContractionRayInjectivity` |
| module `Paper2022ObjectiveFusionReady` | `ContractionIteration` |
| module `Paper2022RealFreePortIso` | `ContractionFreePorts` |
| module `Paper2022PrincipalResidual` | `ContractionPrincipalSolution` |
| module `Paper2022TwoStepOrder` | `ContractionTwoStep` |
| module `Paper2022GroundValueConfluence` | `ContractionGroundValues` |
| module `Extension` | `DiagramExtension` |
| `DiagramOver.paper2022FusionRaw` | `DiagramOver.withFusedStar` |
| `DiagramOver.objectivePaper2022InstanceResidualDiagramOver` | `DiagramOver.contractEdge` |
| `DiagramOver.objectivePaper2022InstanceResidual_correct2022` | `DiagramOver.contractEdge_correct2022` |
| `DiagramOver.objectivePaper2022InstanceResidual_rayInjective` | `DiagramOver.contractEdge_rayInjective` |
| `DiagramOver.objectivePaper2022Residual_edgeCount_lt` | `DiagramOver.contractEdge_edgeCount_lt` |
| `DiagramOver.ObjectiveFusionReady` | `DiagramOver.ContractionReady` |
| `DiagramOver.ObjectiveFusionReady.closed_under_paper2022` | `DiagramOver.ContractionReady.contractEdge` |
| `DiagramOver.paper2022RealFreePortIso` | `DiagramOver.contractEdgeFreePortBijection` |
| `DiagramOver.ObjectiveTwoStep` | `DiagramOver.TwoStepContraction` |

#### Qualified declaration names affected by batch 2

These are all 36 public declarations whose fully qualified names changed in #87, found by comparing every declaration of the library before and after. Names are relative to `TranscendentalSyntax.SourceStellar`. No statement changed, the number of declarations is the same, and no compatibility aliases are added.

| Before #87 | After #87 |
| --- | --- |
| `DiagramOver.ObjectiveFusionReady` | `DiagramOver.ContractionReady` |
| `DiagramOver.ObjectiveFusionReady.closed_under_paper2022` | `DiagramOver.ContractionReady.contractEdge` |
| `DiagramOver.ObjectiveFusionReady.correct` | `DiagramOver.ContractionReady.correct` |
| `DiagramOver.ObjectiveFusionReady.mk` | `DiagramOver.ContractionReady.mk` |
| `DiagramOver.ObjectiveFusionReady.prefixOnly` | `DiagramOver.ContractionReady.prefixOnly` |
| `DiagramOver.ObjectiveFusionReady.rayInjective` | `DiagramOver.ContractionReady.rayInjective` |
| `DiagramOver.ObjectiveTwoStep` | `DiagramOver.TwoStepContraction` |
| `DiagramOver.ObjectiveTwoStep.ExternalGroundJointRealisable` | `DiagramOver.TwoStepContraction.ExternalGroundJointRealisable` |
| `DiagramOver.ObjectiveTwoStep.crossOrderFreePortIso` | `DiagramOver.TwoStepContraction.crossOrderFreePortBijection` |
| `DiagramOver.ObjectiveTwoStep.crossOrder_original_provenance` | `DiagramOver.TwoStepContraction.crossOrder_original_provenance` |
| `DiagramOver.ObjectiveTwoStep.exists_for_order` | `DiagramOver.TwoStepContraction.exists_for_order` |
| `DiagramOver.ObjectiveTwoStep.externalGround_crossOrder_iff` | `DiagramOver.TwoStepContraction.externalGround_crossOrder_iff` |
| `DiagramOver.ObjectiveTwoStep.externalGround_forced` | `DiagramOver.TwoStepContraction.externalGround_forced` |
| `DiagramOver.ObjectiveTwoStep.externalGround_iff_original` | `DiagramOver.TwoStepContraction.externalGround_iff_original` |
| `DiagramOver.ObjectiveTwoStep.finalDiagram` | `DiagramOver.TwoStepContraction.finalDiagram` |
| `DiagramOver.ObjectiveTwoStep.final_edgeCount` | `DiagramOver.TwoStepContraction.final_edgeCount` |
| `DiagramOver.ObjectiveTwoStep.final_ready` | `DiagramOver.TwoStepContraction.final_ready` |
| `DiagramOver.ObjectiveTwoStep.first` | `DiagramOver.TwoStepContraction.first` |
| `DiagramOver.ObjectiveTwoStep.freePortIso` | `DiagramOver.TwoStepContraction.freePortBijection` |
| `DiagramOver.ObjectiveTwoStep.free_port_no_loss_no_duplication` | `DiagramOver.TwoStepContraction.free_port_no_loss_no_duplication` |
| `DiagramOver.ObjectiveTwoStep.ground_actualisation_cross_order` | `DiagramOver.TwoStepContraction.ground_actualisation_cross_order` |
| `DiagramOver.ObjectiveTwoStep.ground_free_value` | `DiagramOver.TwoStepContraction.ground_free_value` |
| `DiagramOver.ObjectiveTwoStep.middle` | `DiagramOver.TwoStepContraction.middle` |
| `DiagramOver.ObjectiveTwoStep.middle_ready` | `DiagramOver.TwoStepContraction.middle_ready` |
| `DiagramOver.ObjectiveTwoStep.mk` | `DiagramOver.TwoStepContraction.mk` |
| `DiagramOver.ObjectiveTwoStep.second` | `DiagramOver.TwoStepContraction.second` |
| `DiagramOver.objectivePaper2022InstanceResidualDiagramOver` | `DiagramOver.contractEdge` |
| `DiagramOver.objectivePaper2022InstanceResidualPresentedDiagram` | `DiagramOver.contractEdgePresentedDiagram` |
| `DiagramOver.objectivePaper2022InstanceResidual_correct2022` | `DiagramOver.contractEdge_correct2022` |
| `DiagramOver.objectivePaper2022InstanceResidual_prefixOnly` | `DiagramOver.contractEdge_prefixOnly` |
| `DiagramOver.objectivePaper2022InstanceResidual_rayInjective` | `DiagramOver.contractEdge_rayInjective` |
| `DiagramOver.objectivePaper2022Residual_edgeCount` | `DiagramOver.contractEdge_edgeCount` |
| `DiagramOver.objectivePaper2022Residual_edgeCount_lt` | `DiagramOver.contractEdge_edgeCount_lt` |
| `DiagramOver.paper2022FusionRaw` | `DiagramOver.withFusedStar` |
| `DiagramOver.paper2022FusionRaw_embeds` | `DiagramOver.withFusedStar_embeds` |
| `DiagramOver.paper2022RealFreePortIso` | `DiagramOver.contractEdgeFreePortBijection` |

A branch written against the old names can be updated mechanically:

```sh
git grep -lE 'Paper2022(FusionEmbedding|DirectInstanceDescent|ResidualCoherence|ResidualIncidence|ObjectiveFusionReady|RealFreePortIso|PrincipalResidual|TwoStepOrder|GroundValueConfluence)|TranscendentalSyntax\.Extension|objectivePaper2022InstanceResidual|objectivePaper2022Residual_edgeCount|paper2022FusionRaw|ObjectiveFusionReady|paper2022RealFreePortIso|ObjectiveTwoStep|closed_under_paper2022' -- '*.lean' |
  xargs perl -pi -e '
    s/\bPaper2022FusionEmbedding\b/ContractionConstellation/g; s/\bPaper2022DirectInstanceDescent\b/ContractionResidual/g;
    s/\bPaper2022ResidualCoherence\b/ContractionCorrectness/g; s/\bPaper2022ResidualIncidence\b/ContractionRayInjectivity/g;
    s/\bPaper2022ObjectiveFusionReady\b/ContractionIteration/g; s/\bPaper2022RealFreePortIso\b/ContractionFreePorts/g;
    s/\bPaper2022PrincipalResidual\b/ContractionPrincipalSolution/g; s/\bPaper2022TwoStepOrder\b/ContractionTwoStep/g;
    s/\bPaper2022GroundValueConfluence\b/ContractionGroundValues/g; s/\bTranscendentalSyntax\.Extension\b/TranscendentalSyntax.DiagramExtension/g;
    s/\bclosed_under_paper2022\b/contractEdge/g;
    s/\bobjectivePaper2022InstanceResidualDiagramOver\b/contractEdge/g;
    s/\bobjectivePaper2022InstanceResidualPresentedDiagram\b/contractEdgePresentedDiagram/g;
    s/\bobjectivePaper2022InstanceResidual_(correct2022|rayInjective|prefixOnly)\b/contractEdge_$1/g;
    s/\bobjectivePaper2022Residual_edgeCount(_lt)?\b/contractEdge_edgeCount$1/g;
    s/\bpaper2022FusionRaw(_embeds)?\b/withFusedStar$1/g;
    s/\bObjectiveFusionReady\b/ContractionReady/g; s/\bpaper2022RealFreePortIso\b/contractEdgeFreePortBijection/g;
    s/\bObjectiveTwoStep\b/TwoStepContraction/g'
```

The edition and the fragment stay visible:
- the hypotheses `hi`, `ho` and `hc` remain in every signature;
- the docstrings keep citing ES2022 Def 2.22 and the nondeleting Φ+φ.

`Paper2022TwoStepOrder` proves only that both orders of two steps exist, with a free-port bijection between their results. So its new name, `ContractionTwoStep`, does not claim coherence or confluence; those names are kept for theorems that prove them.

#### The step as an object

Renaming the constructor is not enough. The sources treat a step, Gδ ↝ Gδ′, as one object, and the induction down to zero edges (A3) needs it as one. #86 implements this contract as `DiagramOver.ContractionStep`, in the module `ContractionStep`:

```lean
structure DiagramOver.ContractionStep (δ : DiagramOver Ψ A) where
  ready : δ.ContractionReady  -- correct (ES2022), ray-injective, objective
  edge : Fin δ.diagram.presentation.graph.edgeCount
  unifier : (δ.underlyingEquation edge).PrincipalUnifier
```

- **A record whose result is a definition.** The record holds a step's input; its result is computed:
  `s.target := δ.contractEdge s.ready.rayInjective s.ready.prefixOnly s.ready.correct s.edge s.unifier`.
  So the steps are exactly the graph of `contractEdge`. A relation between two given diagrams would need a dependent pair, because the result's constellation, Φ+φ, depends on the step.
- **Properties are theorems, not fields.** `target_ready`, `target_edgeCount_lt` and `freePortBijection` are theorems about the record. Preserving actualisation is not part of the definition; it stays the theorem that A2 and A3 must prove.
- **The source version stays visible.** The `ready` field carries three conditions:
  - correctness in the sense of ES2022;
  - ray-injectivity in the sense of ES2020 Def 18 and thesis §49.16;
  - the objective fragment of ES2022 p. 9.

  The result lies in ES2022's nondeleting Φ+φ, and the docstrings say so.
- **Two steps compose.** `DiagramOver.TwoStepContraction` (formerly `ObjectiveTwoStep`) holds two unifiers. Since #90 it also exposes them as two `ContractionStep`s, `firstStep` and `secondStep`. By definition, its middle and final diagrams are their results and its free-port bijection is their composition (`firstStep_target`, `secondStep_target`, `freePortBijection_eq_trans`).
- **No path type yet.** The induction to zero edges can recurse on the edge count, using `target_edgeCount_lt`.

### Batch 3: consolidation (#82 P2)

The retirements went first, in #89. The merges were planned for after the A2 and B0 checkpoints, but a dry run (20 October 2026) showed they cost the open PRs only import lines: at most three per PR, none for #68, and no PR edits a module that merges. So they went ahead, in three PRs by area: #94 for the foundations, #95 for the contraction graph and constellation, and #96 for descent, decoders and free rays.

The dry run also showed that four families, grouped by topic, would create import cycles, because their members sit at different stages of the contraction chain. They were adjusted:
- `ObjectiveFragment` also takes `PlainPrincipalUnifiers`.
- `ContractionPortDecoder` merges only the three Φ+φ decoders. `CanonicalPortDecoder` stays separate, because the traced rays use it earlier in the chain.
- `ContractionFreeRays` is split by stage. The five carrier-level modules become `ContractionCarrierFreeRays`, and the two Φ+φ free-port modules merge into `ContractionFreePorts`.
- `ContractionValues` is dropped. Its two modules sit on either side of `ContractionFreePorts`.

Each merged module copies its members' text verbatim, with their module docstrings as sections, and keeps every declaration name.

The batch does three things:
- **Merge.** Supporting modules merge into the modules named in §4's "merge into" entries.
- **Retire.** Done in #89: the declarations listed in §6.
- **Leave the occurrence-expanded residual of §4 alone.**
  - The step over Φ+φ was built through this intermediate.
  - #98 built the step directly over Φ+φ (below), and #104 then retired the residual diagram.

#### Building the step directly over Φ+φ

#98 built the step without the occurrence-expanded residual diagram, as a `ResidualEdgeRealisation` over Φ+φ:
- **Rays.** At an untouched end, the ray is the old template ray at its old position. At the fused end, it is the fused star's ray for the old port.
- **Duality.** `SourceDualDescent.dual_of_subst` reflects `Dual` from the θ-substituted old rays. Those are dual by the objective fragment, the plainness of the principal unifier and one common solution of the remaining equations (#38's theorem).
- **Correctness.** The same common solution is carried to each vertex by one substitution per vertex, as in #49.
- **Equality.** #98 proved the result equal to the step built through the residual (`DiagramOver.contractEdgeDirect_eq`, in `ContractionDirect.lean` at commit 61dae16). At each edge end, both constructions' rays decode to the same old port, and the decoder is injective there.
  - The equality is propositional, not definitional, between two implementations of the same nondeleting step.
  - It is the historical certificate for #104's switch, and it was deleted with the old construction.

**Source scope.** The step is ES2022 Def 2.22's nondeleting step on the ray-injective, objective, correct fragment, given a principal unifier of the selected edge's equation. It is not a verified implementation of thesis §§49.33–49.38 ([thesis audit](thesis-2023-fusion-audit.md)):
- **Target constellation.** Thesis §49.33 deletes the two fused templates (`IΦ′ := IΦ − {i, i′}`) and adds a fresh fused index. A template may occur at several vertices (§§48.14–48.15, 49.16–49.18), so the deletion can strand untouched occurrences. Keeping the templates, as ES2022 does, is a choice between the formulations. `contractEdgeDirect_eq` compared two implementations of the nondeleting step, not the step with the deleting update. #111 relates the two:
  - **Agreement.** When no untouched occurrence shares a contracted template, the printed update, on the contracted diagram, is the step relabelled (`thesisContractEdge`), with the merged vertex's rays renumbered (#119). The whole constellations still differ.
  - **Failure.** Otherwise the printed update strands another occurrence (non-loop) or changes its star (self-loop).
  - **One step at a time.** The condition must hold afresh at each step, and it need not hold at all. On a path of three occurrences of one template no edge satisfies it, so the printed update cannot take even a first step there (#119, `ThesisUpdateRepeatedPath`).
- **Ray incidence.** Ray-injectivity is the thesis's condition (§49.16) and ES2020's (Def 18). ES2022 Def 2.16 asks only for simple ray links, so the domain is restricted relative to the 2022 definitions. A self-loop that consumes two distinct rays of its one star is a formal reading of the thesis's incident-edge notation (§49.18).
- **Free rays.** The free-port bijection is for occurrence-local free rays (ES2022 Notation 2.18). Thesis §49.21 prints free rays by their ambient degree, and the bijection neither repairs that definition nor, alone, proves §49.37. `ContractionActualisation` proves its actualisation invariance for ES2022's nondeleting step (#139). The transfer to the thesis's update is not proved.
- **Step count.** Thesis §49.38 counts `|Eδ|` steps, while ES2022 Theorem 2.25 writes `|P(δ)|`. `ContractionSequence` proves the theorem for the step with `|Eδ|` steps, the equations being indexed by edges (#140).

A dependency check showed that the direct step used nothing from `PrefixResidualRealisation`, `PrincipalPrefixResidualCarrier`, `ObjectiveCanonicalResidualDiagram`, `CertifiedObjectivePrefixReduction` or `TracedRetainedSourceRays`, nor the certified and traced rays. It still needs, from the family:
- **facts about δ and θ alone:**
  - remainder solvability (`ObjectiveFusionSolvability`);
  - erased provenance (`PrincipalRayErasureProvenance`);
  - old-ray values (`RetainedEdgeOldRayValues`);
  - fused-star membership and survivors (`CanonicalSourceRayMembership`, `RetainedEdgeFusionMembership`);
  - the carrier `ResidualEdgeRealisation`;
- **the fused star,** `DiagramOver.fusedRawStar`, and four general lemmas that sat in family modules.

**#104 retired the residual diagram.** `contractEdge` (`ContractionResidual`) is now the direct step. #104:
- **deleted ten supporting modules** (§6 says what each retired declaration did and what does its job now):
  - `PrefixResidualRealisation` and `PrincipalPrefixResidualCarrier`;
  - `ObjectiveCanonicalResidualDiagram` and `CanonicalResidualCorrectness`;
  - `CertifiedObjectivePrefixReduction` and `CanonicalRayErasedProvenance`;
  - `RetainedEdgeCertifiedValues`, `TracedRetainedSourceRays` and `CanonicalTracedRetainedRays`;
  - `CanonicalResidualVertexLabels`;
- **removed the residual-only lemmas** of `ContractionDescent`, and folded `ContractionDirect` into `ContractionResidual`;
- **moved, unchanged,** the four general lemmas and one value lemma to the modules that use them (§6);
- **re-proved** `contractEdge_correct2022`, `contractEdge_rayInjective`, `contractEdge_prefixOnly` and `contractEdge_endPort_decodes` for the direct rays, with their statements unchanged;
- **kept** the occurrence-expanded constellation, `fusedOccurrenceExpandedConstellation`. #45's descent criterion and `Paper2022AlphaDescent` compare Φ+φ with it, and `Paper2022AlphaDescent` lost only its two constructions over the residual;
- **changed what #68 needs.** Its two proofs that unfold `contractEdge`, in `Paper2022ForwardRetainedRawTransport` and `Paper2022RetainedEdgeScopeTransport`, now need `DiagramOver.contractEdge_edgeSide_instance` (`ContractionCorrectness`) in place of the residual's internals.
- **removed seven study docs** that described only retired code. Their sources and findings are in the source audits and in this blueprint:
  - the studies of the routed, certified and traced rays, and of the port trace;
  - Studies 48 and 49, the step and its correctness through the residual;
  - the contraction proof ledger of #23, superseded by §2.

  The other study docs that name retired declarations now open with a note saying so.

### Batch 4: names left after #104 (#123)

#104 retired the residual diagram, which left 47 declarations named after the edition (`paper2022…`) or after the retired residual (`canonicalResidual…`). The review of #123 classified them by meaning, not by name, and a public name that loses a source distinction is rejected even if Lean typechecks:
- **(A) Historical prefixes on the step's own results** take the step's vocabulary, for example `contractEdge_endPort_decodes`, and `fusedRawStar` for the fused star. `contractEdge` is ES2022's nondeleting step and `thesisContractEdge` the thesis's update, so the names keep that distinction.
- **(B) Names that carry a source contrast** get descriptive names:
  - the comparison map from the nondeleting Φ+φ into the occurrence-expanded inventory becomes `nondeletingToExpanded…`;
  - the ray in Φ+φ's retained-template summand, and the obstructions about it, become `retainedTemplate…`.

  #45's criterion, `DiagramOver.Paper2022UntouchedStable` and `DiagramOver.paper2022_rawStarAgreement_iff`, keeps its names, because the edition is its content.
- **(C) A retired construction's name on a model still in use:** `canonicalResidualConstellation` becomes `fusedOccurrenceExpandedConstellation`. #104 retired the residual diagram over it, not the model.

**Edition names that stay** (#135's naming criterion; the reviews of #226 and #229). A name keeps its edition only where the edition is its content, as the classification above decides. These families remain:
- **The thesis's update against ES2022's step:** `thesisContractEdge` and the `thesisContraction…` declarations, the module `ContractionThesisUpdate` and the calibration `ThesisUpdateRepeatedPath`. Thesis §49.33 updates the constellation differently from ES2022 Def 2.22, whose nondeleting step is `contractEdge`.
- **The two editions' correctness:** `correct2020`, `correct2022` and the lemmas named after them. ES2020 Def 25 and ES2022 Def 2.23 differ (`correct2020_implies_correct2022`, `closed_solvable_separates_correctness`). Here the edition is a suffix, not a prefix.
- **#45's criterion:** `DiagramOver.Paper2022UntouchedStable` and `DiagramOver.paper2022_rawStarAgreement_iff`, as above.
- **The experiments `Paper2022AlphaDescent` and `Paper2022AlphaExperiment`**, with their `paper2022…` declarations. They weaken #45's criterion to a coherent α-descent into ES2022's nondeleting Φ+φ, so the edition is their content too.

The calibrations `Paper2022OccurrenceExperiment` and `Paper2022TwoStepRepeatedFixture` had no such reason, and #229 renames them.

The first PR of the batch (#129) renames 44 declarations. It changes no module and no statement: comparing the elaborated type of all 2,016 public declarations before and after, up to the renaming, finds no difference. The rest of the batch follows #123:
- the supporting modules, merged by responsibility;
- `paper2022VertexInstance`, merged into `contractionVertexInstance`, which is an interface change recorded separately;
- `PresentedDiagram.InstanceRelabelling`, which nothing had used since #104: retired in #134 (§6).

**Part 2 (#130): supporting modules by responsibility.** The new import graph was planned and checked for cycles before any code moved:

| Before | After | Why this target |
| --- | --- | --- |
| `CanonicalSourceRayMembership`, `RetainedEdgeFusionMembership` | `ContractionFusedRays` | the rays of the fused star; both were imported only by `ContractionResidual` |
| `PrincipalRayErasureProvenance`, `ObjectiveFusionSolvability` | `ContractionRemainder` | the remaining equations after a principal unifier; both were imported only by `ContractionResidual` |
| `Paper2022FusedFreeActualisation` | merged into `ContractionFreePorts` | its only importer |
| `Paper2022ActualisationValueBridge` | renamed `ContractionFreePortValues` | a merge with the module above would put `ContractionFreePorts` in a cycle |
| `RetainedEdgeOldRayValues` | merged into `ContractionDescent` | its only importer |
| `CanonicalResidualConstellation` | split: `fusedRawStar` to `FusionCanonical`, `fusedOccurrenceExpandedConstellation` to `ContractionDescent` | the dispatcher sits with the two stars it chooses between; the model sits with #45's criterion, which uses it |

Each merged module copies its members' text verbatim, with their docstrings as sections. The declaration names are identical before and after; 49 declarations change module, exactly along the nine paths above; and the elaborated types of all 2,016 public declarations hash identically.

**Part 3 (#131): one vertex instance.** `paper2022VertexInstance e₀ u` was indexed by the canonical graph's vertices and took a principal unifier. `contractionVertexInstance e₀ θ` is indexed by `ContractedVertices e₀` and takes any substitution. The transport between them along the canonical vertex isomorphism is the Lean theorem `DiagramOver.contractionVertexInstance_transport` (`ContractionResidual`), checked in CI. Its right side is the case split by which `paper2022VertexInstance` was defined, with `θ := u.substitution`. Before the removal, the same equality was also checked locally against `main` at `0f5b40c`, but that check is not a repository artifact. The theorem is the certificate.

This is batch 4's one recorded change of an elaborated statement. `contractEdge_edgeSide_instance` now states its result with `contractionVertexInstance e₀ u.substitution (indices.vertex.forward w)` in place of `paper2022VertexInstance e₀ u w`, which the transport shows equivalent. Every other public declaration's elaborated type is unchanged. Two `rfl` simp lemmas, `contractionVertexInstance_fused` and `contractionVertexInstance_untouched`, replace the old proofs that unfolded the definition, and `contractionVertexInstance_transport` replaces the definition's equation. A branch that used it rewrites each `δ.paper2022VertexInstance e₀ u w` as above, and each `unfold DiagramOver.paper2022VertexInstance` as a rewrite along the vertex isomorphism, followed by one of the two lemmas.

#### Qualified declaration names affected by batch 4

Names are relative to `TranscendentalSyntax.SourceStellar`.

(A) Historical prefixes:

| Before | After |
| --- | --- |
| `DiagramOver.canonicalResidualRawStar` | `DiagramOver.fusedRawStar` |
| `DiagramOver.paper2022AllForward_freeRayTerm` | `DiagramOver.contractEdge_forward_freeRayTerm` |
| `DiagramOver.paper2022FusedForward_actualisation` | `DiagramOver.contractEdge_fusedForward_actualisation` |
| `DiagramOver.paper2022FusedForward_freeRayTerm` | `DiagramOver.contractEdge_fusedForward_freeRayTerm` |
| `DiagramOver.paper2022FusedFreeRay_afterEquationFusion` | `DiagramOver.fusedFreeRay_afterEquationFusion` |
| `DiagramOver.paper2022FusedFreeRay_is_free` | `DiagramOver.contractEdge_fusedFreeRay_is_free` |
| `DiagramOver.paper2022FusedFreeRay_selectedPrincipal` | `DiagramOver.fusedFreeRay_selectedPrincipal` |
| `DiagramOver.paper2022FusedFreeRay_subst` | `DiagramOver.fusedFreeRay_subst` |
| `DiagramOver.paper2022FusedIndexedRay` | `DiagramOver.fusedStarIndexedRay` |
| `DiagramOver.paper2022FusedIndexedRay_position` | `DiagramOver.fusedStarIndexedRay_position` |
| `DiagramOver.paper2022FusedIndexedRay_value` | `DiagramOver.fusedStarIndexedRay_value` |
| `DiagramOver.paper2022GroundFree_actualisation` | `DiagramOver.contractEdge_groundFree_actualisation` |
| `DiagramOver.paper2022GroundFree_value` | `DiagramOver.contractEdge_groundFree_value` |
| `DiagramOver.paper2022Residual_available_decodes` | `DiagramOver.contractEdge_available_decodes` |
| `DiagramOver.paper2022Residual_endPort_decodes` | `DiagramOver.contractEdge_endPort_decodes` |
| `DiagramOver.paper2022Residual_free_of_decodes` | `DiagramOver.contractEdge_free_of_decodes` |
| `DiagramOver.paper2022Residual_fusedVertexLabel` | `DiagramOver.contractEdge_fusedVertexLabel` |
| `DiagramOver.paper2022Residual_newFree_decodes_oldFree` | `DiagramOver.contractEdge_newFree_decodes_oldFree` |
| `DiagramOver.paper2022Residual_one_edge_actualisation` | `DiagramOver.contractEdge_one_edge_actualisation` |
| `DiagramOver.paper2022Residual_principal_nullary` | `DiagramOver.contractEdge_principal_nullary` |
| `DiagramOver.paper2022Residual_principal_of_one_edge` | `DiagramOver.contractEdge_principal_of_one_edge` |
| `DiagramOver.paper2022Residual_principal_of_singleMGU` | `DiagramOver.contractEdge_principal_of_singleMGU` |
| `DiagramOver.paper2022SurvivorEdge` | `DiagramOver.contractEdgeSurvivorEdge` |
| `DiagramOver.paper2022UntouchedForward_freeRayTerm` | `DiagramOver.contractEdge_untouchedForward_freeRayTerm` |
| `DiagramOver.paper2022UntouchedFreeRay_is_free` | `DiagramOver.contractEdge_untouchedFreeRay_is_free` |
| `DiagramOver.paper2022_all_original_free_rays_survive` | `DiagramOver.contractEdge_original_free_rays_survive` |

(B) Source contrasts, given descriptive names:

| Before | After |
| --- | --- |
| `DependencyEdge.paper2022ToExpanded` | `DependencyEdge.nondeletingToExpanded` |
| `DiagramOver.paper2022OldEdgeSideRay` | `DiagramOver.retainedTemplateEdgeSideRay` |
| `DiagramOver.paper2022OldEdgeSideRay_position` | `DiagramOver.retainedTemplateEdgeSideRay_position` |
| `DiagramOver.paper2022OldEdgeSideRay_value` | `DiagramOver.retainedTemplateEdgeSideRay_value` |
| `DiagramOver.paper2022ToExpandedIndex` | `DiagramOver.nondeletingToExpandedIndex` |
| `DiagramOver.paper2022ToExpandedIndex_injective` | `DiagramOver.nondeletingToExpandedIndex_injective` |
| `DiagramOver.paper2022ToExpandedIndex_not_surjective` | `DiagramOver.nondeletingToExpandedIndex_not_surjective` |
| `DiagramOver.paper2022ToExpandedIndex_succ` | `DiagramOver.nondeletingToExpandedIndex_succ` |
| `DiagramOver.paper2022ToExpandedIndex_zero` | `DiagramOver.nondeletingToExpandedIndex_zero` |
| `DiagramOver.paper2022_no_changed_endpoint_at_oldPort` | `DiagramOver.retainedTemplate_no_changed_endpoint_at_oldPort` |
| `DiagramOver.paper2022_oldRay_expanded_instance` | `DiagramOver.retainedTemplateRay_expanded_instance` |
| `DiagramOver.paper2022_oldTemplate_forces_endpoint_value` | `DiagramOver.retainedTemplate_forces_endpoint_value` |
| `GraphHomomorphism.paper2022ToExpanded` | `GraphHomomorphism.nondeletingToExpanded` |
| `IndexedRay.paper2022ToExpanded` | `IndexedRay.nondeletingToExpanded` |
| `IndexedRay.paper2022ToExpanded_position` | `IndexedRay.nondeletingToExpanded_position` |
| `IndexedRay.paper2022ToExpanded_value` | `IndexedRay.nondeletingToExpanded_value` |
| `PresentedDiagram.paper2022ToExpanded` | `PresentedDiagram.nondeletingToExpanded` |

(C) A model still in use:

| Before | After |
| --- | --- |
| `DiagramOver.canonicalResidualConstellation` | `DiagramOver.fusedOccurrenceExpandedConstellation` |

A branch written against the old names can be updated mechanically:

```sh
git grep -lP '(?<![A-Za-z0-9_\x27])(paper2022_oldTemplate_forces_endpoint_value|paper2022Residual_newFree_decodes_oldFree|paper2022FusedFreeRay_afterEquationFusion|paper2022_no_changed_endpoint_at_oldPort|paper2022_all_original_free_rays_survive|paper2022Residual_one_edge_actualisation|paper2022Residual_principal_of_singleMGU|paper2022Residual_principal_of_one_edge|paper2022FusedFreeRay_selectedPrincipal|paper2022ToExpandedIndex_not_surjective|paper2022UntouchedForward_freeRayTerm|paper2022FusedForward_actualisation|paper2022Residual_principal_nullary|paper2022Residual_available_decodes|paper2022_oldRay_expanded_instance|paper2022ToExpandedIndex_injective|paper2022Residual_fusedVertexLabel|paper2022GroundFree_actualisation|paper2022FusedForward_freeRayTerm|paper2022Residual_endPort_decodes|paper2022UntouchedFreeRay_is_free|paper2022Residual_free_of_decodes|paper2022FusedIndexedRay_position|paper2022OldEdgeSideRay_position|paper2022AllForward_freeRayTerm|paper2022FusedIndexedRay_value|canonicalResidualConstellation|paper2022ToExpandedIndex_succ|paper2022ToExpandedIndex_zero|paper2022FusedFreeRay_is_free|paper2022OldEdgeSideRay_value|paper2022ToExpanded_position|paper2022FusedFreeRay_subst|paper2022ToExpanded_value|paper2022GroundFree_value|paper2022ToExpandedIndex|paper2022FusedIndexedRay|canonicalResidualRawStar|paper2022OldEdgeSideRay|paper2022SurvivorEdge|paper2022ToExpanded)(?![A-Za-z0-9_\x27])' -- '*.lean' |
  xargs perl -pi -e '
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_endPort_decodes(?![A-Za-z0-9_\x27])/contractEdge_endPort_decodes/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_free_of_decodes(?![A-Za-z0-9_\x27])/contractEdge_free_of_decodes/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_fusedVertexLabel(?![A-Za-z0-9_\x27])/contractEdge_fusedVertexLabel/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_newFree_decodes_oldFree(?![A-Za-z0-9_\x27])/contractEdge_newFree_decodes_oldFree/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedFreeRay_is_free(?![A-Za-z0-9_\x27])/contractEdge_fusedFreeRay_is_free/g;
    s/(?<![A-Za-z0-9_\x27])paper2022UntouchedFreeRay_is_free(?![A-Za-z0-9_\x27])/contractEdge_untouchedFreeRay_is_free/g;
    s/(?<![A-Za-z0-9_\x27])paper2022_all_original_free_rays_survive(?![A-Za-z0-9_\x27])/contractEdge_original_free_rays_survive/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_available_decodes(?![A-Za-z0-9_\x27])/contractEdge_available_decodes/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_one_edge_actualisation(?![A-Za-z0-9_\x27])/contractEdge_one_edge_actualisation/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_principal_of_one_edge(?![A-Za-z0-9_\x27])/contractEdge_principal_of_one_edge/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_principal_of_singleMGU(?![A-Za-z0-9_\x27])/contractEdge_principal_of_singleMGU/g;
    s/(?<![A-Za-z0-9_\x27])paper2022Residual_principal_nullary(?![A-Za-z0-9_\x27])/contractEdge_principal_nullary/g;
    s/(?<![A-Za-z0-9_\x27])paper2022GroundFree_actualisation(?![A-Za-z0-9_\x27])/contractEdge_groundFree_actualisation/g;
    s/(?<![A-Za-z0-9_\x27])paper2022GroundFree_value(?![A-Za-z0-9_\x27])/contractEdge_groundFree_value/g;
    s/(?<![A-Za-z0-9_\x27])paper2022SurvivorEdge(?![A-Za-z0-9_\x27])/contractEdgeSurvivorEdge/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedIndexedRay(?![A-Za-z0-9_\x27])/fusedStarIndexedRay/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedIndexedRay_position(?![A-Za-z0-9_\x27])/fusedStarIndexedRay_position/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedIndexedRay_value(?![A-Za-z0-9_\x27])/fusedStarIndexedRay_value/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedFreeRay_subst(?![A-Za-z0-9_\x27])/fusedFreeRay_subst/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedFreeRay_selectedPrincipal(?![A-Za-z0-9_\x27])/fusedFreeRay_selectedPrincipal/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedFreeRay_afterEquationFusion(?![A-Za-z0-9_\x27])/fusedFreeRay_afterEquationFusion/g;
    s/(?<![A-Za-z0-9_\x27])paper2022AllForward_freeRayTerm(?![A-Za-z0-9_\x27])/contractEdge_forward_freeRayTerm/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedForward_freeRayTerm(?![A-Za-z0-9_\x27])/contractEdge_fusedForward_freeRayTerm/g;
    s/(?<![A-Za-z0-9_\x27])paper2022UntouchedForward_freeRayTerm(?![A-Za-z0-9_\x27])/contractEdge_untouchedForward_freeRayTerm/g;
    s/(?<![A-Za-z0-9_\x27])paper2022FusedForward_actualisation(?![A-Za-z0-9_\x27])/contractEdge_fusedForward_actualisation/g;
    s/(?<![A-Za-z0-9_\x27])canonicalResidualRawStar(?![A-Za-z0-9_\x27])/fusedRawStar/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpandedIndex(?![A-Za-z0-9_\x27])/nondeletingToExpandedIndex/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpandedIndex_zero(?![A-Za-z0-9_\x27])/nondeletingToExpandedIndex_zero/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpandedIndex_succ(?![A-Za-z0-9_\x27])/nondeletingToExpandedIndex_succ/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpandedIndex_injective(?![A-Za-z0-9_\x27])/nondeletingToExpandedIndex_injective/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpandedIndex_not_surjective(?![A-Za-z0-9_\x27])/nondeletingToExpandedIndex_not_surjective/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpanded(?![A-Za-z0-9_\x27])/nondeletingToExpanded/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpanded_position(?![A-Za-z0-9_\x27])/nondeletingToExpanded_position/g;
    s/(?<![A-Za-z0-9_\x27])paper2022ToExpanded_value(?![A-Za-z0-9_\x27])/nondeletingToExpanded_value/g;
    s/(?<![A-Za-z0-9_\x27])paper2022OldEdgeSideRay(?![A-Za-z0-9_\x27])/retainedTemplateEdgeSideRay/g;
    s/(?<![A-Za-z0-9_\x27])paper2022OldEdgeSideRay_position(?![A-Za-z0-9_\x27])/retainedTemplateEdgeSideRay_position/g;
    s/(?<![A-Za-z0-9_\x27])paper2022OldEdgeSideRay_value(?![A-Za-z0-9_\x27])/retainedTemplateEdgeSideRay_value/g;
    s/(?<![A-Za-z0-9_\x27])paper2022_oldTemplate_forces_endpoint_value(?![A-Za-z0-9_\x27])/retainedTemplate_forces_endpoint_value/g;
    s/(?<![A-Za-z0-9_\x27])paper2022_no_changed_endpoint_at_oldPort(?![A-Za-z0-9_\x27])/retainedTemplate_no_changed_endpoint_at_oldPort/g;
    s/(?<![A-Za-z0-9_\x27])paper2022_oldRay_expanded_instance(?![A-Za-z0-9_\x27])/retainedTemplateRay_expanded_instance/g;
    s/(?<![A-Za-z0-9_\x27])canonicalResidualConstellation(?![A-Za-z0-9_\x27])/fusedOccurrenceExpandedConstellation/g;'
```

### Batch 5: `IndexBijection` (#135, 3b)

`IndexIso` is a bare bijection between index types. It preserves no structure, like `VariablePermutation`, so #135 renames it `IndexBijection`. #142 renames it together with its namespace (`identity`, `symm`, `trans`, `ofTwo`, `ofUnique`, `sum`, `subtypeIff`), and `positiveSourceIndexIso` becomes `positiveSourceIndexBijection`. Functions named after the bijection they return, such as `contractEdgeFreePortIso` and `DiagramOverIso.freePortIso`, kept their names until batch 6.

It changes no module and no statement: comparing the elaborated type of all 2,241 public declarations of the three libraries and the bridge, before and after and up to the renaming, finds no difference.

A branch written against the old names can be updated mechanically, from the checkout root. Only tracked Lean files that use them are edited:

```sh
git grep -lzP '(?<![A-Za-z0-9_\x27])(IndexIso|positiveSourceIndexIso)(?![A-Za-z0-9_\x27])' -- '*.lean' |
  xargs -0 perl -pi -e '
    s/(?<![A-Za-z0-9_\x27])IndexIso(?![A-Za-z0-9_\x27])/IndexBijection/g;
    s/(?<![A-Za-z0-9_\x27])positiveSourceIndexIso(?![A-Za-z0-9_\x27])/positiveSourceIndexBijection/g;'
```

### Batch 6: `Bijection` and `Isomorphism` names (#143)

After #142, `Iso` in a name could mean a bare bijection or a real isomorphism. #145 spells out both, as the other structure names are spelled out (`GraphHomomorphism`, `DiagramEmbedding`, `VariablePermutation`):
- **Bijections (#143, part A).** 17 public declarations that return or consume a bare `IndexBijection` go from `…Iso` to `…Bijection`:
  - the free-port bijections: `freePortIso` on `DiagramOver.ContractionStep`, `DiagramOver.TwoStepContraction`, `DiagramOverIso` and `ContractionStage.Move`, with `freePortIso_eq_trans`, `crossOrderFreePortIso`, `contractEdgeFreePortIso`, `contractedFreePortIso` and `thesisContractEdgeFreePortIso`;
  - the port, vertex and position bijections: `contractedPortIso`, `fusedStarPortIso`, `loopFusedPortIso`, `contractLoopVertexIso`, `nonloopContractedVertexIso` and `loopFusionPositionsIso`;
  - `IndexEmbedding.ofIso`, which becomes `IndexEmbedding.ofBijection`, and the calibration's `classesIsoBool`, which becomes `classesBijectionBool`.

  The private `IndexEmbedding.toIso` becomes `toBijection`.
- **Isomorphisms.** `DiagramIso` and `DiagramOverIso` become `DiagramIsomorphism` and `DiagramOverIsomorphism`, together with their namespaces. `DiagramEmbedding.ofIso`, which takes a `DiagramOverIso`, becomes `DiagramEmbedding.ofIsomorphism`. This amends #143's part C, which kept the short names. Theorem names keep the short word, as in `sourceDiagram_eq_of_iso` and `rayInjective_iso_iff`. After this batch, every `iso` left in a declaration name denotes a real isomorphism.

It changes no module and no statement. Every changed line of Lean code is its old line with the new names. Docstrings change only in prose: one stale reference is corrected, and twelve that called a bare bijection an isomorphism now say bijection, as do six study notes. Comparing the elaborated types of all 2,266 public declarations of the three libraries and the bridge, before and after and up to the renaming, finds no difference. In the batch tables above, old names are as they were, and new names are in the current spelling.

A branch written against the old names can be updated mechanically, from the checkout root. Only tracked Lean files that use them are edited. The last three substitutions rename the two `ofIso` definitions, which are declared inside their namespaces, and the private `toIso`:

```sh
git grep -lzP '(?<![A-Za-z0-9_\x27])(freePortIso|freePortIso_eq_trans|crossOrderFreePortIso|contractEdgeFreePortIso|contractedFreePortIso|thesisContractEdgeFreePortIso|contractedPortIso|fusedStarPortIso|loopFusedPortIso|contractLoopVertexIso|nonloopContractedVertexIso|loopFusionPositionsIso|classesIsoBool|DiagramIso|DiagramOverIso|ofIso|toIso)(?![A-Za-z0-9_\x27])' -- '*.lean' |
  xargs -0 -r perl -pi -e '
    s/(?<![A-Za-z0-9_\x27])(freePort|crossOrderFreePort|contractEdgeFreePort|contractedFreePort|thesisContractEdgeFreePort|contractedPort|fusedStarPort|loopFusedPort|contractLoopVertex|nonloopContractedVertex|loopFusionPositions)Iso(?=_eq_trans(?![A-Za-z0-9_\x27])|(?![A-Za-z0-9_\x27]))/$1Bijection/g;
    s/(?<![A-Za-z0-9_\x27])classesIsoBool(?![A-Za-z0-9_\x27])/classesBijectionBool/g;
    s/(?<![A-Za-z0-9_\x27])(Diagram|DiagramOver)Iso(?![A-Za-z0-9_\x27])/$1Isomorphism/g;
    s/IndexEmbedding\.ofIso(?![A-Za-z0-9_\x27])/IndexEmbedding.ofBijection/g;
    s/DiagramEmbedding\.ofIso(?![A-Za-z0-9_\x27])/DiagramEmbedding.ofIsomorphism/g;
    s/^def ofIso \{α β : Type\}/def ofBijection {α β : Type}/;
    s/^def ofIso \{δ ε : DiagramOver /def ofIsomorphism {δ ε : DiagramOver /;
    s/\.toIso(?![A-Za-z0-9_\x27])/.toBijection/g;'
```

## 6. Declarations to retire, and a check of #81

### Retired on purpose

None of these is a theorem implied by another. Each is an interface or a construction, retired because something else now does its job (§1). Retiring one claims no equivalence with what does its job. #89 removed them all on 20 October 2026. It deleted `CertifiedResidualTwoGates`, which held nothing else, and renamed the two modules left without their namesakes: `CanonicalResidualDiagramObligations` became `CanonicalResidualConstellation`, and `CanonicalRetainedEdgeRouting` became `CanonicalResidualVertexLabels`.

| Declaration (module) | Kind | What does its job now |
| --- | --- | --- |
| `DiagramOver.CanonicalPrefixResidualObligations` (`CanonicalResidualDiagramObligations`) | Interface: three obligations stated for the routed rays below | `DiagramOver.objectiveCanonicalResidualCarrier` (`ObjectiveCanonicalResidualDiagram`) fills the same carrier, `DiagramOver.PrincipalPrefixResidualCarrier`, using the traced rays, and proves all three fields for them: <ul><li>prefix shape: `DiagramOver.principal_certifiedResidual_prefixRays`, carried over by `DiagramOver.canonicalTracedRetainedRay_value_eq_certified`;</li><li>erasure provenance: `DiagramOver.principal_certifiedRetainedRay_erasedProvenance`;</li><li>port reflection: `DiagramOver.canonicalTracedRetainedRay_reflectsOldPort`.</li></ul> The obligations themselves, about the routed rays, stay unproved, and nothing uses them. |
| `DiagramOver.CanonicalCertifiedResidualGates` (`CertifiedResidualTwoGates`) | Interface | The same construction. Its only user is the next row. |
| `DiagramOver.CanonicalObjectivePortReflection` (`CertifiedObjectivePrefixReduction`) | Interface | The same construction, which proves port reflection for the traced rays. Nothing uses it. |
| `DiagramOver.canonicalRetainedSourceRay`, `DiagramOver.nonloopRetainedSourceRayAtOldPort`, `DiagramOver.loopRetainedSourceRayAtOldPort` (`CanonicalRetainedEdgeRouting`) | Construction: rays routed by old port, with no proved port guarantee | <ul><li>**Replacement:** the traced rays, `DiagramOver.canonicalTracedRetainedRay` (`CanonicalTracedRetainedRays`), with `DiagramOver.canonicalTracedRetainedRay_port`, under which each new position decodes to its old port, and `DiagramOver.canonicalTracedRetainedRay_reflectsOldPort`.</li><li>**Uses:** every use of the routed rays is inside the first row's structure.</li><li>**Not a replacement:** the value-certified rays, `DiagramOver.canonicalValueCertifiedRetainedRay`. They have the same value but may sit at a duplicate position.</li></ul> |
| `DiagramOver.objectivePaper2022ResidualDiagramOver` and its presentation (`Paper2022StrictDescent`) | Construction under the premise `DiagramOver.Paper2022UntouchedStable` | <ul><li>**Replacement:** the more general `DiagramOver.contractEdge` (#48), which needs no such premise and lands in the same constellation.</li><li>**No equivalence claimed:** no theorem says the two diagrams agree when the premise holds.</li><li>**Uses:** nothing uses the restricted construction.</li></ul> |

#91 deleted two more modules on the same terms, as #81 had proposed:
- **`CanonicalPortTraceInjectivity`.** Its injectivity theorems are about port maps defined only in that module (`DiagramOver.nonloopSourcePortOriginal` and its loop counterpart). `DiagramOver.canonicalPortDecode_injective_on_some` (`Paper2022PortDecoderUnique`, now `ContractionPortDecoder`) proves the injectivity that the residual diagram actually uses, for the decoder.
- **`FusionConstellation`.** Its shifted constellations are a retired construction. `DiagramOver.withFusedStar`, with the canonical fused star, does the job now, and no equivalence is claimed.

#104 retired the occurrence-expanded residual diagram on the same terms. `contractEdge` is now built directly over Φ+φ (§5), so the residual, and everything that served only it, had no job left. The table above names the traced construction as the replacement in several rows; #104 retired that construction too, and the direct step now does its job.

| Declaration (module) | Kind | What does its job now |
| --- | --- | --- |
| `DiagramOver.objectiveCanonicalResidualCarrier`, `DiagramOver.objectiveCanonicalResidualPresentedDiagram`, `DiagramOver.objectiveCanonicalResidualDiagramOver` (`ObjectiveCanonicalResidualDiagram`) | Construction: the residual diagram, over the occurrence-expanded constellation | `DiagramOver.contractEdgeRealisation` (`ContractionResidual`), which realises the surviving edges over Φ+φ itself |
| `DiagramOver.objectivePaper2022InstanceRelabelling` (`ContractionResidual`) | Construction: the relabelling of the residual into Φ+φ | The same realisation. `DiagramOver.contractEdge` is its diagram. |
| `DiagramOver.PrincipalPrefixResidualCarrier` (`PrincipalPrefixResidualCarrier`) and `DiagramOver.PrefixResidualCertificate` (`PrefixResidualRealisation`), with their conversions | Interfaces: prefix shape and erased provenance of the residual's rays | `DiagramOver.substitutedEdgeSide_prefix`, `DiagramOver.substitutedEdgeSide_underlying` and `DiagramOver.substitutedEdgeSide_dual` (`ContractionResidual`), stated for the substituted old rays themselves |
| `DiagramOver.canonicalTracedRetainedRay` and its lemmas (`CanonicalTracedRetainedRays`, `TracedRetainedSourceRays`); `DiagramOver.canonicalValueCertifiedRetainedRay` and its lemmas (`RetainedEdgeCertifiedValues`) | Constructions: the residual's rays | `DiagramOver.contractEdgeRay`, with `_instance`, `_port` and `_selectedColour` (`ContractionResidual`) |
| `DiagramOver.principal_certifiedResidual_prefixRays` (`CertifiedObjectivePrefixReduction`), `DiagramOver.principal_certifiedRetainedRay_erasedProvenance` (`CanonicalRayErasedProvenance`) | Theorems about the certified rays | `DiagramOver.substitutedEdgeSide_prefix` and `DiagramOver.substitutedEdgeSide_underlying` |
| `DiagramOver.canonicalResidualVertexLabel` (`CanonicalResidualVertexLabels`) | The residual's vertex labels | `DiagramOver.shiftedContractionVertexLabel` (`ContractionConstellation`), the labels in Φ+φ |
| `DiagramOver.objectiveCanonicalResidual_correct2022` (`CanonicalResidualCorrectness`), `DiagramOver.paper2022InstanceRelabelling_coherentValue` (`ContractionCorrectness`) | Theorems: the residual's correctness, and the coherent instances that carried it to Φ+φ | `DiagramOver.contractEdge_correct2022`, proved without the residual, and `DiagramOver.contractEdge_edgeSide_instance` (`ContractionCorrectness`) |
| `DiagramOver.objectiveCanonicalResidual_incidenceInjective` (`ContractionRayInjectivity`), `DiagramOver.objectiveCanonicalResidual_prefixOnly` (`ContractionIteration`) | Theorems about the residual | `DiagramOver.contractEdge_rayInjective` and `DiagramOver.contractEdge_prefixOnly`, proved without the residual |
| `DiagramOver.paper2022_endpoint_instance_exists`, `DiagramOver.canonicalTracedRetainedRay_oldTemplate_instance` (`ContractionDescent`) | Lemmas for the relabelling | `DiagramOver.contractEdgeRay_exists` (`ContractionResidual`) |
| `DiagramOver.objectivePaper2022AlphaResidualPresentedDiagram`, `DiagramOver.objectivePaper2022AlphaResidualDiagramOver` (`Paper2022AlphaDescent`) | Construction: a coherent-α descent of the residual into Φ+φ | Nothing: the step needs no descent. The module's criterion and obstruction theorems stay. |
| `DiagramOver.contractEdgeDirect`, `DiagramOver.contractEdgeDirect_correct2022`, `DiagramOver.contractEdgeDirect_eq`, `DiagramOver.objectivePaper2022InstanceRelabelling_selectedRay_eq`, `IndexedRay.eq_of_position` (`ContractionDirect`, #98) | The direct step while the residual still existed, and its equality with the old step | `DiagramOver.contractEdge` and `DiagramOver.contractEdge_correct2022` |

#104 moved six declarations, unchanged, because the step or a kept finding still uses them:
- to `ContractionDescent`:
  - `IndexedRay.exists_sourceIndex_transport` (from `CanonicalTracedRetainedRays`);
  - `DiagramOver.expandedOldEdgeSideRay_value` (from `RetainedEdgeCertifiedValues`);
- to `ContractionCorrectness`: `ScopedTerm.subst_fromTerm_constant` (from `CanonicalResidualCorrectness`);
- to `RetainedEdgeOldRayValues`: `DiagramOver.oldEdgeSideScopedTerm_eq` (from `CanonicalRayErasedProvenance`);
- to `ContractionGraph`: `DiagramOver.retainedEdge_newVertex_eq` (from `CanonicalResidualVertexLabels`);
- to `RayDuality`: `HasSelectedColour.subst` (from `ContractionDirect`).

`PresentedDiagram.relabelByRawStars` (#45), which the residual also used, has a user again: since #111, `ContractionThesisUpdate` uses it to carry the step's diagram over to the thesis's updated constellation.

#134 retired `PresentedDiagram.InstanceRelabelling` (#48, #49) on the same terms, after #123 left the choice open: keep it as a finding, or retire it. It is a construction, not a finding. It moves a presented diagram, with the same graph, to another constellation, along substitution instances at the edge ends. Its one job was to carry the residual diagram into Φ+φ, and #104 retired the residual. Its lemmas transfer correctness, ray-injectivity, the objective fragment and ports along it. No equivalence is claimed with what now does the job.

| Declaration (module) | Kind | What does its job now |
| --- | --- | --- |
| `PresentedDiagram.InstanceRelabelling`, with `.toPresentedDiagram` and `.toDiagramOver` (`ContractionDescent`) | Construction: a diagram moved to another constellation along substitution instances | `DiagramOver.contractEdgeRealisation` (`ContractionResidual`), a `DiagramOver.ResidualEdgeRealisation` (`ContractionResidualEdges`), builds the step's diagram over Φ+φ directly |
| `PresentedDiagram.InstanceRelabelling.correct2022_of_coherent` (`ContractionCorrectness`) | Theorem: correctness carried along one instance per vertex | `DiagramOver.contractEdge_correct2022`, with the instance `DiagramOver.contractionVertexInstance` at each contracted vertex |
| `PresentedDiagram.InstanceRelabelling.portAtEdgeSide_eq`, `PresentedDiagram.InstanceRelabelling.rayInjective` (`ContractionRayInjectivity`) | Theorems: the relabelling keeps ports, hence ray-injectivity | `DiagramOver.contractEdge_rayInjective` |
| `PresentedDiagram.InstanceRelabelling.objectivePrefixOnly` (`ContractionIteration`) | Theorem: the objective fragment reflected through the instances | `DiagramOver.contractEdge_prefixOnly` |

The helpers these proofs shared stay, because the step's own proofs use them: `SourceDualDescent.dual_of_subst`, `ScopedTerm.subst_fromTerm_underlying_instance` and `Term.selectedPrefix_of_subst`.

### Kept although nothing uses them

- **`DiagramOver.Paper2022UntouchedStable`** (`Paper2022StrictDescent`, now `ContractionDescent`): `Paper2022AlphaDescent` uses it.
- **`DiagramOver.paper2022_rawStarAgreement_iff`** (`Paper2022StrictDescent`): #45's criterion for when a diagram descends to Φ+φ unchanged. It is a finding.
- **The obstruction theorems of `Paper2022LinkedPortObstruction`** (#45), such as `DiagramOver.retainedTemplate_no_changed_endpoint_at_oldPort`: findings.
- **`DiagramOver.principalProblemSolution_exists_nullary` and `DiagramOver.contractEdge_principal_nullary`** (`NullaryPrincipalUnification`): the main library's only existence results with no extra hypothesis, because #60's general result is in the bridge.

### Where #81 disagrees with these roles

#81's libraries agree with the roles above except for two modules:
- **`DynamicPortExposure`.** #81 puts it in `Calibration`, but its results are stated in terms of a proposed coloured equation, Y = +g(X). The thesis's §49.27 equation is the erased Y = g(X). By #81's own rule, that makes the module an experiment.
- **`Paper2022OccurrenceExperiment`** (now `OccurrenceSpecialisationFixture`, #229). #81 puts it in `Experiments`, but it tests the sources' own nondeleting Φ+φ: an unchanged template cannot carry two different specialisations. That makes it calibration.

#91, which replaced #81, places both modules by role.

Two more modules are calibration with a caveat:
- `StageTwoResidual` works under a proposed repair of thesis §49.52, reading "n > 1" as "n ≥ 1".
- `ContractionSourceLabels` diagnoses thesis §49.33, but also states a labelled alternative policy.

