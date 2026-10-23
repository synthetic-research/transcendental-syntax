# Module and API ownership blueprint

19 October 2026. Snapshot: `main` at `902a59b`, which has 134 primary modules, counting the `Correspondence` bridge. The "#81" column shows where open PR #81 (head `218f6aa`) would put each module. `FiniteModel` is out of scope.

This is the first deliverable that #82 (§5) asks for: which module and declaration owns what, with explicit old→new names. It also covers #82's two P0 items:
- a map from the sources' notions and claims to canonical Lean declarations (§2);
- a precise account of the diagram-domain variants (§3).

The document itself changed no Lean code. Renames, moves and retirements happen in the small batches of §5, each checked by building. Batch 1 was applied on 20 October 2026 (#84, #85, and #88 for the `Correspondence` rename), batch 2's renames the same day (#87), and batch 3's retirements in #89. #91 then created the three libraries by role, replacing #81, and #92 made the root aggregate import only the public-theory modules. Batch 3's family merges followed in #94, #95 and #96, and #97 split the bridge by stage. §2 and §3 use the new names. §4 keeps the old names in its first column, as the mapping, and adds rows for the modules created since: `PrincipalUnification` (batch 1) and `ContractionStep` (#86).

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


Totals at `902a59b`: 46 P, 62 S, 17 C and 9 X, for 134 modules. Batch 1 added `PrincipalUnification` and #86 added `ContractionStep`, both P, giving 136 modules and 48 P. #89 then deleted `CertifiedResidualTwoGates` (S), giving 135 modules and 61 S. #91 deleted `CanonicalPortTraceInjectivity` and `FusionConstellation` (S) and split `ExternalOpenPairFixture` (C) out of `ExternalOpenPairObservations`, giving 134 modules: 48 P, 59 S, 18 C and 9 X. #94 merged 17 modules into 6, giving 123, and #95 merged 12 into 4, giving 115, and #96 merged 17 into 4, giving 102. The main library went from 107 modules to 75. #97 split the bridge into five modules, giving 106, and #98 added `ContractionDirect` (P), giving 107. #104 retired the occurrence-expanded residual diagram: it deleted ten supporting modules and folded `ContractionDirect` into `ContractionResidual`, giving 96, and #111 added `ContractionThesisUpdate` (P), giving 97, and #119 added the calibration `ThesisUpdateRepeatedPath` (C), giving 98. #130, part 2 of batch 4, merged, split or renamed eight supporting modules, so there are now 93: 43 P, 22 S, 19 C and 9 X, with 65 in the main library. #136 added `Execution` (P), giving 94: 44 P, 22 S, 19 C and 9 X, with 66 in the main library. #138 added the calibration `ExecutionMultiplicity` (C), giving 95. #139 added `ContractionActualisation` (P) and `ContractionScopes` (S), giving 97: 45 P, 23 S, 20 C and 9 X, with 68 in the main library. #140 added `ContractionSequence` (P) and the calibration `ContractionRun` (C), giving 99: 46 P, 23 S, 21 C and 9 X, with 69 in the main library. #141 added the calibration `TwoPlusTwo` (C), giving 100: 46 P, 23 S, 22 C and 9 X. #144 added the calibration `TemplateSimpleCensus` (C), giving 101: 46 P, 23 S, 23 C and 9 X.

## 2. From the sources to Lean

Each row names a source notion or claim, its canonical declarations with their modules, and its status. "Proved" means proved in Lean, under the hypotheses given. All declarations are in the namespace `TranscendentalSyntax.SourceStellar`.

### Syntax and identity

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2022 Defs 2.1–2.3, 2.6; thesis §§48.2, 48.7, 48.10, 48.14 | `Signature`, `Term`, `RawStar`, `RawConstellation` (`Syntax`) | Defined. Nested colours, any arity, and repeated rays and stars are all allowed. |
| ES2022 Notation 2.4, Convention 2.5; thesis §48.12 | `AlphaEq`, `alphaSetoid`, `Constellation`, `quotientOfRaw` (`Syntax`); `quotientOfRaw_eq_iff_renaming` (`ConstellationIdentity`) | Defined, reading α-equivalence as bijective renaming. Read literally, the relation is not symmetric (`AlphaCounterexamples`). |
| ES2022 Def 2.3 with Convention 2.5; thesis §§48.10, 48.13 (stars up to α and reindexing) | `RawStar.Variant`, `UnorderedAlphaStar`, `UnorderedAlphaStar.empty`, `RawStar.variant_iff_alphaEq` (`ConstellationIdentity`); `VariablePermutation.exists_extending` (`Syntax`) | Defined. Both sources index a star by an arbitrary finite set (the thesis writes it as an unordered sequence), and ⇓δ is indexed by free(δ), so the stars of different diagrams compare up to reindexing as well as α. Two raw stars are variants exactly when, after reindexing one, they are equal in `AlphaStar`. |
| ES2022 Def 2.6 with Convention 2.5; thesis §48.14 (presentations of a constellation) | `RawStar.VariantMap`, `RawConstellation.Occurrence`, `RawConstellation.starAt`, `RawConstellation.PresentationEquiv` with `refl`, `symm`, `trans` and `rename`, `RawConstellation.PresentationEquivalent`, `RawConstellation.presentationEquivalent_of_quotient_eq`, `Constellation.PresentationEquivalent` (`ConstellationIdentity`); `ConstellationPresentations` (`Calibration`) | Defined (#135, gate 1): a bijection of the occurrences, and a variant map of the star at each, so the variables, the order of each star's rays and the indices of the occurrences can all change. Duplicates stay distinct occurrences. It is data, with identity, inverse and composition, and two raw presentations of one `Constellation` are equivalent. It is weaker than equality of constellations: `[a] + [b]` and `[b] + [a]` are equivalent but different. Transport of diagrams across it is gate 2. |
| ES2022 Notation 2.10 (`⊎`, the disjoint union of constellations, used in Def 3.15, Lemma 3.17 and Def 5.1) | `RawConstellation.ofList`, `RawConstellation.disjointUnion`, `RawConstellation.disjointUnionOccurrences`, `RawConstellation.disjointUnion_starAt`, `RawConstellation.PresentationEquiv.ofOccurrences`, `RawConstellation.PresentationEquiv.viaIndex`, `RawConstellation.PresentationEquiv.disjointUnion`, `RawConstellation.disjointUnion_comm`, `RawConstellation.disjointUnion_assoc`, `RawConstellation.disjointUnion_empty_left`, `RawConstellation.disjointUnion_empty_right`, `Constellation.disjointUnion`, `quotientOfRaw_disjointUnion`, `Constellation.PresentationEquivalent.disjointUnion`, `Constellation.disjointUnion_comm`, `Constellation.disjointUnion_assoc`, `Constellation.disjointUnion_empty_left`, `Constellation.disjointUnion_empty_right` (`ConstellationUnion`); `ConstellationPresentations.ab_eq_union`, `ConstellationPresentations.union_comm_equivalent`, `ConstellationPresentations.aa_eq_union`, `ConstellationPresentations.union_duplicate_not_equivalent`, `ConstellationPresentations.union_emptyStar_not_equivalent` (`Calibration`) | Defined, interleaving the two families' indices, so each star of each side is a separate occurrence, even when equal, or empty. Its occurrences are the disjoint sum of the two sides', with the same stars. It descends to `Constellation` and respects equivalence of presentations on each side, and, on presentations and on constellations, it is commutative and associative with the constellation with no star as its unit, up to equivalence: the interleaving is a choice of presentation. |
| ES2022 Defs 2.14 and 2.16 across presentations (#135, gate 2, structural part) | `IndexedRay.occurrence`, `IndexedRay.position`, `RawConstellation.rayAt`, `PresentationEquiv.ray`, `PresentationEquiv.edge`, `PresentationEquiv.homomorphism`, `PresentationEquiv.presentation`, `PresentationEquiv.port`, `PresentationEquiv.presentedDiagram`, `DiagramOver.transport`, `DiagramOver.transport_rayInjective` (`PresentationTransport`); `ConstellationPresentations.link_transport_labels` (`Calibration`) | Defined: a diagram over one presentation is transported to an equivalent one, keeping its graph. A ray moves to the corresponding occurrence and position, with its value renamed by its star's permutation, and a dependency edge is transported with duality for its renamed rays. The simple ray-link condition and ray-injectivity are transported. Free ports, correctness and actualisation, and classes of diagrams with their extension and saturation, are in the next rows. |
| ES2022 Defs 2.21 and 2.23, and Notation 2.18, across presentations (#135, gate 2, free ports and correctness) | `PresentationEquiv.vertexPermutation`, `DiagramOver.transport_underlyingEquation`, `DiagramOver.transport_correct2022_iff`, `DiagramOver.portAvailable_iff`, `DiagramOver.transportFreePortBijection` (`PresentationTransport`); `ConstellationPresentations.triangle_transport_labels`, `triangle_transport_ports`, `triangle_transport_values`, `triangle_transport_freePort`, `triangle_transport_rayInjective_correct` (`Calibration`) | Proved: a transported diagram's equations are the original ones with each vertex's variables renamed by its star's permutation, so it is correct exactly when the original is. Its free ports correspond one to one with the original's, each moved by its star's ray bijection. The calibration changes all three things at once (rotated occurrences, swapped rays, a separate renaming per star) on a diagram whose centre star shares a variable between its two rays, and checks the labels, positions, renamed values and free port. |
| ES2022 Def 2.23 (actualisation) across presentations (#135, gate 2, actualisation) | `DiagramOver.PrincipalProblemSolution.transport`, `DiagramOver.PrincipalProblemSolution.untransport`, `DiagramOver.transport_principal_iff`, `DiagramOver.freeRayTerm_eq`, `DiagramOver.transport_freeRayTerm`, `DiagramOver.PrincipalProblemSolution.transport_actualisation`, `DiagramOver.transport_outputEquivalentAlong`, `DiagramOver.transport_outputVariant` (`PresentationActualisation`); `ScopedTerm.subst_renameLocal_forward` (`EquationInvariance`); `ConstellationPresentations.triangle_transport_freeRay`, `ConstellationPresentations.principal`, `ConstellationPresentations.triangle_principal_actualisation` (`Calibration`) | Proved: principal solutions correspond, each vertex's variables read through its star's permutation, so a diagram has one exactly when its transport does. A transported free ray is the original one renamed, and the transported solution actualises it to exactly the original actualisation. Whatever principal solutions are chosen on the two sides, the outputs are equivalent along the free-port bijection, so they are variants: one renaming of the variables, injective and shared by every free ray. In the calibration, an explicit principal solution of the triangle actualises its free `+q(Y)` to itself, before and after transport. Extension and saturation are in the next row, and the execution's classes and entries in the gate 3 row. |
| ES2022 Def 2.19 across presentations (#135, gate 2, extension and saturation) | `PresentationEquiv.Fixes`, `PresentationEquiv.Agree`, `DiagramOverIsomorphism.transport`, `DiagramEmbedding.transport`, `DiagramOver.transportFixesIsomorphism`, `DiagramOver.transportTransIsomorphism`, `DiagramOver.represent`, `SourceDiagram.transport`, `SourceDiagram.transportBijection`, `SourceDiagram.transport_presented`, `SourceDiagram.transport_refl`, `SourceDiagram.transport_trans`, `SourceExtension.transport`, `SourceExtension.transport_iff`, `SourceDiagram.rayInjective_transport_iff`, `RayInjectiveSaturated.transport_iff` (`PresentationSaturation`); `PresentationClasses.single_ne`, `PresentationClasses.duplicate_transport_exchanges`, `PresentationClasses.refl_transport`, `ConstellationPresentations.triangle_class_transport` (`Calibration`) | Proved: classes of diagrams correspond one to one across an equivalence of presentations. A class is transported by renaming any representative onto the source presentation and transporting it. Isomorphic and embedded representatives stay so under equivalences that move occurrences and rays alike; transporting along an equivalence that fixes them changes nothing, and transporting twice is transporting along the composite. So transporting back undoes transporting, the identity acts trivially and composites act in turn, as laws on classes. Extension, both ways, ray-injectivity and saturation among ray-injective diagrams are transported. On the triangle of `ConstellationPresentations`, which changes all three things at once, the class of the diagram is transported to the class of its transport, whatever α-representative presents it (`ConstellationPresentations.triangle_class_transport`). The correspondence depends on the equivalence: on `[+c] + [+c]`, swapping the two occurrences exchanges the classes of the two one-vertex diagrams, which are different. |

### Rays and diagrams

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2022 Def 2.11; ES2020 Def 15; thesis §49.7 | `Dual`, `HasSelectedColour`, `dual_rename_iff` (`RayDuality`) | Defined, with the two rays renamed apart, which is how #58 reads ES2022 Example 2.13. `Dual` is not stable under substitution (`DualitySubstitutionCounterexample`). |
| ES2022 Prop 2.12 | `Term.opposite_opposite`, `Dual.symm`, `not_dual_self` (`RayDuality`) | Proved, new in #202: duality is symmetric, by flipping every polarity in a unifier's images and exchanging its even and odd variables, and no ray is dual to itself, since a term with a selected colour has the same shape as its opposite, with the opposite polarity at that colour's head, so the two never unify. ES2022 says ⋈_A is "not reflexive"; irreflexivity is the stronger statement proved here. |
| ES2022 Defs 2.14, 2.16; ES2020 Defs 16, 18; thesis §§49.10, 49.16 | `FiniteMultigraph`, `GraphHomomorphism`, `DiagramPresentation`, `SimpleRayLinks`, `PresentedDiagram` (`Diagrams`); `DiagramOver`, `SourceDiagram` (`DiagramQuotient`) | Defined, with ray ports indexed by occurrence. §3 compares the other readings. |
| Countability of diagram classes (#135, gate 4) | `listCode`, `listCode_injective`, `pow_mul_odd_inj`, `IndexedRay.ext_position`, `DependencyEdge.ext_positions`, `PresentedDiagram.code`, `PresentedDiagram.code_injective`, `DiagramOver.onRaw`, `DiagramOver.onRaw_class`, `SourceDiagram.rep`, `SourceDiagram.code`, `SourceDiagram.code_injective`, `SourceDiagram.natCode`, `SourceDiagram.natCode_injective` (`DiagramCodes`); `ConstellationPresentations.link_code`, `ConstellationPresentations.triangle_codes`, `PresentationClasses.single_codes`, `PresentationClasses.single_natCode_ne` (`Calibration`) | Proved: a diagram presented on a raw constellation is determined by its graph, the occurrences labelling its vertices and the ray positions at its edges' ends, so it has a list of numbers as an injective code. A class is coded by a representative renamed onto the raw constellation, and lists of numbers by numbers (`2^a(2b + 1)`), so the classes of diagrams over a constellation are countable. On `[+c] + [+c]` the two one-vertex classes, whose stars are equal, get different numbers. The code depends on the choice of representatives, and is not invariant under isomorphism or transport; only its injectivity is claimed. `ExecutionConstellation` uses it to place the execution's classes in a constellation. |
| ES2022 Def 2.16 (graphs up to renaming); thesis §49.20 | `DiagramIsomorphism`, `DiagramClass` (`DiagramIdentity`); `DiagramOverIsomorphism` (`DiagramQuotient`) | Defined. Graphs are undirected, so an isomorphism may reverse an edge. |
| ES2022 Notation 2.18; ES2020 Notation 19; thesis §49.21 | `FreePort`, `DiagramClosed`, `SourceDiagram.closed` (`FreeRays`) | Defined per occurrence and ray position. The printed reading, indexed by template, merges the free rays of repeated occurrences, whose values can differ (`RepeatedOccurrenceFreeRays`). |
| ES2022 Def 2.19, Prop 2.20; ES2020 Def 23; thesis §§49.23–49.24 | `SourceExtension`, `sourceExtension_preorder`, `StructurallySaturated` (`DiagramExtension`) | Prop 2.20 proved. What saturation means depends on the reading (§3). |
| ES2022 Def 3.9 (acyclic), Lemma 3.11 (its first step); ES2020 Def 18 | `DependencyDart`, `DependencyWalk`, `DependencyAcyclic`, `DiagramOver.vertex_injective_of_acyclic`, `PresentationEquiv.dart`, `PresentationEquiv.dart_walk`, `PresentationEquiv.dart_reverses_iff`, `DependencyAcyclic.of_presentationEquiv`, `DependencyAcyclic.presentationEquiv_iff`, `DiagramOver.raw_acyclic`, `DiagramOver.vertex_injective_of_acyclicPresentation` (`AcyclicConstellation`); `ConstellationPresentations.triangle_not_acyclic` (`Calibration`); `ForestImmersion.acyclic`, `ForestImmersion.sharedRay_not_injective`, `ForestImmersion.repeated_not_acyclic` (`Calibration`) | Proved, from #124's forest immersion lemma: over a raw constellation whose dependency graph is acyclic, every ray-injective diagram is injective on its vertices. Acyclic means no closed non-backtracking walk of positive length, the standard equivalent of having no cycle when loops and parallel links count; that equivalence is not formalised. Acyclicity does not depend on the presentation: an equivalence of presentations carries non-backtracking walks to non-backtracking walks, both ways (#135, gate 2). So the lemma applies to every diagram over a constellation with some acyclic presentation; on the triangle of `ConstellationPresentations`, a cycle is transported with the presentation. Both hypotheses are needed: an occurrence-simple diagram over a forest can share a ray and repeat a star, and parallel links let a ray-injective diagram repeat one. The rest of Lemma 3.11, finitely many correct saturated diagrams, is not formalised, and needs finite support (next row). |
| ES2022 Lemma 3.11 (its finiteness) and Def 2.6 (countable support) | `InfiniteAcyclic.infinitelyVariable`, `InfiniteAcyclic.no_dependencyEdge`, `InfiniteAcyclic.acyclic`, `InfiniteAcyclic.single_structurallySaturated`, `InfiniteAcyclic.single_saturated`, `InfiniteAcyclic.single_class_injective`, `InfiniteAcyclic.structural_classes_not_finite`, `InfiniteAcyclic.singleClass`, `InfiniteAcyclic.singleClass_injective`, `InfiniteAcyclic.classes_not_finite` (`Calibration`) | Proved, for every signature and selection of colours: with the uncoloured star `[X]` at every index, a countably infinite support as Def 2.6 allows, the dependency graph has no link, so it is acyclic, and the one-vertex diagram on each index is correct and saturated among all diagrams (Defs 2.16, 2.19 and 2.23 as printed), hence also a correct saturated class of the ray-injective domain. Different indices give different classes, so in both domains no numbering of the classes by a finite set is injective. So Lemma 3.11's finiteness fails without finitely many stars, as its proof's step to "finitely many graphs" assumes. The forest lemma does not need finite support. |

### Equations, correctness and actualisation

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2022 Def 2.21; ES2020 Def 22; thesis §49.27 | `ScopedTerm`, `ScopedEquation`, `DiagramOver.underlyingEquation`, `DiagramOver.underlyingProblem`, `DiagramOver.equationsSolvable` (`UnderlyingEquations`) | Defined, with one equation per edge occurrence and one variable scope per vertex. This refines the printed set of equations (#58 A). |
| ES2022 Def 2.23; ES2020 Def 25; thesis §49.34 (correct diagrams) | `DiagramOver.correct2022`, `DiagramOver.correct2020`, `closed_solvable_separates_correctness` (`DiagramCorrectness`); `DiagramOverIsomorphism.correct2022_iff`, `SourceDiagram.correct2022` (`EquationInvariance`) | Defined for both editions. ES2020 also requires a free ray, so the two differ on closed diagrams. |
| ES2022 Example 2.9, Figure 11 (which diagrams are correct) | `TwoPlusTwo.correct2022`, `TwoPlusTwo.not_correct2022_A`, `TwoPlusTwo.not_correct2022_C`, `TwoPlusTwo.templateSimple_A`, `TwoPlusTwo.not_templateSimple_C` (`Calibration`) | Proved: of Figure 11's three paths for `Φ^{2+2}_N`, the one with the rule at two vertices (11(b)) is correct, and those with it at one (11(a)) and three (11(c)) are not: the fact forces the first rule's `X = 0`, and the query's `add(2, …)` then matches only after two rules. These are diagrams in the occurrence-simple reading of Def 2.16. 11(c) is not template-simple, since its two recursion links join the same template ports, so under the literal template reading it is not a diagram, although ES2022 draws it as one. In the ray-injective domain, 11(b) is the only correct saturated class (Execution, below). |
| ES2022 Def 2.23; ES2020 Def 25; thesis §49.34 (actualisation) | `DiagramOver.PrincipalProblemSolution` with its `actualisation` and `actualisations_mutual_instances` (`Actualisation`); `DiagramOverIsomorphism.principalProblemSolution_transport` (`ActualisationInvariance`) | Defined from an explicit principal solution. Any two principal solutions give actualisations that are instances of each other. |

### Unification

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2020 Defs 1–6; ES2022 Appendix A; thesis Appendix B | `ScopedEquation.PrincipalUnifier`, `ScopedEquation.PrincipalFamilySolution` (`PrincipalUnification`) | Defined by universal factorisation. Moved out of `Fusion` in batch 1. |
| Existence, main library | `ScopedEquation.principalVarEquation` (`ScopedElementaryUnification`); `ScopedEquation.principalGroundGround`, `ScopedEquation.principalVarGround` (`ScopedGroundUnification`); `ScopedEquation.singleMGUExists_of_nullary`, `DiagramOver.principalProblemSolution_exists_nullary` (`NullaryPrincipalUnification`); `ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU`, `DiagramOver.principalProblemSolution_exists_of_singleMGU` (`FinitePrincipalMGUExistence`) | Proved for the variable, ground and nullary cases. For other signatures, proved assuming every single equation has a principal unifier (`SingleEquationMGUExists`). |
| Existence, bridge | `ScopedEquation.singleMGUExists_fromCertifiedBinary`, `ScopedEquation.singleMGUExists_fin_certified`, `DiagramOver.principalProblemSolution_exists_certified` (`BinaryUnifierCorrespondence`) | Proved for every signature with no extra hypothesis (#60), but only in the bridge, which the main library does not import. So main-library theorems keep `SingleEquationMGUExists` as a hypothesis. |
| Properties | `ScopedEquation.PrincipalFamilySolution.plain_substitution` (`ObjectiveFragment`); `PrincipalOutsideRenaming.untouched_vertex_renamed` (`PrincipalOutsideRenaming`) | Proved. A principal solution of uncoloured equations is uncoloured. Outside its own equation, a principal unifier only renames variables. |
| Composition (actualising in stages; #135, gate 5) | `ScopedEquation.PrincipalFamilySolution.compose`, `ScopedEquation.PrincipalFamilySolution.solvable_sum_iff` (`EquationReduction`); `PrincipalStages.compose_X`, `PrincipalStages.compose_Y`, `PrincipalStages.stages_unsolvable` (`Calibration`) | Proved: a principal solution of one sub-family, then a principal solution of the other with it substituted, compose to a principal solution of both, and both are solvable exactly when the second is after substitution. It generalises `afterFusion` from one equation to a sub-family. New mathematics, standard in unification theory: the equation side of comparing actualisation in stages with actualisation at once, as partial execution (ES2022 Lemma 3.17, thesis Lemma 64.9) needs. That comparison itself, with its diagrams, ports and saturation, is not proved here, and this does not repair Lemma 3.17 (#180). |

### Fusion and contraction

"Same inputs" means the following, as hypotheses:
- a diagram that is ray-injective (`hi`), objective (`ho`) and correct in the ES2022 sense (`hc`);
- an edge `e₀`;
- a principal unifier `u` of that edge's equation.

These hypotheses restrict the domain. Ray-injectivity is the condition of ES2020 Def 18 and thesis §49.16, but ES2022 Def 2.16 asks only for simple ray links, so results on the same inputs do not cover every diagram the 2022 definitions admit.

| Source | Declarations (module) | Status |
| --- | --- | --- |
| Thesis §49.30 (fusion of two stars); ES2022 Figure 15 | `DiagramOver.fusedStarRay` (`FusionStar`); `DiagramOver.loopFusedRay` (`FusionLoop`) | Defined inside a diagram, with variables scoped by occurrence. Associativity (thesis §49.32) is not formalised. |
| ES2022 Def 2.22; thesis §49.33 (one step on a diagram) | `ScopedEquation.fusionRemainder` (`EquationReduction`); `FiniteMultigraph.contractToFinite` (`ContractionGraph`); `DiagramOver.withFusedStar` (`ContractionConstellation`); `DiagramOver.contractEdge` (`ContractionResidual`) | Defined on the same inputs. The step lands in ES2022's nondeleting Φ+φ, not in the thesis's deleting update. Since #104 it is built directly over Φ+φ, without the occurrence-expanded residual diagram (§5). |
| Thesis §49.33 (its constellation update) | `DiagramOver.thesisContractionConstellation`, `DiagramOver.thesisContractEdge`, `DiagramOver.ContractedTemplatesUnshared`, `DiagramOver.thesisLoopStar`, `DiagramOver.thesisNonloopStar` (`ContractionThesisUpdate`) | Defined on the same inputs, given a fresh index and the condition that no untouched occurrence shares a contracted template. Under that condition, on the contracted diagram, it is the step relabelled, so correctness, ray-injectivity, the objective fragment and the free-port bijection all transfer. The merged vertex's rays are renumbered: the thesis keeps their original indices, and `loopCanonicalRawStar_eq_thesisLoopStar` and `nonloopCanonicalRawStar_eq_thesisNonloopStar` give the bijection. The whole constellations still differ, since the thesis deletes templates that Φ+φ keeps. Without the condition, the printed update deletes another occurrence's star for a non-loop (`thesisContraction_strands`) and changes it for a self-loop (`thesisContraction_rewrites_changes`). The condition need not hold at all: `Calibration.ThesisUpdateRepeatedPath` is a correct diagram on which no edge satisfies it. |
| Properties of one step | `DiagramOver.contractEdge_correct2022` (`ContractionCorrectness`); `DiagramOver.contractEdge_rayInjective` (`ContractionRayInjectivity`); `DiagramOver.ContractionReady.contractEdge`, `DiagramOver.contractEdge_edgeCount_lt` (`ContractionIteration`) | Proved on the same inputs. The result is again correct, ray-injective and objective, and has one edge fewer. |
| The step as one object (§5) | `DiagramOver.ContractionStep`, `DiagramOver.ContractionStep.target`, `DiagramOver.ContractionStep.target_ready`, `DiagramOver.ContractionStep.target_edgeCount_lt`, `DiagramOver.ContractionStep.freePortBijection`, `DiagramOver.ContractionStep.exists_for_edge` (`ContractionStep`) | Defined on the same inputs; its result is `DiagramOver.contractEdge`. The properties are proved. A step at any given edge exists, one whose `edge` is that edge, assuming `SingleEquationMGUExists`, and for every signature in the bridge (`DiagramOver.ContractionStep.exists_for_edge_certified`). |
| Thesis §49.37; ES2022 Lemma 2.24 | `DiagramOver.contractEdge_actualisation_instances`, `DiagramOver.contractEdge_actualisation_outputEquivalent`, `DiagramOver.contractEdge_actualisation_outputVariant`, `DiagramOver.thesisContractEdge_actualisation_instances`, `DiagramOver.thesisContractEdge_actualisation_outputVariant` (`ContractionActualisation`); `DiagramOver.contractEdgeForward`, `DiagramOver.contractEdgeBack` (`ContractionScopes`); `ScopedEquation.familySolvable_fusionRemainder_iff` (`EquationReduction`); `DiagramOver.contractEdgeFreePortBijection` (`ContractionFreePorts`) | Proved on the same inputs, for the nondeleting step: for any principal solutions before and after the step, the outputs are mutual instances along the free-port bijection, so variants. This is conditional on the two principal solutions, and compares scoped families, not `AlphaStar`s. It transfers to the thesis's update (§49.33, `thesisContractEdge`) where `ContractedTemplatesUnshared` holds, which need not hold at all (`Calibration.ThesisUpdateRepeatedPath`). `ContractionRun.secondStep_thesisUpdate_actualisation` instantiates the transfer on a real step, and `ContractionRun.firstStep_templatesShared` shows the premise failing at the run's first step. The proof uses the universal property of principal solutions, not the confluence of unification that the thesis cites (#139, from draft #68). |
| ES2022 Thm 2.25; thesis §49.38 | `ContractionStage`, `ContractionStage.Reaches`, `ContractionStage.Reaches.actualisation`, `ContractionStage.Reaches.actualisation_of_terminal`, `ContractionStage.contraction_reaches_actualisation` (`ContractionSequence`); `ContractionStage.contraction_reaches_actualisation_certified` (bridge); `DiagramOver.contractEdge_one_edge_actualisation` (`ContractionPrincipalSolution`); `DiagramOver.TwoStepContraction.ground_actualisation_cross_order` (`ContractionGroundValues`) | Proved on the same inputs, for the nondeleting step. Every sequence of steps that removes every edge, in any order, has one step per edge and ends at one vertex, whose free rays are the actualisation up to equivalence along the composite free-port bijection. Such a sequence exists assuming `SingleEquationMGUExists`, and for every signature in the bridge. The principal solutions at each stage are part of the sequence. `Calibration.ContractionRun` runs both steps of a three-vertex diagram (#140, from draft #107). `Calibration.TwoPlusTwo` checks ES2022 Example 2.9 (Figures 11(b) and 14): every solution sends `R` to `4`, every principal actualisation is `[4]`, and every contraction sequence ends at `[4]` (#141, from drafts #113 and #126). Figure 14's own run, its three fusions in its order with its unifiers and an explicit principal solution at each stage, is `TwoPlusTwo.figure14_run`, and it ends at `[4]` (`TwoPlusTwo.figure14_ends_at_four`, #153). |
| Thesis §§49.35–49.36 (termination and confluence of contraction) | `DiagramOver.contractEdge_edgeCount_lt`; `DiagramOver.objectiveTwoOrders_exist` (`ContractionTwoStep`); `EquationOrderIndependence.any_two_first_choices_coherent`, `DiagramOver.sourceEquationOrders_actualisations_coherent` (`EquationOrderIndependence`) | Partly proved: <ul><li>each step removes an edge;</li><li>two steps can be taken in either order, with a free-port bijection between the results, assuming `SingleEquationMGUExists`;</li><li>for the equations alone, any solving order gives results that are instances of each other.</li></ul> Open: confluence in general. |
| ES2022 Def 3.9 and the proof of Lemma 3.13 (exact edges); the step of Def 2.22 | `ScopedEquation.variableValued_solution_iff_skeleton`, `ScopedEquation.PrincipalUnifier.variableValued_of_solution`, `DiagramOver.variableValued_of_exactEdge`, `DiagramOver.contractEdge_forward_variableForm`, `DiagramOver.contractEdge_underlyingEquation_variableSkeleton`, `DiagramOver.TwoStepContraction.second_variableValued`, `DiagramOver.SkeletonBalanced`, `ContractionStage.Reaches.variableSkeleton`, `ContractionStage.Reaches.variableForm`, `DiagramOver.contractEdge_forward_variableSkeleton`, `DiagramOver.TwoStepContraction.variableSkeleton_crossOrder` (`ContractionVariableForm`); `RepeatedLeafVariableForm` (`Calibration`) | Proved. Under variable-valued principal unifiers, a step keeps bare-variable free rays bare and every free ray's skeleton. At an exact edge every principal unifier is variable-valued, the per-edge content of the remark in Lemma 3.13's proof that "the solution must always be a renaming", in Notation 2.4's sense of variables to variables. That is not a bijective renaming, since it need not be injective. Exactness of whole constellations is in the next row: literal exactness of a raw presentation is formalised, and depends on the representatives, while no presentation-independent source notion of exactness is. Lemma 3.13's printed equality `Diags_A(Φ) = CSatDiags_A(Φ)` is refuted there; its proof's content, that every diagram is correct, is proved. The two-order statement is conditional on variable-valued unifiers in both orders and concerns skeletons only, not shared variables. |
| ES2022 Def 3.9 and Lemma 3.13 (exact constellations) | `RawConstellation.Exact`, `DiagramOver.correct2022_of_skeletons`, `DiagramOver.correct2022_of_exact`, `RawConstellation.SkeletonExact`, `Constellation.SkeletonExact`, `DiagramOver.correct2022_of_skeletonExact`, `DiagramOver.correct2022_of_exactPresentation`, `RawConstellation.SkeletonExact.presentationEquiv`, `Constellation.SkeletonExact.of_presentationEquivalent`, `Constellation.skeletonExact_iff_of_presentationEquivalent` (`ExactConstellations`); `IndexedRay.unrename`, `DependencyEdge.unrename` (`DiagramIdentity`); `SaturationExamples.exact`, `SaturationExamples.lemma3_13_statement_fails`, `ExactPresentations` (`Calibration`) | Proved: every diagram over an exact constellation is correct, which is what Lemma 3.13's proof shows. More generally, so is every diagram whose equations have two sides with the same skeleton, which does not depend on the stars' representatives. Exactness is stated on a raw presentation, as Def 3.9 reads literally, and depends on it: `[+a(X)] + [−a(X)]` is exact, but renaming one star's `X` gives a presentation of the same constellation that is not. Skeleton-exactness does not depend on the presentation, and any equivalence of presentations (#135), which can also reorder rays and reindex occurrences, keeps it. So it descends to `Constellation`, and if any presentation is exact, every diagram is correct. It is a sufficient condition for correctness, with no converse claimed: `[+p(X), +q(X)] + [−p(Y), −q(Z)]` is skeleton-exact, but no α-representative of it is exact (`ExactPresentations.sharedApart_skeletonExact`, `ExactPresentations.sharedApart_no_exact_representative`). The printed statement `Diags_A(Φ) = CSatDiags_A(Φ)` also claims saturation, which fails: in `SaturationExamples`' exact constellation, with `[+c]` at index 0 and `[−c]` at every other index, the one-vertex diagram `[+c]` is correct but not saturated. The counterexample uses only indices 0 and 1. |

### Observations

| Source | Declarations (module) | Status |
| --- | --- | --- |
| None: these are not the behaviours of ES2022 §5 | `DiagramOver.PrincipalProblemSolution.jointRealisable_iff` (`PrincipalActualisationObservations`); `DiagramOver.PrincipalProblemSolution.externalJointRealisable_iff` (`ExternalGroundJointObservation`) | Proved: the joint values that the free rays can take do not depend on which principal solution is chosen. |

### Execution

On the ray-injective domain of §3, with ES2022's correctness, so closed diagrams count. This restricts ES2022's `Ex`, whose Def 2.16 admits diagrams in which one ray carries several links, and the names say so.

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2022 Notation 2.26; thesis §49.41 (correct saturated diagrams) | `RayInjectiveCorrectSaturatedDiagram` (`Execution`) | Defined: the classes that are ray-injective, saturated over every ray-injective extension, and correct. It counts diagram classes, not construction schedules or output values. |
| ES2022 Def 2.27; thesis §§49.42, 52.3 (execution) | `RayInjectiveCorrectSaturatedDiagram.Presentation` with `output`, `output_variant` and `presentation_nonempty`; `RayInjectiveCorrectSaturatedDiagram.chosenPresentation`; `OutputVariant`, `OutputEquivalent`, `OutputEquivalent.variant`, `outputRawStar`, `outputVariant_iff_outputRawStar_variant`, `outputVariant_iff_alphaStar`, `RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar`, `rayInjectiveExecution`, `rayInjectiveExecution_eq` (`Execution`); `DiagramOver.freePortOrder` (`FreeRays`) | Defined, indexed by class, so two classes with the same output count twice, as §52.3 prints. Every representative and every principal solution of a class give variant outputs: one renaming of the variables, injective and shared by all free rays, and a bijection of free ports. Reified into `RawStar`s, with the free ports ordered, variants are exactly the stars equal up to α and reindexing, and equal in `AlphaStar` once the ports are ordered compatibly. The execution's entry at a class is that star (`rayInjectiveExecution`), the same for every presentation (`rayInjectiveExecution_eq`). A presentation exists assuming `SingleEquationMGUExists`, and for every signature in the bridge (`RayInjectiveCorrectSaturatedDiagram.presentation_nonempty_certified`). A chosen presentation is a means of construction, not the execution. |
| ES2022 Def 2.27 across presentations (#135, gate 3) | `SourceDiagram.correct2022_transport_iff`, `RayInjectiveCorrectSaturatedDiagram.transport`, `RayInjectiveCorrectSaturatedDiagram.transportBijection`, `RayInjectiveCorrectSaturatedDiagram.transport_refl`, `RayInjectiveCorrectSaturatedDiagram.transport_trans`, `RayInjectiveCorrectSaturatedDiagram.Presentation.transport`, `RayInjectiveCorrectSaturatedDiagram.Presentation.transport_output_variant`, `rayInjectiveExecution_transport`, `rayInjectiveExecution_presentationEquiv` (`PresentationExecution`); `TwoPlusTwo.whole_execution_presentations`, `ExecutionMultiplicity.swapNegatives`, `ExecutionMultiplicity.swap_exchanges_classes` (`Calibration`) | Proved: along an equivalence of presentations, the correct saturated classes correspond one to one, and corresponding classes have equal entries, as stars up to α and reindexing. So the ray-injective execution is the same family, reindexed by a bijection of its classes, in every equivalent presentation. The bijection depends on the equivalence, and it keeps classes with equal entries apart: in thesis §52.3's example, swapping the two `[−c(X)]` exchanges the two classes, each with entry `[X]`. The identity acts trivially and composites act in turn. ES2022 Example 2.9's execution is `[4]`, once, in every presentation of `Φ^{2+2}_N`. The execution as a constellation is in the next row. |
| ES2022 Def 2.27, the execution as a constellation (#135, gate 4) | `RawStar.Variant.toVariantMap`, `UnorderedAlphaStar.rep`, `RawConstellation.ofFamily`, `RawConstellation.ofFamily_starAt`, `RawConstellation.ofFamilyOccurrences`, `RawConstellation.ofFamilyEquiv`, `RayInjectiveCorrectSaturatedDiagram.natCode_injective`, `rayInjectiveExecutionRaw`, `rayInjectiveExecutionConstellation`, `rayInjectiveExecutionRaw_occurrences`, `rayInjectiveExecutionRaw_starAt`, `rayInjectiveExecutionRaw_presentationEquivalent_of`, `rayInjectiveExecutionRaw_presentationEquiv`, `rayInjectiveExecutionConstellation_presentationEquivalent`, `rayInjectiveExecutionConstellation_presentationEquivalent_of_eq` (`ExecutionConstellation`); `ExecutionMultiplicity.printed_example_constellation`, `ExecutionMultiplicity.printedExecution`, `ExecutionMultiplicity.execution_equivalent_printed`, `TwoPlusTwo.fourOnce`, `TwoPlusTwo.execution_equivalent_fourOnce` (`Calibration`) | Defined, with a chosen presentation, as #135 decided: the entry of each correct saturated class, as a chosen raw star, at the number coding the class. Only an injective numbering keeps the family, and the codes are injective. Its occurrences are exactly the classes, so classes with equal entries are different occurrences, and thesis §52.3's execution is a constellation with two occurrences, equivalent to the printed `[X] + [X]` itself. ES2022 Example 2.9's is equivalent to `[4]`, once. Any other injective numbering of the classes and any other raw stars for the entries give an equivalent presentation, and so do equivalent presentations of the input, so the execution as a constellation is defined up to the equivalence of gate 1. Composition (Lemma 3.17, Thm 3.18, Def 3.15) is gate 5. |
| ES2022 Lemma 3.17 and Thm 3.18 (#135, gate 5) | `ConfluenceCounterexample.dual_SAB`, `ConfluenceCounterexample.not_dual_SA`, `ConfluenceCounterexample.not_dual_SB`, `ConfluenceCounterexample.census`, `ConfluenceCounterexample.executionEquiv`, `ConfluenceCounterexample.execution_twice`, `ConfluenceCounterexample.pairClass`, `ConfluenceCounterexample.empty_star`, `ConfluenceCounterexample.theorem3_18_fails`, `ConfluenceCounterexample.theorem3_18_fails_swapped`, `ConfluenceCounterexample.proof_step_fails`, `ConfluenceCounterexample.lemma3_17_instance`, `ConfluenceCounterexample.TwoStars.theorem3_18_fails`, `ConfluenceCounterexample.TwoStars.theorem3_18_fails_swapped`, `ConfluenceCounterexample.TwoStars.proof_step_fails`, `ConfluenceCounterexample.TwoStars.lemma3_17_instance`, `ConfluenceCounterexample.Prefix.SA_SB_disjoint`, `ConfluenceCounterexample.Prefix.not_op_closed`, `ConfluenceCounterexample.Prefix.prefixRays`, `ConfluenceCounterexample.Prefix.dual_SAB`, `ConfluenceCounterexample.Prefix.theorem3_18_fails`, `ConfluenceCounterexample.Prefix.theorem3_18_fails_swapped`, `ConfluenceCounterexample.Prefix.proof_step_fails`, `ConfluenceCounterexample.Prefix.lemma3_17_instance` (`Calibration`) | Proved, in the reading of Def 2.11 that `Dual` formalises (each ray has some colour in the set), that Thm 3.18 fails as printed, for any two one-ray stars whose rays are dual, and correctly linked, for `A ∪ B` while no two rays are dual for `A` or for `B` alone (`TwoStars`). In `Φ = [f(+a(X), Y)] + [f(Z, +b(W))]`, with `A = {a}` and `B = {b}`, the two rays are `{a, b}`-dual, but no two rays are `{a}`-dual or `{b}`-dual. So executing for `A`, for `B`, or for one and then the other gives `Φ` again, up to presentation, while `Ex_{A∪B}(Φ)` has a closed class, the two stars linked, whose entry is the empty star. Neither composite is an equivalent presentation of `Ex_{A∪B}(Φ)`, and the proof's step `Ex_{A∪B}(Ex_B(Φ)) = Ex_A(Ex_B(Φ))` fails; Lemma 3.17 with `Φ′ = ∅`, which the proof uses, holds here. The printed statement leaves `Φ′` unbound; the proof takes `Φ′ := ∅`. If Def 2.11 means one colour that both rays have, the two rays are not dual and the example does not bear on Thm 3.18. The rays have internal colours, which Def 2.2 allows but the paper says it does not use (p. 9). Within the prefix-only fragment it fails too, with signed selections not closed under `op`, which Def 2.1's signed colours allow: `[+a(X)] + [−a(Y)]` with `A = {+a}` and `B = {−a}` (`Prefix`). With selections closed under `op`, a link for `A ∪ B` between prefix rays is a link for `A` or for `B` (`prefix_dual_union`), so this obstruction disappears; whether Thm 3.18 then holds is not formalised. Def 3.15 is not formalised. |
| ES2022 Thm 3.18, its proof's step that `Ex_B(Φ)` "already uses all colours in `B`" (#135, gate 5) | `PlainTerm.not_hasSelectedColour`, `HasSelectedColour.of_subst_plain`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource`, `rayInjectiveExecutionRaw_ray`, `rayInjectiveExecutionRaw_no_dependencyEdge`, `rayInjectiveExecution_no_dependencyEdge_of_equivalent`, `rayInjectiveExecutionConstellation_no_dependencyEdge` (`ExecutedColours`); `ExecutionMultiplicity.execution_uses_colour` (`Calibration`) | Proved, under `hMGU`: the execution for `B` has no link for `B`, in any presentation. A ray of the execution is a renamed plain instance of a free ray of a saturated class, since principal solutions are plain, so a link between two of them gives a link of the input at a free ray, which a new occurrence of a star could use. This is for the execution built with the library's `Dual`, where each ray has some colour in `B`, one reading of Def 2.11. That execution has no link where both rays share a colour in `B` either; for an execution built with that duality, the argument is expected to carry over, but that is not formalised. A free ray with a colour in `B` can remain, with nothing to link to. It does not give the proof's next step, `Ex_{A∪B}(Ex_B(Φ)) = Ex_A(Ex_B(Φ))`, which fails under the library's reading (`ConfluenceCounterexample`, #175). `SourceDualDescent.dual_of_subst` and its helpers moved from `ContractionDescent` to `RayDuality`, and `SourceDualDescent.toSource_subst_fromTerm` to `ScopedReification`, with their names, so that this module does not import the contraction modules. |
| ES2022 Lemma 3.17 with `Φ′ = ∅` and `A ⊆ B`; thesis §49.55 (idempotence) (#135, gate 5) | `HasSelectedColour.mono`, `Dual.mono` (`RayDuality`, moved from `ExecutionIdempotence` in #182); `DiagramOver.no_edge_of_unlinked`, `DiagramOver.vertexCount_eq_one_of_unlinked`, `PresentedDiagram.single`, `DiagramOver.single`, `DiagramOver.single_rayInjective`, `DiagramOver.single_correct`, `DiagramOver.single_saturated`, `RayInjectiveCorrectSaturatedDiagram.single`, `unlinkedCensus`, `rayInjectiveExecution_of_single`, `rayInjectiveExecution_single`, `rayInjectiveExecution_unlinked`, `rayInjectiveExecutionRaw_unlinked`, `rayInjectiveExecutionRaw_idempotent`, `rayInjectiveExecutionRaw_execute_sub`, `rayInjectiveExecutionConstellation_execute_sub` (`ExecutionIdempotence`); `ExecutionMultiplicity.execution_idempotent_printed` (`Calibration`) | Proved, under `hMGU`, for every constellation. With no link for `S`, no presentation has one, so every diagram is one star, the correct saturated classes are the occurrences, each entry is the star at its occurrence, and the execution is the constellation again, up to equivalence of presentations. A class of the one-vertex diagram on a star has that star as its entry even when other stars are linked (`rayInjectiveExecution_of_single`, #207). The execution for `B` has no link for `B`, so executing it again for `B`, or for any `A` contained in `B`, gives it back. In this calculus, the case `A ⊆ B` of Lemma 3.17 with `Φ′ = ∅` is an instance, as `A ∪ B` is then `B`; Lemma 5.2 uses Lemma 3.17 with `A ∪ B` all colours. Thesis §49.55 proves idempotence for objective constellations, and §49.57 warns that it can be lost with internal colours. It holds here for every constellation because underlying equations erase every colour (thesis §48.7's formal `⌊·⌋`), so principal solutions are plain; the thesis's worked examples keep inner colours, a discrepancy open on #30, and nothing here settles its behaviour with internal colours or its iterated and hyper execution (§§49.50–49.61). Lemma 3.17 for disjoint `A` and `B` is a separate matter. |
| ES2022 Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 inside the head-coloured fragment; thesis Lemma 64.9 and Thm 64.10 (#135, gate 5) | `PreExecutionCounterexample.SA_SB_disjoint`, `PreExecutionCounterexample.selections_opClosed`, `PreExecutionCounterexample.no_class`, `PreExecutionCounterexample.executionAB_empty`, `PreExecutionCounterexample.pairClass`, `PreExecutionCounterexample.executionB_ray`, `PreExecutionCounterexample.executionB_no_link`, `PreExecutionCounterexample.execution_after_B_nonempty`, `PreExecutionCounterexample.lemma3_17_fails`, `PreExecutionCounterexample.theorem3_18_fails`, `PreExecutionCounterexample.objective`, `PreExecutionCounterexample.not_separated`, `PreExecutionCounterexample.separated` (`Calibration`) | Proved, for every `hMGU`: in `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`, with head-coloured rays and the name selections `A = {a}` and `B = {b, c}`, a saturated diagram for `A ∪ B` uses every ray, so it needs `X = 0`, `X = Y` and `Y = 1`, and `Ex_{A∪B}(Φ)` has no occurrence. Executing for `B` first fixes `X = 0` and `Y = 1` in separate classes, so the rays of `Ex_B(Φ)` are `+a(0)` and `−a(1)`, which do not unify, and `Ex_{A∪B}(Ex_B(Φ))` and `Ex_A(Ex_B(Φ))` have occurrences. So Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 fail inside the fragment that ES2022 (p. 9) and the thesis (Chapter 9) use, with selections of colour names (both polarities), on which the readings of Def 2.11 that relate prefix rays agree. The proof of Lemma 3.17 asserts that expanding the stars of `Ex_B(Φ)` back into their diagrams gives saturated diagrams, and Thm 3.18's proof applies it; here the `a`-link that executing for `B` erased is still in `Φ`. This is on the ray-injective domain, the library's reconstruction; under the literal Def 2.16 (a simple ray-link graph) the `B`-pair would not be saturated, and the failure is not proved there. That executing for `A` first gives no occurrence either is not formalised. |
| ES2022 Lemma 3.17 with `Φ′ ≠ ∅` and `A = B`, under Def 3.15; Lemma 5.2; thesis §64.7 (#135, gate 5) | `SharedRayCounterexample.no_variable`, `SharedRayCounterexample.dual_ray`, `SharedRayCounterexample.not_dual_self`, `SharedRayCounterexample.link`, `SharedRayCounterexample.shared_ray`, `SharedRayCounterexample.closed_of_saturated`, `SharedRayCounterexample.entry_empty`, `SharedRayCounterexample.pairClass`, `SharedRayCounterexample.pairClass_entry`, `SharedRayCounterexample.executionΦ_count`, `SharedRayCounterexample.executionΦ_occurrence`, `SharedRayCounterexample.executedUnion_no_edge`, `SharedRayCounterexample.minus_entry`, `SharedRayCounterexample.empty_entry_after`, `SharedRayCounterexample.union_entries`, `SharedRayCounterexample.lemma3_17_fails`, `SharedRayCounterexample.lemma3_17_fails_presentations`, `SharedRayCounterexample.lemma5_2_fails` (`Calibration`) | Proved, for every `hMGU`, on ES2022 Figure 20 without its variable: `Φ = [+c] + [−c]` and `Φ′ = [−c]`, with every colour selected (here only `c`, so the links of `{±c}`). No ray of `Φ ⊎ Φ′` has a variable, so Def 3.15's `Φ ⋒_{A∪B} Φ′` is empty under every reading, as each asks for `X ∈ vars(r′)`; that step reads the printed definition, which is not formalised. Every ray of `Φ` and of `Φ ⊎ Φ′` can be linked, so their saturated diagrams are closed, whatever their shape. So the stars of `Ex(Φ)` are empty, and there is at least one (not counted); nothing links in `Ex(Φ) ⊎ Φ′`, and `Ex(Ex(Φ) ⊎ Φ′)` has the entries `[]` and `[−c]`, while `Ex(Φ ⊎ Φ′)` has only `[]`. Hence Lemma 3.17 with `A = B` fails as sets of entries, and the two executions are not equivalent presentations; and Lemma 5.2 fails for ⊥₁, read on the sets of entries, as `Ex(Φ ⊎ Φ′)` has one entry and `Ex(Ex(Φ) ⊎ Φ′)` has both `[]` and `[−c]`. The ray `+c` can be linked to both `[−c]`, so thesis §64.7's set of shared rays is not empty, and the thesis's Lemma 64.9 is not refuted. With multiplicities, by hand and not formalised: `[+c, +d] + [−c]` with `[−c, −d]` refutes Lemma 5.2 for ⊥₁ and ⊥_fin, since `Ex(Φ ⊎ Φ′)` then has a closed class for every even cycle and `Ex(Ex(Φ) ⊎ Φ′) = [−c]`. On the ray-injective domain, the library's reconstruction. |
| The fragment and hypotheses of the repaired partial execution (thesis §48.7; ES2022 p. 9; #135, gate 5, core part 4a) | `PrefixRay`, `ObjectiveRay`, `RawConstellation.Objective`, `OpClosed`, `RawConstellation.Objective.of_presentationEquiv`, `RawConstellation.Objective.of_quotient_eq`, `prefix_dual_union`, `ObjectiveRay.dual_union`, `ObjectiveRay.not_hasSelectedColour_of_disjoint`, `rayInjectiveExecutionRaw_objective`, `Term.HasVar`, `RawConstellation.Separated`, `RawConstellation.Separated.of_presentationEquiv`, `RawConstellation.Separated.of_quotient_eq`, `ScopedEquation.OccursInFamily`, `ScopedEquation.PrincipalFamilySolution.outside_var`, `ScopedEquation.PrincipalFamilySolution.outside_injective`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_not_occurs`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed`, `RawConstellation.RenamesSelected`, `RawConstellation.Separated.renamesSelected`, `RawConstellation.RenamesSelected.of_quotient_eq`, `rayInjectiveExecutionRaw_ray_renamed`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_dual_iff`, `DiagramOver.not_occursInFamily_of_separated`, `RayInjectiveCorrectSaturatedDiagram.Presentation.SelectedPort`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant_selected`, `RawConstellation.Normalising`, `RawConstellation.Normalising.of_quotient_eq` (`PartialExecutionFragment`); `PreExecutionCounterexample.objective`, `PreExecutionCounterexample.not_separated`, `PreExecutionCounterexample.separated` (`Calibration`) | Defined and proved, under `hMGU` where an execution occurs. Objective rays are uncoloured or a colour applied to plain arguments, and objectivity does not depend on the presentation. With selections closed under `op`, a link for `A ∪ B` between objective rays is a link for `A` or for `B`, and execution keeps the fragment. Under separation (H1), no star sharing a variable between a ray with a colour in `A` and one with a colour in `B`, executing for `B` only renames the free rays with a colour in `A`: their variables occur in no equation, and a principal solution sends such variables to distinct variables, by one renaming for all of a presentation's such rays at once. That each such ray is renamed is semantic separation (H1′, `RawConstellation.RenamesSelected`, #197), which H1 implies and which is all the repaired partial execution uses: under it, links survive the execution for `B`. H1′ holds without H1 when the links for `B` only rename (#199's `RenamingLinked.renamesSelected`, with the non-separated `RenamingSeparationExamples`), so it is strictly weaker; by hand, not formalised, ES2022 Def 4.27's cut-free tests, whose stars `[−addr_S(v, X), +c.p_v(g·X)]` break H1, are such a case. H1′ gives each such ray its own renaming, not one common to all of them. Normalisation (H2) is defined: every star lies in a correct saturated class for `B`; it holds for any raw presentation of the constellation. H1 (or H1′) and H2 are the hypotheses of the repair proposed on #135, which they motivate: #180's example is in the fragment but not separated, nor does it meet H1′, and a hand example on #135 is separated but not normalising. Neither necessity nor sufficiency of the full repair is proved yet. New mathematics: the sources state neither hypothesis. `PrefixRay` and `prefix_dual_union` moved here from `ConfluenceCounterexample` (#178), with their names. |
| ES2022 Lemma 3.17's blow-up, thesis Lemma 64.9's star expansion: expanding a diagram over `Ex_B(Φ)` (#135, gate 5, core part 4b) | `RayInjectiveCorrectSaturatedDiagram.aligned`, `RayInjectiveCorrectSaturatedDiagram.alignedDiagram`, `RayInjectiveCorrectSaturatedDiagram.aligned_rayInjective`, `RayInjectiveCorrectSaturatedDiagram.aligned_saturated`, `execClass`, `execVariant`, `execPort`, `execPort_value`, `DiagramOver.freeRay`, `endSource_dual`, `edgeLink`, `expansionData`, `expansion_ends_free`, `expansion_ends_distinct`, `expansion`, `expandedDiagram`, `expandedDiagram_rayInjective`, `liftSolution`, `liftSolution_embed`, `liftSolution_solves`, `expandedDiagram_correct`, `exists_freeRay_of_normalising`, `not_linkable_B`, `not_linkable_A`, `expandedDiagram_saturated`, `RawConstellation.normalising_empty`, `RawConstellation.separated_empty` (`PartialExecutionExpansion`); `PartialExpansionExamples.expansion_correct_saturated`, `PartialExpansionExamples.part_single` (`Calibration`) | Proved, under `hMGU`: a ray-injective diagram `Δ` over `Ex_B(Φ)`, presented on its raw constellation, expands into a gluing of the aligned diagrams of the classes at its vertices, linked at the free ports that its edges' rays come from. The expansion is ray-injective; it is correct when `Δ` is, with the parts' principal solutions followed by `Δ`'s solution; and it is saturated when `Δ` is, for objective `Φ`, disjoint selections closed under `op`, semantic separation (H1′, which separation, H1, implies; #197) and normalisation for `B` (H2), #184's fragment and hypotheses. New mathematics, on the ray-injective reconstruction. `ScopedTerm.fromTerm_underlying` and `ScopedTerm.underlying_subst_plain` moved from `ContractionRemainder` to `ObjectiveFragment`, with their names, so that this module does not import the contraction modules. Not here: isomorphism invariance of the expansion, the contraction, the correspondence of classes and the equality of entries (core parts 4c, 4d). |
| ES2022 Lemma 3.17's contraction of `B`-parts, thesis Lemma 64.9's inverse of star expansion: contracting a diagram over `Φ` into `Ex_B(Φ)` (#135, gate 5, core part 4c) | `ScopedTerm.substAcross_fromTerm_of_eq`, `ObjectiveRay.dual_prefix`, `dual_prefix_of_erased_instances`, `contractionPart`, `contractionPart_correct`, `contractionPart_saturated`, `ContractionHypotheses`, `contractionClass`, `contractionPresentation`, `contractionOcc`, `contractionOcc_class`, `contractionVariant`, `contractionPort`, `contractionPort_value`, `linkEndVertex`, `linkEndRay`, `linkEndPort`, `linkEndPart`, `linkEndLocal`, `liftPort_linkEndLocal`, `linkEndLocal_free`, `linkEndPos`, `linkEndSource`, `linkEnd_dualA`, `linkEnd_value`, `linkEndFree`, `freeRay_linkEnd`, `linkEnd_value_subst`, `exists_linkSolution`, `contractionEdge_dual`, `contractionEdge`, `contractionGraph`, `contractionHomomorphism`, `contractionDiagramPresentation`, `contraction_port`, `positionOrigin`, `portOrigin`, `portOrigin_linkEnd`, `contraction_ends_distinct`, `contraction_simple`, `contraction`, `contraction_rayInjective`, `contraction_correct`, `portOrigin_injective`, `contraction_saturated` (`PartialExecutionContraction`); `PartialContractionExamples.hypotheses`, `PartialContractionExamples.contraction_correct_saturated`, `PartialContractionExamples.part_single`, `PartialContractionExamples.Φpath`, `PartialContractionExamples.Sb`, `PartialContractionExamples.path_objective`, `PartialContractionExamples.pathPresented`, `PartialContractionExamples.path_rayInjective`, `PartialContractionExamples.path_correct`, `PartialContractionExamples.path_saturated`, `PartialContractionExamples.path_hypotheses`, `PartialContractionExamples.path_parts`, `PartialContractionExamples.path_linkAt`, `PartialContractionExamples.pathContraction_counts`, `PartialContractionExamples.pathContraction_edge`, `PartialContractionExamples.pathContraction_correct_saturated`, `PartialEntriesExamples.free_linkAt`, `PartialEntriesExamples.contraction_edge` (`Calibration`) | Proved, under `hMGU`: a ray-injective, correct and saturated diagram `δ` over `Φ` for `A ∪ B`, presented on its raw constellation, contracts into a diagram over `Ex_B(Φ)` with one vertex per part of `δ` for `B`, at the occurrence of the part's class, and one edge per link of `δ`, when `Φ` is objective and `A` and `B` are disjoint and closed under `op`, #184's fragment. Each part is a correct saturated class for `B`, its ends of links are free ports, and every link is for `A`, between a colour and its opposite applied to plain arguments. A solution of `δ`, factored through the parts' principal solutions, unifies the rays of `Ex_B(Φ)` at the two ends of every link, so they are dual and the contraction is correct; it is ray-injective, and saturated, as a link at a free port of the contraction would give one at a free port of `δ` (#176's descent). Neither separation (H1) nor normalisation (H2) is needed, so the failure of Lemma 3.17 in #180 lies entirely in the expansion: that constellation is in the fragment, though not separated, and has no correct saturated diagram for `A ∪ B` to contract. The proofs of ES2022 Lemma 3.17 (`ϕ⁻¹`) and thesis Lemma 64.9 (`φ⁻¹`) fuse along `B` first, by the confluence of fusion, and assert that the result is correct and saturated; this proves it with `Φ′ = ∅`. The calibration instantiates it with nothing executed first, and on the path `[−b(0)] — [+a(X), +b(Y)] — [−a(Z)]` over `[+a(X), +b(Y)] + [−b(0)] + [−a(Z)]` for `A = {±a}` and `B = {±b}`, which is ray-injective, correct and saturated: its contraction has two vertices, the part of the `B`-pair and that of `[−a(Z)]`, and one edge, the `a`-link, at the ports of `+a(X)` and `−a(Z)`. New mathematics, on the ray-injective reconstruction. Not here: isomorphism invariance of the contraction (core part 4d). #190 numbers the ports at a part through an isomorphism from its class's aligned diagram, and proves one round trip with the expansion (below). |
| ES2022 Lemma 3.17's blow-up, thesis Lemma 64.9's star expansion: equal entries (#135, gate 5, core part 4d) | `ScopedTerm.substAcross_fromTerm_rename_toSource`, `ScopedTerm.substAcross_encode_decode`, `position_lt_of_available`, `freePosition`, `partPortOf`, `expansionPort`, `expansionPortBack`, `expansionPortBack_expansionPort`, `expansionPort_expansionPortBack`, `expansionFreePorts`, `freeRayTerm_presented`, `freeRayTerm_expanded`, `endRay_underlying`, `expansion_output_instance`, `presented_output_instance`, `expansion_outputEquivalent`, `expansion_outputVariant`, `presentedClass`, `expandedClass`, `rayInjectiveExecution_expansion`, `rayInjectiveExecution_expansion_of_fragment` (`PartialExecutionEntries`); `PartialExpansionExamples.expansion_entry`, `PartialEntriesExamples.freePort_iff`, `PartialEntriesExamples.output_equivalent`, `PartialEntriesExamples.free_entry`, `PartialEntriesExamples.sharedStar_ne_unshared`, `PartialEntriesExamples.contraction_entry`, `PartialEntriesExamples.pairPresented`, `PartialEntriesExamples.pairPrincipal`, `PartialEntriesExamples.pair_saturated`, `PartialEntriesExamples.pairClass`, `PartialEntriesExamples.pair_entry`, `PartialEntriesExamples.pairStar_ne_unshared`, `PartialEntriesExamples.executedPair_star`, `PartialEntriesExamples.singleAEClass`, `PartialEntriesExamples.singleAE_entry`, `PartialEntriesExamples.executedSingle_star` (`Calibration`) | Proved, under `hMGU`, with `Φ′ = ∅`: for a ray-injective, correct diagram `Δ` over `Ex_B(Φ)`, presented on its raw constellation, the free ports of `Δ` are those of its expansion, and the two outputs are instances of each other at corresponding free ports, whichever principal solutions are chosen, so they are variants. When `Δ` and its expansion are saturated, their classes have equal entries in the execution, as α-classes of stars up to reindexing; in #184's fragment, under H1′ and H2, the expansion's saturation follows from `Δ`'s (#186). Actualising in stages, the classes for `B` and then `Δ`, is actualising at once; #181 is the equation side. A calibration with free rays that share a variable through a part for `B` (#193) computes the entry `[c(X), d(X), e(Z)]` of the path `[+b(X), c(X)] — [−b(Y), d(Y), +a(W)] — [−a(V), e(V)]`, which records the sharing, and its contraction's class over `Ex_B(Φ)` has the same entry, by these equal entries and #190's round trip. Its first stage is computed directly too (#196), without #188 or #190: the `B`-pair's class has the entry `[c(X), d(X), +a(Z)]`, from its own principal solution `Y ↦ X`, so the sharing is already in the star of `Ex_B(Φ)` at that class, and the class of `[−a(V), e(V)]` alone has the star `[−a(V), e(V)]`. New mathematics, on the ray-injective reconstruction: the printed proofs build a bijection of classes and do not compare entries. Here the entries are compared through principal solutions, without contraction. Not here: isomorphism invariance of the expansion and the correspondence of classes (core part 4d). |
| ES2022 Lemma 3.17 and thesis Lemma 64.9: isomorphism invariance of the gluing and the expansion, and the expansion on classes (#135, gate 5, core part 4d) | `IndexBijection.sigmaFin`, `sigmaFin_ext`, `SameUndirectedLink.of_map`, `DiagramOverIsomorphism.ofEq`, `Gluing.mapEnd`, `GluingIsomorphism`, `GluingIsomorphism.vertexPairs`, `GluingIsomorphism.edgePairs`, `GluingIsomorphism.edgeEnd_pairs`, `GluingIsomorphism.glued`, `execPort_congr`, `vertexOcc_iso`, `partOver_iso`, `linkEnd_iso`, `expansionGluingIsomorphism`, `expansionIsomorphism`, `expansionClass`, `expansionClass_eq` (`PartialExecutionClasses`); `RayInjectiveCorrectSaturatedDiagram.onRaw`, `RayInjectiveCorrectSaturatedDiagram.onRaw_class`, `RayInjectiveCorrectSaturatedDiagram.onRaw_rayInjective`, `RayInjectiveCorrectSaturatedDiagram.onRaw_correct`, `RayInjectiveCorrectSaturatedDiagram.onRaw_saturated` (`ExecutionConstellation`, moved there from `PartialExecutionClasses` in #195) | Proved, under `hMGU`: two gluings over one raw constellation, with a bijection of their parts, an isomorphism of each part onto the corresponding one and a bijection of their links matching the ends up to reversal, glue to isomorphic diagrams. So isomorphic ray-injective diagrams over `Ex_B(Φ)`, presented on its raw constellation, have isomorphic expansions: corresponding vertices are at one occurrence, so their parts are one aligned diagram, and corresponding ends of edges are at one position of one star, so at one free port. A class over `Ex_B(Φ)`, presented on the raw constellation by a chosen representative, has an expansion class over `Φ` under #184's fragment and hypotheses, which is the class of the expansion of any presentation of it. New mathematics, on the ray-injective reconstruction: the proofs of Lemma 3.17 and Lemma 64.9 treat the expansion as a map on diagrams, and do not check that it respects isomorphism. Not here: the contraction on classes, since #187's contraction numbers the ports at a vertex through a variant chosen for its part's own output star and nothing relates the choices for isomorphic parts; the round trips and the entries. #190 numbers them through chosen isomorphisms with the classes' aligned diagrams instead, which still relates no choices for isomorphic diagrams, and proves one round trip (next row). |
| ES2022 Lemma 3.17 ("It is obvious that ϕ(ϕ⁻¹(δ)) = δ") and thesis Lemma 64.9 (`φ(φ⁻¹(δ)) = δ`): expanding the contraction (#135, gate 5, core part 4d) | `DiagramOverIsomorphism.actualisation_transport` (`Execution`); `renameRawConstellation_identity`, `ScopeCode.forFin_encode_forFinDecode`, `ScopeCode.forFinPermutation`, `ScopeCode.forFinPermutation_encode`, `ScopedTerm.toSource_representativeTransport`, `DiagramOverIsomorphism.outputVariantMap`, `contractionPartIso`, `contractionPort_forward` (`PartialExecutionContraction`); `contractionExpansion`, `contractionDecomposition`, `endVertex_contraction`, `linkEnd_contractionDecomposition`, `mapEnd_contraction`, `contractionGluingIsomorphism`, `expansionContractionIsomorphism`, `sourceDiagramOf_expandedDiagram_contraction`, `expansionContractionIsomorphism_embed`, `expansionContractionIsomorphism_linkEdge`, `RayInjectiveCorrectSaturatedDiagram.onRaw_contractionHypotheses`, `exists_expandedDiagram_eq`, `expansionClass_surjective` (`PartialExecutionRoundTrip`); `PartialContractionExamples.pathRoundTrip`, `PartialContractionExamples.pathRoundTrip_class`, `PartialContractionExamples.pathRoundTrip_link`, `PartialContractionExamples.pathRoundTrip_vertexNegA` (`Calibration`) | Proved, under `hMGU`, for a ray-injective, correct and saturated diagram `δ` over `Φ` for `A ∪ B`, presented on its raw constellation, in #184's fragment: expanding its contraction gives `δ` back, up to isomorphism. The contraction now numbers the ports at a part through an isomorphism, chosen, from its class's aligned diagram onto the part, and the part presents its class with the aligned diagram's principal solution, transported along it, so each star of `Ex_B(Φ)` is a variant of the part's output star through the aligned one; the proofs of #187 are unchanged. The expansion of the contraction and the decomposition of `δ` for `B` are then isomorphic gluings, with those isomorphisms on the parts and the identity on the links, so they glue to isomorphic diagrams, and gluing the decomposition gives `δ`. So every correct saturated class over `Φ` for `A ∪ B` is the class of the expansion of a correct saturated diagram over `Ex_B(Φ)`, without H1, H1′ or H2, and with H1′ and H2 the expansion on classes is onto. The calibration checks the round trip on the path `[−b(0)] — [+a(X), +b(Y)] — [−a(Z)]`: it sends the expansion's link to the `a`-link, and the vertex of the part of `[−a(Z)]` to `[−a(Z)]`. The round trip is per representative: the contraction is defined on representatives, through chosen isomorphisms, not on classes, and #189's hand example, formalised in `MultiplicityCounterexample` (#192), shows that the expansion on classes is not injective, so that it has no two-sided inverse on classes (being onto, it has classically chosen right inverses) and, read on classes, `ϕ⁻¹(ϕ(δ)) = δ` fails. New mathematics, on the ray-injective reconstruction: both sources assert the round trips without proof. Not here: isomorphism invariance of the contraction, and the equality of entries. |
| ES2022 Lemma 3.17 with `Φ′ = ∅` and Thm 3.18, thesis Lemma 64.9 and Thm 64.10, as sets of entries (ES2022 Def 2.27's `{⇓δ \| δ ∈ CSatDiags_A(Φ)}`) (#135, gate 5) | `RawConstellation.SameLinks`, `RawConstellation.SameLinks.symm`, `RawConstellation.SameLinks.of_quotient_eq`, `DependencyEdge.reselect`, `PresentedDiagram.reselect`, `DiagramOver.reselect`, `DiagramOverIsomorphism.reselect`, `SourceDiagram.reselect`, `SourceDiagram.reselect_reselect`, `SourceDiagram.rayInjective_reselect_iff`, `SourceDiagram.correct2022_reselect_iff`, `DiagramOver.linkable_reselect_iff`, `RayInjectiveDiagram.reselect`, `RayInjectiveSaturated.reselect_iff`, `RayInjectiveCorrectSaturatedDiagram.reselect`, `RayInjectiveCorrectSaturatedDiagram.reselectBijection`, `RayInjectiveCorrectSaturatedDiagram.Presentation.reselect`, `RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar_reselect`, `rayInjectiveExecution_reselect`, `rayInjectiveExecutionRaw_reselect`, `rayInjectiveExecutionEntries`, `rayInjectiveExecutionEntries_iff`, `rayInjectiveExecutionEntries_reselect`, `rayInjectiveExecutionEntries_presentationEquiv`, `rayInjectiveExecutionRaw_sameLinks`, `rayInjectiveExecutionRaw_after`, `rayInjectiveExecution_expansionClass`, `rayInjectiveExecutionEntries_expansion`, `rayInjectiveExecutionEntries_stages`, `RawConstellation.Separated.symm`, `rayInjectiveExecutionEntries_confluence`, `rayInjectiveExecutionEntries_confluence_of_presentationEquiv`, `RawConstellation.Normalising.of_contractionHypotheses`, `RawConstellation.sameLinks_union_comm`, `ContractionHypotheses.swap`, `RawConstellation.Normalising.of_contractionHypotheses_swap` (`PartialExecutionSets`); `PartialConfluenceExamples.path_separated`, `PartialConfluenceExamples.path_vertex`, `PartialConfluenceExamples.path_normalising`, `PartialConfluenceExamples.path_lemma`, `PartialConfluenceExamples.path_confluence`, `PartialConfluenceExamples.path_closed`, `PartialConfluenceExamples.empty_entry`, `PartialEntriesExamples.free_objective`, `PartialEntriesExamples.free_separated`, `PartialEntriesExamples.free_hypotheses`, `PartialEntriesExamples.free_vertex`, `PartialEntriesExamples.free_normalising`, `PartialEntriesExamples.shared_entry` (`Calibration`) | Proved, under `hMGU`, with `Φ′ = ∅`, in #184's fragment (objective `Φ`, disjoint selections closed under `op`), read on the sets of entries, α-classes of stars up to reindexing, which are the stars of the execution as a constellation: under semantic separation (H1′, which separation, H1, implies; #197) and normalisation for `B` (H2), `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same sets of entries, since expansion keeps entries (#188) and every class over `Φ` is an expansion class (#190); under H1′ in both directions and H2 for both selections, `Ex_B(Ex_A(Φ))`, `Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have the same sets of entries. Equivalent presentations have the same entries (#166), so this holds however `Ex_A(Φ)` and `Ex_B(Φ)` are presented. The step of Thm 3.18 holds with multiplicities: selections that give the same links on a constellation have the same correct saturated classes, one to one and with equal entries, so equivalent executions, and after executing for `B` a link for `A ∪ B` is one for `A`, so `Ex_{A∪B}(Ex_B(Φ))` and `Ex_A(Ex_B(Φ))` are equivalent presentations, without disjointness, H1, H1′ or H2. A diagram that satisfies the contraction's hypotheses and has a vertex at every star gives H2 for both selections, through its parts. The calibration checks the hypotheses on #187's constellation `[+a(X), +b(Y)] + [−b(0)] + [−a(Z)]`, and that the empty star, the entry of the closed path, is an entry of `Ex_B(Ex_A(Φ))` and of `Ex_A(Ex_B(Φ))`. A second calibration (#193) does the same with free output: on `[+b(X), c(X)] + [−b(Y), d(Y), +a(W)] + [−a(V), e(V)]`, the hypotheses hold, and `[c(X), d(X), e(Z)]`, whose first two rays share `X` through the `b`-link, is an entry of both. Without the fragment, Thm 3.18 fails by a mixed link (#175, #178); inside it, Lemma 3.17 and Thm 3.18 fail without H1 (#180), and Lemma 3.17 without H2, by a hand example on #135. New mathematics: the sources state neither H1, H1′ nor H2. Not here: `Φ′ ≠ ∅`. With multiplicities, Lemma 3.17 and Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)` fail even under these hypotheses (`MultiplicityCounterexample`, #192). |
| ES2022 Lemma 3.17 with `Φ′ = ∅` and thesis Lemma 64.9, counting classes, under separation (H1) and normalisation (H2) (#135, gate 5) | `MultiplicityCounterexample.objective`, `MultiplicityCounterexample.SA_opClosed`, `MultiplicityCounterexample.SB_opClosed`, `MultiplicityCounterexample.SA_SB_disjoint`, `MultiplicityCounterexample.separated`, `MultiplicityCounterexample.normalising`, `MultiplicityCounterexample.normalising_SA`, `MultiplicityCounterexample.renamesSelected`, `MultiplicityCounterexample.cycleClass`, `MultiplicityCounterexample.singleClass`, `MultiplicityCounterexample.posOf`, `MultiplicityCounterexample.posOf_ray`, `MultiplicityCounterexample.posOf_ray_selected`, `MultiplicityCounterexample.posC_cases`, `MultiplicityCounterexample.posC_ne`, `MultiplicityCounterexample.occC_ray`, `MultiplicityCounterexample.posA_ray`, `MultiplicityCounterexample.posPlain_ray`, `MultiplicityCounterexample.delta`, `MultiplicityCounterexample.delta_rayInjective`, `MultiplicityCounterexample.delta_correct`, `MultiplicityCounterexample.delta_saturated`, `MultiplicityCounterexample.deltaOne`, `MultiplicityCounterexample.deltaTwo`, `MultiplicityCounterexample.delta_not_iso`, `MultiplicityCounterexample.deltaOne_ne_deltaTwo`, `MultiplicityCounterexample.DEStar`, `MultiplicityCounterexample.delta_heads`, `MultiplicityCounterexample.two_occurrences`, `MultiplicityCounterexample.census_shape`, `MultiplicityCounterexample.census_iso`, `MultiplicityCounterexample.class_eq_cycleDE`, `MultiplicityCounterexample.occurrence_eq_of_deStar`, `MultiplicityCounterexample.one_occurrence`, `MultiplicityCounterexample.lemma3_17_fails`, `MultiplicityCounterexample.lemma3_17_fails_constellation`, `MultiplicityCounterexample.theorem3_18_fails`, `MultiplicityCounterexample.expansionClass_not_injective`, `MultiplicityCounterexample.deltaOne_deltaTwo_entry` (`Calibration`) | Proved, for every `hMGU`: in `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`, with the name selections `A = {a}` and `B = {b}`, `Φ` is objective, separated (H1) and normalising for `B` (H2), so #184's fragment and hypotheses hold, and, under `hMGU`, normalising for `A` too, through the class of `D` below, so H2 holds for both selections. `[+b(x), −b(x), +a(y)]` lies in the 2-cycle `C` of two copies linked by their `b`-rays, whose star in `Ex_B(Φ)` has two rays, each `+a` of a variable, at `C`'s two free ports. Linking them to the `−a` rays of the stars at `[−a(z), d(z)]` and `[−a(z), e(z)]`, in either order, gives two correct saturated classes over `Ex_B(Φ)` for `A ∪ B` that are not isomorphic, `Δ₁` and `Δ₂`, each with one `d`-ray and one `e`-ray in its output, and with equal entries. Over `Φ`, every correct saturated class with such an output is the class of `D`, `C` with its `+a(y)`s linked to the two stars: a ray-injective diagram whose free rays are one `d(z)` and one `e(z)` uses every coloured ray, and connectivity rules out a `b`-link within one copy. So `Ex_{A∪B}(Ex_B(Φ))` has at least two occurrences with one `d`-ray and one `e`-ray and `Ex_{A∪B}(Φ)` exactly one, and they are not equivalent presentations: Lemma 3.17 with `Φ′ = ∅` and thesis Lemma 64.9 fail when the execution counts classes, as thesis §52.3 does and the library's execution formalises, even under H1 and H2. So does Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`, under the hypotheses with which #191 proves it as sets, since `Ex_{A∪B}(Ex_B(Φ))` and `Ex_A(Ex_B(Φ))` are equivalent presentations (#191). The expansion on classes (#189) maps `Δ₁` and `Δ₂` to `D`'s class, so it is not injective. The reading with equal entries counted once, ES2022 Def 2.27's `{⇓δ | δ ∈ CSatDiags_A(Φ)}` and #135's target, is not refuted: both sides have such an occurrence. Whether `Ex_{A∪B}(Ex_B(Φ))` has a third, and the other entries of either side, are not determined. On the ray-injective domain, the library's reconstruction. |
| ES2022 Notation 2.10's union, executed when nothing links its two sides (#135, gate 5) | `IndexedRay.relabel`, `DependencyEdge.relabel`, `PresentedDiagram.relabel`, `PresentedDiagram.relabel_rayInjective_iff`, `PresentedDiagram.relabel_correct_iff`, `PresentedDiagram.relabel_portIncident_iff`, `PresentedDiagram.relabel_portAvailable_iff`, `PresentedDiagram.relabel_freePort_iff`, `DiagramOverIsomorphism.relabel`, `PresentedDiagram.relabelBackIsomorphism`, `RawConstellation.disjointUnion_of_even`, `RawConstellation.disjointUnion_of_odd`, `RawConstellation.NoLinkAcross`, `RawConstellation.NoLinkAcross.parity`, `PresentedDiagram.label_parity`, `PresentedDiagram.inl`, `PresentedDiagram.inr`, `PresentedDiagram.toLeft`, `PresentedDiagram.toRight`, `PresentedDiagram.inl_linkable_iff`, `PresentedDiagram.inr_linkable_iff`, `PresentedDiagram.inl_saturated_iff`, `PresentedDiagram.inr_saturated_iff`, `PresentedDiagram.toLeft_inl_isomorphism`, `PresentedDiagram.toRight_inr_isomorphism`, `PresentedDiagram.inl_label_even`, `PresentedDiagram.inr_label_odd`, `PresentedDiagram.inl_toLeft_isomorphism`, `PresentedDiagram.inr_toRight_isomorphism`, `PresentedDiagram.relabel_freeRayTerm`, `rayInjectiveExecution_relabel`, `RayInjectiveCorrectSaturatedDiagram.ofPresented`, `RayInjectiveCorrectSaturatedDiagram.inl`, `RayInjectiveCorrectSaturatedDiagram.inr`, `RayInjectiveCorrectSaturatedDiagram.split`, `RayInjectiveCorrectSaturatedDiagram.inl_class`, `RayInjectiveCorrectSaturatedDiagram.inr_class`, `RayInjectiveCorrectSaturatedDiagram.elim_split`, `RayInjectiveCorrectSaturatedDiagram.split_inl`, `RayInjectiveCorrectSaturatedDiagram.split_inr`, `RayInjectiveCorrectSaturatedDiagram.unionBijection`, `rayInjectiveExecution_inl`, `rayInjectiveExecution_inr`, `rayInjectiveExecution_split`, `RawConstellation.PresentationEquiv.toDisjointUnion`, `rayInjectiveExecutionRaw_disjointUnion`, `rayInjectiveExecutionRaw_disjointUnion_unlinked` (`ExecutionUnion`); `rayInjectiveExecutionEntries_disjointUnion` (`PartialExecutionUnion`) | Proved, under `hMGU`: when no ray of `Ψ₁` is dual to a ray of `Ψ₂` for `S`, every dependency edge of `Ψ₁ ⊎ Ψ₂` joins two indices of the same parity, so a diagram over the union, being connected, lies on one side. A diagram moves between a side and the union by relabelling its stars' indices, which keeps its graph, rays, equations, ray-injectivity, correctness, free ports and free rays; a port is linkable in the union exactly when it is in its side, so saturation is the same. So the correct saturated classes over the union are those over its two sides, with the same entries, and the execution of the union is an equivalent presentation of the union of the executions, multiplicities included; when `Ψ₂` has no link at all, of `Ex_S(Ψ₁) ⊎ Ψ₂` (#179). The entries of the union are those of its sides. New implementation mathematics, on the ray-injective reconstruction; no source states it. |
| ES2022 Lemma 3.17 with `Φ′ ≠ ∅` and thesis Lemma 64.9, when no ray of `Φ′` has a colour in `B`, as sets of entries (#135, gate 5) | `RawConstellation.NoSelectedRay`, `RawConstellation.NoSelectedRay.noLinkAcross`, `RawConstellation.NoSelectedRay.no_dependencyEdge`, `RawConstellation.Objective.disjointUnion`, `RawConstellation.Separated.disjointUnion`, `RawConstellation.NoSelectedRay.of_quotient_eq`, `RawConstellation.RenamesSelected.disjointUnion`, `RawConstellation.Normalising.disjointUnion`, `rayInjectiveExecutionRaw_disjointUnion_noSelectedRay`, `rayInjectiveExecutionEntries_expansion_disjointUnion`, `rayInjectiveExecutionEntries_stages_disjointUnion` (`PartialExecutionUnion`) | Proved, under `hMGU`, in #184's fragment (objective `Φ` and `Φ′`, disjoint selections closed under `op`), with semantic separation (H1′; #197) and normalisation for `B` (H2) on `Φ`, when no ray of `Φ′` has a colour in `B`: `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and `Ex_{A∪B}(Φ ⊎ Φ′)` have the same sets of entries, α-classes of stars up to reindexing, and so have `Ex_A(Ex_B(Φ) ⊎ Φ′)` and `Ex_{A∪B}(Φ ⊎ Φ′)`. Nothing links `Φ′` for `B`, so executing `Φ ⊎ Φ′` for `B` executes `Φ` and keeps `Φ′`, multiplicities included, and H1′ and H2 pass from `Φ` to `Φ ⊎ Φ′` (a class for `B` over the union lies on one side; on `Φ`'s, relabelled onto the even half of its raw presentation, it is a class over `Φ` with the same principal solution); #191's case `Φ′ = ∅` for `Φ ⊎ Φ′` then gives the lemma. Def 3.15's condition is not assumed: `NoSelectedRay`, a different sufficient condition (neither implies the other), takes its place; nor is it necessary, as the first stage only uses that nothing links `Φ′` to `Φ` for `B` and that `Φ′` has no link of its own for `B`. Not here: `Φ′` with rays coloured in `B`, the case Lemma 5.2 uses, where Def 3.15's condition is not enough (#135); and multiplicities. |
| A local sufficient condition for semantic separation (H1′) in the repaired ES2022 Lemma 3.17 and Thm 3.18 (#135, gate 5) | `RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_var_injective`, `RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_solution` (`PartialExecutionFragment`); `RawConstellation.RenamingLinked`, `RawConstellation.SelectedAtMostOneVariable`, `RawConstellation.RenamingLinked.of_presentationEquiv`, `RawConstellation.RenamingLinked.of_quotient_eq`, `RawConstellation.SelectedAtMostOneVariable.of_presentationEquiv`, `RawConstellation.SelectedAtMostOneVariable.of_quotient_eq`, `DiagramOver.renamingSolution`, `DiagramOver.renamingSolution_var`, `DiagramOver.renamingSolution_solves`, `RawConstellation.RenamingLinked.renamesSelected` (`PartialExecutionRenaming`); `RenamingSeparationExamples.shared_objective`, `RenamingSeparationExamples.shared_not_separated`, `RenamingSeparationExamples.renamingLinked_b`, `RenamingSeparationExamples.renamingLinked_a`, `RenamingSeparationExamples.atMostOneVariable`, `RenamingSeparationExamples.renamesSelected_ab`, `RenamingSeparationExamples.renamesSelected_ba`, `RenamingSeparationExamples.sharedPath`, `RenamingSeparationExamples.sharedPath_rayInjective`, `RenamingSeparationExamples.sharedPath_correct`, `RenamingSeparationExamples.sharedPath_saturated`, `RenamingSeparationExamples.sharedPath_hypotheses`, `RenamingSeparationExamples.sharedPath_vertex`, `RenamingSeparationExamples.normalising`, `RenamingSeparationExamples.shared_lemma`, `RenamingSeparationExamples.shared_confluence`, `RenamingSeparationExamples.sharedPath_closed`, `RenamingSeparationExamples.empty_entry` (`Calibration`) | Proved, on the ray-injective reconstruction: if any two rays dual for `B` have colour-erased terms that are variants (renaming links for `B`), and every ray with a colour in `A` has at most one variable, then H1′ holds. Every diagram for `B` then has a solution that only identifies variables, sending the variables each link matches to one chosen representative. A solution that sends a free ray's variables to distinct variables factors through the principal solution, which then does so too, so the ray is only renamed; the core of #184's `output_renamed` is factored out for this, with its type unchanged. Both conditions are properties of the constellation. The calibration `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, with `A = {±a}` and `B = {±b}`, is not separated (H1 fails, `X` being in `+a(X)` and `+b(X)`), yet meets the condition both ways and H2 for both selections, so #191's Lemma 3.17 and Thm 3.18 as sets apply to it; the empty star, the entry of its closed path, is an entry of both orders. So H1′ is strictly weaker than H1, as #197 could only say by hand. By hand, not formalised: the cut-free tests of Def 4.27 meet the condition with `A = {±t}` and `B = {±c}`; tests with cuts do not, as a cut star's variable is instantiated, though their `t`-rays are still only renamed. New mathematics: the sources state neither H1′ nor this condition (#199). |
| A sufficient condition for normalisation (H2) in the repaired ES2022 Lemma 3.17 and Thm 3.18 (#135, gate 5) | `RawConstellation.SupportBelow`, `RawConstellation.UniquePartners`, `IndexedRay.key`, `IndexedRay.eq_of_index`, `KeyLt`, `RawConstellation.UniquePartners.occ`, `RawConstellation.UniquePartners.ray`, `RawConstellation.UniquePartners.dual`, `RawConstellation.UniquePartners.key_eq`, `RawConstellation.UniquePartners.key_partner_partner`, `RawConstellation.UniquePartners.key_congr`, `RawConstellation.UniquePartners.key_ne`, `RawConstellation.Linked`, `RawConstellation.LinkReach`, `RawConstellation.component`, `RawConstellation.mem_component`, `RawConstellation.component_nodup`, `RawConstellation.mem_component_of_linked`, `RawConstellation.componentVertex`, `RawConstellation.ComponentPort`, `RawConstellation.componentPorts`, `RawConstellation.portRay`, `RawConstellation.IsLeftPort`, `RawConstellation.leftPorts`, `RawConstellation.portOf`, `RawConstellation.edgeRay`, `RawConstellation.componentGraph`, `RawConstellation.componentMap`, `RawConstellation.componentPresentation`, `RawConstellation.exists_edge_of_dual`, `RawConstellation.componentGraph_connected`, `RawConstellation.componentPresentation_simple`, `RawConstellation.componentDiagram`, `RawConstellation.componentDiagram_rayInjective`, `RawConstellation.componentDiagram_correct`, `RawConstellation.componentDiagram_saturated`, `RawConstellation.UniquePartners.normalising` (`PartialExecutionNormalisation`); `RenamingSeparationExamples.shared_supportBelow`, `RenamingSeparationExamples.uniquePartners_b`, `RenamingSeparationExamples.uniquePartners_a`, `RenamingSeparationExamples.normalising_of_uniquePartners`, `UniquePartnersExamples.Φloop`, `UniquePartnersExamples.loop_supportBelow`, `UniquePartnersExamples.loop_uniquePartners`, `UniquePartnersExamples.loop_renamingLinked`, `UniquePartnersExamples.loop_normalising`, `UniquePartnersExamples.mixed_supportBelow`, `UniquePartnersExamples.mixed_uniquePartners`, `UniquePartnersExamples.mixed_renamingLinked`, `UniquePartnersExamples.mixed_normalising` (`Calibration`) | Proved, new in #202, on the ray-injective reconstruction: if the support is bounded, every ray with a colour in `B` is dual for `B` to exactly one ray (unique partners), and the links for `B` only rename (#199's renaming links), then every star lies in a correct saturated class for `B`, so H2 holds. The class is that of the star's component, the stars it reaches through links: one vertex per star, one edge per pair of partners, oriented from the smaller key (star index, position). Duality being symmetric and irreflexive (ES2022 Prop 2.12), partnership is an involution without fixed points, so the diagram is connected, ray-injective with simple ray links, correct by #199's solution that only identifies variables, and saturated by #185's criterion, every ray with a colour in `B` being used. Components may be cycles, and an edge may join two rays of one star. The calibrations derive H2 this way for #199's `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, for both selections, and for `[+b(X), −b(X)]`, whose component is one vertex with a loop. Sufficient, not necessary. Meant for the tests of ES2022 Def 4.27 (#198), whose `c`-rays `±c.p_v(g·X)` in a well-formed cut-free structure each have exactly the partner of opposite sign with the same `v`; that instantiation is not here. New mathematics: the sources state neither H2 nor this condition. |
| The census of an execution whose components are trees, for ES2022 Lemma 4.18's axiom–cut case (#135, the plan for Thm 4.19) | `IndexBijection.ofBijective`, `RawConstellation.restrict`, `RawConstellation.restrict_of_mem`, `IndexedRay.restrict`, `IndexedRay.mem_of_restrict`, `IndexedRay.unrestrict`, `DependencyDart.unrestrict`, `DependencyWalk.unrestrict`, `DependencyAcyclic.restrict`, `PresentedDiagram.restrict`, `PresentedDiagram.restrict_rayInjective`, `RawConstellation.TreeComponent`, `DependencyAcyclic.treeComponent`, `RawConstellation.TreeComponent.vertex_injective`, `RawConstellation.LinkReach.eq_of_noSelected`, `RawConstellation.treeComponent_of_noSelected`, `DependencyDart.rays_dual`, `DependencyDart.tailRay_key`, `DependencyDart.headRay_key`, `DependencyDart.ends`, `RawConstellation.UniquePartners.reverses`, `RawConstellation.AtMostOneSelected`, `RawConstellation.AtMostOneSelected.key_eq`, `RawConstellation.UniquePartners.not_atMostOneSelected`, `RawConstellation.UniquePartners.dependencyAcyclic`, `RawConstellation.mem_component_of_vertex`, `RawConstellation.UniquePartners.exists_edge_at`, `RawConstellation.UniquePartners.exists_vertex`, `RawConstellation.TreeComponent.iso`, `RayInjectiveCorrectSaturatedDiagram.HasVertexAt`, `RayInjectiveCorrectSaturatedDiagram.HasVertexAt.of_class`, `RawConstellation.componentClass`, `RawConstellation.componentClass_hasVertexAt_iff`, `RawConstellation.TreeComponent.eq_componentClass`, `RawConstellation.exists_eq_componentClass`, `RawConstellation.componentClass_eq_iff`, `RawConstellation.componentCensus`, `rayInjectiveExecutionRaw_presentationEquivalent_components`, `RawConstellation.componentClass_eq_single`, `RawConstellation.componentClass_entry_of_noSelected` (`PartialExecutionTreeComponents`); `rayInjectiveExecution_of_single` (`ExecutionIdempotence`); `TreeComponentsExamples.shared_atMostOneSelected`, `TreeComponentsExamples.shared_acyclic`, `TreeComponentsExamples.shared_trees`, `TreeComponentsExamples.negA_noSelected`, `TreeComponentsExamples.reach_path`, `TreeComponentsExamples.pathStar`, `TreeComponentsExamples.loneStar`, `TreeComponentsExamples.transversal`, `TreeComponentsExamples.transversal_cover`, `TreeComponentsExamples.transversal_separate`, `TreeComponentsExamples.pathClass`, `TreeComponentsExamples.census`, `TreeComponentsExamples.shared_execution`, `TreeComponentsExamples.loopLink`, `TreeComponentsExamples.loop_not_tree`, `TreeComponentsExamples.loop_not_acyclic`, `TreeComponentsExamples.twoCopiesGraph`, `TreeComponentsExamples.twoCopies`, `TreeComponentsExamples.twoCopies_rayInjective`, `TreeComponentsExamples.twoCopies_saturated`, `TreeComponentsExamples.twoCopies_correct`, `TreeComponentsExamples.twoCopiesClass`, `TreeComponentsExamples.loopClass`, `TreeComponentsExamples.loop_two_classes` (`Calibration`) | Proved, new in #207, under `hMGU` where an execution occurs, on the ray-injective reconstruction, with #202's bounded support, unique partners and renaming links. A component is a tree when the constellation of its stars alone is acyclic in #151's sense (ES2022 Def 3.9). A ray-injective saturated diagram with a vertex at a star whose component is a tree is isomorphic to the component's diagram: it is connected, so its stars are in the component; it is saturated, so every ray for `B` is at an edge whose other end is at the ray's one partner, and every star of the component is at a vertex; the component is a tree, so at only one (#151's forest lemma); and each edge joins two partners, so ray-injectivity on both sides makes the edges correspond. Correctness is not used. So a tree component's class is the only correct saturated class at its stars. When every component is a tree, the classes correspond one to one to the components, two stars having one class exactly when they are linked, and the execution is presented, up to equivalence of presentations, by one star for each component, presenting the entry of its class. A star with no ray for `B` is its own component, whose entry is the star itself, by #179's single-star entry, generalised here so that other stars may be linked (`rayInjectiveExecution_of_single`). A sufficient condition for acyclicity: under unique partners, every link has an end at a star with at most one ray for `B`; it covers a path of three stars whose middle star has two rays for `B` and whose ends have one each, as the axiom–cut–axiom triple. The calibrations check the census for #199's `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` with `B = {±b}`, a path and a lone star, and show that uniqueness needs the tree: in #202's `[+b(X), −b(X)]`, whose component is a loop, the cycle through two copies of the star is a second correct saturated class. New implementation mathematics for the census of `Ex_B(Ψ_R)` in Lemma 4.18's axiom–cut case, where the axiom–cut–axiom triple is a path component and every other star is unlinked for the cut's colour. Not here: the instantiation for `Ψ_R`, and the rest of Lemma 4.18. |
| ES2022 Lemma 3.17's blow-up, thesis Lemma 64.9's star expansion: gluing diagrams along free ports (#135, gate 5, core part 2) | `DependencyEdge.mono`, `PresentedDiagram.mono`, `ScopedTerm.subst_mapScope_eq_substAcross`, `RayPort.ext`, `GluingData`, `GluingData.skeleton`, `GluingData.linkEnd`, `GluingData.PartPortUsed`, `GluingData.graph`, `GluingData.homomorphism`, `GluingData.presentation`, `GluingData.embed`, `GluingData.embedEdge`, `GluingData.linkEdge`, `GluingData.vertex_cases`, `GluingData.edge_cases`, `GluingData.label_embed`, `GluingData.graph_connected`, `GluingData.incident_iff`, `Gluing`, `Gluing.simple`, `Gluing.glued`, `Gluing.diagramOver`, `Gluing.partOver`, `Gluing.rayInjective`, `Gluing.underlyingEquation_embedEdge`, `Gluing.underlyingEquation_linkEdge`, `Gluing.satisfied_iff`, `Gluing.freePort_embed_iff`, `Gluing.partLifted`, `Gluing.partEmbedding` (`DiagramGluing`); `IndexBijection.ofComplete`, `sigmaList`, `sigmaList_nodup` (`Indexing`); `PreExecutionCounterexample.pathGluing`, `PreExecutionCounterexample.path_counts`, `PreExecutionCounterexample.path_labels`, `PreExecutionCounterexample.path_link_ports`, `PreExecutionCounterexample.path_rayInjective` (`Calibration`) | Defined: diagrams for a selection `S₀` over one raw constellation, glued by links for a larger selection `S` between free ports of theirs, possibly two ports of the same part. It targets the ray-injective reconstruction: no two link ends share a port, whereas ES2022 Def 2.16 literally allows several edges at one port. The glued graph numbers the parts' vertices by a list of pairs, so each part embeds. It is connected when the skeleton of parts and links is, its ray links are simple when no part edge uses an end of a link and no two ends share a port, and it is ray-injective when the parts are. A substitution solves its problem exactly when, moved to each part, it solves the part's, and it solves each link's equation; its free ports are the parts' free ports that no link uses. The calibration glues `PreExecutionCounterexample`'s two `B`-pairs by the `a`-link into the four-vertex path. This is the expansion step of the correspondence behind partial execution; it is implementation mathematics, not a source definition, and the decomposition into parts and the correspondence itself are still to come. |
| ES2022 Lemma 3.17's contraction of `B`-parts, thesis Lemma 64.9's inverse of star expansion: decomposing a diagram into its parts (#135, gate 5, core part 3) | `FiniteMultigraph.PWalk`, `FiniteMultigraph.rep`, `FiniteMultigraph.component`, `FiniteMultigraph.component_eq_iff`, `FiniteMultigraph.component_target`, `DiagramOver.PartEdge`, `DiagramOver.partCount`, `DiagramOver.partOf`, `DiagramOver.partGraph`, `DiagramOver.partGraph_connected`, `DiagramOver.decompositionPart`, `DiagramOver.decompositionPart_rayInjective`, `DiagramOver.decompositionPart_freePort_iff`, `DiagramOver.decompositionData`, `DiagramOver.decompose`, `DiagramOver.decompose_isomorphism`, `DiagramOver.sourceDiagramOf_decompose`, `DiagramOver.partOf_target_of_partEdge`, `DiagramOver.mem_links`, `Gluing.partOf_eq_iff`, `Gluing.partCorrespondence`, `Gluing.partIsomorphism`, `Gluing.linkCorrespondence` (`DiagramDecomposition`); `PreExecutionCounterexample.path_decomposition` (`Calibration`) | Defined: the parts of a diagram for a smaller selection `S₀` are the components of its edges whose rays are dual for `S₀`, numbered by their least vertices; each is a connected diagram for `S₀`, ray-injective when the diagram is, whose free ports are the available ports that no edge for `S₀` uses. The other edges are the links. For a ray-injective diagram, the parts and links are valid gluing data, and gluing them gives the diagram back up to isomorphism, so the same diagram class. Conversely, decomposing a gluing whose links are not for `S₀` gives back its parts and links, each part up to isomorphism. New implementation mathematics, not a source definition: the contraction side of the expansion that the proofs of Lemma 3.17 and Lemma 64.9 use, in the form needed for the repaired version on #135. |
| Thesis §52.3 (its printed example) | `ExecutionMultiplicity.printed_example`, `ExecutionMultiplicity.classesBijectionBool`, `ExecutionMultiplicity.output_variant_X`, `ExecutionMultiplicity.rayInjectiveExecution_eq_X` (`Calibration`) | Proved in the ray-injective domain: `[X, +c(X)] + [−c(X)] + [−c(X)]` has exactly two correct saturated classes, one through each `[−c(X)]`. Each has a presentation, with no MGU hypothesis, and each has output `[X]` up to a variant (`OutputVariant`), so `[X]` occurs twice. As stars, both entries of the execution are `[X]` (`ExecutionMultiplicity.rayInjectiveExecution_eq_X`). It adapts #67's census of the ground constellation `[a, +c] + [−c] + [−c]`. |
| ES2022 Example 2.9 (its execution) | `TwoPlusTwo.whole_execution`, `TwoPlusTwo.saturated_correct_iff`, `TwoPlusTwo.saturated`, `TwoPlusTwo.classesBijectionUnit`, `TwoPlusTwo.rayInjectiveExecution_eq_four` (`Calibration`); `not_rayInjectiveSaturated_of_linkable` (`RayInjectiveSaturation`) | Proved in the ray-injective domain: `Φ^{2+2}_N` has exactly one correct saturated class, Figure 11(b)'s path fact — rule — rule — query, and its entry in the execution is the star `[4]`, whatever hypothesis supplies the principal unifiers. The path is saturated because its only free ray, the query's `R`, has no colour. Conversely, a saturated diagram uses every ray that some link could use (`not_rayInjectiveSaturated_of_linkable`), and in a correct one the links' first arguments then force the query, a rule with `X = 1`, a rule with `X = 0` and the fact, and nothing else. |
| ES2022 Def 2.27 against a context (issue #64, Track D) | `ContextualSharingCensus.saturated_iff`, `ContextualSharingCensus.shared_no_class`, `ContextualSharingCensus.independent_unique`, `ContextualSharingCensus.rayInjectiveExecution_independent` (`Calibration`); `PortwiseShape.execution_not_perRayAlpha`, `PortwiseShape.execution_not_portwise` (`Experiments`) | Proved in the ray-injective domain: `[+p(X), +q(X), c]` and `[+p(X), +q(Y), c]`, each tested by `[−p(a)] + [−q(b)]`, have one saturated class, the full two-link diagram. With the shared variable it is not correct, so the execution is empty. With independent variables there is one class, whose entry is `[c]`. Interfaces that read each ray on its own identify the two centres, so they cannot predict whether the execution has a class. One is per-ray α-equivalence, with an independent permutation per ray, which is coarser than α-equivalence. The other is `portwiseShape`, which respects it, and is coarser still: `[p(X, X)]` and `[p(X, Y)]` have the same shape but are not per-ray α-equivalent (`PortwiseShape.portwiseShape_aliased`, `PortwiseShape.aliased_not_perRayAlphaEq`). From #69. |
| Thesis §52.4; ES2022 p. 42 (closed diagrams) | `RayInjectiveCorrectSaturatedDiagram.ofClosed`, `RayInjectiveCorrectSaturatedDiagram.ofClosed_output_empty`, `rayInjectiveExecution_ofClosed` (`Execution`) | Proved: a closed, correct, ray-injective diagram is a class, and its output has no rays. Its entry in the execution is the empty star (`rayInjectiveExecution_ofClosed`). |

### Proofs (ES2022 §4)

| Source | Declarations (module) | Status |
| --- | --- | --- |
| ES2022 Figure 21a, Def 4.1, Notation 4.4, Def 4.5, Figure 21d (formulas, proof-structures, cut elimination) | `Formula`, `ProofStructure` with `WellFormed`, `WellTyped` and `conclusions`, `CutStep` (`ProofStructures`) | Defined. Proof-structures are unlabelled, as in Def 4.1, and `WellTyped` is the typing that Figure 24's translation produces. The ax/cut step requires the axiom's other conclusion to differ from the cut's other end, as in the proof of Lemma 4.18, so a vicious circle does not reduce. From #65, whose structures were labelled only and whose cut step accepted the vicious circle. |
| ES2022 Def 4.1 and Figure 21d (what cut elimination keeps); Lemma 4.18's statement | `ProofStructure.wellFormed_iff` (`ProofStructures`); `ProofStructure.reduceAxiom_wellFormed`, `ProofStructure.reduceTensorPar_wellFormed`, `CutStep.wellFormed`, `CutStep.wellTyped`, `CutStep.conclusions`, `ProofStructure.wellTyped_iff`, `ProofStructure.isAtom_iff`, `ProofStructure.isTensorConclusion_iff`, `ProofStructure.isParConclusion_iff` (`ProofStructureReduction`); `ProofStructureExamples.untypable_wellFormed`, `ProofStructureExamples.untypable_not_wellTyped`, `ProofStructureExamples.untypable_step`, `ProofStructureExamples.untypable₁_not_wellFormed` (`Calibration`) | Proved: the ax/cut step keeps well-formedness with no typing; every step keeps a typing, and the conclusions in order; and every step from a well-formed, well-typed structure gives a well-formed one. Without a typing, the ⊗/⅋ step can break Def 4.1's constraint on cuts, since it cuts the tensor's premises against the par's whatever links introduce them: `untypable` is well formed, but its reduct cuts two tensor conclusions. So the ⊗/⅋ reduct of an unlabelled proof-structure need not be a proof-structure, although Lemma 4.18 reads `R ↝ S` between proof-structures. The reduct of a well-typed one is, and Def 4.6's proof-nets, the translations of sequent proofs (Figure 24), are well typed; the translation is not formalised. Termination, confluence and the preservation of the correctness criterion are not formalised. |
| ES2022 Def 4.23 and the Danos–Regnier criterion (§4.3) | `ProofStructure.switching`, `ProofStructure.CorrectMLL`, `ProofStructure.CorrectMIX` (`ProofStructures`) | Defined by the criterion: every switching graph is a tree (MLL) or a forest (MLL+MIX). That this characterises the proof-nets of Def 4.6 is not proved. |
| ES2022 Defs 4.8, 4.9, 4.16 and 4.17 (addresses, the vehicle) | `ProofStructure.address?`, `signature`, `Colour`, `colouredWith`, `ProofStructure.axiomStarWith?`, `ProofStructure.vehicleWith?`, `ProofStructure.axiomStar?_eq_axiomStarWith?`, `ProofStructure.vehicle?_eq_vehicleWith?`, `ProofStructure.vehicle?`, `ProofStructure.cutConstellation`, `ProofStructure.computationalContent?` (`ProofStructureVehicle`); `RawConstellation.disjointUnion` (`ConstellationUnion`) | Defined, as constellations of the stellar syntax. `p` is indexed by positions, as Def 4.9 and Def 4.17 use it, although the basis on p. 34 lists `p_A` for formulas. Addresses are partial: `none` on a directed cycle of tensor and par links, which Def 4.1 allows and Remark 4.7 excludes. The signature also has §4.3's colour `t` and constant `g` (#198), and the vehicle can be coloured `c` or `t` (Def 4.16's full colouration). |
| ES2022 Examples 4.20 and 4.21 | `ProofStructureExamples` (`Calibration`) | Proved: 4.20 is an MLL proof-net, with a cut between a par and a tensor, whose vehicle and cuts are the printed ones and whose three cut steps reach `Ax(3, 6)`. 4.21 is not correct, and its reduct, two vicious circles, has no cut step. |
| ES2022 Def 4.27 and §4.3's colours (the tests of a proof-structure, and the vehicle `+t.Φ^ax_S` they face) | `gTerm`, `gX`, `unaryStar`, `ternaryStar`, `ProofStructure.atomTestStar?`, `ProofStructure.tensorTestStar`, `ProofStructure.parTestStars`, `ProofStructure.conclusionTestStar`, `ProofStructure.test?`, `ProofStructure.test?_eq_none_of_length_ne`, `ProofStructure.testVehicle?`, `selectC`, `selectT`, `selectC_opClosed`, `selectT_opClosed`, `selectC_selectT_disjoint`, `TestRay`, `TestRay.objective`, `TestRay.dual_selectC`, `TestStar`, `RawConstellation.ofList_ray`, `List.exists_of_mapM_eq_some`, `ProofStructure.test?_testStar`, `ProofStructure.test?_objective`, `ProofStructure.test?_sameLinks`, `ProofStructure.vehicleWith?_objective`, `ProofStructure.testVehicle?_noSelectedRay` (`ProofStructureTests`); `ProofStructureTestExamples.figure29_test`, `ProofStructureTestExamples.figure29_testVehicle`, `ProofStructureTestExamples.figure29_not_correctMIX`, `ProofStructureTestExamples.example420_test_left`, `ProofStructureTestExamples.example420_test_right`, `ProofStructureTestExamples.example420_test_missing`, `ProofStructureTestExamples.figure29_test_surplus`, `ProofStructureTestExamples.example420_test_facts` (`Calibration`) | Defined: the test `Φ_S^{test(ϕ)}` of a switching, one choice per par link as in `switching`, and the vehicle `+t.Φ^ax_S` it faces. The test has, for each atom `v`, `[−t.addr_S(v, X), +c.p_v(g·X)]`; for each tensor `v = u ⊗ w`, `[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]`; for each par, `[−c.p_u(g·X), +c.p_v(g·X)] + [−c.p_w(g·X)]` (`⅋L`) or `[−c.p_u(g·X)] + [−c.p_w(g·X), +c.p_v(g·X)]` (`⅋R`); for each conclusion, `[−c.p_v(g·X), p_v(X)]`; and for each cut, `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]`. The stars are listed by links, which the proof of Lemma 4.28 notes is equivalent to Def 4.27's listing by vertices. Readings: Def 4.27's `out(e) = {u, w}` is read as the premises, `in(e)` in Def 4.23; the address ray is coloured `−t`, as in the proof of Prop 5.7; Figure 29's `+t` on its second atom star is read as a misprint. Proved: every ray of the test and of the vehicle is objective; `{±c}` and `{±t}` are closed under `op` and disjoint; no ray of `+t.Φ^ax_S` has a colour in `{±c}`; and, as every `t`-ray of a test is negative, `{±c} ∪ {±t}` and `{±c}` give the same links on a test. The calibration checks the printed test and vehicle of Figure 29 and Example 4.20's test for both switchings. H1′ for cut-free tests, and Prop 5.9's instance of Lemma 5.2 given H2, are in the next row (#201). Not here: H2 for tests and `{±c}`; Def 5.4's tests of a sequent, Prop 5.7's adapters, Lemma 4.28, Cor 4.29 and Thm 4.31. |
| ES2022 Prop 5.9's use of Lemma 5.2: a cut-free proof-structure's test against the vehicle `+t.Φ^ax_S` (#135) | `OnlyX`, `onlyX_X`, `onlyX_app`, `onlyX_gTerm`, `onlyX_dot`, `onlyX_gX`, `onlyX_branchTerm`, `onlyX_pathTerm`, `onlyX_located`, `onlyX_colouredWith`, `OnlyXStar`, `onlyXStar_binary`, `onlyXStar_unary`, `onlyXStar_ternary`, `onlyX_cgX`, `ProofStructure.test?_forall`, `ProofStructure.atomTestStar?_onlyX`, `ProofStructure.parTestStars_onlyX`, `ProofStructure.test?_onlyX`, `ProofStructure.test?_selectedAtMostOneVariable`, `CutFreeTestRay`, `CutFreeTestStar`, `cutFreeTestStar_binary`, `cutFreeTestStar_unary`, `cutFreeTestStar_ternary`, `cutFreeTestRay_c`, `CutFreeTestRay.of_selectC`, `located_eq_of_dual`, `ProofStructure.atomTestStar?_cutFree`, `ProofStructure.parTestStars_cutFree`, `ProofStructure.test?_cutFreeRay`, `ProofStructure.test?_renamingLinked`, `ProofStructure.test?_renamesSelected`, `ProofStructure.test?_eq_some`, `ProofStructure.parTestStars_length`, `ProofStructure.parStars_length`, `ProofStructure.length_of_mem_allChoices`, `ProofStructure.test?_complete`, `selectCT`, `OneEntry`, `ProofStructure.test_vehicle_entries`, `ProofStructure.test_vehicle_oneEntry_iff` (`ProofStructureTestExecution`); `ProofStructureTestExecutionExamples.parAxiom`, `ProofStructureTestExecutionExamples.parAxiom_cutFree`, `ProofStructureTestExecutionExamples.parAxiom_atoms`, `ProofStructureTestExecutionExamples.parAxiom_choices`, `ProofStructureTestExecutionExamples.parAxiom_test_complete`, `ProofStructureTestExecutionExamples.parAxiom_test_left`, `ProofStructureTestExecutionExamples.parAxiom_testVehicle`, `ProofStructureTestExecutionExamples.parAxiom_renamesSelected`, `ProofStructureTestExecutionExamples.parAxiom_entries` (`Calibration`) | Proved, under `hMGU`, for a cut-free proof-structure. Every ray of a test has the one variable `X`, so at most one variable per ray for any selection. Without cuts every `c`-ray of a test is `±c.p_v(g·X)`, two of them linked for `{±c}` have the same `p_v`, and their colour-erased terms are equal, so the test is renaming-linked for `{±c}`; with #199's condition, H1′ holds with `A = {±t}` and `B = {±c}`. A switching with one choice per par link, as `allChoices` lists them, gives a test when every atom has an address, its par links giving exactly two stars each (#198's review). For the test `Φ` of a switching, the vehicle `Ψ = +t.Φ^ax_S` and H2 for `Φ` and `{±c}`, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, `Ex` executing for `{±c} ∪ {±t}`: by #195 with `A = {±t}` and `B = {±c}`, and #191, as `Ex(Φ)` and `Ex_c(Φ)` are equivalent presentations. So `Φ ⊥₁ Ψ` exactly when `Ex(Φ) ⊥₁ Ψ`, ⊥₁ read on the sets of entries: Prop 5.9's use of Lemma 5.2 for its proof-structure tests, which Lemma 5.2 as printed does not give (#194). The calibration instantiates it on `⊢ X⊥ ⅋ X`, whose left-switched test and vehicle it computes by `rfl`; Example 4.20 has a cut. Cuts break renaming links: a cut star's `−c.p_u(X)` links to the test's `+c.p_u(g·X′)`, and `X` against `g·X′` is no renaming; H1′ should still hold there by a finer argument, not given. Not here: H2 for tests, a hypothesis here and proved for well-formed cut-free structures in #203 (next row); the tests of a sequent (Def 5.4) and Prop 5.7's adapters, ⊥_R, and multiplicities. New mathematics on the ray-injective reconstruction. |
| ES2022 Prop 5.9's use of Lemma 5.2, without the hypothesis H2: the tests of well-formed cut-free proof-structures are normalising (#135) | `coloured_located_inj`, `cKey`, `cKey_coloured`, `cKey_eq_some`, `cKey_t`, `cKey_plain`, `keysOfStar`, `keyList`, `keysOfStar_unary`, `keysOfStar_binary`, `keysOfStar_ternary`, `countP_ge_two`, `le_sum_map_of_getElem?`, `add_le_sum_map`, `count_pos_keysOfStar`, `keysOfStar_index_eq`, `count_keyList`, `ofList_key_unique`, `ofList_key_exists`, `dual_c`, `eq_not_of_dual_c`, `ProofStructure.test?_stars`, `ProofStructure.keysOfStar_atom`, `ProofStructure.keyList_atoms`, `ProofStructure.keysOfStar_tensor`, `ProofStructure.keyList_par`, `ProofStructure.keysOfStar_conclusion`, `foldl_add_add`, `length_filter_eq_sum`, `exists_of_sum_pos`, `count_le_one_of_nodup`, `count_eq_one_of_nodup_mem`, `count_map_true`, `count_map_true_false`, `sum_map_zero`, `sum_map_ite_eq`, `foldl_ends`, `foldl_links`, `ProofStructure.linkKeys`, `ProofStructure.count_keyList_par`, `ProofStructure.count_keyList_append`, `ProofStructure.count_keyList_test`, `ProofStructure.count_linkKeys_true`, `ProofStructure.count_linkKeys_false`, `ProofStructure.count_true_keyList_test`, `ProofStructure.count_false_keyList_test`, `ProofStructure.live_of_introCount_pos`, `ProofStructure.live_of_useCount_pos`, `ProofStructure.count_conclusions`, `ProofStructure.testStars`, `ProofStructure.count_keyList_test_le`, `ProofStructure.count_keyList_test_live`, `ProofStructure.live_of_count_keyList_pos`, `ProofStructure.test?_supportBelow`, `ProofStructure.test?_uniquePartners`, `ProofStructure.test?_normalising`, `ProofStructure.test_vehicle_entries_of_wellFormed`, `ProofStructure.test_vehicle_oneEntry_iff_of_wellFormed` (`ProofStructureTestNormalisation`); `ProofStructureTestNormalisationExamples.parAxiom_wellFormed`, `ProofStructureTestNormalisationExamples.parAxiom_uniquePartners`, `ProofStructureTestNormalisationExamples.parAxiom_normalising`, `ProofStructureTestNormalisationExamples.parAxiom_entries_of_wellFormed`, `ProofStructureTestNormalisationExamples.parAxiom_oneEntry_iff` (`Calibration`) | Proved, under `hMGU`, for a well-formed cut-free proof-structure (`ProofStructure.WellFormed`, Def 4.1). A `c`-ray `±c.p_v(g·X)` of a test has the key `(sign, v)`; two `c`-rays are linked for `{±c}` exactly when they have opposite signs and one position. In the test, the positive key `(true, v)` occurs as often as `v` is the target of a link, and the negative key `(false, v)` as often as `v` is the source of one, plus once if `v` is a conclusion; Def 4.1 makes each live position the target of exactly one link and the source of at most one, and a conclusion exactly when the source of none, so each key occurs at most once, and both keys of a live position exactly once. In a constellation given by a list of stars, a key occurring once is carried by one ray, so every `c`-ray of the test has exactly one partner (#202's `UniquePartners`), and with bounded support and #201's renaming links, #202's condition gives H2 for the test. So Prop 5.9's instance of Lemma 5.2 holds without that hypothesis: `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, and `Φ ⊥₁ Ψ` holds exactly when `Ex(Φ) ⊥₁ Ψ` does, ⊥₁ read on the sets of entries. The calibration checks that `⊢ X⊥ ⅋ X` is well formed and its tests normalising, and the identity for them with no hypothesis left. Not here: Prop 5.9's other instance (Def 5.4's tests of a sequent, Prop 5.7's adapters), ⊥_R, multiplicities, and structures with cuts. New mathematics on the ray-injective reconstruction. |
| ES2022 Def 5.1 and thesis §69.4 (orthogonality `⊥^fin`, `⊥^1`, `⊥^R`) (#135) | `FiniteEntries`, `SingleEntry`, `RawConstellation.FiniteClasses`, `RawConstellation.SingleClass`, `finiteEntries_of_finiteClasses`, `singleEntry_of_singleClass`, `RawConstellation.FiniteClasses.of_presentationEquiv`, `RawConstellation.SingleClass.of_presentationEquiv`, `Term.hasColour`, `starRays`, `RawConstellation.rootRays`, `RawConstellation.roots`, `RawConstellation.rootRays_succ`, `RawConstellation.rootRays_of_supportBelow`, `RawConstellation.roots_eq_of_supportBelow`, `OrthogonalFin`, `OrthogonalOne`, `OrthogonalRoots`, `OrthogonalRootsClasses`, `OrthogonalFinClasses`, `OrthogonalOneClasses`, `OrthogonalFinClasses.orthogonalFin`, `OrthogonalOneClasses.orthogonalOne`, `OrthogonalRootsClasses.orthogonalRoots`, `OrthogonalRoots.orthogonalOne`, `orthogonalFin_comm`, `orthogonalOne_comm`, `orthogonalFinClasses_comm`, `orthogonalOneClasses_comm` (`Orthogonality`); `OrthogonalityExamples.sharedRay_lemma5_2_fails`, `OrthogonalityExamples.same_apart_quotient`, `OrthogonalityExamples.same_rootRays`, `OrthogonalityExamples.apart_rootRays`, `OrthogonalityExamples.roots_depends_on_presentation`, `OrthogonalityExamples.multiplicity_singleEntry_not_singleClass` (`Calibration`) | Defined, on the ray-injective execution under `hMGU`, in two readings of `|Ex|`: on sets of entries, as ES2022 Def 2.27 writes the execution, and counting correct saturated classes, as the thesis's abstract execution does (§52.3; §69.4 writes `|AEx_C(Φ₁ ⊎ Φ₂)| = 1`). Counting classes implies counting entries, not conversely. `⊥^fin` and `⊥^1` are symmetric in both readings, since `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations. `Roots(Φ)`, "the star of uncoloured rays", is formalised as printed: the rays without a colour of the stars below a bound of the support, in one star with their variables as they are. It does not depend on the bound, but as printed it depends on the presentation: `[f(X)] + [f(X)]` and `[f(X)] + [f(Y)]` present one constellation, with stars of uncoloured rays `[f(X), f(X)]` and `[f(X), f(Y)]`, which are not variants. The sources' uses give every star the one variable `X` (thesis Figure 70.1); keeping each star's variables apart would make `Roots` presentation-invariant but would change the roots those uses expect (by hand). ES2022 writes `Ex` without `A` in `⊥^R`, the thesis `Ex_C`, which is followed. In Def 5.1's terms, #194's example refutes Lemma 5.2 for `⊥^1` on sets. Not here: the symmetry of `⊥^R`, orthogonals and behaviours (Defs 5.10–5.11). |
| ES2022 Lemma 5.2 and thesis Lemma 69.8 for the tests of well-formed cut-free proof-structures against their vehicles, `⊥^fin` and `⊥^1` on sets of entries (#135) | `oneEntry_iff_singleEntry`, `ProofStructure.test_vehicle_orthogonalFin_iff`, `ProofStructure.test_vehicle_orthogonalOne_iff`, `ProofStructure.vehicle_test_orthogonalFin_iff`, `ProofStructure.vehicle_test_orthogonalOne_iff` (`ProofStructureOrthogonality`); `OrthogonalityExamples.parAxiom_orthogonal_iff` (`Calibration`) | Proved, under `hMGU`, with `Ex` for all colours `{±c} ∪ {±t}`: for a well-formed cut-free proof-structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`, `Φ ⊥ Ψ` exactly when `Ex(Φ) ⊥ Ψ`, and `Ψ ⊥ Φ` exactly when `Ψ ⊥ Ex(Φ)`, for `⊥^fin` and `⊥^1` read on sets of entries, since the two executions have the same entries. The calibration checks it for `⊢ X⊥ ⅋ X` with no hypothesis left. Not here: the readings counting classes, where #192 shows such identities can fail; `⊥^R`; and Prop 5.9's other instance, Def 5.4's tests of a sequent with Prop 5.7's adapters. |

### Not yet formalised

| Source | Status |
| --- | --- |
| ES2022 Defs 2.28–2.29; thesis §§49.43–49.46, 49.52 (concealing, noise filtering, hyperexecution); the execution as a constellation | Not formalised (#135). `Calibration` reproduces parts of the example in thesis §§49.50–49.53. |
| ES2022 Lemma 3.17, Thm 3.18 (partial pre-execution, confluence), in general | Not formalised. Both fail as printed (#175, #180). What holds is in the gate-5 rows above: no link for `B` remains in `Ex_B(Φ)`, the case `A ⊆ B` of Lemma 3.17 with `Φ′ = ∅`, and, for disjoint selections, Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 as sets of entries, in #184's fragment under semantic separation (H1′) and normalisation (#191, #197). With multiplicities, Lemma 3.17 and Thm 3.18 fail even under those hypotheses (#192). Lemma 3.17 with `Φ′ ≠ ∅` holds as sets when no ray of `Φ′` has a colour in `B` (#195). Not formalised: Lemma 3.17 when `Φ′` has rays coloured in `B`, the case Lemma 5.2 uses, where Def 3.15's condition is not enough: the lemma fails even for `A = B` when the shared ray has no variable (#194). |
| ES2022 §3 (logic programs, Turing machines, tile systems) | Not formalised. |
| ES2022 §4: the sequent calculus and its translation (Figure 24), Lemma 4.18 and Thm 4.19 (simulation of cut elimination), §4.3's stellar correctness and Thm 4.31 | Not formalised. A first slice, from #65, is above (#159), and so are Def 4.27's tests (#198). |
| ES2022 §§5–6 (orthogonality Def 5.1, behaviours Defs 5.10–5.11, Thms 5.20, 5.21, 6.7, 6.11, 6.12) | Not formalised (#58 B1, C3), except Def 5.1, defined in two readings of `|Ex|` with `Roots` as printed (#204, rows above). Lemma 5.2 (invariance of orthogonality under execution) fails for ⊥₁ under Def 3.15's condition, read on the sets of entries (#194). Its identity holds, as sets, for a cut-free proof-structure's test against `+t.Φ^ax_S` given H2 for the test, the instance of Prop 5.9's proof (#201), and without that hypothesis for well-formed cut-free proof-structures, whose tests are normalising (#203); with it, Lemma 5.2 holds for `⊥^fin` and `⊥^1` on sets for those tests against their vehicles (#204). Def 5.4's tests of a sequent and Prop 5.7's adapters are not formalised. |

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
| `PartialExecutionUnion` | P | — | — | new in #195: #135 gate 5, ES2022 Lemma 3.17 with `Φ′` that has no ray coloured in `B`, as sets of entries |
| `PartialExecutionRenaming` | P | — | — | new in #199: #135 gate 5, a local sufficient condition for semantic separation (H1′): renaming links for `B`, and at most one variable per ray with a colour in `A` |
| `PartialExecutionNormalisation` | P | — | — | new in #202: #135 gate 5, a sufficient condition for normalisation (H2): bounded support, unique partners and renaming links give each star the correct saturated class of its component |
| `PartialExecutionTreeComponents` | P | — | — | new in #207: #135, the plan for Thm 4.19: a tree component is the only correct saturated class at its stars, so when every component is a tree the execution has one star for each component (the census of `Ex_B(Ψ_R)` in Lemma 4.18's axiom–cut case) |
| `Orthogonality` | P | — | — | new in #204: #135, ES2022 Def 5.1 and thesis §69.4, the orthogonality relations `⊥^fin`, `⊥^1` and `⊥^R` in two readings of `|Ex|`, symmetry, and `Roots` as printed |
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
| `ProofStructureVehicle` | P | — | — | new in #159: ES2022 Defs 4.9 and 4.17, the addresses and the vehicle, from #65; #198: §4.3's colour `t` and constant `g`, and the vehicle with either colour |
| `ProofStructureReduction` | P | — | — | new in #165: what ES2022's cut elimination keeps of a proof-structure, from the review of #159 |
| `ProofStructureTests` | P | — | — | new in #198: ES2022 Def 4.27, the tests of a proof-structure, and the vehicle `+t.Φ^ax_S` they face, with their objective rays and links (#135) |
| `ProofStructureTestExecution` | P | — | — | new in #201: #135, H1′ for cut-free tests through renaming links, complete switchings, and Lemma 5.2's identity, as sets, for a cut-free test against `+t.Φ^ax_S` given H2 for the test (ES2022 Prop 5.9's instance) |
| `ProofStructureTestNormalisation` | P | — | — | new in #203: #135, H2 for the tests of well-formed cut-free proof-structures (unique partners, by counting keys), and so Lemma 5.2's identity for Prop 5.9's instance without that hypothesis |
| `ProofStructureOrthogonality` | P | — | — | new in #204: #135, ES2022 Lemma 5.2 for `⊥^fin` and `⊥^1` on sets of entries, for the tests of well-formed cut-free proof-structures against their vehicles |

### Calibration

| Module | Role | #81 | Proposed | Note |
| --- | --- | --- | --- | --- |
| `Examples` | C | `Calibration` | — |  |
| `DualitySubstitutionCounterexample` | C | `Calibration` | — |  |
| `PrincipalDualityCounterexample` | C | `Calibration` | — |  |
| `RepeatedOccurrenceFreeRays` | C | `Calibration` | — |  |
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
| `Paper2022TwoStepRepeatedFixture` | C | `Calibration` | — |  |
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
| `OrthogonalityExamples` | C | — | — | new in #204: Lemma 5.2 for `⊢ X⊥ ⅋ X`'s tests with no hypothesis left; #194's example in Def 5.1's terms; `Roots` as printed depends on the presentation |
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
| `TreeComponentsExamples` | C | — | — | new in #207: the census for `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` with `{±b}`, a path and a lone star; and in `[+b(X), −b(X)]`, whose component is a loop, a second correct saturated class, so uniqueness needs the tree (#135, the plan for Thm 4.19) |
| `PrincipalStages` | C | — | — | new in #181: solving equations in stages, `X = f(Y)` then `Y = c`, and a clash found at the second stage (#135, gate 5) |
| `MultiplicityCounterexample` | C | — | — | new in #192: ES2022 Lemma 3.17 with `Φ′ = ∅` and thesis Lemma 64.9 fail with multiplicities under separation and normalisation, and so does Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`; the expansion on classes is not injective (#135, gate 5) |
| `Paper2022OccurrenceExperiment` | C | `Experiments` | — | placed in `Calibration` by role in #91 (§6) |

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
- **`Paper2022OccurrenceExperiment`.** #81 puts it in `Experiments`, but it tests the sources' own nondeleting Φ+φ: an unchanged template cannot carry two different specialisations. That makes it calibration.

#91, which replaced #81, places both modules by role.

Two more modules are calibration with a caveat:
- `StageTwoResidual` works under a proposed repair of thesis §49.52, reading "n > 1" as "n ≥ 1".
- `ContractionSourceLabels` diagnoses thesis §49.33, but also states a labelled alternative policy.

## 7. Not covered

- **Declaration names inside supporting modules.** Batch 3 may change them freely, so they are not mapped one by one.
