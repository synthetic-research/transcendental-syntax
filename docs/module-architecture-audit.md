# Mathematical module ownership and dependency audit

**Retired requirement — 8 December 2026.** The decision below that primary research belongs in flat `TranscendentalSyntax/*.lean` is retired. With 277 modules in the main library, a flat directory shows neither which mathematical theory a module belongs to nor whether theories depend on each other in the right direction. The import graph grew in development order instead: 29 imports go against the dependency order of the theories. It is replaced by [the architecture](architecture.md) by mathematical theory, adopted at step S0, which moves no module: S0 gives each module of the main library and `Calibration` a unit, and the later steps move the modules into the units' directories. CI already checks those modules' imports against the units' dependency DAG, moved or not, apart from 29 listed exceptions that may only be removed.

**Historical snapshot — 18 October 2026 (PR #23).** This document
records the module names and dependency decisions at that checkpoint. Its
fixed-presentation diagram classes (`DiagramIsomorphism`, `DiagramClass`) are
retired: the current model is in
[`DiagramQuotient`](../TranscendentalSyntax/DiagramQuotient.lean). It is
**not the current import or public API inventory** after the batch-1 renames
and declaration moves in [PR #85](https://github.com/synthetic-research/transcendental-syntax/pull/85).
For the current source-to-declaration map, module ownership, and exact
old-to-new qualified declaration names, use the
[module and API ownership blueprint](module-ownership-blueprint.md).
The old module names below are deliberately retained as historical evidence.

**Removed in #264.** `contractToFinite_connected`, named below, no longer exists; it is `FiniteMultigraph.ContractionFinIndex.connected` (`ContractionGraph`) applied to `FiniteMultigraph.canonicalContractionFinIndex`.

Status: **structural research refactor**, 18 October 2026, PR #23 (merged). This is not a theorem of source adequacy or a declaration that the research calculus has been definitively selected.

## Decision

Primary formal research belongs in flat `TranscendentalSyntax/*.lean`, named for mathematical objects, relations, and their substantial invariance theorems. `FiniteModel/` is **provisional historical experimentation** rather than a permanent peer mathematical architecture. Its results may be reused selectively or retired; this refactor does not change any of its 100 Lean modules.

The mathematical declaration namespace `TranscendentalSyntax.SourceStellar` and its pre-existing theorem names remain stable. Filename changes do not amount to an assertion that the 2020, 2022, and 2023 calculi are equivalent. Their admissibility and correctness differences remain explicit.

## Ownership and intentional direct dependencies

| Module | Owns | Direct primary imports |
| --- | --- | --- |
| `Syntax` | Term/signature/star/constellation grammar and α-equivalence | — |
| `AlphaCounterexamples` | Failure of the literal one-way renaming to form a symmetric relation | `Syntax` |
| `ConstellationRenaming` | Raw-star and constellation renaming and alpha-class invariance | `Syntax` |
| `ConstellationQuotient` | Quotient representative existence and characterization by bijective renaming | `ConstellationRenaming` |
| `Duality` | Selected colours, duality, duality invariance under α-renaming | `ConstellationRenaming` |
| `DualitySubstitutionCounterexample` | Concrete source-syntax failure of duality preservation under **arbitrary** substitutions | `Duality` |
| `PrincipalDualityCounterexample` | Concrete **correct**, ray-injective source diagram whose selected edge's proved **principal** unifier destroys source `Dual` on two surviving rays in the canonical fused RawStar; thesis-equivalence not claimed | `DualitySubstitutionCounterexample`, `Fusion`, `Correctness`, `DiagramIncidence`, `FusionCanonical` |
| `Diagrams` | Dependency edges, graph homomorphisms, selected ray ports, valid diagram presentations | `Duality` |
| `ContractionCarrier` | Selected-edge deletion, merged-vertex carrier, contracted-edge endpoints and walks; proved connectivity and self-loop vertex bijection | `Diagrams`, `Indexing` |
| `ContractionReindex` | `ContractionFinIndex` certificates and honest `FiniteMultigraph` with proven connectivity *given* bijections | `ContractionCarrier` |
| `ContractionFinIndexTotal` | **Proven unconditional** finite graph numerical reindexing, with non-loop vertex merge and self-loop vertex bijection; `contractToFinite_connected` | `ContractionReindex`, `FusionFinPositions` |
| `RayLinkInterpretations` | Comparison of template-indexed and diagram-occurrence-indexed simple ray-link graphs; source-admissibility identity audit | `Diagrams` |
| `DiagramRenaming` | Transport of indexed rays, dependency edges, and diagram presentations | `Diagrams` |
| `Indexing` | Generic invertible index maps (`IndexBijection`) independent of graph and fusion semantics | — |
| `DiagramIsomorphism` | Labelled undirected graph isomorphism and fixed-presentation classes | `DiagramRenaming`, `Indexing` |
| `DiagramClassRenaming` | Renaming operation on *fixed raw* diagram-isomorphism classes | `DiagramIsomorphism` |
| `DiagramQuotient` | Combined graph and raw-α representative quotient `SourceDiagram` | `ConstellationQuotient`, `DiagramIsomorphism` |
| `FreeRays` | Free ports, closedness, quotient invariance | `DiagramQuotient` |
| `Extension` | Source embedding preorder and ambient structural saturation | `FreeRays` |
| `RayInjectivity` | Restricted ray-injective diagram domain and extension | `Extension` |
| `DiagramIncidence` | Injective edge-end-to-port assignment, including both ends of a graph loop; proved equivalent to ray injectivity **on already simple diagrams** | `RayInjectivity` |
| `ContractionIncidence` | Surviving edge-end port trace and injectivity; residual port-incidence/free-status equivalence relative to old occurrence ports | `ContractionCarrier`, `DiagramIncidence` |
| `ContractionRayPorts` | Exact surviving ray-port bijection onto contracted vertex carrier, preserving edge-end locations and injectivity | `ContractionIncidence` |
| `ContractionOccurrenceStars` | Occurrence-indexed substituted `RawStar`s for all old vertices, disjoint from original source-template inventory; concrete new indexed port rays and exact coloured term values | `FusionCanonical`, `ContractionReindex`, `ContractionStarTerms` |
| `ContractionResidualEdges` | Construct full graph homomorphism and valid presented diagram from explicit **new** edge ray, duality, and faithful-position witnesses; proof obligations remain input data | `ContractionOccurrenceStars`, `DiagramIncidence` |
| `ContractionStarTerms` | Exact free-ray index bijection and coloured value equality; source lookup valid/unique for all retained edge ends | `ContractionRayPorts`, `Actualisation` |
| `ContractionSourceLabels` | Conditional global-template deletion obstruction; defined source labels under candidate nondeleting fresh template (requires a fresh index) | `ContractionRayPorts`, `ContractionReindex` |
| `ContractionFreshIndex` | Shift source template indices into positive Nat, reserve zero, preserve original graph homomorphism and source-star labels | `ContractionSourceLabels` |
| `RayInjectiveSaturation` | Closed ⇒ saturated theorem **only for** the restricted domain | `RayInjectivity` |
| `PermissiveSaturation` | Degeneracy of ambient saturation: no permissive diagram with an edge is `StructurallySaturated` | `Extension` |
| `UnderlyingEquations` | Diagram-occurrence-scoped terms, equation family and mathematical solvability | `DiagramQuotient` |
| `Correctness` | **Distinct** 2020/2022 presentation-level correctness criteria | `UnderlyingEquations`, `FreeRays` |
| `EquationRenaming` | Local α-renaming of equation scopes and actual problem invariance for raw renaming | `UnderlyingEquations` |
| `EquationTransport` | Solution transport under vertex/edge reindexing | `EquationRenaming` |
| `EquationInvariance` | Actual selected-ray correspondence across α/graph isomorphisms, complete diagram-isomorphism solvability, quotient-lifted correctness | `EquationTransport`, `Correctness` |
| `Fusion` | Principal single-equation unifier; indexed remainder; solvability correspondence; and composition of a principal remainder solution into a principal whole-family solution | `EquationRenaming` |
| `FusionPositions` | Generic disjoint two-star surviving-ray indices, and a corresponding index isomorphism | `Indexing` |
| `FusionFinPositions` | Explicit finite-numbering isomorphisms for deleted ray slots, disjoint ray inventories and two-deletion loop inventories | `FusionPositions` |
| `ScopedReification` | Lean-core injective `Fin n × Nat → Nat` variable code, coloured scoped-term-to-source-term reification and erasure invariance | `UnderlyingEquations` |
| `FusionPorts` | Source ray-port survival under a candidate contraction, literal residual trace iff safety, and 2020 ray-injectivity sufficiency | `RayInjectivity`, `FusionPositions` |
| `Actualisation` | Principal whole-problem solution, exact free-ray output index, witnessed coloured residuals, universal instance property, and sequential/composed principal fusion equality on free-ray terms | `Fusion`, `FreeRays` |
| `FusionStar` | Non-loop local fused-star ray family and explicit `IndexBijection` to original local surviving ray ports; coloured substitution composition; restricted port trace | `Actualisation`, `FusionPorts` |
| `FusionLoop` | Separate single-star two-ray deletion for a selected self-loop; source ray-count equality, distinct selected positions, survivor isomorphism and coloured substitution composition | `FusionStar`, `ContractionIncidence` |
| `FusionRawStar` | Source `RawStar σ` constructors from checked scoped fusion terms, given explicit finite-index and name-code certificates; reified substitution-composition theorems | `ScopedReification`, `FusionLoop` |
| `FusionConstellation` | Candidate raw and quotient constellations containing actual fused `RawStar`, with old source templates preserved under +1 shift | `FusionRawStar`, `ContractionFreshIndex` |
| `FusionCanonical` | Genuine non-loop and loop `RawStar` and candidate constellations with **both** code/index certificates discharged | `FusionConstellation`, `FusionFinPositions` |
| `Examples` | Independent source syntax/diagram fixtures | `Diagrams` |
| `SaturationExamples` | Permissive/ray-injective extension, correctness, and shared-port fusion counterexamples | `Correctness`, `RayInjectiveSaturation`, `FusionPorts`, `RayLinkInterpretations` |

All source imports are one-way; source modules never import `FiniteModel`. The root `TranscendentalSyntax.lean` is an aggregate import of the primary modules only, not a mathematical source or an adequacy proof; it does not import `FiniteModel`, so `lake build` and CI no longer compile that directory.

**Current status:** the flat primary theory also includes source-independent indexing (`Indexing`, `FusionPositions`) and thesis-motivated edge-incidence work (`DiagramIncidence`) plus source-neutral graph contraction (`ContractionCarrier`), certified Fin reindexing (`ContractionReindex`), surviving incidence/port/coloured-ray transport (`ContractionIncidence`, `ContractionRayPorts`, `ContractionStarTerms`), candidate source-template policies (`ContractionSourceLabels`, `ContractionFreshIndex`), separate one-star loop fusion (`FusionLoop`), arithmetic finite ray numbering (`FusionFinPositions`), injective scope reification (`ScopedReification`), and actual source-star/constellation construction (`FusionRawStar`, `FusionCanonical`, `FusionConstellation`). The historical `FiniteModel/` implementation remains untouched. These additions are not adequacy wrappers around that legacy model.

## Changes and reasons

1. **Removed a false mathematical dependency:** `UnderlyingEquations` imported `RayInjectiveSaturation` solely because of development order. It now imports `DiagramQuotient`. `Correctness`, `EquationInvariance`, and `SaturationExamples` import their actual dependencies explicitly. The underlying equation problem does **not** depend on the ray-injective saturation theorem.
2. **Separated duality from diagram formation:** `HasSelectedColour` and `Dual` moved from `Diagrams` into `Duality` with their invariance proofs. Diagram formation depends on duality, not vice versa.
3. **Removed a second backwards edge:** `ConstellationQuotient` no longer imports `DiagramClassRenaming`. Characterizing α-equivalent star representatives only depends on constellation renaming. `DiagramQuotient` independently imports the graph-isomorphism structure it uses.
4. **Consolidated closely related modules:** former `QuotientPresentations` and `PresentationEquivalence` now jointly form `ConstellationQuotient`. The source-ray identity lemma from `EquationPortIdentity` was first consolidated into `EquationInvariance` and then moved to `Diagrams`: it is an intrinsic property of indexed source rays, shared by equation correspondence and actualisation.
5. **Named concepts, not the path taken through proofs:** `AlphaAudit` → `AlphaCounterexamples`, `AlphaInvariance` → `ConstellationRenaming`, `DiagramInvariance` → `DiagramRenaming`, `SourceDiagram.lean` → `DiagramQuotient.lean`, `CorrectnessVariants` → `Correctness`, `RayInjective` → `RayInjectivity`, and the equation renaming/transport modules similarly.

These are declaration-preserving reorganizations: the existing `TranscendentalSyntax.SourceStellar` theorem names, Lean statement types, and proof bodies are not intentionally altered. Moving `Dual` and `HasSelectedColour` to an earlier module changes availability/import ownership, not their fully qualified identities.

## Why some modules remain separate

- `DiagramClassRenaming` acts on a **fixed raw constellation's** diagram classes, distinct from the combined `DiagramQuotient`. Combining them would blur the two quotient levels.
- `RayInjectiveSaturation` states a substantive restriction-specific theorem. Folding it into ambient `Extension` would hide a real source-version distinction.
- `EquationRenaming`, `EquationTransport`, and `EquationInvariance` cover different mathematical transports and a final canonicality theorem. Collapsing hundreds of lines into one file would reduce proof localization without clarifying ownership.
- `Examples` and `SaturationExamples` keep independent positive/negative fixtures separate from the larger model-separating counterexamples.

## Research gates not discharged by this refactor

Full 2023 thesis fidelity, ambiguity in 2022's one-way α-renaming wording, and 2020 versus 2022 admissibility/correctness/execution compatibility remain open. The equation-reduction part of fusion and witness-indexed principal actualisation have been proved in `Fusion` and `Actualisation`. `RayLinkInterpretations` separates the literal 2022 template-ray indexing from our existing occurrence-indexed interpretation, and a three-template-index fan validates the negative regression under both. `FusionPorts` and the permissive two-edge fan also establish a **non-totality obstruction for literal port-preserving residuals** of 2022-correct diagrams. Contracted-diagram fusion (with an explicit rule for shared consumed rays), canonical residual quotient/actualisation invariance, source execution and executable-model adequacy remain unproved. A green Lean build verifies the present statements, not published-calculus completeness.

**Thesis v2 evidence gate (18 October 2026):** Direct examination of §§49.16 and 49.33 reveals that `δ_v:Neigh(v)→IdRays(δ(v))` is phrased on incident *edges* although the same-vertex contraction consumes two ray positions of one edge. `DiagramIncidence` is an explicitly **candidate incidence-level clarification**, not a claimed transcription of the literal author's map. §49.21's global dependency-graph degree and §49.33's repeated-template index update remain source-fidelity obligations. See [primary HAL v2 audit](thesis-2023-fusion-audit.md).

Future namespace simplification is a **separate** change requiring an API collision audit. No alias layer or mandatory migration path from `FiniteModel` should be introduced merely for organizational reasons.
