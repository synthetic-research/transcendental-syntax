# Mathematical module ownership and dependency audit

Status: **structural research refactor**, 18 October 2026, draft PR #23. This is not a theorem of source adequacy or a declaration that the research calculus has been definitively selected.

## Decision

Primary formal research belongs in flat `TranscendentalSyntax/*.lean`, named for mathematical objects, relations, and their substantial invariance theorems. `FiniteModel/` is **provisional historical experimentation** rather than a permanent peer mathematical architecture. Its results may be reused selectively or retired; this refactor does not change any of its 100 Lean modules.

The mathematical declaration namespace `TranscendentalSyntax.SourceStellar` and its theorem names remain stable. Filename changes do not amount to an assertion that the 2020, 2022, and 2023 calculi are equivalent. Their admissibility and correctness differences remain explicit.

## Ownership and intentional direct dependencies

| Module | Owns | Direct primary imports |
| --- | --- | --- |
| `Syntax` | Term/signature/star/constellation grammar and α-equivalence | — |
| `AlphaCounterexamples` | Failure of the literal one-way renaming to form a symmetric relation | `Syntax` |
| `ConstellationRenaming` | Raw-star and constellation renaming and alpha-class invariance | `Syntax` |
| `ConstellationQuotient` | Quotient representative existence and characterization by bijective renaming | `ConstellationRenaming` |
| `Duality` | Selected colours, duality, duality invariance under α-renaming | `ConstellationRenaming` |
| `Diagrams` | Dependency edges, graph homomorphisms, selected ray ports, valid diagram presentations | `Duality` |
| `RayLinkInterpretations` | Comparison of template-indexed and diagram-occurrence-indexed simple ray-link graphs; source-admissibility identity audit | `Diagrams` |
| `DiagramRenaming` | Transport of indexed rays, dependency edges, and diagram presentations | `Diagrams` |
| `DiagramIsomorphism` | Labelled undirected graph isomorphism and fixed-presentation classes | `DiagramRenaming` |
| `DiagramClassRenaming` | Renaming operation on *fixed raw* diagram-isomorphism classes | `DiagramIsomorphism` |
| `DiagramQuotient` | Combined graph and raw-α representative quotient `SourceDiagram` | `ConstellationQuotient`, `DiagramIsomorphism` |
| `FreeRays` | Free ports, closedness, quotient invariance | `DiagramQuotient` |
| `Extension` | Source embedding preorder and ambient structural saturation | `FreeRays` |
| `RayInjectivity` | Restricted ray-injective diagram domain and extension | `Extension` |
| `RayInjectiveSaturation` | Closed ⇒ saturated theorem **only for** the restricted domain | `RayInjectivity` |
| `UnderlyingEquations` | Diagram-occurrence-scoped terms, equation family and mathematical solvability | `DiagramQuotient` |
| `Correctness` | **Distinct** 2020/2022 presentation-level correctness criteria | `UnderlyingEquations`, `FreeRays` |
| `EquationRenaming` | Local α-renaming of equation scopes and actual problem invariance for raw renaming | `UnderlyingEquations` |
| `EquationTransport` | Solution transport under vertex/edge reindexing | `EquationRenaming` |
| `EquationInvariance` | Actual selected-ray correspondence across α/graph isomorphisms, complete diagram-isomorphism solvability, quotient-lifted correctness | `EquationTransport`, `Correctness` |
| `Fusion` | Principal single-equation unifier; indexed remainder; solvability correspondence; and composition of a principal remainder solution into a principal whole-family solution | `EquationRenaming` |
| `FusionPorts` | Source ray-port survival under a candidate contraction, literal residual trace iff safety, and 2020 ray-injectivity sufficiency | `RayInjectivity` |
| `Actualisation` | Principal whole-problem solution, exact free-ray output index, witnessed coloured residuals, universal instance property, and sequential/composed principal fusion equality on free-ray terms | `Fusion`, `FreeRays` |
| `FusionStar` | Occurrence-scoped local fused-star indexed rays; exact unique surviving-position correspondence for non-loop edges; coloured substitution composition; restricted port trace | `Actualisation`, `FusionPorts` |
| `Examples` | Independent source syntax/diagram fixtures | `Diagrams` |
| `SaturationExamples` | Permissive/ray-injective extension, correctness, and shared-port fusion counterexamples | `Correctness`, `RayInjectiveSaturation`, `FusionPorts` |

All source imports are one-way; source modules never import `FiniteModel`. The root `TranscendentalSyntax.lean` is an aggregate import, not a mathematical source or an adequacy proof.

**Current status:** the flat primary theory contains 26 mathematical modules after adding independent `Fusion.lean`, `FusionPorts.lean` and `Actualisation.lean` (up from the 21 modules at completion of the structural audit). The 100 provisional `FiniteModel/` modules are untouched. These additions are not adequacy wrappers around that legacy model.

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

Future namespace simplification is a **separate** change requiring an API collision audit. No alias layer or mandatory migration path from `FiniteModel` should be introduced merely for organizational reasons.
