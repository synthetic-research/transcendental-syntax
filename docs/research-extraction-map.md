# Primary mathematical architecture and extracted research

Status: source-critical research extraction from PR #26, 19 October 2026. This is a **review/dependency map**, not a new claimed theorem, immutable architecture decision, or source-adequacy certificate.

## 1. Read the primary library as it already exists

This map follows the existing [mathematical module ownership and dependency audit](module-architecture-audit.md) from merged PR #23, the main `README.md` and the primary Lean declarations themselves. In particular:

- **Flat, concept-owned modules.** Substantial mathematics belongs under `TranscendentalSyntax/*.lean`; filenames refer to mathematical objects/relations, not conversation parts or version-labelled source snapshots. Do not introduce another `SourceStellar/`, `Core/`, `Experiments/` or other directory layer solely to house this PR's research.
- **Stable declaration names.** The primary declaration namespace remains `TranscendentalSyntax.SourceStellar`, even though the files have shorter conceptual names. The namespace is not the source-fidelity claim that all 2020, 2022, 2023/2026 variants coincide.
- **Root imports are an aggregate**, not the owner of mathematics. The main `TranscendentalSyntax.lean` imports the primary theory; it is not an axiom warehouse or runtime orchestrator.
- **One-way mathematical dependencies**, with separate theorems whenever they express different claims. The audit explicitly rejected the old accidental dependency `UnderlyingEquations → RayInjectiveSaturation` and keeps source-quotient formation independent of saturation.
- **`FiniteModel/` is provisional historical work, excluded.** Do not import it, rename it into a permanent peer calculus, or carry over its executable solver into the primary theory without an explicit adequacy proof. PR #27's Lean 4.35 import-boundary/axiom/lint checks remain unchanged.

### Existing conceptual chain

| Layer | Existing principal owners | Mathematical abstraction / invariant |
| --- | --- | --- |
| Raw mathematical syntax | `Syntax`, `ConstellationRenaming`, `ConstellationQuotient` | Signatures, coloured/plain terms, indexed raw stars, arbitrary-support constellations, α-renaming and quotient classes |
| Dependency and representatives | `Duality`, `Diagrams`, `DiagramIsomorphism`, `DiagramQuotient` | Source `Dual` is a **coloured** compatibility relation; graph edges have their own identity and actual indexed rays; a `DiagramOver` represents a diagram against a constellation while `SourceDiagram` quotients appropriate representatives |
| Ray identity and correctness | `RayLinkInterpretations`, `FreeRays`, `Extension`, `RayInjectivity`, `DiagramIncidence`, `Correctness` | Occurrence ports versus source-template ray indices are different. Free ports and 2020 vs 2022 correctness/saturation predicates cannot be conflated |
| Scoped unification and invariance | `UnderlyingEquations`, `EquationRenaming`, `EquationTransport`, `EquationInvariance` | `ScopedTerm` is indexed by **diagram vertex**, colour-erased equation families use those independent scopes; α-renaming and graph reindexing are proved transports |
| Principal solving and observables | `Fusion`, `Actualisation` | Principal unifier is a **universal factorisation property**, not an assumed algorithm. A whole-family principal solution yields an occurrence-indexed fully coloured actualisation family |
| Geometric contraction and actual syntax | `ContractionCarrier`, `ContractionReindex`, `ContractionIncidence`, `ContractionRayPorts`, `ContractionStarTerms`, `FusionPositions`, `FusionLoop`, `ScopedReification`, `FusionCanonical`, `ContractionResidualEdges` | Distinguish graph contraction, **free-port transport**, finite-index survivor bijections, scoped-to-source variable coding, raw-star construction, and actual source residual edge `Dual` witnesses |

The **semantic separation** matters: the fact that an underlying equation is solvable is not the same as residual coloured `Dual`; a proof of bijective free-port transport is not yet a proof that a new source dependency edge exists; and a correct `RawStar` value is not by itself an invariant output-star quotient under arbitrary principal solutions.

## 2. Exact PR #26 extraction, following real imports

The original [PR #26](https://github.com/synthetic-research/transcendental-syntax/pull/26) had 47 changed files, 9,821 added lines, 27 newly added primary Lean files, 19 notes, and updates to the root aggregate and `RayInjectiveSaturation`. Its title reflected its *first* hyperexecution study, not its later semantic developments. All 47 paths are allocated to the following extracted changes; the mathematical Lean contents are copied byte-for-byte from the verified Lean 4.35 PR #26 head unless a later explicit change says otherwise.

| PR | Mathematical result owned | Dependencies and review intent |
| --- | --- | --- |
| [#31](https://github.com/synthetic-research/transcendental-syntax/pull/31) | **Occurrence identity and the saturation frontier**: repeated-template free-ray non-descent, restricted sealed-incidence results | Targets `main`; extends `RayInjectiveSaturation` and imports new `RepeatedOccurrenceFreeRays` |
| [#32](https://github.com/synthetic-research/transcendental-syntax/pull/32) | **Representative naturality**: fully coloured free-ray α/graph transport, substitution conjugation, principal-solution invariance | Independently targets `main`; extends existing `Actualisation` and `EquationInvariance` |
| [#33](https://github.com/synthetic-research/transcendental-syntax/pull/33) | **Actual contraction and fused values**: no free-ray loss, exact non-loop/loop positions and canonical raw-star values, explicit general-colour `Dual` certificate | Independently targets `main`; mathematical source fusion is not asserted total |
| [#34](https://github.com/synthetic-research/transcendental-syntax/pull/34) | **Paper-used prefix-only fragment**: automatic plainness of arbitrary principal erased-equation solutions, prefix `Dual`, scope reification, weaker conditional residual diagram construction | **Stacked on #33** because `PrefixOnlyDuality` uses its general coloured `Dual` implication |
| [#35](https://github.com/synthetic-research/transcendental-syntax/pull/35) | **Γ₂ and staged hyperexecution diagrams**: dynamic port exposure, reinserted chain, stage selection and residual arity | **Stacked on #31**, which supplies the restricted ray-injective saturation frontier |
| [#36](https://github.com/synthetic-research/transcendental-syntax/pull/36) | **Subjective-colour and polarised interaction case studies**: distinguish source matchability, active/selected erasure and plausible source fusion conventions | Independently targets `main` and is separate from the Γ₂ chain |

Suggested merge order: #31, #32, #33, then #34 and #35 after their respective bases, with #36 independently reviewable. Update the stacked PR bases to `main` after merging the parent and rerun CI. A green CI check against a moving base should be verified again after that base advances.

Do not merge the original #26 after extraction: use it as the preserved proof/source discussion chronology and close it as **superseded** only after all six results are accounted for. Never call a passing Lean job proof of source adequacy; it proves the declared Lean proposition under its stated definitions.

## 3. Distinguish four types of research content

1. **Source-grounded definitions:** cite the exact Eng–Seiller 2020, 2022 or later thesis definitions, with their different restrictions. Do not treat 2022 source-template ray keys and the 2020 ray-injective domain as interchangeable.
2. **Chosen reconstruction:** give the precise Lean representation and extra assumptions, especially the occurrence-indexed ray ports, diagram-incidence semantics, and any chosen polarity convention.
3. **Formal mathematical theorem or counterexample:** name the fully qualified Lean declaration, its hypotheses and the verified CI/toolchain. In particular, the existing `PrincipalDualityCounterexample` concerns the internally coloured general syntax and does not refute the explicitly prefix-only working fragment by itself.
4. **Open source-fidelity gate:** list the missing existence/contraction/original-definition equivalence, not a speculative new theorem. Present `AEx²`, subjective-colour source ambiguities, free-ray template/ambient indices and the residual output-star quotient as open where no source-complete proof exists.

This fourth distinction is what makes the module architecture durable: a later revised source reading should not require renaming the primary syntax or silently rewriting previously verified conditional mathematical results.

## 4. Next development boundary

After these extracted PRs are reviewed, continue at `ContractionResidualEdges` and `PrefixResidualRealization`: derive the **actual all-surviving-edge IndexedRay and port-reflection mapping** of a canonical contraction in the prefix-only fragment. Keep unification existence/algorithm completeness separate from the already verified theorem that any *supplied* principal erased-equation solution is plain-valued. Extend to general internal colours only with a precise source-authorised polarity rule or strengthened hypotheses.
