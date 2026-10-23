# Transcendental Syntax

Formalisation research on stellar resolution, interaction, saturation, and mathematical meaning.

This repository is an exploratory Lean 4 development. Earlier finite-model experiments are preserved in Git history; current research is **literature-first**, and neither the complete transcendental-syntax programme nor Eng–Seiller's full stellar-resolution semantics has been formalised. The [module and API ownership blueprint](docs/module-ownership-blueprint.md) is the current theorem-to-source ledger: its §2 maps each source result to its declarations, hypotheses and kind of evidence, and its "Not yet formalised" table lists what remains open. The [primary-literature map and post-#23 proof-gate ledger](docs/literature-first-post23-2026.md) is a dated overview from 19 October 2026.

## Research libraries and certified unifier

- **Primary mathematical research:** the evolving formalisation is located
  directly under `TranscendentalSyntax/*.lean`, with conceptual filenames
  such as `Syntax.lean`, `Diagrams.lean` and `UnderlyingEquations.lean`.
  No `SourceStellar*` filename prefix or intermediary `Stellar/` directory
  is needed. Source versions and unresolved definitional choices are
  documented and made mathematically explicit, not hidden by the file layout.
  It holds the source calculus's definitions, notions defined from them, and
  general theorems about them, whether or not a research target in
  [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58)
  uses them yet. The root `TranscendentalSyntax.lean` is a curated index:
  it imports the public-theory modules directly, and supporting modules
  arrive through their imports. It is not an export boundary, since
  importing it still brings in every supporting declaration.
  `docs/module-roles.tsv` records each module's role, and CI checks the
  root and both aggregates against it.
- **Calibration:** `Calibration/*.lean` tests the sources' own definitions
  and claims: the papers' worked examples, counterexamples and diagnostics
  for a printed definition or claim, and fixtures about specific diagrams.
  The aggregate `Calibration.lean` imports them all.
- **Experiments:** `Experiments/*.lean` holds candidate operations,
  semantics or premises that the sources do not define, such as alternative
  colour erasures, and results stated in terms of them. The aggregate
  `Experiments.lean` imports them all.
- **Certified unifier:** `TranscendentalSyntax/FiniteModel/` retains the 18 checked binary-unification modules needed by the separate `BinaryUnifierCorrespondence` bridge. The retired finite-model experiments remain available at [commit `9308316`](https://github.com/synthetic-research/transcendental-syntax/tree/9308316/TranscendentalSyntax/FiniteModel).
- **Bridge:** the `TranscendentalSyntax/BinaryUnifier*.lean` modules import
  both, to prove that the certified binary unifier is adequate for source
  unification. Each holds one stage of the proof, and
  `BinaryUnifierCorrespondence` states the public results. CI typechecks it and audits its axioms; the root
  does not import it. It does not oblige us to keep the legacy model
  indefinitely.

The provisional finite model must not import primary research modules,
and primary mathematics, including the root aggregate
`TranscendentalSyntax.lean`, must not import the finite model (directly
or through the `BinaryUnifierCorrespondence` bridge). Primary modules must
not import `Calibration` or `Experiments`, and `Calibration` must not import
`Experiments`. CI enforces these dependency boundaries. No claim about the
substantive correctness of the old model follows from them.

The [module and API ownership blueprint](docs/module-ownership-blueprint.md)
assigns each module its library by role. A module that nothing uses is not
thereby superseded. Two modules were removed when the libraries were split,
each for a stated reason, and can be read at commit
[`7c5e058`](https://github.com/synthetic-research/transcendental-syntax/tree/7c5e058/TranscendentalSyntax):
- `CanonicalPortTraceInjectivity`: its injectivity theorems concern port
  maps defined only in that module. `DiagramOver.canonicalPortDecode_injective_on_some`
  (`Paper2022PortDecoderUnique.lean`) proves the injectivity the residual
  diagram actually uses.
- `FusionConstellation`: an obsolete operational candidate. Its shifted
  constellations were replaced by `DiagramOver.withFusedStar`, ES2022's Φ+φ.

**Namespace scope:** source PR #23 (merged 19 October 2026) reorganised **module ownership and imports**,
including moving the unchanged duality declarations out of diagram formation,
and consolidating representative and equation invariance lemmas. Existing
`TranscendentalSyntax.SourceStellar` declaration names and theorem statements
remain intact at that historical checkpoint; a semantic namespace audit is a
separate task. The [18 October module architecture audit](docs/module-architecture-audit.md)
is a dated snapshot, not the current import/name inventory.
The [module and API ownership blueprint](docs/module-ownership-blueprint.md)
(#82) gives every module a role, maps the sources' notions and claims to
canonical declarations, and records the module and fully qualified
declaration-name migrations of batch 1 (#85) and batch 2 (#87).
The root modules describe the developing theory, not immutable copies
of any single paper.

### Independent source research

The [source-first reconstruction](docs/source-first-2022.md) defines
mathematical stars, α-equivalence, dependency graph homomorphisms and
source diagram presentations without importing FiniteModel.
[Research PR #23](https://github.com/synthetic-research/transcendental-syntax/pull/23)
was merged on 19 October 2026; merging does not certify source
faithfulness, and the adequacy theorems remain open.
The [post-#23 literature and outstanding proof-gate ledger](docs/literature-first-post23-2026.md)
records primary-source anchors, unresolved questions and falsification
criteria as of 19 October 2026; for the current status, see the
[blueprint](docs/module-ownership-blueprint.md). A green Lean build does not discharge these correspondence obligations.

The newer primary modules `EquationReduction.lean` and `Actualisation.lean` now contain
independent Lean-checked **partial** source operations: principal unification
of one selected edge equation preserves global problem solvability when
propagated to the remainder; a whole-problem principal solution evaluates
an indexed family of exactly the diagram's free rays. `ContractionGraph.lean` (formerly `FusionPorts.lean`)
characterises literal port survival, and `SaturationExamples.distinctTemplateFan`
supplies a **negative result**:
this **three-source-index** two-edge fan is simple under both the
source-template and diagram-occurrence ray-port readings, has solvable
equations, and
cannot retain its unfused edge's original endpoint after the first
fusion consumes that same indexed ray. The 2020 ray-injective domain
excludes this obstruction. The earlier fan using a *repeated negative
source-star index* is simple only under the occurrence-indexed
interpretation and was insufficient as an unconditional 2022 source
example; see [the explicit source-indexing audit](docs/fusion-ray-link-identity.md). This proves non-totality only of the
*literal endpoint-preserving contraction interpretation*; alternative
operational conventions require explicit source evidence.

These were the first results, in October 2026. Later work formalised the
published contraction step and its termination in the actualisation (ES2022
Thm 2.25, #139–#140), the source execution as a constellation of diagram
classes (#136, #171), principal-unifier existence through the certified
unifier (#60, #137), and ES2022's results through Prop 5.9 (#244). The
provisional `FiniteModel/` was removed apart from the bridge's unifier
modules (#133). The [blueprint](docs/module-ownership-blueprint.md)'s §2
records each result with its hypotheses, and its "Not yet formalised" table
lists what remains; the [source crosswalk](docs/source-first-2022.md) and the
[module architecture audit](docs/module-architecture-audit.md) are dated
snapshots.

The equation-level construction `ScopedEquation.PrincipalFamilySolution.afterFusion`
(in `EquationReduction.lean`) and the theorem
`DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation`
(in `Actualisation.lean`) show that a
principal selected-edge unifier followed by a principal remainder solution
composes to a principal solution of the original problem, and produces
identical **coloured free-ray terms** under sequential versus composed
substitution. Both Lean builds passed at `54589975`. These are conditional
mathematical results, not a constructed source graph contraction.

`not_structurallySaturated_of_edge` (in `PermissiveSaturation.lean`) shows
that the permissive `StructurallySaturated` predicate is degenerate: under
the occurrence-indexed simple ray-link condition used by `PresentedDiagram`,
no diagram with an edge is saturated, because any edge can be copied onto
a fresh occurrence of its target star. `SaturationExamples.closed_but_not_saturated`
is one instance. The restricted `RayInjectiveSaturated` is unaffected, and
`rayInjective_closed_implies_saturated` proves closed ⇒ saturated there.

## Certified binary unifier

The 18 remaining `FiniteModel/` modules provide binary terms, finite unification,
proof-carrying decisions, termination and the fuel-free solver
`TotalExecutableUnifier.solve`. The separately built and audited
`BinaryUnifierCorrespondence` bridge proves source-scoped single-equation
MGU existence for every signature. The primary library continues to require
this as an explicit hypothesis instead of importing the bridge.

Retained documentation: [principal unification](docs/study21-finite-principal-unification.md),
[decisions](docs/study21-certified-unification-decisions.md),
[termination](docs/study21-unification-termination.md), and
[total solver](docs/study21-total-executable-unification.md).

The removed `Study20Completeness.finite_connected_diagram_generates`
([historical source](https://github.com/synthetic-research/transcendental-syntax/blob/9308316/TranscendentalSyntax/FiniteModel/Study20Completeness.lean))
covered connected ray-injective diagrams whose links join distinct occurrences.
This restricted result excludes self-links. Thesis §50.7 has **not** been
formalised at the `DiagramOver` source level; see [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30).

## References

The [research bibliography](docs/references.md) collects the publications and source links cited in *Transcendental Syntax Research*, Studies 1–57, with study cross-references and clearly marked unresolved references. It is a literature index, not a record of Lean-verified results; see the [source-first proof ledger](docs/literature-first-post23-2026.md) for that provenance.

## Build

Install [Lean 4](https://lean-lang.org/) via elan, which selects the
toolchain pinned in `lean-toolchain` (Lean v4.35.0), then run:

```sh
lake build
```

This compiles the three libraries, `TranscendentalSyntax`, `Calibration`
and `Experiments`; `FiniteModel/` is not imported by any of them. A GitHub
Actions workflow runs the same build on pushes and pull requests, typechecks
the bridge, and enforces the import boundaries above. Both builds use
`lake build --wfail`, so any warning fails CI, including those of Lean's
default linters and of its extra linter set (`linter.extra` in
`lakefile.toml`). The workflow audits the axioms of every declaration in the
three libraries, the bridge and its `FiniteModel` modules
(`.github/scripts/CheckAxioms.lean`): it fails on `sorry`, `native_decide`, or
any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and a
self-test checks that the audit reports a `sorry` planted in a new module of
each library. It also
checks that every module of each library is reachable from the library's
aggregate root, so that nothing drops out of the build,
and that every project module uses each module it imports
(`.github/scripts/CheckImports.lean`),
so imports record real dependencies rather than the order modules were written.

## Language convention

Use UK English in explanatory text and documentation. Existing Lean identifiers, file paths, and external API names keep their spelling for compatibility.

Use Greek Unicode identifiers for mathematical metavariables in Lean proofs and research notation (e.g. `μ`, `ν`, `σ`, `ρ`, `θ`, `ψ`, `η`, `ζ`; hypotheses `hμ`, `hν`). Keep descriptive declaration and public API names unchanged. ASCII transliterations in external identifiers are left intact for compatibility.

## Research methodology

1. Record an exact definition and its source before proving results.
2. Keep *structural saturation* distinct from *global correctness*, even if an additional link makes the global equations inconsistent.
3. Do not silently identify indexed execution witnesses with sets of residual results.
4. State hypotheses for restricted theorems (fixed versus fresh occurrences, ray injectivity, acyclicity, sealed colours, context language).
5. Avoid `sorry` and unsupported axioms for accepted core results (CI's axiom audit enforces this for the default build).

See the [blueprint](docs/module-ownership-blueprint.md)'s §2 for provenance and coverage, and its "Not yet formalised" table for the open proof obligations; the [source-first proof ledger](docs/literature-first-post23-2026.md) is a dated overview. See the [research workflow](docs/research-workflow.md) for how targets are planned, reviewed and merged.
