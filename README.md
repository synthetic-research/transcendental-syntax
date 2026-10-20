# Transcendental Syntax

Formalisation research on stellar resolution, interaction, saturation, and mathematical meaning.

This repository is an exploratory Lean 4 development. Earlier finite-model experiments remain available as historical material; current research is **literature-first**, and neither the complete transcendental-syntax programme nor Eng–Seiller's full stellar-resolution semantics has been formalised. The [primary-literature map and post-#23 proof-gate ledger](docs/literature-first-post23-2026.md) provides the source-first research overview.

## Research modules and provisional legacy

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
- **Provisional legacy:** `TranscendentalSyntax/FiniteModel/` contains the
  earlier Studies 20–21 operational experiments. Their theorems remain
  valid **within their stated restricted model**, but their adequacy to
  the published calculus is unproved. This directory is not a permanent
  peer architecture; retain reusable results selectively and retire it
  when a sounder mathematical direction and implementation are established.
  The root `TranscendentalSyntax.lean` does not import it, so the default
  `lake build` excludes it. CI builds the bridge below separately, and with
  it the `FiniteModel` modules the bridge imports. That keeps those modules
  compiling; it does not make the legacy library adequate or primary.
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
criteria. A green Lean build does not discharge these correspondence obligations.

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

These results
**do not yet** establish the published graph-contraction fusion rule, a
canonical quotient of actualised residual stars, source execution,
principal-unifier existence for every solvable diagram, or a connection
to the provisional `FiniteModel/` implementation. See the
[source crosswalk](docs/source-first-2022.md) and
[module architecture](docs/module-architecture-audit.md) for the exact
hypotheses and open gates.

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

## Formalisation milestones

The milestones below describe `FiniteModel/`. They were checked with
Lean v4.24.0; that directory is no longer part of the default build.

The initial files give:

- A free first-order term language with substitution and elementary laws.
- Polarised, coloured rays; stars; occurrence-indexed ports and links.
- An explicit ray-injectivity predicate, following the discipline distinguished in Study 20.
- A **finite, indexed** interaction model separating individually possible links, structurally available extensions, saturation, and joint unification correctness (Studies 17–20 and 44–46).
- Elementary Lean propositions about substitution, consistency, and saturation.

The **finite fixed-port model** is intentionally not identified with unrestricted stellar execution. A separate development in `FiniteModel/Occurrence.lean` and following modules handles arbitrarily many fresh star occurrences, structural extension, and graph connectedness.

### Study 20: certified spanning-tree extraction

`CertifiedTreeExtraction.connected_source_has_certified_tree` is a Lean-verified theorem. For a finite independent source diagram that is connected, has valid occurrence indices, is locally link-compatible and ray-injective, it **constructs** a complete discovery order, original ray-link trace, and an actual `TreeGeneration.CertifiedTree`. The certified operational tree is equal to the independently reindexed source **tree-only** diagram.

### Study 20: certified internal chords

`Study20Converse.connected_source_has_spanning_certificate` now **extracts a complete operational spanning certificate** from an independently given connected source diagram, adding every non-tree original link as an admissible internal chord. In addition to connectedness, valid indices, local compatibility and ray injectivity, the current grammar requires every original source link to connect **distinct occurrences**.

`ChordCoverage` proves that each original link belongs either to the selected tree (up to orientation) or to the translated chord list, with no extra candidate chords.

### Study 20: finite structural generative completeness

`Study20Completeness.finite_connected_diagram_generates` now proves that the completely certified operational output is **equivalent to the fully reindexed original source diagram**, with identical reindexed template inventories and the same undirected ray-pair incidence, regardless of edge-list order or individual endpoint reversals.

`CorrectnessReindexing.finite_source_generated_correct_iff` further proves that **joint occurrence-scoped unification correctness holds for the original input if and only if it holds for the generated output**. Structural generation requires only locally compatible links, not global joint unifiability.

The full finite converse is verified for **connected, valid-index, ray-injective, locally compatible source diagrams whose links join distinct occurrences**. This is a precise restricted operational theorem, not full Eng–Seiller stellar-execution adequacy.

**Still open:** admitting same-occurrence internal links, verifying canonical MGU actualisation, indexed execution-witness multiplicity, typed/exponential-cut adequacy, and the comparison to the complete abstract stellar calculus.

See [Study 20 finite completeness and correctness transport](docs/study20-correspondence-completeness.md), [certified chord extraction](docs/study20-certified-chords.md), and [tree extraction](docs/study20-certified-tree-extraction.md).

### Study 21: solution transport and finite principal unification

`SourceResidualAdequacy.finite_source_generated_solution_residual_profile`
proves that each original occurrence-local solution is transported to
the certified generated diagram, and that every in-bounds free-ray
observation has the same instantiated content at the corresponding port.

`FiniteUnification.Derivation.principal` now proves **soundness and
universal factorisation** for successful finite first-order derivations
using reflexive deletion, orientation, pair decomposition and
occurs-checked variable elimination. `ScopedUnification.encode_injective`
separates variables from different reusable-star occurrences, while
`jointlyCorrect_iff_finite_solvable` identifies well-formed stellar
link correctness with solvability of the compiled finite equations.

`ScopedUnification.finite_diagram_principal_of_derivation` and
`PrincipalResidual.finite_diagram_principal_residual_profile` show
that a successful certified derivation gives a most-general
occurrence-local link solution whose **entire indexed residual profile**
is instantiated by one common global factor for any other solution.
The two-copy regression fixture verifies that identically numbered
local variables do not collide.

The executable solver now distinguishes a successful **certified principal
unifier**, a proof that **no unifier exists**, and **exhausted fuel**.
`UnificationObstructions` proves genuine occurs-check and constructor
clashes, `UnificationDecision.decideFuel` carries evidence in both decided
outcomes, and `StellarUnificationDecision.decide_stellar_sound` interprets
those outcomes for occurrence-scoped stellar links. Regression fixtures
check these outcomes, including two contradictory constraints sharing
one local variable within the same occurrence.

The search now also has a **well-founded finite-decision proof**:
`UnificationFuel.exists_decisive` establishes that every finite equation
system reaches a certified result at some finite fuel level. Its
termination measure is lexicographic: live-variable count, total term
weight, then a head-orientation bit. The theorem
`StellarFiniteDecision.principal_residual_or_incorrect` lifts this to
a principal indexed residual profile or proved joint incorrectness
for well-formed stellar links.

A stable threshold has also been proved: above some finite fuel budget,
every later run returns the same definitive success/refutation status.
The fuel-free executable `TotalExecutableUnifier.solve` subsequently
replaced the need to supply that budget: it computes its variable bound
from the input and terminates by the verified well-founded recursion.

`PrincipalActualisation.principal_residual_mutual_instances` proves
mutual instantiation of residual rays under different MGUs.
`ResidualListTransport.residualWith_postcompose` strengthens this to
exact substitution transport of the **whole ordered indexed residual
list**, preserving every port and its list position.
`PrincipalResidualLists.principal_lists_mutual_instances` proves that
two principal unifiers produce mutually instantiable concrete lists.

`ResidualInstanceQuotient.principal_class_invariant` first
established MGU independence in a mutual-instantiation quotient.
`VariableRenaming`, `AlphaResidual`, `SupportAlpha`, and
`SupportBijection` now prove that this equivalence **is exactly
alpha-equivalence by inverse variable renamings on the finite variable
supports occurring in the residual lists**. The variable maps
preserve support membership and give a genuine bijection between
the two observed supports; no global permutation of unused variables
is asserted.

`AlphaClass.principal_alpha_class_invariant` constructs the
explicit alpha quotient, and fuel-free `AlphaClass.actualiseAlpha`
computes its MGU-independent result. For finite **well-formed**
stellar link systems, `actualiseAlpha_some_iff_jointlyCorrect`
proves a result is produced exactly when the diagram is jointly correct.
A canonical concrete list representative and complete unrestricted
**execution-witness** multiplicities remain open.

`IndexedExecutionWitnesses` introduces a first **finite witness
census** over supplied structural certificates (spanning trees plus
internal chords), retaining each candidate's original input index
even when different candidates produce the same alpha-class. It
proves an exact count of successful jointly correct candidates and
never deduplicates by residual value. Two independently certified
root choices with the same alpha-result are explicitly counted twice.
This is *not* yet a completeness theorem for all structural
executions or their intended multiplicities.

See [Study 21 solution and residual transport](docs/study21-residual-correspondence.md),
[finite principal unification](docs/study21-finite-principal-unification.md),
[certified unification decisions](docs/study21-certified-unification-decisions.md),
[finite termination](docs/study21-unification-termination.md),
[total executable unification](docs/study21-total-executable-unification.md),
[principal residual invariance](docs/study21-principal-actualisation.md),
[canonical finite residual classes](docs/study21-canonical-finite-residual.md),
[support-level alpha-renaming](docs/study21-alpha-renaming.md),
and [indexed execution-witness census](docs/study21-indexed-execution-witnesses.md).

## References

The [research bibliography](docs/references.md) collects the publications and source links cited in *Transcendental Syntax Research*, Studies 1–57, with study cross-references and clearly marked unresolved references. It is a literature index, not a record of Lean-verified results; see the [formalisation plan](docs/formalisation.md) for that provenance.

## Build

Install [Lean 4](https://lean-lang.org/) via elan, which selects the
toolchain pinned in `lean-toolchain` (Lean v4.35.0), then run:

```sh
lake build
```

This compiles the three libraries, `TranscendentalSyntax`, `Calibration`
and `Experiments`; `FiniteModel/` is not imported by any of them. A GitHub
Actions workflow runs the same build on pushes and pull requests, typechecks
the bridge, enforces the import boundaries above, runs
`lake lint` with Lake's builtin linters and Lean's extra linter set
(`builtinLint` and `linter.extra` in `lakefile.toml`), and audits axioms in
every library and in the bridge: it fails on `sorry`, `native_decide`, or any
axiom other than `propext`, `Classical.choice` and `Quot.sound`. It also
checks that every module of each library is reachable from the library's
aggregate root, so that nothing drops out of the build or the axiom audit,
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

See [formalisation roadmap](docs/formalisation.md) for provenance, coverage and next proof obligations, and [research workflow](docs/research-workflow.md) for how targets are planned, reviewed and merged.
