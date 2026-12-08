# Transcendental Syntax

This repository studies one foundational question: can syntactic interaction support compositional observations from which logical judgments and mathematical meaning can be justified, rather than merely implementing a preselected term-rewriting calculus ([#58](https://github.com/synthetic-research/transcendental-syntax/issues/58))?

**Start with the [index of findings](docs/findings.md),** a dated research view, as of 2026-12-08 and main `30a17c6e`. For each question it separates what is established, what is obstructed and what is open:
- interaction;
- meaning;
- judgment;
- dependence and higher identity;
- comparative foundations.

Each finding comes with its scope, what it leaves open, and its evidence: a Lean theorem at that snapshot, a Lean theorem in an open PR, labelled as such, a hand result checked by the coordinator, a hand proof, script check or comparison reported on #58, or a published source. Hypotheses and conjectures are listed as such, not as results. Most of the results so far are constraints: published theorems that fail as printed, obstructions, and characterisations under stated hypotheses. The index is updated at each landing or #58 record that changes a finding.

**What is studied.** The most developed object of study is Eng–Seiller's stellar resolution. Lean 4 formalises it with no dependency beyond Lean itself, under the hypotheses each result states. Neither the complete transcendental-syntax programme nor Eng–Seiller's full stellar-resolution semantics has been formalised. That stellar resolution has been formalised correctly is a calibration step, not evidence of a foundation.

## Start here

- **What has been found:** the [index of findings](docs/findings.md), a dated research view by foundational question: what is established, obstructed or open, with each finding's scope and the kind of its evidence.
- **What is proved:** the [module and API ownership blueprint](docs/module-ownership-blueprint.md) is the theorem-to-source ledger. Its §2 maps each source result to its declarations, hypotheses and kind of evidence, its "Not yet formalised" table lists what remains, and its §3 compares the readings of which ray links a diagram may have. The next section outlines it.
- **The documents:** the [index of `docs/`](docs/README.md) separates the current references from the dated research notes.
- **The code:** `TranscendentalSyntax.lean`, `Calibration.lean` and `Experiments.lean` are the roots of the three libraries described below, and `TranscendentalSyntax/BinaryUnifierCorrespondence.lean` states the bridge's public results. [`docs/module-roles.tsv`](docs/module-roles.tsv) records each module's role.
- **How the code is organised:** the [architecture](docs/architecture.md) arranges the libraries by mathematical theory, in units with a dependency DAG that CI checks for the imports of the main library and `Calibration`, apart from listed exceptions that may only be removed, and sets out the migration to it and the invariant each step keeps.
- **Namespaces:** in the primary library, the stellar calculus, from stars and diagrams to execution, orthogonality and behaviours, is in `TranscendentalSyntax.SourceStellar`, and ES2022 §§4–5's proof-structures, cut elimination, switching graphs, tests, correctness criteria, tests of a sequent and logical correctness are in `TranscendentalSyntax.MLL`. The certified unifier's declarations are directly in `TranscendentalSyntax`.
- **How work is planned and reviewed:** the [research workflow](docs/research-workflow.md).

## What is proved, and in what scope

This is an outline of the blueprint's §2, where each result carries its own hypotheses. Lean checks the proofs; that a definition means what its source means is a separate claim, which the blueprint records row by row.

- **Sources.** The main source is ES2022: Eng and Seiller, *Multiplicative linear logic from a resolution-based tile system*, arXiv:2207.08465v1. Eng's thesis (*An exegesis of transcendental syntax*, HAL tel-04179276v2) and ES2020 (Eng and Seiller, *Stellar resolution: multiplicatives*, arXiv:2007.16077v1) are compared where they differ, and each result names its edition.
- **Domain.** The execution is the ray-injective reconstruction of ES2022 Def 2.27: each ray port of a diagram carries at most one link end (ES2020 Def 18, thesis §49.16), and correctness is ES2022's, so closed diagrams count. ES2022 Def 2.16 asks only for simple ray links, so these results do not cover every diagram ES2022 admits. Contraction results also assume correct diagrams whose links join rays with a coloured head and uncoloured arguments (the objective fragment).
- **Principal unifiers.** Results that need them assume `hMGU`: every solvable single equation over a finite scope (`Fin n`) admits a principal unifier (`ScopedEquation.SingleEquationMGUExists`). The primary library proves this for the variable, ground and nullary cases, and the `BinaryUnifierCorrespondence` bridge for every signature (`ScopedEquation.singleMGUExists_fin_certified`). The primary library does not import the bridge, so its theorems keep `hMGU` as a hypothesis.
- **Two readings of `|Ex|`.** ES2022 Def 2.27 writes the execution as a set, `{⇓δ | δ ∈ CSatDiags_A(Φ)}`, while the thesis counts correct saturated diagrams (§52.3, §69.4). A result about the execution states its reading: sets of entries (stars up to α-equivalence and reindexing) or counting classes. Some hold in one reading only.

Within this scope:
- **Stellar calculus (ES2022 §2):** stars, constellations, duality, diagrams, free rays, saturation, equations, correctness and actualisation are defined; Props 2.12 and 2.20 and the invariance of these notions across presentations are proved, and ES2022 Example 2.9's correct diagrams are checked.
- **Contraction:** a step at an edge (ES2022 Def 2.22, with thesis §49.33's loop clause) keeps correctness, ray-injectivity and objectivity, and the actualisations before and after it are variants (thesis §49.37). Every sequence of steps that removes every edge ends at the actualisation, up to equivalence (ES2022 Thm 2.25, thesis §49.38).
- **Execution:** ES2022 Def 2.27, its invariance under presentation, and the executions of ES2022 Example 2.9 and thesis §52.3. ES2022 Lemma 3.17 and Thm 3.18 fail as printed (#180; #175 only with signed selections not closed under `op`, or internal colours); restricted forms hold in a fragment, on sets of entries and, under further hypotheses, counting classes.
- **Proofs (ES2022 §§4–5):** proof-structures and cut elimination; Lemma 4.18; Thm 4.19 as a simulation along a supplied cut-reduction sequence, as sets of entries (Figure 24's translation of cuts is not formalised); the existence of a cut-free normal form, and so Thm 4.19 with no supplied reduction, for well-formed, well-typed structures whose atom/cut graph is acyclic (#343), which every well-typed `CorrectMIX` structure is, so Thm 4.19 holds for ES2022's MLL+MIX proof-nets in that reading, as sets of entries (#346); a cut-free MLL+MIX sequent calculus with atomic axioms and list sequents (#321), Figure 24's translation of its derivations, up to isomorphism of positions (`Derivation.translate`, `Derivation.translate_iso`), and Thms 4.25–4.26 in cut-free typed forms, with Def 4.24's certification read as a labelled isomorphism from the structure to that translation (#336); Def 4.27's tests and Lemma 4.28; Thm 4.31 and Cor 4.32 for well-formed, well-typed structures, with stated exceptions on sets of entries, and Thm 4.31 with its printed left-hand side, MLL-certifiability, for well-formed cut-free structures with a typing, counting classes, under `hMGU` (`ProofStructure.thm4_31_certifiable`, #336); Def 5.1's orthogonalities in both readings, and behaviours (Defs 5.10–5.11, Prop 5.13); Prop 5.7; and Def 5.8 and Prop 5.9 for well-formed, well-typed, cut-free structures, with the structure's own sequent and adapters. Read literally, Prop 5.9 fails (#244). Lemma 5.2 fails as printed, for `⊥^1` on sets of entries (#194), and holds for `⊥^fin` and `⊥^1` in the two instances that Prop 5.9's proof uses, for those structures. Thms 5.20–5.21 fail as printed, on sets of entries (Thm 5.21 for `⊥^1`), by a variable-free version of Figure 32 (#282). The thesis's versions fail too, under its shared-ray premise, which is read by hand: §69.43 on Lean counterexamples (#582), and §69.44 by hand so far (the index's I.19).
- **A located reconstruction of ES2022 §6:** a semantics of its own, not ES2022's printed definitions, over located bases in the linear base, counting classes, on the ray-injective execution ([the located linear semantics](docs/located-linear-semantics.md)). For well-formed, well-typed, cut-free structures: with nonempty conclusions, the stable vehicle of every `CorrectMIX` structure lies in the sequent's interpretation over any basis that realises every atomic axiom (#327, #328); `CorrectMIX` holds exactly when that vehicle is orthogonal to every located switching test (#319); and `CorrectMLL` exactly when it is in `StrictOne`, a located analogue of Def 6.13's strict interpretation with no basis (#337). The source switching test partially executes to the located test with the conclusions' roots added, up to equivalence of presentations, and removing the roots from that presentation gives the located test (`ProofStructure.stableTest_execution`, #335). None of these is the printed Thm 6.7, 6.11, 6.12 or 6.14.

Not formalised, among others: ES2022 Defs 2.28–2.29 (concealing, noise filtering) and the thesis's hyperexecution; ES2022 §3's simulations of logic programs, Turing machines and tile systems; cut in the sequent calculus, Figure 24's cut and compound-axiom cases, and Thms 4.25–4.26 as printed; and §6's Thms 6.7, 6.11, 6.12 and 6.14 as printed. The blueprint's table lists the rest.

## Libraries

- **Primary library:** `TranscendentalSyntax/*.lean`, with conceptual
  filenames such as `Syntax.lean`, `Diagrams.lean` and `UnderlyingEquations.lean`.
  It holds the source calculus's definitions, notions defined from them, and
  general theorems about them, whether or not a research target in
  [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58)
  uses them yet. Its modules describe the developing theory, not immutable
  copies of any single paper. The root `TranscendentalSyntax.lean` is a curated index:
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
  colour erasures, and results stated in terms of them. Its subdirectory
  `Experiments/LocalisedStellar/` holds the localised stellar model ((V0) of
  [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58)),
  an experimental alternative to ES2022's semantics under the hypotheses its
  headers state, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
  The aggregate `Experiments.lean` imports them all.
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
assigns each module its library by role, and its §5 records the renames of
each batch. A module that nothing uses is not
thereby superseded. Two modules were removed when the libraries were split,
each for a stated reason, and can be read at commit
[`7c5e058`](https://github.com/synthetic-research/transcendental-syntax/tree/7c5e058/TranscendentalSyntax):
- `CanonicalPortTraceInjectivity`: its injectivity theorems concern port
  maps defined only in that module. `DiagramOver.canonicalPortDecode_injective_on_some`
  (`ContractionPortDecoder.lean`) proves the injectivity that the contraction
  step's port decoding uses.
- `FusionConstellation`: an obsolete operational candidate. Its shifted
  constellations were replaced by `DiagramOver.withFusedStar`, ES2022's Φ+φ.

## Certified binary unifier

The 18 remaining `FiniteModel/` modules provide binary terms, finite unification,
proof-carrying decisions, termination and the fuel-free solver
`TotalExecutableUnifier.solve`. The `BinaryUnifierCorrespondence` bridge,
which CI builds separately and audits with the libraries, proves
source-scoped single-equation MGU existence for every signature. The primary
library continues to require this as an explicit hypothesis instead of
importing the bridge.

Retained documentation: [principal unification](docs/study21-finite-principal-unification.md),
[decisions](docs/study21-certified-unification-decisions.md),
[termination](docs/study21-unification-termination.md), and
[total solver](docs/study21-total-executable-unification.md).

The removed `Study20Completeness.finite_connected_diagram_generates`
([historical source](https://github.com/synthetic-research/transcendental-syntax/blob/9308316/TranscendentalSyntax/FiniteModel/Study20Completeness.lean))
covered connected ray-injective diagrams whose links join distinct occurrences.
This restricted result excludes self-links. Thesis §50.7 has **not** been
formalised at the `DiagramOver` source level; see [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30).

## History

The source-first foundations were merged in
[PR #23](https://github.com/synthetic-research/transcendental-syntax/pull/23)
on 19 October 2026. The [source crosswalk](docs/source-first-2022.md) from
that PR, the [primary-literature map and proof-gate ledger](docs/literature-first-post23-2026.md)
and the [module architecture audit](docs/module-architecture-audit.md) are
dated snapshots from 18–19 October 2026, kept as records; the
[index of `docs/`](docs/README.md) lists the other dated research notes.

## References

The [research bibliography](docs/references.md) collects the publications and source links cited in *Transcendental Syntax Research*, Studies 1–57, with study cross-references and clearly marked unresolved references. It is a literature index, not a record of Lean-verified results; see the [blueprint](docs/module-ownership-blueprint.md) for that provenance.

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
`lakefile.toml`); the linters run in the build, and there is no separate lint
step. The workflow audits the axioms of every declaration in the
three libraries, the bridge and its `FiniteModel` modules
(`.github/scripts/CheckAxioms.lean`): it fails on `sorry`, `native_decide`, or
any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and a
self-test checks that the audit reports a `sorry` planted in a new module of
each library. It also checks that every module of each library is reachable
from the library's aggregate root, so that nothing drops out of the build;
that every project module uses each module it imports
(`.github/scripts/CheckImports.lean`), so imports record real dependencies
rather than the order modules were written; and that every declaration the
blueprint's §2 names exists in one of the modules its row files it under
(`.github/scripts/check_blueprint_ledger.py`).

## Language convention

Use UK English in explanatory text and documentation. Existing Lean identifiers, file paths, and external API names keep their spelling for compatibility.

Use Greek Unicode identifiers for mathematical metavariables in Lean proofs and research notation (e.g. `μ`, `ν`, `σ`, `ρ`, `θ`, `ψ`, `η`, `ζ`; hypotheses `hμ`, `hν`). Keep descriptive declaration and public API names unchanged. ASCII transliterations in external identifiers are left intact for compatibility.

## Research methodology

1. Record an exact definition and its source before proving results.
2. Keep *structural saturation* distinct from *global correctness*, even if an additional link makes the global equations inconsistent.
3. Do not silently identify indexed execution witnesses with sets of residual results.
4. State hypotheses for restricted theorems (fixed versus fresh occurrences, ray injectivity, acyclicity, sealed colours, context language).
5. Avoid `sorry` and unsupported axioms for accepted core results (CI's axiom audit enforces this in all three libraries and the bridge).

See the [blueprint](docs/module-ownership-blueprint.md)'s §2 for provenance and coverage, and its "Not yet formalised" table for the open proof obligations; the [source-first proof ledger](docs/literature-first-post23-2026.md) is a dated overview. See the [research workflow](docs/research-workflow.md) for how targets are planned, reviewed and merged.
