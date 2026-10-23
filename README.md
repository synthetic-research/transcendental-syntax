# Transcendental Syntax

Lean 4 research on stellar resolution, syntactic interaction, execution, and the question of whether interaction can support compositional mathematical meaning.

**Status:** exploratory and **source-first**. Substantial theorems and counterexamples are Lean-checked in named fragments; the complete programme of Girard or Eng–Seiller is **not** formalised. A successful build does not establish that a theorem matches an unrestricted printed claim, or that the resulting calculus is a sufficient mathematical foundation.

## Start here

| Question | Authoritative reference |
| --- | --- |
| What are we trying to prove or falsify next? | [Research gates and decisions, issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) |
| Which source claim has which Lean theorem and hypotheses? | [Detailed source-to-declaration inventory](docs/source-declaration-inventory.md) |
| Which results are still outside the formalisation? | [Blueprint §2: not yet formalised](docs/module-ownership-blueprint.md#2-from-the-sources-to-lean) and [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) |
| Who owns a mathematical concept or module? | [Ownership blueprint](docs/module-ownership-blueprint.md), [CI-checked role manifest](docs/module-roles.tsv) |
| Where do source ambiguities or counterexamples belong? | [Source-fidelity / errata issue #30](https://github.com/synthetic-research/transcendental-syntax/issues/30), [calibration modules](Calibration/) |
| How do we review and merge work? | [Research workflow](docs/research-workflow.md), [maintenance gate #248](https://github.com/synthetic-research/transcendental-syntax/issues/248) |
| Where are older names, abandoned constructions and past experiments? | [Migration and retirement record](docs/module-migration-history.md), [research bibliography](docs/references.md), and Git history |

Research notes in `docs/` are *evidence and dated investigations*, not competing sources of current status.

## Code organisation

| Path | Meaning | Boundary |
| --- | --- | --- |
| `TranscendentalSyntax/*.lean` | Source definitions and general theorems, plus supporting proofs | The mathematical theory; no dependence on calibration, experiments or the legacy solver |
| `Calibration/*.lean` | Independent paper examples, source-interpretation tests and negative results | Tests the selected source calculus |
| `Experiments/*.lean` | Candidate interpretations and operations not established by a primary source | Does not silently redefine the theory |
| `TranscendentalSyntax/FiniteModel/*.lean` | Retained certified binary-unification implementation (18 modules) | Legacy support, not part of the default theory import |
| `TranscendentalSyntax/BinaryUnifier*.lean` | Separate correspondence bridge between source unification and the certified solver | Explicitly compiled/audited; not imported by the primary root |

The aggregate files `TranscendentalSyntax.lean`, `Calibration.lean` and `Experiments.lean` collect the three default libraries. **The main root is a broad research aggregate, not a sealed public API.** The P/S/C/X roles in [`module-roles.tsv`](docs/module-roles.tsv) describe ownership, not a stability promise. The source-to-legacy unifier bridge is built separately.

## Build and checks

Install [Lean](https://lean-lang.org/) via `elan`; `lean-toolchain` pins the project's version. From the repository root:

```sh
lake build
lake build TranscendentalSyntax.BinaryUnifierCorrespondence
python3 .github/scripts/test_check_import_boundary.py
python3 .github/scripts/check_import_boundary.py
lake env lean --run .github/scripts/CheckImports.lean
lake env lean --run .github/scripts/CheckAxioms.lean
```

CI also runs `lake lint`, the built-in root-library axiom audit and a planted-`sorry` self-test. The audits reject `sorry`, `native_decide` and axioms other than `propext`, `Classical.choice` and `Quot.sound`; the boundary check requires that **every retained module remains reachable and audited**. See [the Lean workflow](.github/workflows/lean.yml) for the exact checks.

## Research and maintenance rules

- Cite the precise **paper, edition and statement** for source claims; identify every stronger premise, repair and fragment restriction.
- Keep **structural saturation** distinct from correctness, and **diagram-class multiplicity** distinct from the set of equal-valued execution results.
- Preserve source counterexamples and negative calibrations; a proof module is not redundant merely because no other theorem imports it.
- Separate new theory from experiments. Changes to foundational definitions require a source-fidelity review; structural cleanup must preserve theorem statements and audit coverage.
- Use [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) for research priorities, [#248](https://github.com/synthetic-research/transcendental-syntax/issues/248) for repository cleanup, and [the PR template](.github/pull_request_template.md) to state what changed and what remains unproved.

Use UK English in documentation and explanatory text, Greek Unicode metavariables in Lean proofs, and preserve existing declaration/API spellings unless a separately reviewed migration explicitly changes them.
