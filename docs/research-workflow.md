# Research workflow: targets, review and status

**19 October 2026 · process note · applies to the primary library (`TranscendentalSyntax/*.lean`) and `docs/`**

Lean checks proofs. It cannot check three other things:
- that a definition means what a source means;
- that a theorem is the one the research needs;
- that a status note is still true.

This note sets out how work is planned, reviewed and merged so that those three stay under control. It follows the practice of large Lean projects organised around a blueprint, such as the [Liquid Tensor Experiment](https://github.com/leanprover-community/lean-liquid), [PFR](https://github.com/teorth/pfr), [FLT](https://github.com/ImperialCollegeLondon/FLT) and [Carleson](https://github.com/fpvandoorn/carleson).

Where things live:
- [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) sets the research priorities and decision gates. It is the canonical ordering.
- [#21](https://github.com/synthetic-research/transcendental-syntax/issues/21) is the technical backlog.
- [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) is the source-fidelity ledger.
- [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) covers theorem-to-source provenance.

## 1. Plan from named targets

Every piece of work serves a named target: either a numbered result in a primary source, such as ES2022 Lemma 2.24, or an exit condition in #58.

The targets form a blueprint, a dependency graph. Each node records:
- the informal statement;
- the source, edition and number;
- its fidelity: literal, restricted or repaired, naming each restriction or repair;
- the Lean declarations that state and prove it;
- the nodes it depends on.

Work is pulled from the graph's critical path, not pushed by whichever lemma happens to be open. The initial nodes come from #58:

| Gate | Source results |
| --- | --- |
| A | ES2022 Lemma 2.24 and Thm 2.25; thesis Corollary 49.36 and §49.38 |
| B1.0 | Output carrier: a set as in ES2022 Def 2.27 and thesis §49.42, or a multiset as in thesis §52.3. This is a decision, not a theorem. |
| Execution | ES2022 Def 2.27; thesis §49.42 |
| B0 | ES2022 Lemma 3.17 and Thm 3.18; thesis §§64.9–64.10 |
| B1 | ES2022 Def 5.1, Lemma 5.2, Prop 5.13 and Thms 5.20–5.21 |
| C | ES2022 Thms 4.19, 4.31, 6.7, 6.11 and 6.12; thesis Chapter 10 |

### State targets before proving them

CI rejects `sorry`, so each target is stated as a proposition and later closed by a theorem:

```lean
/-- ES2022 Lemma 2.24, restricted to objective, ray-injective diagrams.
Source: arXiv:2207.08465v1, p. 15. Fidelity: restricted (#58 source contract). -/
def Targets.es2022Lemma2_24 : Prop := ...

theorem Targets.es2022Lemma2_24_holds : Targets.es2022Lemma2_24 := ...
```

The statement is reviewed and merged first, and proofs follow in later PRs. The library has no separate `Targets` module: the [blueprint](module-ownership-blueprint.md)'s §2 records each target with the declarations that state and prove it, and its "Not yet formalised" table lists the targets not yet formalised. CI checks that every declaration §2 names exists in one of the modules its row files it under (`.github/scripts/check_blueprint_ledger.py`).

[leanblueprint](https://github.com/PatrickMassot/leanblueprint) can render the graph from the informal statements and their `\lean{…}` references. [checkdecls](https://github.com/PatrickMassot/checkdecls) checks that every referenced declaration exists.

## 2. Review definitions and statements, not proofs

- Lean guarantees the proofs. Human review is spent on what Lean cannot check:
  - every new or changed `def`, `structure` and `inductive`;
  - every target statement, and every statement a target depends on.

  Proofs can be skimmed.
- Core definitions are frozen. This covers the definitions in `Syntax`, `RayDuality`, `Diagrams`, `UnderlyingEquations`, `DiagramCorrectness`, `FreeRays`, `DiagramAdmissibility` (formerly `RayInjectivity`) and `Actualisation`, and those named in #58's source contract. Changing one needs sign-off in #30 or #58 first.
- A definition that claims to follow a source is calibrated against that source's own worked examples. Keep them as fixtures, together with at least one negative example. The current calibration targets are:
  - positive: ES2022 Example 2.9, with its diagrams in Figure 11 and its fusion in Figure 14;
  - negative: the rings of ES2020 Example 24 (see #30).
- A construction with nothing proved about it is not a result. A PR that adds a `def` producing a mathematical object also states what is proved about that object, or says plainly that nothing is yet.

## 3. One source of truth for status

- Current status lives in #58's checkboxes and in the [blueprint](module-ownership-blueprint.md). Nowhere else.
- Research notes in `docs/` record what was found and why.
  - They do not carry "current status", "next steps" or "still open" sections that a later PR would have to correct.
  - When a claim is superseded, replace it rather than appending a correction banner.
- Each result records its evidence class: Lean theorem, source correspondence, fixture, counterexample, conditional result or conjecture.

## 4. Keep the main line small

The project has three libraries, and each module belongs to exactly one:

| Library | Contents | May import |
| --- | --- | --- |
| `TranscendentalSyntax` | The source calculus's definitions, notions defined from them, and general theorems about them, whether or not a target uses them yet | `TranscendentalSyntax` only |
| `Calibration` | Tests of the sources' own definitions and claims: the papers' worked examples, counterexamples and diagnostics for a printed definition or claim, and fixtures about specific diagrams | `TranscendentalSyntax`, `Calibration` |
| `Experiments` | Candidate operations, semantics or premises that the sources do not define, and results stated in terms of them | `TranscendentalSyntax`, `Calibration`, `Experiments` |

- The root `TranscendentalSyntax.lean` is a curated index of the public-theory modules. It imports them directly, and supporting modules arrive through their imports. It hides nothing: importing it still brings in every supporting declaration.
  - CI checks the libraries' import boundaries (`.github/scripts/check_import_boundary.py`): the main library imports neither `Calibration` nor `Experiments`, `Calibration` does not import `Experiments`, and the reconstructed library's directories import only each other (`Sources/` may import the old library until it is deleted).
  - CI also checks that every module of each library is reachable from its aggregate, because Lake builds only what a root reaches, and the axiom audit, which imports every `.lean` file under the libraries' directories, fails on a module that was not built.
- Where a module goes depends on what its statements are about, not on whether a target uses it yet. The [ownership blueprint](module-ownership-blueprint.md) records each module's role. A module that mixes general theorems with fixture-specific results or results under a candidate premise is split.
- `TranscendentalSyntax/Terms/` holds terms and the certified unifier, the first part of the reconstructed library. The bridge, the `TranscendentalSyntax/BinaryUnifier*.lean` modules, relates it to the signature-based terms of the old library; it moves to `Sources/`.
- That nothing uses a module does not make it superseded. A PR deletes a module only when a named theorem replaces it, or when it is an operational candidate the project has retired, and says which.
- A PR that supersedes a construction deletes it, or explains in the PR why both must stay.
- Import only the modules you use. CI fails when a project module imports a module it references nothing from (`.github/scripts/CheckImports.lean`). An import needed for a reason the check cannot see, such as notation, ends with `-- import-check: keep`.
- CI enforces the import rules in the table (`.github/scripts/check_import_boundary.py`).
- CI builds with `lake build --wfail`, so any warning fails it, including those of Lean's linters; the linters run in the build, and there is no separate lint step.
- CI audits the axioms of every declaration in the three libraries and the bridge, with the `FiniteModel` modules the bridge imports (`.github/scripts/CheckAxioms.lean`). Only `propext`, `Classical.choice` and `Quot.sound` are allowed, so `sorry` and `native_decide` fail it. A self-test plants a `sorry` in a new module of each library and checks that the audit reports all three.

## 5. Merge rules

Every PR states exactly one of the following, and the PR template asks for it:
1. **Source result:** the numbered result it proves or refutes, with edition and fidelity. For example: "ES2022 Lemma 2.24, objective fragment, restricted".
2. **Exit condition:** the #58 checkbox it meets, or the named hypothesis it removes.
3. **Infrastructure or exploration:** which numbered target it serves.

Only classes 1 and 2 carry a gate tag such as `[A2]` in the title.

In addition:
- One target node per PR. Keep each PR small enough to review in one sitting.
- Merging needs at least one approving review from someone other than the author.
- An author has at most three open PRs at a time.
- Progress summaries go in #58 at milestones, not in a long comment on every PR.

## 6. Decision gates

- Each milestone in #58 has a falsifiable exit: either a theorem, or a checked counterexample showing why the target fails.
- Each milestone has a time box. When it runs out, the gate review decides whether to continue, repair the target or stop.
- Classical results that the sources take as given, such as first-order unification, are assumed as named hypotheses until a target needs them discharged.

## 7. AI agents

The rules above apply unchanged. In addition:
- The agent proposes and a maintainer decides. A plan goes in an issue, the maintainer approves the target statement, and only then is the proof written.
- Agent PRs target an existing blueprint node or #58 checkbox, and use the PR template.
- Agents do not merge, and the same limit on open PRs applies to them.

## 8. Repository settings

A PR cannot change these; a maintainer sets them:
- **Branch protection on `main`:** require a pull request with at least one approving review, and require the `Lean` workflow to pass.
- **Separate accounts:** agents work under their own GitHub account or app. GitHub does not let an author approve their own pull request, so agent PRs opened from a maintainer's account cannot be reviewed under the rule above.
- **Optional:** a `CODEOWNERS` entry for the core definition modules, with "Require review from Code Owners" enabled.
