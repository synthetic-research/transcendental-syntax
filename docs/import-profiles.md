# Focused Lean imports (research profiles, not a stable public API)

The top-level `import TranscendentalSyntax` builds the **full theorem corpus**. It is an intentionally broad audit aggregate, not a sealed minimal interface. Use the source-owned modules below when you need just one layer of the research. These profiles **reuse existing module boundaries**; they do not create wrapper modules, additional concepts or separate versions of the definitions.

| Task | Lean import | What the importing module makes available |
| --- | --- | --- |
| Investigate source stellar terms and constellations | `TranscendentalSyntax.Syntax` | Source `Signature`, `Term`, `RawStar`, `RawConstellation` |
| Work with diagrams and their ray edges | `TranscendentalSyntax.Diagrams` | `FiniteMultigraph`, diagram presentations, dependency edges; no general correctness result |
| State occurrence-scoped equations | `TranscendentalSyntax.UnderlyingEquations` | `ScopedTerm`, `ScopedEquation`, `DiagramOver.underlyingEquation` |
| Distinguish source-versioned correctness | `TranscendentalSyntax.DiagramCorrectness` | `DiagramOver.correct2020`, `DiagramOver.correct2022` plus prerequisites |
| Evaluate qualified stellar execution | `TranscendentalSyntax.Execution` | Ray-injective correct saturated diagram-class carrier and `rayInjectiveExecution` |
| Test finiteness, uniqueness or roots | `TranscendentalSyntax.Orthogonality` | Entry-set and diagram-class-count observations, with explicitly different semantics |
| Inspect type/behaviour closure | `TranscendentalSyntax.Behaviours` | Behaviour / biorthogonal closure over chosen source observations |
| Inspect the MLL logic calibration | `TranscendentalSyntax.LogicalCorrectness` | Proof-structure-based scoped ES2022 Prop. 5.9; brings a substantially larger proof graph |

**Import size is not semantic strength.** The [CI coupling census, PR #253](https://github.com/synthetic-research/transcendental-syntax/pull/253) measured transitive project-module footprints at `main` `c11cac7`: `Diagrams` 3, `UnderlyingEquations` 8, `Execution` 23, `Orthogonality` 46 and `LogicalCorrectness` 83 (each **including itself**). These are import-reachability counts, not independent theorem counts or execution costs. Exact counts may change as the development grows.

## Contracts and limitations

- These files are **source-owned theorem modules**, not a new fixed API layer. Lean's transitive imports expose their supporting declarations; limiting the selected import does not seal their interface.
- The current execution carrier is qualified by **ray injectivity**, not all diagrams that could be admitted under ES2022's literal simple-link reading. It keeps **diagram-class multiplicity** even when residual values coincide.
- `Orthogonality` distinguishes finite/single **sets of execution values** from finite/single **diagram classes**. The raw-root observation `OrthogonalRoots` remains **presentation-sensitive**; do not promote it to a quotient-level semantic invariant (research gate #58 B1.6).
- `LogicalCorrectness` formalises conditional, scoped MLL results; importing it is not evidence of a foundational or source-complete reconstruction.
- For every claim used in research, cite its **edition, fragment and hypotheses** from the [ownership blueprint](module-ownership-blueprint.md) on `main`, or from the [separately proposed detailed source inventory in PR #249](https://github.com/synthetic-research/transcendental-syntax/pull/249) after that PR is merged.
- To compile *every* research theorem, calibration, experiment, and the separate unifier bridge, keep using the aggregate builds; no profile supersedes the [CI axiom/import checks](../.github/workflows/lean.yml).

## Compile-isolation checks

Each fixture imports **exactly one** source-owned entrypoint and typechecks representative fully qualified declarations, without importing the root aggregate:

```sh
lake env lean .github/scripts/ImportSource.lean
lake env lean .github/scripts/ImportExecution.lean
lake env lean .github/scripts/ImportOrthogonality.lean
```

CI runs these three checks after the regular Lean build. Adding a new public-facing result does **not** require a new profile: expand this contract only when a concrete consumer or research workflow needs a stable entrypoint. The first genuine M2 refactor in [maintenance #248](https://github.com/synthetic-research/transcendental-syntax/issues/248) can then use measured import and declaration dependencies rather than indiscriminately reclassifying the 111 modules imported by the research aggregate.
