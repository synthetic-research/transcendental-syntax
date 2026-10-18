# Transcendental Syntax

Formalization research on stellar resolution, interaction, saturation, and mathematical meaning.

This repository is an exploratory Lean 4 development informed by *Transcendental Syntax Research*, Studies 1–58. It does **not** claim that the complete research program, or Eng–Seiller's full stellar-resolution semantics, has been formalized.

## Formalization milestones

The initial files give:

- A free first-order term language with substitution and elementary laws.
- Polarized, colored rays; stars; occurrence-indexed ports and links.
- An explicit ray-injectivity predicate, following the discipline distinguished in Study 20.
- A **finite, indexed** interaction model separating individually possible links, structurally available extensions, saturation, and joint unification correctness (Studies 17–20 and 44–46).
- Elementary Lean propositions about substitution, consistency, and saturation.

The **finite fixed-port model** is intentionally not identified with unrestricted stellar execution. A separate development in `Occurrence.lean` and following modules handles arbitrarily many fresh star occurrences, structural extension, and graph connectedness.

### Study 20: certified spanning-tree extraction

`CertifiedTreeExtraction.connected_source_has_certified_tree` is a Lean-verified theorem. For a finite independent source diagram that is connected, has valid occurrence indices, is locally link-compatible and ray-injective, it **constructs** a complete discovery order, original ray-link trace, and an actual `TreeGeneration.CertifiedTree`. The certified operational tree is equal to the independently reindexed source **tree-only** diagram.

### Study 20: certified internal chords

`Study20Converse.connected_source_has_spanning_certificate` now **extracts a complete operational spanning certificate** from an independently given connected source diagram, adding every non-tree original link as an admissible internal chord. In addition to connectedness, valid indices, local compatibility and ray injectivity, the current grammar requires every original source link to connect **distinct occurrences**.

`ChordCoverage` proves that each original link belongs either to the selected tree (up to orientation) or to the translated chord list, with no extra candidate chords.

### Study 20: finite structural generative completeness

`Study20Completeness.finite_connected_diagram_generates` now proves that the completely certified operational output is **equivalent to the fully reindexed original source diagram**, with identical reindexed template inventories and the same undirected ray-pair incidence, regardless of edge-list order or individual endpoint reversals.

`CorrectnessReindexing.finite_source_generated_correct_iff` further proves that **joint occurrence-scoped unification correctness holds for the original input if and only if it holds for the generated output**. Structural generation requires only locally compatible links, not global joint unifiability.

The full finite converse is verified for **connected, valid-index, ray-injective, locally compatible source diagrams whose links join distinct occurrences**. This is a precise restricted operational theorem, not full Eng–Seiller stellar-execution adequacy.

**Still open:** admitting same-occurrence internal links, verifying canonical MGU actualization, indexed execution-witness multiplicity, typed/exponential-cut adequacy, and the comparison to the complete abstract stellar calculus.

See [Study 20 finite completeness and correctness transport](docs/study20-correspondence-completeness.md), [certified chord extraction](docs/study20-certified-chords.md), and [tree extraction](docs/study20-certified-tree-extraction.md).

## Build

Install [Lean 4](https://lean-lang.org/) via elan, then run:

```sh
lake build
```

A GitHub Actions workflow checks the same build on pushes and pull requests.

## Research methodology

1. Record an exact definition and its source before proving results.
2. Keep *structural saturation* distinct from *global correctness*, even if an additional link makes the global equations inconsistent.
3. Do not silently identify indexed execution witnesses with sets of residual results.
4. State hypotheses for restricted theorems (fixed versus fresh occurrences, ray injectivity, acyclicity, sealed colors, context language).
5. Avoid `sorry` and unsupported axioms for accepted core results.

See [formalization roadmap](docs/formalization.md) for provenance, coverage and next proof obligations.
