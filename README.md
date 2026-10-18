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

The full finite-diagram generative-completeness converse is **not yet proved**: reconstructing the remaining non-tree links as legal internal chords, with complete index and observational equivalence, remains open. General MGU actualization, indexed execution-witness multiplicity, and exponential-cut adequacy are also open.

See [certified tree extraction](docs/study20-certified-tree-extraction.md) for exact hypotheses and proof boundaries.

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
