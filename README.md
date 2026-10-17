# Transcendental Syntax

Formalization research on stellar resolution, interaction, saturation, and mathematical meaning.

This repository is an exploratory Lean 4 development informed by *Transcendental Syntax Research*, Studies 1–58. It does **not** claim that the complete research program, or Eng–Seiller's full stellar-resolution semantics, has been formalized.

## First milestone

The initial files give:

- A free first-order term language with substitution and elementary laws.
- Polarized, colored rays; stars; occurrence-indexed ports and links.
- An explicit ray-injectivity predicate, following the discipline distinguished in Study 20.
- A **finite, indexed** interaction model separating individually possible links, structurally available extensions, saturation, and joint unification correctness (Studies 17–20 and 44–46).
- Elementary Lean propositions about substitution, consistency, and saturation.

The finite model is intentionally **not** identified with unrestricted stellar execution: it has a fixed port inventory and does not yet implement the generation of arbitrarily many fresh star occurrences, global connectedness, actualization, or execution witness multiplicity.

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
