# Contraction

A Lean package that formalises the paper *Execution in Transcendental Syntax as an Algebra of
Contraction* (the contraction paper). Its Lean comments cite the paper at commit `a38b294d` of the
branch `paper/contraction`, by statement number.

## Design

- **A separate package.** The library `Contraction` lives in its own Lake package, in this
  directory, with its own `lakefile.toml`, `lean-toolchain` (the core's, Lean v4.35.0) and
  `lake-manifest.json`. It requires Mathlib at the tag `v4.35.0` and the core package
  `transcendental-syntax` by path (`..`). The core library stays free of dependencies: the root
  `lakefile.toml` does not require Mathlib.
- **The core's syntax.** Terms, literals, items, lists of items, substitutions, the certified
  unifier and staged unification are the core's (`TranscendentalSyntax.Terms`,
  `TranscendentalSyntax.Interactions`); this package does not redefine them.
- **Mathlib's algebra.** The configuration algebra is `MonoidAlgebra k (Configuration Symbol)`
  over a field `k` of characteristic `0`, series are `PowerSeries` over it, and `z` is
  `PowerSeries.X`.
- **Positions.** A configuration is a class of lists of items up to renaming and permutation
  (Definition 2.2). Pairs, matchings and contractions are taken in families of items indexed by a
  finite type, so that the positions left by a contraction are a subtype of the old ones.
- **Not module-system files.** Mathlib is written for Lean's module system and the core is not;
  `allowNonModules` in `lakefile.toml` keeps Lake from warning about it.

## What is formalised

| Module | The paper's statements |
| --- | --- |
| `Contraction/Configuration.lean` | Definition 2.2: variants, configurations, their product and unit, the commutative monoid |
| `Contraction/Algebra.lean` | Definition 3.1 (configuration algebra), Definition 3.4 (`A`-free configurations, closure projection), Proposition 3.5, Definition 3.6 (augmentation) |
| `Contraction/Series.lean` | Definition 3.3 (series, programmes, clauses, finite programmes, exponential and logarithm), the augmentation of series and its value at `z = 1` (Definition 3.6) |
| `Contraction/Unifier.lean` | Fact 2.5 (tidy principal unifiers: existence and uniqueness up to a renaming); Fact 2.7 is the core's `FiniteUnification.Principal.factor_append`, `compose_append` and `solvable_append_iff` |
| `Contraction/Matching.lean` | Definition 2.6 (pairs, matchings, solvable, closed, contraction `C/M`) and its independence of the unifier and of the representing family, Lemma 2.8 (contracting in stages), Lemma 2.9 (separate factors) |
| `Contraction/Exponential.lean` | The exponential of a locally nilpotent operator, and `e^{D + D'} = e^D e^{D'}` for commuting ones (used in Section 4 and in the proof of Theorem 5.3) |
| `Contraction/Operator.lean` | Definition 4.1 (contraction operator) and the facts after it, Proposition 4.6 (laws of contraction), Proposition 4.7 (matching identity) |
| `Contraction/Expectation.lean` | Definition 5.1 (expectation and hiding), Proposition 5.2 (expectation of a configuration), Theorem 5.3 (a conditional expectation: items (1), (2) and the tower property (3)) |
| `Contraction/MatchingOn.lean` | Definition 2.6, Lemma 2.9 and Proposition 5.2 restated for the positions of a finite set inside a family indexed by any type, as Section 6 uses them |
| `Contraction/Interaction.lean` | Definition 6.1 (families and the programmes they present), Definition 6.2 (instances, occurrences, interactions, isomorphisms), Definition 6.3 (weighted execution) |
| `Contraction/Relabelling.lean` | The remark after Definition 6.2: relabelling instances by a map that keeps indices keeps degree, weight, connectedness and the closed solvable matchings with their residuals |
| `Contraction/Components.lean` | Lemma 6.8(1) (components) for labelled instances: the decomposition at the component of an instance, and its form weighted by degrees |
| `Contraction/Copies.lean` | Lemma 6.6 (copies) in sequence form: in degree `d`, `e^{S_P}` sums over the sequences of indices of total degree `d`; with Proposition 5.2, the same for `E_A[e^{S_P}]` |
| `Contraction/ExponentialFormula.lean` | The step of the proof of Theorem 6.4 that groups interactions by components, on labelled instances: `d F_d = ∑ d₁ G_{d₁} F_{d₂}`, and the solution `F = e^G` of this equation |

Definition 2.3, Lemma 2.4 and Proposition 3.2 (components, factorisation and the polynomial
algebra), Definition 4.3 (the fusion bracket) and Propositions 4.4 and 4.5 are not formalised:
the later statements formalised here do not use them.

## Build and check

From this directory:

```sh
lake exe cache get   # Mathlib's prebuilt files; never build Mathlib from source
lake build --wfail
lake env lean --run ../.github/scripts/CheckImports.lean --library Contraction \
  --dependency TranscendentalSyntax
lake env lean --run ../.github/scripts/CheckAxioms.lean --library Contraction
```

The build also builds the core library, in the repository root's `.lake`. CI runs these steps in
the job `contraction` of `.github/workflows/lean.yaml`: the build with warnings as errors, the
check that every import of a package module or of a core module is used (imports of Mathlib are
not checked), the audit of the axioms of every declaration of the package (only `propext`,
`Classical.choice` and `Quot.sound`), and a self-test of the audit on planted declarations.
