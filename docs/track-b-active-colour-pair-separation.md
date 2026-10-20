# Track B — active selected-colour source-pair separation

**Research checkpoint — 20 October 2026. Draft PR #127.**

This checkpoint follows the fully verified **colour-silent** 2022
two-classes/one-value collision in PR #125. Here, selected colours
are nonempty and both displayed diagrams have a genuine linking edge.

## Ground source fixture

In [`TrackBActivePairFixture.lean`](../TranscendentalSyntax/TrackBActivePairFixture.lean),
the nullary signature has distinct selected colour heads `c₀`, `c₁`
and an uncoloured neutral symbol `a`. The raw indexed source is

```text
0 ↦ [a,+c₀]    1 ↦ [-c₀]
2 ↦ [a,+c₁]    3 ↦ [-c₁]
```

The selected-colour family contains both `c₀` and `c₁`.
Two one-edge **connected** source diagrams use the source pairs
`(0,1)` and `(2,3)`. Their common constellation is disconnected
*as a dependency graph*, not because either individual diagram is
disconnected. The pair's source index is retained under the diagram
quotient. Do not confuse the equal *uncoloured* neutral residual with
equality of the coloured centre/source stars.

Lean establishes:

- `activeDiagram_templateSimple`: both displayed linked diagrams
  satisfy the 2022-style template-level simple linking rule.
- `activeNoCrossZeroOne` and `activeNoCrossOneZero`:
  the **specific** cross-colour pairs `+c₀,-c₁` and `+c₁,-c₀`
  fail the *semantic source Dual judgment*; these are not merely
  excluded by an application-level graph convention.
- `activePairSourceClassesDistinct`: the two source-labelled diagram
  quotient classes are different.
- `activeNeutralFree`, `activePrincipal`,
  `activePrincipalActualisesNeutral`: each displayed linked diagram
  has a genuine neutral free port, a principal **whole-equation**
  solution, and an identical actualised neutral ground ray `a`.

## Universal template-simple maximality interface

[`TemplateOneLinkSaturation.lean`](../TranscendentalSyntax/TemplateOneLinkSaturation.lean)
proves `templateSimple_oneLink_embedding_is_iso`. Any embedding
into a template-simple target whose **every** link has the embedded
edge's one unordered *source-template ray pair* must be a labelled
diagram isomorphism, irrespective of graph size or representative.
It also proves `connected_partition_invariant`: an edge-preserved
vertex partition of a nonempty connected graph is constant on all
its vertices. Together, they permit a modular proof of two-component
structural saturation once the source duality census is established.

## **Open saturation obligation**

Do **not** claim that the two concrete linked diagrams are globally
saturated until all the following are formalized:

1. Ground rigidity under every independent source-star variable
   renaming in the alpha quotient, not merely the displayed `activeRaw`.
2. A **universal** classification of every dependency edge in any
   diagram representative over this raw source as one of exactly the
   two unordered indexed template-link pairs `(0,1)` and `(2,3)`.
   This uses the source `Dual` judgment, not assumptions about a
   hand-picked two-edge list. The specific no-cross theorems above
   are an intermediate witness, not yet the universal classification.
3. Use `connected_partition_invariant` to show that an extension of
   the first pair cannot introduce a vertex from the second pair,
   and conversely.
4. Use the template-pair census with
   `templateSimple_oneLink_embedding_is_iso` to turn **every**
   admissible extension of either linked candidate into an
   isomorphism. Then deduce saturation in the selected 2022 source
   diagram class domain.
5. Establish fully quotient-relative residual output identity across
   arbitrary raw and graph-isomorphic presentations, not merely the
   principal chosen representatives.

A proof of correctness or cross-colour non-duality alone does **not**
suffice for structural saturation (Eng–Seiller 2022, Definition 2.19,
[arXiv:2207.08465](https://arxiv.org/pdf/2207.08465)).
The paper's Definition 2.27 prints a set comprehension of output
actualisations and separately discusses indexed-family quantitative
counting. A source-class-indexed candidate is **not yet identified**
with the published `Ex` occurrence quotient.

**No published `|Ex|`, `⊥₁`, `⊥fin` or `⊥R` statement
is established at this checkpoint.**

## Verification

- Generic one-template-link certificate: full
  [CI #39444311170](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39444311170)
  passed on retry (first attempt failed Lean toolchain HTTP 500).
- Concrete two-colour source-label and source-duality results:
  [CI at `ec3aa16e`](https://github.com/synthetic-research/transcendental-syntax/commit/ec3aa16e52d5f4ee20355d7f49e9623bcfad00d7)
  passed.
- Principal whole-problem solutions and equal neutral actualisation:
  [CI #39446324905](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39446324905)
  passed.
- Connected partition invariant: [CI #39446710330](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39446710330)
  requested; verify final status at the exact final head.
