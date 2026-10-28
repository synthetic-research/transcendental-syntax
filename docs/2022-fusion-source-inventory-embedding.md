# Source-fidelity comparison: 2022 `Φ + φ` and occurrence expansion

> **Dated note (19 October 2026):** cites declarations since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** The maps named below that embed Φ+φ into the occurrence-expanded constellation (`paper2022ToExpandedIndex_injective`, `paper2022ToExpandedIndex_not_surjective` and the four `paper2022ToExpanded`, later `nondeletingToExpanded…`), `withFusedStar_embeds`, `expanded_extraOccurrence_present` and `expanded_extraOccurrence_not_from_paper` no longer exist. They have no successor: the step is built over Φ+φ itself (`DiagramOver.contractEdge`, `ContractionResidual`). #45's criterion, `DiagramOver.paper2022_rawStarAgreement_iff` (`ContractionDescent`), still compares the two constellations.

> **Retired (20 October 2026, #104).** `objectiveCanonicalResidualPresentedDiagram`, named below, no longer exists. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 · issue #30 · primary Eng–Seiller (2022) arXiv:2207.08465v1, Definitions 2.3–2.6, 2.16, 2.21–2.25, PDF pp. 9, 12, 14–16; Boris Eng, *An exegesis of transcendental syntax*, HAL tel-04179276v2, §§49.16, 49.18, 49.27, 49.33 (previously audited against typeset source PDF in [thesis audit](thesis-2023-fusion-audit.md)).

**Source evidence:** The 2022 paper's Definition 2.22 explicitly describes the result as a diagram into `D[Φ + φ; A]` (PDF p. 14; the following numbered steps continue onto p. 15). It solves one selected edge equation, removes its two linked rays, combines the substituted survivors into `φ`, and merges the selected diagram vertices. The constellation `Φ` is retained as a summand of `Φ + φ`. Definition 2.21 separately scopes variables by diagram vertex, not just by ambient source-star template. The 2022 source also explicitly allows copying one star multiple times as diagram vertices (discussion following Definition 2.27, PDF p. 17). These are distinguishable pieces of the published specification.

The 2026 thesis §49.33 instead prints a *different index-domain policy*, deleting selected global template names while introducing a fresh fused one, even though §49.18 permits repeated references to one template. That formula has independently recorded domain and repeated-occurrence problems. **Do not silently identify the 2022 `Φ + φ` definition with thesis §49.33.** This comparison uses the primary 2022 paper plus the previously primary-PDF-verified thesis audit; it is *not* a new audit of the entire thesis.

## Three different, explicit raw constellations

| Policy | Source indices | Actual content | Source status |
| --- | --- | --- | --- |
| 2022 `Φ + φ` | A tagged disjoint sum of old template indices with one new fused label | All old templates plus one fused star; no explicit one-star-per-diagram-occurrence materialization in Definition 2.22 | Source-stated; `withFusedStar` represents the nondeleting sum using 0 for `φ` and `i+1` for old template `i` |
| Thesis §49.33 (literal) | Remove old selected template indices; attempt to add one fresh fused index | Globally deleting selected templates is incompatible with an unaffected vertex that still references one of them unless a repair is specified | Printed source differs; see `deletedTemplate_strands_repeatedOccurrence` and thesis audit |
| Candidate from PR #42 | 0 fused, 1..N independently substituted old diagram occurrences, N+1+i unchanged ambient old template `i` | Preserves exact post-substitution source rays for every retained linked endpoint while also retaining the original ambient source | Fully constructed and Lean-proved as a valid **candidate** objective/prefix-only contracted source diagram, not shown equivalent to the paper's ambient source |

Here `N` is the old diagram's finite vertex count. The candidate's extra copies are not gratuitous *for our construction*: because Definition 2.21 scopes variables **per diagram occurrence**, different vertices reading the same original template can receive different substitutions. The copied stars are used as the images of *untouched* contracted vertices. Their necessity as **published-source semantics** remains an interpretation problem, not a proved fact.

## What is now formally proved

The `ContractionConstellation.lean` module establishes a literal source-index inclusion from the first policy to the third.

```text
2022-style: fused 0                 ↦ expanded 0
2022-style: old template i+1       ↦ expanded N+1+i

Expanded-only: occurrence v+1      (not in image of source-index map)
```

- `paper2022ToExpandedIndex_injective`: injective on all Nat source indices, even for a fully supported countably infinite original constellation.
- `withFusedStar_embeds`: **exact equality of full raw indexed stars** at corresponding labels, not just equality up to substitution or α-equivalence.
- `IndexedRay.paper2022ToExpanded` and its value/position lemmas: every concrete source ray in the paper-style inventory lifts with its complete coloured term and original finite ray position intact.
- `DependencyEdge.paper2022ToExpanded`: every source dependency edge lifts with both actual ray members and its `Dual` witness.
- `GraphHomomorphism.paper2022ToExpanded` and `PresentedDiagram.paper2022ToExpanded`: any actual connected finite diagram over the paper-style source inventory lifts to one over the expanded source family with the **same finite graph, edge identities, connectedness and ray-link simplicity**.
- `expanded_extraOccurrence_present` and `expanded_extraOccurrence_not_from_paper`: **every old graph occurrence** is materialized at `v+1`, while **no** index of the paper-style source inventory maps to that label. `paper2022ToExpandedIndex_not_surjective` proves strictly one-way index inclusion whenever an original vertex exists.

These are **theorems about the defined raw indexed source families and their morphisms**. They do not prove that a newly added source star is α-inequivalent to every original template, that the dependency-edge relation is strictly larger, or that execution/actualisation changes. An injective but non-surjective indexing function is not, by itself, a counterexample to an equivalence after quotienting. The actual paper's `Φ + φ` uses a countable indexed family, so writing the sum at these Nat labels is a choice of faithful concrete *presentation*.

## Source consequence for PR #42

PR #42's proof that
`objectiveCanonicalResidualPresentedDiagram` is a real source diagram over the **expanded** raw family cannot simply be substituted for the published claim that the residual is a diagram over **`Φ + φ`**. Our direction of available transport is:

```text
Diagram over paper-style Φ+φ    ─────► Diagram over expanded source
                                     ▲
                        PR #42 constructs its residual here
```

The missing step for **publication fidelity** is a *descent* of the particular PR #42 residual graph and its source-ray labels to some diagram over the paper-style nondeleting constellation, or a source-justified equality/equivalence of these diagram judgments. Such a descent is not implied by this inclusion; the preserved old templates generally have different concrete terms from occurrence-specific substituted stars.

A suitable next test is a repeated-template diagram with two distinct occurrences and a selected principal substitution specialising their variables differently. Try to construct a diagram over literal `Φ + φ` using its actual source ray membership/duality, **without adding copies or silently applying substitutions to old templates**. If that can be done only after allowing per-occurrence instantiation in dependency edges, the extra interpretation must be specified and formalized, not presumed from the existing first-order `IndexedRay` API.

## Source-fidelity disposition

- **Closed mathematically:** candidate objective/prefix-only residual diagram construction and exact finite-source ray port reflection (#42); exact one-way source inventory embedding (this PR).
- **Open:** source-calculus equivalence or descent to the paper's `Φ + φ`; thesis §49.33's distinct global-deletion rule; source-free ray global-versus-local semantics (§49.21); unrestricted nested colours; existence of a principal unifier (theorem currently takes one as input); full source actualisation/iteration.
- **Not claimed:** equivalence of the 2022 and thesis source definitions, theorem 2.25 as literally printed, or a contradiction of either published theorem.

Primary 2022 PDF: https://arxiv.org/pdf/2207.08465 . Thesis HAL v2: https://hal.science/tel-04179276v2 .
