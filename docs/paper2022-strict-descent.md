# Descent from occurrence-expanded fusion to the literal 2022 source inventory

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

> **Retired construction (20 October 2026, #89).** The conditional descent construction described below, `objectivePaper2022ResidualDiagramOver`, no longer exists. `DiagramOver.contractEdge` (#48), in [`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean), replaced it and needs no stability premise. The criterion `paper2022_rawStarAgreement_iff` and `Paper2022UntouchedStable` remain, in [`Paper2022StrictDescent`](../TranscendentalSyntax/ContractionDescent.lean).

**19 October 2026 · source-fidelity issue #30 · follows merged PRs #42–#44**

**Primary source boundary:** Eng–Seiller (2022), Definition 2.22, writes the residual as a diagram over `D[Φ + φ; A]`: the ambient original constellation and one new fused star. Our representation `withFusedStar` makes that nondeleting disjoint sum explicit at source labels 0 (fused) and `i+1` (old template `i`). Merged PR #44 proved an **embedding in one direction** from that indexed family to the larger occurrence-expanded family used by PR #42. The present study addresses the **reverse direction for an actual residual diagram**, and finds an exact conditional proof and a strict-port obstruction.

## Result 1: local raw-star agreement transports entire diagrams

`IndexedRay.relocateByRawStar` proves that a genuine source ray at label `i` in raw family `Φ` can be transported to label `j` in another source family `Φ′` when **`Φ′ j = Φ i`**. Its *entire coloured ray value* and exact finite ray position are unchanged. No source-index injectivity is required.

`GraphHomomorphism.relabelByRawStars` lifts every edge, both selected `IndexedRay` witnesses, and the original `Dual` proof across such local agreements at graph vertices. `PresentedDiagram.relabelByRawStars` lifts the whole finite graph, connectedness and ray-link simplicity without additional global constellation equivalence. This is stronger than an inventory-index injection: it permits **relabeling non-injectively** when two graph occurrences address the same actual raw source star.

This transport does **not** prove arbitrary α-equivalent raw stars or globally α-quotiented constellations can be substituted. It requires literal *raw star equality at the labels that the particular diagram actually uses*, not equality of the whole countable source families.

## Result 2: exact criterion for strict old-template descent

The prescribed 2022-style contracted-vertex source labels are:

- fused contracted vertex → new source label `0`;
- untouched old diagram occurrence `v` → its old **template label** `δ(v)+1`.

Our PR #42 occurrence-expanded representation instead labels untouched `v` by `v+1` and places the individually substituted raw source star at that index.

Define `Paper2022UntouchedStable e₀ θ` to mean that for every untouched old diagram occurrence `v`, its **complete** source `RawStar` after substitution and source Nat-variable reification is *literally equal* to its original `RawStar` template at `δ(v)`. No condition is imposed on the consumed/fused original occurrences, which become the one fused star at label `0`.

`paper2022_rawStarAgreement_iff` proves that this is **equivalent** to literal raw-star agreement at *every* contracted vertex under the canonical old-template label policy.

Given the old diagram's `correct2022`, `DiagramRayInjective`, the explicitly restricted `ObjectivePrefixOnly` source language, and a selected equation's mathematical principal unifier `u`, the new `objectivePaper2022ResidualPresentedDiagram` and `objectivePaper2022ResidualDiagramOver` construct **genuine finite connected residual source diagrams over the 2022-style raw `Φ+φ`** if `Paper2022UntouchedStable e₀ u.substitution` holds. No new edge-duality, port reflection, or post-fusion graph certificate is assumed; the full construction is transported from PR #42's previously proved occurrence-expanded diagram.

This is the **first successful conditional descent theorem for the actual PR #42 output**, not merely a statement about indexing its source inventory.

### Why the qualification matters

The stability hypothesis is intentionally strict. It can fail even for harmless occurrence-dependent renaming of variables because the occurrence-expanded construction injectively recodes each old local variable `x` as `vertexCount*x + vertex`. Source α-equivalence might identify some such terms, but literal indexed-star equality does not. It can also fail when a principal substitution genuinely changes a linked ray on an untouched occurrence. Neither case is automatically a counterexample to the published theorem: a more liberal source representation might carry a per-occurrence instantiation or different α-congruence.

## Result 3: unchanged old templates cannot silently realize changed old-port ray terms

`Paper2022LinkedPortObstruction.lean` proves an independent necessity statement about the *fixed old template label and original finite ray port*, with no correctness, objective or principality assumptions.

- `paper2022OldEdgeSideRay` constructs the real old edge-end source ray in the **old template** summand `i+1` of literal `Φ+φ`. Its value and index are definitionally unchanged.
- `paper2022_oldTemplate_forces_endpoint_value` proves that **every** genuine source ray at that template label and same finite index has the original old coloured value. A different ray value at the same port is impossible, regardless of a chosen membership witness.
- `paper2022_no_changed_endpoint_at_oldPort` proves that whenever a fully substituted and reified old edge-end term differs from its original source-ray term, no genuine ray in literal `Φ+φ` at the **fixed old-template label and old finite port** can realize the new value.
- `expanded_vs_paper_oldPort_value` states the values of both actual source rays side by side: PR #42's individually substituted occurrence ray reads the new value; the paper-style retained template ray reads the old one.

This is a **conditional obstruction for one particular, source-natural descent policy**, not a proof that the 2022 rule lacks a diagram with different source labels or ray-position arrangements.

## Result 4: concrete two-occurrence substitution experiment

`OccurrenceSpecialisationFixture.lean` (formerly `Paper2022OccurrenceExperiment.lean`) constructs one source template containing the ray `X`, read by two independent diagram occurrences, and an explicit occurrence-scoped substitution sending the first `X` to a nullary plain symbol `f₀`, the second to a different nullary plain symbol `f₁`. The proof `two_occurrences_require_distinct_values` establishes the two substituted source terms are actually different, while `repeated_template` establishes that both occurrences started with *identical* original source stars. The proof `paper_cannot_host_first_value_at_old_position` shows a retained copy of the original template in `Φ+φ` still carries `X`, not `f₀`, at the same old ray position.

**Important limitation:** This concrete fixture is an experiment on source syntax and arbitrary occurrence-scoped substitution. It is not a full correct objective diagram with a demonstrated principal selected-edge MGU, so it is **not a counterexample to the source Theorem 2.25**. It isolates why independent occurrence instantiation is a real mathematical choice and why a value-preserving strict descent cannot be automatic.

## What remains before claiming the printed theorem

1. Relax literal raw-star agreement to source α-equivalence, with correctly tracked **per-occurrence** variable scopes, while preserving genuine endpoint ray positions and `Dual` witnesses. Prove or disprove descent under that precise equivalence. Arbitrary renaming of source-template indices is **not** in the current `SourceDiagram` quotient.
2. Construct a **correct objective/prefix-only, repeated-template source diagram** with a selected genuinely principal edge unifier, and test whether the residual descends into `Φ+φ` using only the paper's literal existing template rays. The concrete experiment above does *not* yet establish that.
3. Resolve whether Definition 2.22 tacitly reuses source stars under per-occurrence instance substitution after fusion, and whether the 2026 thesis §49.33's separate global deletion policy is a repair, shorthand, or a genuinely different calculus.
4. Only then approach source actualisation invariance and the exact number of contraction steps. Those conclusions depend on the ambient source dependency graph and cannot be transported merely from injective source-index inclusion.

**Formal outcome:** one sufficient-and-necessary condition for **literal full-star agreement under the fixed canonical label policy**, a constructive conditional full-diagram descent, and a conditional positional source-ray obstruction. This does **not** prove or refute arbitrary published-source fusion, unrestricted subjective syntax, or §49.38.

Primary source: https://arxiv.org/pdf/2207.08465 . Previously audited thesis v2: https://hal.science/tel-04179276v2 .
