# Source-semantics audit: finite operational stellar fragment

**Status:** initial, source-anchored audit supporting issue [#4](https://github.com/synthetic-research/transcendental-syntax/issues/4). This document is **not** an adequacy theorem.

**Source examined:** Boris Eng and Thomas Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System*, arXiv:2207.08465v1 (2022)](https://arxiv.org/pdf/2207.08465). The comparisons below are grounded in the numbered definitions of that paper, not an assumed equivalence with Girard's original or the later Eng thesis. The [bibliography](references.md) records the wider Studies 1–57 literature.

## Definition and theorem crosswalk

| Published judgment | Current Lean analogue | Exact relationship/status |
| --- | --- | --- |
| Def. 2.11–2.14: dual rays and dependency graph (paper pp. 11–12) | `TemplateCompatible` in `Occurrence.lean` | Models opposite polarity, same colour, first-order unification under independent star substitutions, **for this project's free term algebra**. No separately defined dependency multigraph or signature/colour projection adequacy theorem. |
| Def. 2.16: nonempty finite connected multigraph mapped into dependency graph; the ray-link graph must be *simple* (paper pp. 12–13) | `OccurrenceDiagram`, `OccurrenceGraph.Connected`, `OccurrenceLinearity.RayInjective` | **Not equivalent definitions.** The raw Lean diagram does not enforce any of these. The current operational fragment insists on occurrence-wise port degree ≤ 1 and distinct-occurrence links. This is stricter than the cited simple-graph requirement, which prohibits ray-vertex loops and parallel edges but does not itself prohibit all distinct incident edges. |
| Def. 2.19: maximality under diagram extension up to subgraph isomorphism (paper p. 13) | `StructuralGrowth`, `StructurallySaturated` in `Occurrence.lean` | The Lean predicate quantifies over chains of its own primitive external/internal steps. `saturated_iff_no_frontier` is an internal characterization, **not** a proof that this grammar captures all graph-homomorphism extensions. |
| Def. 2.21: star-index-scoped renaming and associated link equations (paper p. 14) | `ScopedUnification.encode`, `scopeTerm`, `constraints` | Explicit, injective occurrence/local-variable encoding; finite first-order equation correspondence proved under `WellFormedLinks`. The restricted address language has only variables, atoms, and binary pairs. |
| Def. 2.23: correctness iff the complete equation system has a solution (paper p. 15) | `JointlyCorrect`; `jointlyCorrect_iff_finite_solvable`; total unifier | Strong internal agreement in the finite free-term fragment **when link well-formedness is established**. Raw invalid endpoints previously compiled to a reflexive fallback equation; the checked public interface in #3 now distinguishes invalid input. |
| Def. 2.22 and Lemma 2.24: edge fusion and relation to equation reduction (paper pp. 14–15) | `StructuralStep`, total unification | **Missing** as a source-to-target simulation. Structural growth *adds* links; fusion *consumes* connected rays and applies substitutions. They are not the same operational relation. |
| Def. 4.17 and Lemma 4.18: proof-structure vehicles and cut-elimination simulation (paper p. 36) | No independent source proof-structure grammar or compiler | **Open:** issues #8–9. Generic certified finite graph generation cannot substitute for cut-reduction adequacy. |

## Independent validity is not the same as unifiability

The checked finite **link-system** domain in `StellarValidation.lean`
is now explicitly `LocalFormation ∧ FragmentAdmissible`, not a generic
`Valid` judgment. `LocalFormation` requires defined templates and
well-formed dual rays; `FragmentAdmissible` adds occurrence-wise ray
injectivity and the distinct-occurrence rule. The executable check requires:
1. Every occurrence's template index resolves into the catalogue.
2. Every linked endpoint resolves to a real ray with equal colour and opposite polarity.
3. No port is reused by different links and no link repeats its endpoint.
4. The current *operational grammar's* distinct-occurrence restriction is respected.

It intentionally **does not** require joint equation solvability: a well-formed diagram can be globally inconsistent. The public finite `TotalStellarUnification.check` reports input invalidity separately from an impossible equation system. `ScopedUnification.constraints` remains a low-level compiler whose assumptions must not be silently ignored.

A separate `ConnectedFormation` proposition records local formation
plus the independently defined occurrence-graph connectedness relation.
The link-system validator deliberately does **not** establish it:
a disconnected system may be a legitimate finite equation problem but
not a source diagram. A checked source diagram would need to carry the
extra formation evidence. The validator is **not** a decision procedure
for the full published definition of a diagram: it does not check nonemptiness,
graph connectedness, graph-homomorphism provenance, general simple ray-link
graph admissibility, or saturation. Conversely, it rejects structures that may be admissible under the published simple-graph condition (notably port degree greater than one). The precise interpretation of internal same-occurrence links is an open question (#14).

## Research obligations

- **O1 — Formation correspondence:** define the paper's independent dependency multigraph / diagram homomorphism and a precise translation into the finite occurrence structure. Determine the maximal justified input fragment; supply positive and negative source-derived examples.
- **O2 — Saturation correspondence:** compare the two extension relations. Either construct the required simulation and maximality correspondence or give the smallest counterexample.
- **O3 — Actualisation/fusion:** prove a restricted result relating a *source* fusion/reduction step to target unification and residual observations. Avoid reasoning only about results obtained from the same internal equations.
- **O4 — MLL compiler:** independently specify proof structures, their vehicles and cut reduction. Establish source-to-target correctness under explicit hypotheses (#8–9).
- **O5 — Quantitative execution:** distinguish sets of residual values, certified presentation lists, and mathematical execution witnesses before inferring multiplicities (#12–13).
- **O6 — Later literature:** compare the 2022 simple-ray-link requirement with Eng's thesis treatment of occurrence-wise ray injectivity before presenting one as a universally accepted notion. This reconciliation remains **unverified** here.

**Methodological rule:** a Lean theorem is a verified implication in the stated model; source adequacy needs an independently defined source semantics and proof or a falsifying case. Passing tests alone cannot establish correspondence.
