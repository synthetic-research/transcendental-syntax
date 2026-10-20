# Whole-inventory ray-port injectivity: supplementary theorem to PR #42

> **Retired (20 October 2026, #104).** `TracedRetainedSourceRays`, `CanonicalTracedRetainedRays` and `objectiveCanonicalResidualPresentedDiagram`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 · source port trace research, issue #30.

## What this PR proves

The constructors in `CanonicalPortTraceInjectivity.lean` cover **all candidate
positions**, not just the source rays currently used by residual graph
edges. The candidate inventories include arbitrary untouched
occurrence-local ray ports alongside the canonical fused-star survivor
positions. The proofs ignore term values and source-template names,
so duplicate terms, repeated source templates, and parallel old
graph edges do not collapse distinct original occurrences.

For a **selected non-loop**, `NonloopCanonicalSourcePort` is the
disjoint union of untouched old occurrence ports and
`FusedStarPositions`. The map `nonloopSourcePortOriginal`
returns the exact old `RayPort` for either summand, and the theorem
`nonloopSourcePortOriginal_injective` proves that distinct
candidate positions cannot refer to the same old occurrence port.

For a **selected self-loop**, `LoopCanonicalSourcePort` uses
untouched ports and `LoopFusedPositions` of the **one original star**
after removing both selected ray positions. The corresponding
`loopSourcePortOriginal_injective` establishes the same property.
The fused/untouched cross cases are ruled out by old vertex identity,
not by equality or inequality of ray terms.

These are independent **all-position combinatorial results**. They
do not assert every `Nat` position of an untouched occurrence is a
valid source `IndexedRay`; the subtype only enforces that the
vertex is untouched. A later star-inventory theorem should restrict
those old ports to positions with source ray membership.

## Relationship to merged PR #42

PR #42 already closes the *specific link-end port reflection gate* of
the canonical objective/prefix-only residual source diagram:

- `CanonicalPortDecoder` maps genuine NEW numeric source ports
  back to old occurrence positions.
- `TracedRetainedSourceRays` and
  `CanonicalTracedRetainedRays` construct actual `IndexedRay`
  witnesses carrying full coloured values **and** exact old-port
  traces for every surviving *linked edge end*.
- `objectiveCanonicalResidualPresentedDiagram` reconstructs a real
  residual diagram over the candidate occurrence-expanded source
  constellation without any additional port-reflection premise.

Therefore PR #43 is **not needed for the already completed PR #42
diagram theorem**, and its earlier claim that the ray-index gate
remained open was superseded. Its genuine incremental result is a
standalone statement about the **whole** fused-and-untouched
combinatorial position inventory, potentially useful for future
free-ray/actualisation preservation proofs.

Existing `contractedPortIso` also provides a different bijection of
surviving old ports with a carrier retaining their original identity.
The new sum-based theorems do not replace it: they describe the
specific **canonical non-loop and self-loop fused-star inventories**.
A future comparison should connect these two combinatorial
presentations to bounded actual indexed source rays.

## Published-source scope

Merged PR #44 proves that the 2022-style nondeleting `Φ+φ` inventory
embeds into the larger occurrence-expanded source; it does **not**
prove that the constructed residual diagram descends to the printed
2022 source family. PR #43's source-port injectivity adds no
published-source correspondence and makes no new claim about the
thesis §49.33 global template deletion rule.

The goal of this PR is intentionally limited to the two Lean-checked
uniform port-injectivity lemmas. The separate source-fidelity
problem remains tracked in issue #30.
