# Canonical fused source stars: Lean-checked bridge, 19 October 2026

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

**Research status:** Source-only mathematical Lean development, PR #23. Primary source is Boris Eng, *An exegesis of transcendental syntax*, HAL tel-04179276v2 (18 March 2026), especially §§49.16, 49.27, 49.30–49.38. The user's uploaded typeset PDF was directly examined in the preceding audit. This document describes *our* candidate representation and proofs, not a claim that the thesis specifies the same scope/index encoding.

## What changed

Previously, `FusionStar` and `FusionLoop` computed families of `ScopedTerm σ (Fin vertexCount)` indexed by survivor subtypes. That is **not** an Eng-style source star: `RawStar σ = Σ n, Fin n → Term σ` demands a finite numeric ray index and **Nat**-named variables.

The new modules bridge this exact representation gap.

| Module | New checked mathematics | Remaining qualification |
| --- | --- | --- |
| `ScopedReification.lean` | `ScopedTerm.toSource` reifies an occurrence-scoped, fully coloured term into a genuine source `Term σ`; `ScopeCode.forFin n` encodes variable (vertex, local name) as `n·name + vertex.val` and proves injectivity for any finite vertex set, using only Lean core arithmetic. Reification of `fromTerm` equals precise variable renaming; colour erasure commutes with reification. | Source term equality/renaming does not automatically establish equivalence of full mathematical diagram semantics |
| `FusionFinPositions.lean` | `omitFinPosition` establishes an explicit finite-index bijection from `Fin (n−1)` to all original positions except the selected index. `finiteSumPositions` indexes disjoint sums. `fusionFinPositions` proves the exact non-loop survivor cardinality `(n−1)+(m−1)`. `loopFinPositions` deletes two *different* positions of **one** star and constructs `Fin ((n−1)−1)` as its source index set. | No longer any ray-index certificate needed for local fused stars. This does not establish new dependency-edge links |
| `FusionRawStar.lean` | `nonloopFusedRawStar` and `loopFusedRawStar` construct **actual** `RawStar σ` families from the earlier scoped-ray constructions given explicit code/index objects, with exact ray-position theorems and reified sequential-vs-composed substitution equalities. | The raw star alone is not a post-contraction diagram |
| `FusionCanonical.lean` | `nonloopCanonicalRawStar` and `loopCanonicalRawStar` remove **both certificate parameters** using the proved arithmetic encoding and canonical finite ray indexing. Exact ray-at-position properties establish faithful local term/position reconstruction, including the separate self-loop rule. | The selected substitution remains explicit; no MGU algorithm or automatic proof of solvability is manufactured |
| `FusionConstellation.lean` | Supplies genuine candidate `RawConstellation σ` and quotient `Constellation σ` with the fused `RawStar` at a reserved template index. Every contracted vertex has a defined source star, including repeated template occurrences and full-support original constellations. | The chosen policy, shifting old template labels `i ↦ i+1`, is **not** shown to equal Eng's printed §49.33 update or preserve source diagram/execution meaning |

## The two distinct cardinalities

For an edge joining different diagram occurrences with indexed source stars of cardinalities `n` and `m`, consuming one ray from each leaves exactly

`(n − 1) + (m − 1)`

positions, represented as a disjoint tagged union before enumeration. This representation never identifies duplicate-valued rays.

For a graph self-loop (both ends at the *same* occurrence) with one source star of `n` rays and two **distinct** selected indices, the surviving ray family has exactly

`(n − 1) − 1`

positions. This is not the same as two-star fusion, nor should the star be duplicated.

The types of selected indices imply required lower bounds; no lemma assumes `n>0` without a selected ray witness.

## Critical difference: verified source syntax versus verified source reduction

A mathematical substitution `θ` on occurrence-scoped variables constructs the fully coloured reified RawStar **for any θ**. The local certificate-free construction is therefore total *as a function of θ*, but Eng's fusion operation is a **partial** reduction requiring a unifier of the selected equation and an updated dependency relation.

What remains **unproved**:

1. *Done since:* `ContractionFinIndexTotal` constructs the finite numeric reindexing of **contracted graph vertices/edges** for every selected edge (`FiniteMultigraph.canonicalContractionFinIndex`, `FiniteMultigraph.contractToFinite`).
2. Construct every surviving `DependencyEdge` over the new constellation using the new reindexed selected ray positions; prove the correctly coloured duality and graph-homomorphism source/target laws under the chosen substitution.
3. Decide formally whether `ScopeCode.forFin` and the global index shift preserve the intended shared-variable semantics *after further contractions*, particularly for source α-quotients and variable scopes in unaffected diagram occurrences.
4. Reconcile the thesis's printed per-vertex edge-to-ray map at self-loops (§49.16), global dependency-graph free-ray formula (§49.21), and constellation template deletion (§49.33). The present model is an explicit **candidate clarification**, not a source-derived repair.
5. Derive source-correctness preservation, one-step actualisation equality (§49.37), and exact edge-count completion (§49.38), with proper quotient transport.

**Disposition:** PR #23 was merged on 19 October 2026. The old `fusionLocalSurvivor_iff_unique_position` theorem and the newer raw-star constructions are useful intermediate foundations; the published graph-level fusion and actualisation theorems are not yet certified by Lean.
