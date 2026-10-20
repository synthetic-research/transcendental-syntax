# PR #46 — Coherent alpha-descent into the 2022 nondeleting constellation

> **Retired (20 October 2026, #104).** `objectivePaper2022AlphaResidualDiagramOver`, named below, no longer exists. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

## Source and predecessor

Eng–Seiller (2022), Notation 2.4 and Convention 2.5 regard each finite indexed source star up to variable renaming. Definition 2.22 places its contracted diagram over the nondeleting source inventory `Φ + φ`. This is NOT the same as constructing a new raw source star independently for every old diagram occurrence.

PR #42 proves a concrete residual diagram over an **occurrence-expanded** raw constellation. PR #44 embeds old `Φ + φ` into it, while PR #45 proved descent under *literal* equality of all untouched, substituted old occurrence stars with their raw old source templates.

## The alpha-coherent extension

Let `δ` be the old source diagram, `e₀` its selected edge, `θ` a scoped selected-edge unifier, and `ρ : Nat → VariablePermutation` a family indexed by ORIGINAL SOURCE TEMPLATE labels.

Define the source representative `Φᵨ + φ` by:

- at index 0, keep the actual fused raw star `φ` unchanged;
- at every original source index `i+1`, replace `Φ(i)` by its bijective alpha-renaming `ρ(i)Φ(i)`.

`paper2022AlphaFusionRaw_sameQuotient` proves that this raw constellation presents exactly the **same source alpha-quotient** as the literal paper `Φ + φ`.

The new premise is **coherent untouched alpha-stability**:

> For every untouched graph vertex `v`, its fully substituted and scoped-reified star is precisely `ρ(label(v))` applied to its original raw source star.

The shared `ρ(label(v))` is intentional. If two untouched vertices carry the **same original source-template label**, they must share the same renaming. Merely proving an independent alpha-equivalence at each graph vertex does **not** imply this condition.

Given this premise, the implementation reuses the *entire* verified objective residual diagram from #42 and the actual-ray transport from #45. Its new `GraphHomomorphism` selects real rays of the renamed old source templates, preserving:

- all finite graph vertices, links, endpoints and original ray positions;
- all selected rays' fully coloured values and actual `Dual` witnesses;
- connectedness and simple ray links;
- the identical 2022 source constellation **after alpha quotient**, with no occurrence-expanded source inventory.

`objectivePaper2022AlphaResidualDiagramOver` is the precise quotient-level result. The strong condition from #45 is an instance obtained by taking every `ρ(i)` to be the identity.

## A sharp obstruction, including identity-scoped substitution

`paper2022_coherentAlpha_agreement_iff` strengthens the result to an **if and only if**: for the specific old-label policy and a fixed family of alpha-renamings, the local raw-star agreement required to reuse the occurrence-expanded residual diagram is exactly coherent untouched alpha-stability.

`coherentAlpha_sameTemplate_sameSubstituted` proves that, if two untouched diagram vertices have the same original template label, coherent alpha-stability forces their *fully substituted and source-reified raw stars to be literally equal*. `no_coherentAlpha_of_divergentOccurrences` derives a no-go result whenever they differ.

`Paper2022AlphaExperiment.lean` isolates the significance with a **source-syntax fixture under the identity scoped substitution**:

- The raw template is `[X]`, reused twice.
- The collision-free code for two occurrences encodes their distinct local variables as source names `0` and `1`.
- Both reified stars remain separately alpha-equivalent to `[X]`; one uses identity, the other exchanges variable names `0` and `1`.
- No *single* permutation of the shared source-template index can produce both values.

Thus coherent template-level alpha descent is *strictly stronger* than occurrence-wise alpha agreement. The gap is present even without ground or compound instantiation. This is **not a correct principal-fusion diagram fixture**; it demonstrates an obstruction in the chosen representation mechanism, not failure of the printed theorem.

For a genuinely general proof, we probably need to reconstruct retained dependency edges from old source-template rays using their existential duality condition, rather than insisting their actual ray terms equal an occurrence-reified residual ray.

## Why this is not the unrestricted published contraction theorem

We have NOT proved that ordinary correctness or a principal selected-edge unifier implies coherent untouched alpha-stability. A substitution may instantiate variables with ground or compound terms, which is not alpha-renaming. In addition, independently scoped occurrences of the same source template can acquire different renamings, which need not be representable by ONE source-template permutation.

Nor have we proved that the 2022 definition authorizes occurrence-local substitution for *all* old source stars; the existing quotient only identifies bijective source-template representative changes. The thesis's separate 2026 global-deletion construction remains outside this theorem.

Finally, this construction establishes a real new source diagram, **not** the full source-level fusion/actualisation equivalence (Eng–Seiller Theorem 2.25).

## Next falsification-oriented test

Build a **correct, objective/prefix-only, repeated-template** source diagram and select a genuinely principal edge MGU. Determine separately:

1. whether that MGU may be normalized to act trivially outside its two endpoint scopes;
2. whether each untouched occurrence is alpha-equivalent to its source template;
3. whether those witnesses can be made **coherent across repeated source-template indices**;
4. whether source duality alone allows descent even when no such coherent family exists.

If (3) fails, this refutes universality of our new sufficient premise, not automatically the published contraction theorem. A successful (4) would require constructing true retained edges from the *unsubstituted* old template ray terms and independently proving their `Dual` witnesses; mere relabelling by star equality is inadequate.

## Status

Lean source: `Experiments/Paper2022AlphaDescent.lean`.

GitHub CI verification is required for the claims marked as proved in the source; do not treat an unchecked committed file as a verified Lean theorem.

Primary source: https://arxiv.org/pdf/2207.08465 (Definitions 2.4–2.6 and 2.22–2.25).
