# Study 21 — Solution-sensitive residual correspondence

## Objective

Study 20 constructed a finite tree-and-chord diagram equivalent to the entire independently reindexed source diagram. Its semantic theorem preserved the existence of occurrence-local substitutions solving all links. This milestone preserves **each particular substitution witness and its residual-ray observations**.

## Formalisation

`TranscendentalSyntax/FiniteModel/ResidualCorrespondence.lean` defines:

- `Solves Φ D ρ`: the specified family `ρ` simultaneously satisfies every selected link. `JointlyCorrect` existentially hides that family.
- `FreeRayAt Φ D ρ p r`: port `p` is unused in `D`, its ray exists in the template inventory, and `r` is that ray after applying `ρ` at `p`'s occurrence. Distinct ports remain distinct even if their resulting rays coincide.

The module proves:

1. `jointlyCorrect_iff_exists_solves`: the witness predicate recovers the original joint-correctness definition.
2. `solves_iff`: each fixed `ρ` solves two undirected-incidence-equivalent diagrams simultaneously or neither.
3. `free_ray_iff`: at each specified port, the exact instantiated ray is the same for both diagrams under fixed `ρ`.
4. `solution_and_residual_profile`: joint solution and residual-view preservation.
5. `finite_generated_residual_profile`: Study 20's certified generation produces a reachable diagram with the same profile as the **fully reindexed** source.

After reindexing, the generated and source diagrams share their occurrence-template inventory, and undirected ray-pair incidence determines exactly which ports remain free.

## Source-to-reindexed and source-to-generated transport (2026-10-18)

`TranscendentalSyntax/FiniteModel/ReindexedResidual.lean` bridges the gap from the
**unreindexed source** to the independently fully reindexed source.
It defines `pushSolution order ρ`, which looks up the original occurrence
for each new discovery index. It proves:

- `translatedPort_injective_on_order`: two successfully moved ray ports cannot collide;
- `used_iff_reindexed` / `free_iff_reindexed`: all selected source links determine exactly the same occupancy for each in-bounds source port and its moved port;
- `free_ray_iff_reindexed`: the instantiated ray at each surviving source port is exactly the instantiated ray at its moved port under the pushed solution;
- `finite_source_generated_free_rays`: composition with Study 20's generated-diagram equivalence preserves these observations.

`TranscendentalSyntax/FiniteModel/SourceResidualAdequacy.lean` separately proves:

- `solves_iff_reindexed_push`: for **each chosen source solution** `ρ`, the source equations are satisfied if and only if the pushed solution satisfies the independently reindexed source equations;
- `finite_source_generated_solution_residual_profile`: the certified generated diagram simultaneously preserves this solution predicate and all source indexed free-ray observations.

The second theorem is stronger than the earlier
`finite_source_generated_correct_iff`: it identifies a concrete
**witness transport** rather than only the truth value of existence of
some witness. Its two-sided implication concerns each given `ρ` and
**its explicit pushforward**; it does not yet show a bijection between
all unconstrained substitution functions on the two infinite index
domains. Neither result constructs or chooses a canonical MGU.

These modules passed the repository Lean 4.24.0 GitHub Actions build
after importing both into `TranscendentalSyntax.lean`.

## Boundaries

These statements do **not** establish a canonical most-general unifier, equality of canonical actualizations, preservation of concrete residual lists as ordered lists under occurrence renaming, indexed execution-witness multiplicities, same-occurrence internal links, or full Eng–Seiller execution adequacy. The source-to-generated correspondence now explicitly transports a fixed solution family from original to generated occurrence indices. This is not yet an equivalence of canonical actualizations or a bijection of unrestricted indexed solution spaces.

## Next proof obligations

1. Define occurrence-scoped MGUs for finite link-equation systems and prove their universal factorisation property, including consistent variable freshness.
2. Establish invariance of actualized residuals under equivalent MGUs, alpha-renaming, and residual ordering; connect the relational `FreeRayAt` statement to concrete `residualWith` lists.
3. If full solution-space equivalence is needed, construct an explicit pullback and prove its inverse laws on in-bounds occurrence indices.
4. Relate canonical actualizations to indexed execution witnesses and saturation.
