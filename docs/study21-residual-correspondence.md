# Study 21 — Solution-sensitive residual correspondence

## Objective

Study 20 constructed a finite tree-and-chord diagram equivalent to the entire independently reindexed source diagram. Its semantic theorem preserved the existence of occurrence-local substitutions solving all links. This milestone preserves **each particular substitution witness and its residual-ray observations**.

## Formalization

`TranscendentalSyntax/ResidualCorrespondence.lean` defines:

- `Solves Φ D ρ`: the specified family `ρ` simultaneously satisfies every selected link. `JointlyCorrect` existentially hides that family.
- `FreeRayAt Φ D ρ p r`: port `p` is unused in `D`, its ray exists in the template inventory, and `r` is that ray after applying `ρ` at `p`'s occurrence. Distinct ports remain distinct even if their resulting rays coincide.

The module proves:

1. `jointlyCorrect_iff_exists_solves`: the witness predicate recovers the original joint-correctness definition.
2. `solves_iff`: each fixed `ρ` solves two undirected-incidence-equivalent diagrams simultaneously or neither.
3. `free_ray_iff`: at each specified port, the exact instantiated ray is the same for both diagrams under fixed `ρ`.
4. `solution_and_residual_profile`: joint solution and residual-view preservation.
5. `finite_generated_residual_profile`: Study 20's certified generation produces a reachable diagram with the same profile as the **fully reindexed** source.

After reindexing, the generated and source diagrams share their occurrence-template inventory, and undirected ray-pair incidence determines exactly which ports remain free.

## Boundaries

These statements do **not** establish a canonical most-general unifier, equality of canonical actualizations, preservation of concrete residual lists under occurrence renaming, indexed execution-witness multiplicities, same-occurrence internal links, or full Eng–Seiller execution adequacy. The solution family is held fixed **on the common reindexed occurrence domain**; a further theorem is needed to transport it to the original occurrence indices.

## Next proof obligations

1. Prove source-to-reindexed free-port and ray-observation transport for the old/new index correspondence.
2. Define occurrence-scoped MGUs for finite link-equation systems and prove their universal factorization property.
3. Establish residual invariance under MGU equivalence, alpha-renaming, port reindexing, and residual ordering.
4. Relate these canonical actualizations to indexed execution witnesses and saturation.
