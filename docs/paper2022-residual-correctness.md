# Study 49 — Residual correctness after direct 2022 instance descent

> **Retired (20 October 2026, #104).** `CanonicalResidualCorrectness`, `objectiveCanonicalResidual_correct2022` and `paper2022InstanceRelabelling_coherentValue`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 · parent: merged PR #48 · source-fidelity tracking: issue #30.

## Mathematical question

Merged #48 built a genuinely connected, occurrence-simple source diagram over the **nondeleting 2022** `Φ+φ`, in the explicitly ray-injective, objective/prefix-only subfragment with a selected mathematical principal equation unifier. The diagram's valid `Dual` links do **not** by themselves guarantee Definition 2.23's correctness: that requires ONE common substitution solving **ALL** occurrence-scoped underlying equations.

This study separates two necessary bridges, neither relying on equality of untouched source raw stars or coherent source-template-level α-permutations.

## Results

### 1. Actual residual ray injectivity

`ContractionRayInjectivity.lean` proves `contractEdge_rayInjective`: the exact resulting `DiagramOver` of #48 has an injective map from its indexed **(edge, side)** incidence identities into its new diagram-occurrence ray ports. The proof first establishes that `PresentedDiagram.InstanceRelabelling` preserves those ports, then uses the canonical source position decoder and original ray injection. This is stronger than simple-ray-link admissibility and handles selected self-loops, new loops from parallel edges and repeated source templates. It does *not* prove the distinct, literal `TemplateSimpleRayLinks` reading of Definition 2.16.

### 2. Common solution of the occurrence-expanded residual

`CanonicalResidualCorrectness.lean` proves `objectiveCanonicalResidual_correct2022` for #42's *occurrence-expanded* canonical contraction. It derives one continuation Nat-variable unifier for every surviving edge from `principalContraction_reifiedRemainder_solvable`, which already follows from original global `correct2022` and principal fusion. Injecting every Nat-variable term into the same residual occurrence scope gives one legitimate scoped substitution satisfying all the new equations. This is a genuine correctness proof rather than an assertion of `Dual` on each edge.

### 3. Generic transport of a single solution

`CoherentInstanceCorrectness.lean` proves `PresentedDiagram.InstanceRelabelling.correct2022_of_coherent`. It requires that the original diagram be `correct2022`, and that there be a **single source term substitution for each new graph vertex** accounting for all the actual instantiated endpoint values at that vertex. Composing these vertexwise substitutions with the original common scoped equation solution produces one solution of the target family. The proof works with arbitrary nested colours because it explicitly evaluates `Term.underlying` after substitution.

This coherence hypothesis is **mathematically stronger** than the mere existence of possibly unrelated instance functions for every edge end. That distinction is necessary, not a software restriction.

### 4. Concrete vertexwise source-instance policy

`ContractionCorrectness.lean` defines `paper2022VertexInstance` for the **exact** source diagram constructed in #48: identity substitution at the fused vertex; the selected principal unifier, source-reified in the original occurrence scope, at each untouched vertex. `paper2022InstanceRelabelling_coherentValue` compares the actual, possibly classically chosen source `IndexedRay` at every residual edge end with the uniquely determined ray of the same source star and finite position. There is no need to prove equality of arbitrary existentially chosen substitution *functions*, only equality of their action on every actually used source ray.

Combining this with #42's common solution and the generic transport gives `contractEdge_correct2022` for the literal nondeleting paper-style `Φ+φ` source under the stated input premises.

## Source-fidelity boundaries

- The result is for the **ray-injective, objective/prefix-only fragment**, not all permissive 2022 diagrams whose simple ray-link graph permits reuse of a consumed port.
- Existence of a selected mathematical principal unifier is still supplied, not algorithmically derived for arbitrary signatures.
- New `correct2022` alone does **not** establish a principal solution of the new problem or the actualisation identity in source Lemma 2.24.
- Occurrence-indexed `SimpleRayLinks` and literal template-indexed `TemplateSimpleRayLinks` remain distinct source-version judgments.
- Literal §49.33 thesis global deletion, §49.21 ambient-global free rays, set cardinality `|P(δ)|` versus indexed edge count, and the full 2022 Theorem 2.25 are still open.
- No inference from existence of a correct residual diagram to all correct saturated diagram classes, to output multiplicities, or to hyperexecution is made.

**Compiler status:** The theorems must be considered verified only after the final complete Lean build succeeds on this branch. Green CI on earlier lemmas does not certify the complete `contractEdge_correct2022` until its importing module builds.
