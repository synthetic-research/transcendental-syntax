# Shared-ray fusion: source-variant and ray-port identity audit

> **Dated note (18 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `rayInjective_fusion_endpoint_trace`, named below, no longer exists; it follows from `literalFusionPortTrace_iff_safe` and `fusionPortSafe_of_rayInjective` (`ContractionGraph`).

**Checkpoint:** 18 October 2026 · PR #23 · Source-first research. This is a source interpretation and counterexample study, **not** a repair to the 2022 publication or a new definition of stellar execution.

**Additional accessible primary evidence:** Eng's own [2023 PhD defense slides](https://engboris.refl.fr/documents/slides_phd.pdf) (slides labelled 10/21 and 12/21, displayed on PDF pages 55–56 and 69–71) directly illustrate **local fusion of two stars** by solving the selected equation and substituting in the remaining rays, and state **associativity of successful fusion** up to α-equivalence. This is primary author material, but **not the thesis text or a definition of arbitrary shared-ray graph contraction**. The thesis manuscript still cannot be independently opened at the HAL site.

**Additional 2022 context:** [Definition 3.9 and Examples 3.10](https://arxiv.org/pdf/2207.08465) explicitly distinguish ambivalent, replicating, branching and monovalent configurations **at the constellation/dependency-graph level**. Thus shared-ray choices are addressed by the source's wider computational setting. This does **not** prove that any particular shared-ray diagram is admissible or specify how a shared port is consumed by Definition 2.22.

## Exact published statements (and the remaining interpretive question)

1. **Eng–Seiller 2020**, *Stellar Resolution: Multiplicatives*, [arXiv:2007.16077](https://arxiv.org/pdf/2007.16077), **Definition 18** (PDF p. 5, zero-based page 4): diagrams have an **injective** assignment from edges incident at a star occurrence to the ray chosen at that occurrence. Thus two distinct edges cannot consume the same local ray position.
2. **Eng–Seiller 2022**, *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465](https://arxiv.org/pdf/2207.08465), **Definition 2.16** (PDF pp. 12–13, zero-based 11–12): diagrams are nonempty finite connected graph homomorphisms into the constellation dependency multigraph. Their **ray linking graph** must be **simple** (no self-loop or repeated unordered pair). It is *not* stated that every ray has degree at most one.
3. The **indexing ambiguity in the same Definition 2.16:** the text prints `IdRays(δ) := {(δ(x), j) | x ∈ V(Gδ), j ∈ Iδ(x)}`. A literal graph-homomorphism reading indexes the port by the **source-star index** `δ(x)`, not the **diagram occurrence** `x`. When distinct diagram vertices map to the same source-star index, the two readings induce different equality relations on ray ports. The paper also explicitly allows repeated occurrences of source stars (Figures 11 and 13). **We cannot assume the printed formula uniquely determines the intended occurrence semantics.**
4. **Eng–Seiller 2022 Definition 2.22**, PDF p. 15 (zero-based 14), removes each selected ray from the two contracted stars (steps 3–4), then merges the occurrences and reconnects neighbours (step 5). It does **not** specify what to do when a *different* surviving link still uses one of the deleted ports. **Lemma 2.24 and Theorem 2.25** assert fusion/actualisation correspondence in general, but their proofs do not spell out a shared-ray case.
5. **Eng 2023 thesis**, *An Exegesis of Transcendental Syntax*, [HAL tel-04179276](https://hal.science/tel-04179276), **§49.16** is reported in an indexed secondary transcription at [Scribd](https://www.scribd.com/document/766793480/Main) to demand an injective incident-edge assignment and an additional endpoint-ray distinctness condition. **We could not access the full primary thesis PDF due to a site access challenge**; this is a secondary-source report, not independently authenticated source fidelity. Its §49.30 is reported to define fusion of *two stars*, without itself settling fusion of a fan-shaped diagram.

## Two formal ray-port identity interpretations

See `TranscendentalSyntax/DiagramAdmissibility.lean`.

- `SimpleRayLinks` (existing primary model, `Diagrams.lean`) identifies a ray port by **(diagram vertex, ray position)**, preserving separate occurrences of a repeated source template.
- `TemplateSimpleRayLinks` (new, *alternative reading*) identifies a ray port by **(source-constellation star index, ray position)** and imposes the identical graph-simplicity requirement on those ports.
- `templateSimple_implies_occurrenceSimple` is Lean-verified: the literal template-based condition is stronger, not interchangeable. We **do not** silently replace the domain of `PresentedDiagram` or assert the author's intended choice.

## First fan: why the old source-admissibility claim needs qualification

The prior fixture `SaturationExamples.extendedDiagram` has three graph occurrences: one positive occurrence uses a single positive ray in both links, while **both** negative occurrences map to the **same source-star index 1**.

- `extendedDiagram` is admissible by our **occurrence-indexed** `SimpleRayLinks`; its equation problem is solvable.
- `extended_not_template_simple` proves it is **not admissible** under the new **template-indexed** reading: its two edges collapse onto the same unordered pair of source ray indices.
- Therefore our earlier description of this exact fixture as unconditionally `2022`-admissible was **too strong**. Prior theorem statements remain valid *for their explicitly defined Lean carrier*; they do not, without further source analysis, establish complete fidelity of that carrier to Definition 2.16.

## Replacement robust fan: three different constellation indices

The new `SaturationExamples.distinctTemplateFan` uses source-star indices **0, 1, 2** for the three diagram occurrences. Indices 1 and 2 may have identical ray *terms*, but they are distinct **indexed source-star entries**. Its two links are:

- (source index 0, ray 0) to (source index 1, ray 0);
- (source index 0, ray 0) to (source index 2, ray 0).

Thus no unordered link pair is duplicated even under literal template-port indexing, but the same positive diagram-occurrence ray is connected twice.

New formal results in `SaturationExamples.lean`:

- `distinctTemplateFan_template_simple`: simple under template-index reading (hence under occurrence-index reading).
- `distinctTemplateFan_correct2022`: the actual independently occurrence-scoped underlying equations are simultaneously solvable (both have the same nullary underlying symbol).
- `distinctTemplateFan_not_port_safe`: selecting the first edge consumes a ray still used by the second edge.
- `distinctTemplateFan_robust_fusion_obstruction`: combined theorem: **template simplicity, 2022-criterion solvability and failure of literal port-preserving edge residual**.

The word **robust** here means **robust to the two ray-port identities above**, not robust to all alternative fusion/equivalence semantics.

## Exact domain characterization for a literal residual

`FusionPorts.lean` now also proves:

```lean
all_fusionPortSafe_iff_rayInjective :
  (∀ e₀, FusionPortSafe δ e₀) ↔ DiagramRayInjective δ
```

So the condition **every selected edge permits a literal residual retaining all remaining links' original ray endpoints** is exactly occurrence-wise ray injectivity. This does not prove existence of any *full* fused graph even in the ray-injective case; preservation of duality under substitutions, merging indices, loops, graph connectivity, and output identity remain additional obligations.

## Verified algebraic composition without choosing a graph-level fusion rule

The independent `EquationReduction.lean` (formerly `Fusion.lean`) theorem `ScopedEquation.PrincipalFamilySolution.afterFusion` (both Lean CI checks green at `8b9db19b`) proves that a principal unifier of one selected equation, followed by a principal solution of the remaining **substituted indexed equations**, composes to a principal solution of the **whole** source problem.

The `Actualisation.lean` theorem `DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation` (both checks green at `54589975`) proves the corresponding equality of **colour-preserving actualised free-ray terms** under that same sequential versus composed substitution.

These results advance the conditional **equation-level** content of Eng–Seiller 2022 Lemma 2.24/Theorem 2.25. They do not assert the source-contraction relation is total or supply residual star/diagram equality. This division is intentional: it isolates a verified invariant independently of how the publication's shared-ray link case is eventually interpreted.

## Ray-injective non-loop fused-star construction (18 October 2026)

`FusionStar.lean` now defines the **local fused-star family** with all and only the unconsumed indexed rays from the two endpoint stars of a selected edge. The index is a tagged disjoint union, and `fusedStarOriginalPort` retains original **diagram-occurrence** and ray-position identity rather than identifying equal terms.

For a selected edge between *distinct* diagram vertices, `fusionLocalSurvivor_iff_unique_position` proves both surjectivity and uniqueness of the correspondence to an independently defined `FusionLocalSurvivor` predicate (based on the original ray-position bounds and the exclusion of precisely the two consumed indices). The complete coloured ray is evaluated by `fusedStarRay`; its sequential substitution law and its compatibility with the principal-family composition theorem are proved. In the ray-injective subtheory, `rayInjective_fusion_endpoint_trace` supplies the exact port trace for every remaining edge. Both Lean CI builds passed for these results on commit [`026aea77`](https://github.com/synthetic-research/transcendental-syntax/commit/026aea778c58fbf8c9e275c8a2f3ac0d54bb8401).

This is **not yet a graph contraction** and does not establish a `Star σ n` or `DiagramOver` in the source syntax. It is not the full Lemma 2.24 / Theorem 2.25: occurrence-scoped variables still require a justified fresh-name encoding; the remaining links need a graph map; and source-diagram quotient invariance must be proved.

The next graph gate should be split:
- **Non-loop selected edge:** identify its two distinct diagram occurrences, carry remaining edges without changing their selected ray identities, establish connectedness and simplicity/ray-injectivity in the constructed residual.
- **Cycle/chord:** contracting the selected edge can turn an edge connecting its endpoints into a *graph loop* on the merged vertex, even though the two residual ray positions remain distinct. A graph-vertex loop is not automatically an inadmissible self-loop in the **ray-link graph**. Prove this case, rather than deleting such edges.
- **Loop selected for fusion:** the selected edge already joins two positions of one diagram occurrence. Duplicating the original star as if it came from two occurrences is incorrect; treat it as a separate operation.
- **Shared-ray 2022 case:** the port-safe injection fails. No implicit rewiring, duplication, or deletion rule has been authorized by this result.

## Research decision and constraints

**Confirmed:** Source diagram formation and graph-level fusion need to be specified *together*; link simplicity alone does not ensure consumable-resource uniqueness. The robust fan blocks a naive literal contraction over a non-ray-injective but graph-simple and solvable input.

**Not confirmed:** That the 2022 theorem is false, that its authors implicitly required ray injectivity, that 2023 supersedes 2022, or that an alternative link-rewriting rule can be inferred from an unlabeled diagram.

**Next source gate:** Retrieve the *primary* 2023 thesis PDF or another independently authenticated manuscript, inspect §49.16 and §49.30–§49.36 alongside the 2020 and 2022 rules, and explicitly choose whether the research formalises (a) the 2020/thesis ray-injective calculus, (b) 2022 simple ray-link diagrams with a **partial** fusion relation, or (c) some new sourced link-handling convention. Treat them as distinct theories until a comparison theorem is available.

**Merging PR #23 (19 October 2026) did not resolve this.** No new operator should silently invent surviving ray ports, delete other equations, or infer that old finite-model algorithms settle these source questions.
