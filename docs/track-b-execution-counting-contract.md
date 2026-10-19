# Track B1.0 — execution-output identity and counting (first checkpoint)

**Status:** source-qualified hypothesis and Lean calibration fixture in \`TrackBWitnessMultiplicity.lean\`. This is *not* a complete semantics of \`Ex\`.

**Tracking:** #58 Gate B1.0, #62; supporting #12–#13. Source ambiguities remain tracked in #30.

## The source problem

1. **ES2020 Definition 27** writes normalisation by collecting actualisations of saturated diagrams in set notation. Its Definition 25 makes correctness and free-ray identity diagram-sensitive.
2. **ES2022 Definitions 2.23 and 2.27** again collect actualisations using set-builder notation, but immediately motivate constellations as *indexed families*, specifically to permit quantitative normal-form counting. **Definition 5.1** uses \`|Ex|\` to define both finite-output and exactly-one-output orthogonality.
3. **Eng thesis §52.3** explicitly contrasts a single result \`[X]\` with two separate occurrences \`[X]+[X]\`; its example uses \`[X,+c(X)]+[-c(X)]+[-c(X)]\`.

The text establishes an intention to retain multiplicity, but the printed set comprehension does not on its own specify the output-occurrence index or the exact quotient of diagram presentations and derivation schedules. A mathematical distinction exists between a multiset semantics and a *choice of which witnesses to count*.

## Four different equivalence relations

Let \`H\` denote raw interaction histories, \`D\` the source-level diagram presentations, and \`R\` the residual stars (all within a stated objective/ray-injective fragment).

- **Presentation equivalence** on \`D\`: independent α-renaming and labelled, unoriented graph isomorphism, preserving **source-template labels** and ray ports. The repository already defines this quotient as \`SourceDiagram\`.
- **Schedule equivalence** on \`H\`: commuting independent contractions or extensions that construct the same *source-labelled* diagram. The repository's \`FiniteModel/WitnessSchedule.lean\` handles chord permutations only. This is not yet a complete quotient.
- **Residual equivalence** on \`R\`: equal principal actualisations up to the justified scope/α equivalence (not necessarily syntactic equality). The source core has witnessed actualisation and transport results, but no generic canonical output-value quotient proven for unrestricted stellar execution.
- **Output-occurrence equivalence:** the *chosen counting carrier*. It must specify whether all histories, diagram classes, or residual values count once. This is not determined by merely knowing that two residual values coincide.

A plausible **candidate** carrier is the set of *correct saturated source-diagram classes*, each bearing an actualised star; equal-valued classes give separate output indices. This is close to the source's “all correct saturated diagrams” construction, but proving adequacy requires checking saturation, α/witness invariance, and completeness, not just asserting them.

## Distinguishing calibration

The Lean fixture is the *ground specialization* of the thesis example:

\`\`\`
source 0: [a, +c]
source 1: [-c]
source 2: [-c]   -- a distinct source index, same star value
\`\`\`

The first proposed diagram connects source 0 to source 1; the second connects source 0 to source 2.

The Lean proof obligations are:

- Each is a genuine source-style connected diagram, and ray-injective in the selected fragment.
- Each is correct by a displayed principal solution, and has exactly one free port: the neutral \`a\`.
- The two *diagram classes* differ because labelled graph isomorphism must preserve their source indices.
- Their actualised residual **values** coincide with the same ground \`a\`.
- A *chosen* two-element witness catalogue therefore has two distinct classes, but its value support is a singleton.

This is not an artificial list of abstract tokens: the entries are independently constructed and proven source-style diagram presentations. Nonetheless the family is **selected**, not proven to enumerate all \`CSatDiags\`.

## Saturation gate: three nonidentical diagram domains

The Lean-checked ground candidates are **not** known complete stellar executions. They are in fact **not saturated** in the repository's occurrence-indexed permissive `SimpleRayLinks` domain: `TrackBPermissiveObstruction.not_permissively_saturated` uses the existing theorem `not_structurallySaturated_of_edge`. The explicit `duplicateNegative` construction supplies a proper source-labelled extension that passes the permissive domain's validity checks and *fails* ray injectivity.

**Source-fidelity correction.** Issue #30 and `RayLinkInterpretations.lean` show that printed ES2022 Definition 2.16 defines indexed rays as pairs `(δ(x),j)` of **template source index** and ray position. The existing `SimpleRayLinks` uses pairs `(x,j)` of **diagram occurrence** and ray position. Thus the permissive obstruction is a theorem about the *selected occurrence-indexed* translation, **not** an unconditional theorem about the literal template-indexed source. In particular, reusing the same template pair at a fresh vertex would violate `TemplateSimpleRayLinks`, even while satisfying `SimpleRayLinks`.

| Formal / source domain | Same template pair via fresh occurrence? | Status for two selected one-edge diagrams |
| --- | --- | --- |
| Occurrence-indexed `SimpleRayLinks` and `StructurallySaturated` | Allowed | **Lean-refuted saturation** for both; proper extension exists |
| Literal-style `TemplateSimpleRayLinks` (`RayLinkInterpretations`) | Disallowed | **Lean-refuted maximality of each one-edge candidate in the fixed-raw template-simple domain:** both properly embed in a common correct two-edge **distinct-template** fan |
| ES2020/thesis-inspired `DiagramRayInjective` / `RayInjectiveSaturated` | Disallowed if positive port occupied | Each diagram is ray-injective; saturation not yet proved |

There are **two independent ambiguities** before observable `|Ex|` can be justified: (1) which diagram *admissibility/saturation domain* defines an execution witness; (2) which identity or quotient defines an *output occurrence*. Choosing an indexed family alone cannot repair an under-specified input domain.

### Distinct-template fan (independent second obstruction)

`TrackBTemplateFan.lean` now constructs a three-vertex source diagram whose two links use template-port pairs `(0,1)-(1,0)` and `(0,1)-(2,0)`. These pairs are different, so `fan_template_simple` verifies the literal-style template simple-link predicate. The fan is nevertheless **not ray-injective** (`template_fan_not_ray_injective`) because the one positive *occurrence* port `(vertex 0, position 1)` participates in both links.

The two chosen one-edge diagrams **both embed properly** into this same template-simple fan (`either_candidate_extends_to_template_fan` / `template_fan_not_extension_back`). The fan is correct under the chosen 2022-style equation predicate with an explicit principal **whole-problem** identity solution (`template_fan_correct2022`), and its witness for the neutral free ray actualises to ground `a` (`template_fan_actualises_to_a`). These are checked source-level structural and actualisation facts.

**Not proved:** maximality or uniqueness of that fan among *all* template-simple diagrams, completeness of any source `CSatDiags`, a full output multiset, or quotient-invariance of a newly proposed template-simple saturation domain. In particular, we cannot yet infer either `|Ex|=1` or `|Ex|=2` from these checked facts.

## How observations change

For a hypothetical execution whose complete qualifying witness catalogue is exactly those two source-diagram classes:

| Counting contract | Cardinality | \`⊥₁\` |
|---|---:|---|
| Set of residual values | 1 | true |
| One output occurrence per source-diagram class | 2 | false |
| Multiset obtained by pushing forward the latter family | 2, with coefficient 2 on \`a\` | false |

The last two agree *when* the multiset is explicitly obtained by pushing forward the same witness carrier. A multiset alone does not tell us which unquotiented histories count.

For this **finite** calibration all three contracts satisfy \`⊥fin\`. A valid \`⊥fin\` separator would need a different example with infinitely many eligible witness classes but only finitely many distinct residual values (or another actual cardinality difference). No such unrestricted source-level separator is claimed here.

## Next obligations

1. Prove structural saturation of each displayed source-diagram class **in the exact ray-injective fragment** and determine if there are any other qualifying source-diagram classes for this specific finite constellation. The literal ES2022 simple-link fragment is less restrictive; do not transfer saturation silently.
2. Prove the quotient-level actualisation map is well-defined for the specified witness domain, including alternative principal unifiers. Use the existing actualisation-transport results, not a new independent equation calculus.
3. Provide an *independently justified* witness-history-to-source-diagram map and prove at least one non-chord commuting conversion. Reject unjustified root/tree identifications.
4. Only then formalise the chosen output carrier, the multiset pushforward, and \`⊥₁\` and \`⊥fin\` against real external contexts. The chosen fragment for B0/B1 must be objective; subjective hyperexecution is not covered by published partial-pre-execution/confluence results.

## Source references

- Eng–Seiller, [2020](https://arxiv.org/pdf/2007.16077v1), Definitions 25–27.
- Eng–Seiller, [2022](https://arxiv.org/pdf/2207.08465v1), Definitions 2.23, 2.27, 5.1.
- Eng, [thesis v2](https://hal.science/tel-04179276v2/document), §52.3.
- Repository #30 (source-fidelity audit), #12–#13 (history identity and census completeness).

**Evidence standard:** passing Lean compilation certifies the specific declarations, not an adequacy theorem for the printed execution operator. All candidate semantics and source repairs remain explicitly labelled.
