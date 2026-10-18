# Diagram definitions: source-selection audit (2020 / 2022 / thesis)

Status: **two mathematically different admissibility conditions**;
the final published-source selection is not settled.
Do not infer that a more recent document is automatically the intended
or uniquely correct calculus.

## Independently verified primary statements

1. **Eng–Seiller, 2020, _Stellar Resolution: Multiplicatives_,
   arXiv:2007.16077v1, Definition 18, PDF p. 5.**
   A diagram is a connected graph with a graph homomorphism to the
   constellation's unification graph that is **ray injective**:
   for each diagram vertex the map from its incident edges to the
   selected rays of that star is injective.
   Notation 19 identifies free rays by **diagram vertex and ray**, not
   merely by the label of an underlying source star.
   Primary source: https://arxiv.org/pdf/2007.16077

2. **Eng–Seiller, 2022, _Multiplicative Linear Logic from a
   Resolution-Based Tile System_, arXiv:2207.08465v1,
   Definition 2.16, PDF pp. 12–13.**
   A diagram is a homomorphism from a nonempty finite connected
   multigraph into the dependency multigraph and must have a
   **simple ray-link graph**: no ray-link loops or repeated unordered
   links. This does *not* impose a one-incident-edge-per-ray bound.
   Example 2.17 depicts repeated occurrences of a source star.
   Definition 2.19 defines structural extension/maximality.
   Primary source: https://arxiv.org/pdf/2207.08465

The 2020 and 2022 predicates are **not equivalent**. On the
occurrence-aware reading of ray ports used by our Lean model, a
two-edge fan can satisfy simplicity while using one ray twice.
That is a mathematical separation, not evidence that the broader
admissibility choice is scientifically preferable.

## Thesis follow-up: status of verification

The user-referenced later source is Boris Eng's 2023 doctoral thesis,
_An Exegesis of Transcendental Syntax_:
https://theses.hal.science/tel-04179276
Author's thesis page:
https://engboris.refl.fr/work/phd-thesis/

The preceding research conversation reported that thesis §49.16 uses
injective incident-ray assignments. We have **not yet independently
reproduced the exact text of this definition in the present audit**:
the primary HAL manuscript endpoint denied automated retrieval.
An author-revised March 2026 thesis edition says the revisions are
prose-only, but that does not replace checking its mathematical
definition and neighboring rules. Do not label a quotation of §49.16
or the complete thesis calculus as independently verified until read.

Research implication (hypothesis, not an established historical fact):
the ray-injective convention is a serious candidate for the main
source-calculus track. The 2022 simple-ray-link calculus remains a
legitimate **separately named** source variant. Avoid describing the
2022 wording as an erratum, superseded definition, or authorial mistake
without direct authorial evidence.

## Formal Lean separation

- \`SourceStellarDiagrams.SimpleRayLinks\` and \`PresentedDiagram\`:
  the permissive 2022-style ambient calculus.
- \`SourceStellarRayInjective.DiagramRayInjective\`: per-**diagram-vertex**
  ray-port usage is an injective assignment from incident edge identities.
- \`SourceStellarRayInjective.SourceDiagram.rayInjective\`:
  quotient-independent predicate, invariant under vertex/edge
  isomorphisms, edge reversals and the chosen bijective alpha
  presentation convention.
- \`RayInjectiveDiagram\`: explicit restricted subtheory of source classes.
  Its \`RayInjectiveExtension\` and \`RayInjectiveSaturated\` are relative to
  **ray-injective** extensions, not to extensions in the permissive ambient
  diagram class.
- \`SourceStellarSaturationExamples.base_ray_injective\` and
  \`extended_not_ray_injective\` prove that the previously verified
  \`closed_but_not_saturated\` counterexample **lies outside the restricted
  theory**. The separate saturation theorem below establishes the
  contrast rigorously.

## Verified closedness-to-saturation theorem for the restricted theory

Source module: \`SourceStellarRayInjectiveSaturation.lean\`.
Both pinned Lean CI checks passed for commit \`47407eed\`.

Theorem \`rayInjective_closed_implies_saturated\`:
for **every** ray-injective diagram class \`d\` over a fixed
alpha-quotiented constellation and selected colour set,
\`d.val.closed → RayInjectiveSaturated d\`.

This is proved, not postulated. The stronger structural theorem
\`closed_embedding_is_iso\` shows that any injective source-labelled
embedding of a closed presentation into a ray-injective target
presentation is in fact a labelled undirected graph isomorphism.
The proof first establishes that no new target edge can touch an
existing available ray port, because that port is already occupied
and the target is ray-injective. The target's **connectedness**
propagates this restriction to all vertices; hence the vertex and edge
embedding maps are surjective.

The conclusion is deliberately domain-relative:
- \`DiagramClosed\` is the same quotient-invariant absence of free rays
  defined in the independent source-style graph calculus.
- \`RayInjectiveSaturated\` quantifies over the **restricted** domain
  of ray-injective diagrams, not over every permissive 2022 diagram.
- The proof assumes nonempty finite connected domain graphs and
  label-preserving injective graph extension. Changing extension
  semantics may invalidate the theorem.
- The converse (saturated ⇒ closed) is **not established** and can fail
  if available free rays have no compatible partner in a constellation.
- This theorem establishes internal mathematical consistency of the
  chosen subtheory; it does **not** prove its full equivalence to
  Eng–Seiller (2020), the 2023 thesis, or either source's execution.

A concrete regression is also being added to
\`SourceStellarSaturationExamples\`: the same base diagram is
saturated under ray-injective extension although it was shown
non-saturated under the permissive simple-link extension.

## Open scientific gates

1. Retrieve and independently inspect the thesis's actual diagram,
   free-ray, saturation, fusion and execution definitions, not just
   the predicate 'ray injective'. Compare its treatment of graph loops,
   parallel edges, repeated star occurrences and variable scopes to 2020.
2. Check published positive *and negative* examples in both source
   variants. A diagram may satisfy admissibility while differing in
   correctness or saturation; preserve those distinctions.
3. Establish the appropriate relation between the permissive and
   restricted **execution** semantics. A shared syntax or unification
   algorithm does not prove this relation.
4. **Resolved internally for the current ray-injective subtheory:**
   \`rayInjective_closed_implies_saturated\` and
   \`closed_embedding_is_iso\` are Lean-verified. Remaining question:
   calibrate all hypotheses against the thesis's original diagram
   identity and extension semantics.
5. Clarify the alpha-renaming convention and the identity of repeated
   source-star occurrences before implementing quotient-level
   fusion and actualisation.
6. Only then select the primary calculus for Synthetic's long-range
   investigation of contextual equivalence, interaction-based logical
   reconstruction, and mathematical representation.

**No conclusion about Synthetic's ultimate mathematical representation
follows merely from preferring one of these historical formulations.**
