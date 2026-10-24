# Diagram definitions: source-selection audit (2020 / 2022 / thesis)

> **Dated note (18 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

> **Repository layout (18 October 2026):** The primary mathematical modules are directly under `TranscendentalSyntax/`, with concise conceptual filenames (such as `Syntax.lean`, `Diagrams.lean`, and `UnderlyingEquations.lean`). `FiniteModel/` is provisional earlier research, not a permanent peer calculus. The reorganization also corrected dependency direction and consolidated related proofs; existing Lean declaration names, theorem statements and the `TranscendentalSyntax.SourceStellar` namespace are preserved. See [module audit](module-architecture-audit.md).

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

**Important port identity qualification:** 2022 Definition 2.16 prints ray-link vertices as `(δ(x), j)`, which may identify two separate graph occurrences when they reuse the same source-star index. The original two-edge fan in `SaturationExamples` is *occurrence-simple* but **not template-simple**; it must not be described as unconditionally source-admissible. New `RayLinkInterpretations.lean` defines `TemplateSimpleRayLinks` and proves it implies occurrence simplicity. A separate, three-source-index `distinctTemplateFan` satisfies **both** simple-link conditions while reusing one positive ray and having solvable equations, so the literal port-consumption obstruction survives this correction. See the [ray-link interpretation audit](fusion-ray-link-identity.md).

The 2020 and 2022 predicates are **not equivalent**. On the
occurrence-aware reading of ray ports used by our Lean model, a
new distinct-template two-edge fan satisfies both template- and occurrence-indexed simplicity while using one ray twice; the original repeated-template fan satisfies only occurrence-indexed simplicity.
That is a mathematical separation, not evidence that the broader
admissibility choice is scientifically preferable.

## Thesis follow-up: status of verification

The user-referenced later source is Boris Eng's 2023 doctoral thesis,
_An Exegesis of Transcendental Syntax_:
https://theses.hal.science/tel-04179276
Author's thesis page:
https://engboris.refl.fr/work/phd-thesis/

The preceding research conversation reported that thesis §49.16 uses
injective incident-ray assignments. When this audit was written, the
primary HAL manuscript endpoint denied automated retrieval. The typeset
v2 PDF (`tel-04179276v2`) was later examined directly for §§49.10–49.38,
confirming per-vertex edge-to-ray injections in §49.16; see the
[primary-PDF audit](thesis-2023-fusion-audit.md). The rest of the thesis
calculus has not been independently verified.

Research implication (hypothesis, not an established historical fact):
the ray-injective convention is a serious candidate for the main
source-calculus track. The 2022 simple-ray-link calculus remains a
legitimate **separately named** source variant. Avoid describing the
2022 wording as an erratum, superseded definition, or authorial mistake
without direct authorial evidence.

## Further differences that matter for execution

The diagram rule is **not the only source-version difference**:

- **2020 Definition 10** describes stars as *nonempty* finite multisets; **2022 Definition 2.3** uses finite indexed families of rays (which may be empty). Our general source-style `Star` admits zero rays.
- **2020 Definition 8** uses ordinary terms and head-polarised rays; **2022 Definition 2.2** permits colours nested within arbitrary terms. The current source layer models the larger 2022 term grammar, not a proof of equivalence to the 2020 grammar.
- **2020 Definition 25** demands both a nonempty free-ray set and solvability of the underlying problem for correctness. **2022 Definition 2.23** defines correctness by solvability of the underlying problem alone. Thus even for a fixed graph the two published source versions can disagree about *correctness*, not just diagram formation.
- **2020 Definition 22 / 2022 Definition 2.21** both construct an equation family from link endpoints, with variables renamed per *diagram vertex* rather than per source-template index. The Lean `UnderlyingEquations` representation uses variables of the form `(vertex, localName)` so separate copies cannot collide. `DiagramOver.equationsSolvable` is an independently stated existential substitution relation; it is not the previous finite solver.
- `DiagramOver.correct2020` and `correct2022` name the distinct predicates. The concrete regression `base_correct2022_not_correct2020` exhibits a closed connected diagram whose one uncoloured equation is solvable: it is correct by the 2022 definition and *not* by the 2020 definition (subject to the explicitly selected larger 2022 term/diagram carrier). Do **not** claim this by itself establishes the full 2020/2022 execution discrepancy.

These points must be settled *before* transporting fusion/actualisation results between versions. A theorem about unification on the common fragment cannot decide which correct diagrams contribute to execution.

### Thesis endpoint condition still requiring a faithful encoding

An [indexed transcription of Eng's 2023 thesis §49.16](https://www.scribd.com/document/766793480/Main) explicitly lists not only an injective per-vertex incident-edge-to-ray map `δ_v` but also a condition distinguishing rays chosen at opposite ends of an edge. It further mentions the lost port-membership information when the dependency graph has an internal self-link (Figure 49.4). We have **not established that our current `GraphHomomorphism`, `DiagramRayInjective`, and `SimpleRayLinks` collectively implement every one of those thesis requirements**. The indexed transcription was secondary access; §49.16 has since been checked against the primary v2 PDF (see the [primary-PDF audit](thesis-2023-fusion-audit.md)). Do not silently add an endpoint predicate whose identity convention is unverified.

## Formal Lean separation

- `SimpleRayLinks` (in `Diagrams.lean`) and `PresentedDiagram`:
  the permissive 2022-style ambient calculus.
- `DiagramRayInjective` (in `RayInjectivity.lean`): per-**diagram-vertex**
  ray-port usage is an injective assignment from incident edge identities.
- `SourceDiagram.rayInjective` (in `RayInjectivity.lean`):
  quotient-independent predicate, invariant under vertex/edge
  isomorphisms, edge reversals and the chosen bijective alpha
  presentation convention.
- `RayInjectiveDiagram`: explicit restricted subtheory of source classes.
  Its `RayInjectiveExtension` and `RayInjectiveSaturated` are relative to
  **ray-injective** extensions, not to extensions in the permissive ambient
  diagram class.
- `SaturationExamples.base_ray_injective` and
  `extended_not_ray_injective` prove that the previously verified
  `closed_but_not_saturated` counterexample **lies outside the restricted
  theory**. The separate saturation theorem below establishes the
  contrast rigorously.
- `not_structurallySaturated_of_edge` (in `PermissiveSaturation.lean`)
  proves that in the permissive occurrence-indexed carrier no diagram with
  an edge is `StructurallySaturated`; `closed_but_not_saturated` is one
  instance of this general fact.

## Verified closedness-to-saturation theorem for the restricted theory

Source module: `RayInjectiveSaturation.lean`.
Both pinned Lean CI checks passed for commit `47407eed`.

Theorem `rayInjective_closed_implies_saturated`:
for **every** ray-injective diagram class `d` over a fixed
alpha-quotiented constellation and selected colour set,
`d.val.closed → RayInjectiveSaturated d`.

This is proved, not postulated. The stronger structural theorem
`closed_embedding_is_iso` shows that any injective source-labelled
embedding of a closed presentation into a ray-injective target
presentation is in fact a labelled undirected graph isomorphism.
The proof first establishes that no new target edge can touch an
existing available ray port, because that port is already occupied
and the target is ray-injective. The target's **connectedness**
propagates this restriction to all vertices; hence the vertex and edge
embedding maps are surjective.

The conclusion is deliberately domain-relative:
- `DiagramClosed` is the same quotient-invariant absence of free rays
  defined in the independent source-style graph calculus.
- `RayInjectiveSaturated` quantifies over the **restricted** domain
  of ray-injective diagrams, not over every permissive 2022 diagram.
- The proof assumes nonempty finite connected domain graphs and
  label-preserving injective graph extension. Changing extension
  semantics may invalidate the theorem.
- The converse (saturated ⇒ closed) is **not established** and can fail
  if available free rays have no compatible partner in a constellation.
- This theorem establishes internal mathematical consistency of the
  chosen subtheory; it does **not** prove its full equivalence to
  Eng–Seiller (2020), the 2023 thesis, or either source's execution.

A separate theorem `SaturationExamples.base_saturated_in_ray_injective_theory` applies the general proof to the same base diagram previously shown non-saturated in the permissive simple-link variant. The test is part of the pinned Lean CI build.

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
   `rayInjective_closed_implies_saturated` and
   `closed_embedding_is_iso` are Lean-verified. Remaining question:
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
