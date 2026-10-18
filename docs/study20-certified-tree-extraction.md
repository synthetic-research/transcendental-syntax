# Study 20 — Certified spanning-tree extraction

## Claim and provenance

This file documents the present Lean formalisation of the **tree phase**
of the generative-completeness argument sketched in the original
*Transcendental Syntax Research*, Study 20, §§1–2, using the
occurrence-wise ray-injectivity discipline discussed there with
reference to Eng's thesis §49.16.

The formal theorem does not assert a result about full Eng–Seiller
execution or the complete star-diagram language; it applies to
the explicitly defined `OccurrenceDiagram` and `StructuralStep`
fragment in this repository.

## Main formal result

`CertifiedTreeExtraction.connected_source_has_certified_tree`
assumes an independently supplied finite source diagram `D`
over a catalogue `Φ`, satisfying:

1. `OccurrenceGraph.Connected D` — independent undirected walk
   connectedness, and a nonempty occurrence inventory;
2. `OccurrenceBounds.ValidIndices D` — every selected link refers
   to existing source occurrences;
3. `SpanningExtraction.LocallyCompatible Φ D` — each selected
   link independently admits matching template-address substitutions;
4. `OccurrenceLinearity.RayInjective D` — no source ray position
   belongs to more than one link and links have distinct endpoints.

Lean proves there exist a root source template, a complete original
discovery order, an ordered list of original source ray pairs, and an
actual valid `TreeGeneration.CertifiedTree`. The theorem includes
the equality

```lean
TreeGeneration.realize root branches =
  ReindexedTree.diagram source order chosen
```

where the right-hand side is built independently by reindexing only
the **selected tree edges** from the original diagram.

`CertifiedTreeExtraction.trace_operationally_reachable` further
derives operational reachability from this certified tree by using
the preexisting `TreeGeneration.certified_reachable` theorem.

The result requires **no global joint-unification correctness**
hypothesis. That is intentional: the source graph can be globally
inconsistent even though individual links are structurally compatible.

## Essential verified supporting steps

- `DiscoveryOrder` and `DiscoveryInvariants`: a complete
  duplicate-free discovery order exists for finite connected,
  occurrence-index-valid source graphs.
- `RayDiscovery` and `RayTrace`: each non-root vertex has an
  original linked, locally compatible parent-child ray witness.
- `FiniteReindexing`, `ReindexedRays`, `ReindexedLinks`, and
  `PositionProperties`: a complete discovery order provides
  consistent finite source-template and ray-position reindexing;
  a new child receives the next consecutive index.
- `SourceFreshness` and `TraceLinearity`: source ray-injectivity
  and discovery freshness imply all selected original ray pairs are
  pairwise port-disjoint.
- `ReindexedLinearity` and `ReindexedTree`: those port
  inequalities persist under occurrence reindexing, so the resulting
  tree-only diagram is ray-injective.
- `TreePrefixFreshness.parent_ray_free`: each next reindexed parent
  ray is unused by the already selected tree prefix.
- `TreePrefixUpdate.reindexed_snoc`: appending a new discovery
  pair to the independently defined reindexed tree has precisely
  the operational `extendExternal` shape.
- `CertifiedTreeExtraction.compile_trace`: induction combines
  those two properties with the original source-template compatibility
  witness to construct `CertifiedTree`, not merely a diagram that
  looks like a tree.

The proof does not assume a tree certificate or use an unknown axiom
to construct it.

## Exactly what remains open

**Update (2026-10-18):** The chord-construction obligations
below have since been substantially discharged in
[Study 20 certified chords](study20-certified-chords.md):
`Study20Converse.connected_source_has_spanning_certificate`
constructs `CertifiedChords` for every unselected source link,
under the explicitly stated additional hypothesis that every
source link joins distinct occurrences. The exhaustive source
link classification is verified. The final generated-vs-reindexed
graph equivalence, joint-unifier transport, and indexed execution
interpretation remain open.

**Historical chord-phase research obligations** (retained to show the proof progression):

1. Classify each original source edge as selected tree link
   (allowing source orientation reversal) or an unselected chord.
2. Use original ray-injectivity to prove each remaining chord endpoint
   is free after building the tree, and that sequential chord additions
   preserve this condition.
3. Establish that both chord occurrences are distinct, or explicitly
   extend the operational grammar to handle source self-occurrence
   links. The current grammar forbids such internal links.
4. Prove equivalence between the fully reconstructed diagram and
   the reindexed input, modulo link order and independent orientations.
5. Transfer the source-template inventory and occurrence-local global
   unifier correspondence along the complete reconstruction.
6. Address quantitative execution witnesses separately; link-set
   equivalence is extensional and does not itself preserve a multiset
   of indexed execution witnesses.

The proved tree theorem is therefore a **substantial converse for the
spanning-tree subdiagram**, not yet the unrestricted finite diagram
generative-completeness theorem.

Canonical actualization, general first-order MGU algorithms,
saturation decidability, typed/exponential compiler adequacy,
and observational semantics remain further research obligations.
