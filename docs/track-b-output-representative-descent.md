# Track B — representative-level execution-value descent

**20 October 2026 · Source-qualified research certificate · Draft PR #120**

## Statement and proof scope

For the ground constellation `Φ=[a,+c]+[-c]₁+[-c]₂`, the selected **2022-style template-simple** source-diagram domain has a unique globally saturated source diagram class, namely the common two-edge fan (existing `ground_templateSimple_saturated_iff_fan`).

New module [`TrackBRepresentativeActualisation.lean`](../TranscendentalSyntax/TrackBRepresentativeActualisation.lean) removes a remaining dependence on the *canonical representative*. For **every** presented diagram `δ` satisfying `TemplateSimpleGroundSaturated (sourceDiagramOf δ)`:

- `allTemplateRepresentativesCorrect2022`: the complete whole-equation problem is solvable (correctness transfers across the labelled graph-isomorphism quotient).
- `allTemplateRepresentativesOneFreePort`: its free *occurrence* port subtype is nonempty and subsingleton; the proof transports the canonical neutral `a` port along any diagram-isomorphism.
- `allTemplateRepresentativesFreeRayGroundA`: every witnessed free ray has raw source value `a`. This uses the exact ground-source normalization `raw_eq_phi` and the indexed-ray value uniqueness theorem; no chosen alpha representative or source-template occurrence is silently fixed.
- `allTemplateRepresentativesPrincipalGroundA`: **every** principal complete-diagram unifier actualises **every** free-ray witness to `a` in that witness's scoped vertex. This is not just the existence of one friendly MGU.
- `allTemplateRepresentativesGroundOutputCertificate` packages the three assertions over the unrestricted graph size of this fixed source fragment.

The canonical fan has a separately constructed principal solution. The general theorem proves non-vacuous **correctness** at each representative and value invariance for each principal solution; a generic proof constructing a principal solution for *every* correct source diagram representative is not claimed here.

## What the paper actually specifies

[Eng and Seiller 2022, Definition 2.23 (PDF p. 15)](https://arxiv.org/pdf/2207.08465) defines a diagram's actualisation from its free-ray index family and a solution of its whole equation problem.

[Definition 2.27 (PDF p. 17)](https://arxiv.org/pdf/2207.08465) explicitly collects the actualisations of **correct saturated diagrams**. It does **not** introduce sequential fusion *histories* as execution-output indices. Its displayed set comprehension suggests *extensional image* semantics, whereas the next paragraph explicitly describes indexed families and quantitative output multiplicity. No output-occurrence equivalence relation reconciling those two presentations is supplied there.

**Do not silently add a history quotient.** There are at least two candidate observation conventions to compare:

1. **Extensional result support:** identify outcomes when their actualised stars are equal.
2. **Diagram-class-indexed family:** one outcome index per correct saturated source-diagram class, potentially with equal-valued stars at different indices.

For the fixed 2022-style ground **fan** above, both conventions give *one* (ground `a`) once the selected output carrier and its proper quotient are justified; this case **does not discriminate** the two counting conventions. For the *different* 2020-style ray-injective source domain of the same raw input, two qualified source classes have identical output `a`: class-indexed counting gives **two**, while the value support is a singleton. That is the independently Lean-verified Track B source-domain difference, **not** a published cross-edition `Ex` cardinality statement.

## Remaining gates

- Prove a **general** principal-output map on the source-diagram-class quotient, including actualisation up to output-star scope and alpha-equivalence.
- Establish which exact output-occurrence identity, if any, the *published* 2022 `Ex` uses; its set comprehension and multiplicity remark should be quoted as competing evidence, not silently reconciled.
- Find or rule out a **genuine 2022 template-simple source** example with two correct saturated diagram classes yielding equal stars: only such a source example directly distinguishes set support from indexed-family counting under 2022's admissibility.
- Distinguish source-template relabeling symmetries from source-labelled graph isomorphism, separately from arbitrary computation schedules. Those are not already quotiented by the source definitions examined here.

These are research obligations, not established `⊥₁`, `⊥fin`, or `⊥R` assertions. Keep Issue #62 and both relevant draft PRs open.

## Verification

The representative-descent theorem chain first compiled in a larger live Track B head; a concurrent `TrackBSourceIndexOrbit.lean` edit caused that unrelated branch's run to fail. A **separate verified stack** was therefore created on the previously green Track B base. [CI #39440026515](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39440026515) passed before this final correctness/documentation extension. Subsequent documentation-inclusive CI must be checked at the final commit.
