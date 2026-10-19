# Hyperexecution stage two: structural saturation from a sealed frontier

19 October 2026 — source-critical mathematical proof, conditional on a stated diagram fragment. It is NOT a completed formalization of Eng's hyperexecution.

## Established source-inspired premises

The proposed next-stage constellation, conditional on reading §49.52's recurrence as n >= 1 and accepting the reported first-stage result, is:

    Gamma2 = [+g(X)] + [-g(+g(Y)),a] + [-g(Z),+f(Z),a].

The Lean diagram StageTwoResidual.delta uses the first and third templates with one g-link. The previously verified lemmas establish connectedness, ray-injectivity, a principal unifier, 2020/2022-style correctness and exactly two free occurrence ports: +f(Z) and a. Its occurrence-local actualisation is [+f(Z),a].

The source-template ray vocabulary contains +g, -g(+g), -g, +f and a (with duplicate occurrences of a counted separately). The new Lean theorem residual_frontier_bidirectionally_unmatchable checks that neither free-port value can match any current ray value in EITHER orientation of the source-inspired Dual relation. Both orientations matter because Dual is presented with an oriented unification equation.

## The sealed-frontier maximality lemma (mathematical proof)

Proposition. Fix a constellation Psi. Let D and E be nonempty, finite, connected, ray-injective diagrams over Psi. Let i:D -> E be an injective embedding preserving source-template labels, old edge identities and selected ray incidences. If every unused occurrence ray of D is unmatchable, in both edge orientations, with every source-template ray in Psi, then i is a diagram isomorphism.

Proof. If a new edge of E met a vertex in the image of D, ray-injectivity in E and preservation of the old links imply that its incident ray at that old vertex was UNUSED in D. Its other endpoint is a ray of a template in Psi and the edge must carry an admissible dependency match. This contradicts frontier unmatchability. Thus no new edge touches an old vertex. If E had a new vertex, connectedness supplies a path from an old vertex to it, whose first edge leaving the old vertex set is forbidden. Thus all vertices lie in the image. Any edge of E has an endpoint in that image, so all edges lie in the image as well. Both injective index maps are surjective; their label and port preservation makes i an isomorphism. QED.

This is a generalization of the already Lean-verified closed_embedding_is_iso, allowing UNUSED but unmatchable boundary rays rather than requiring zero unused rays.

Corollary (in the stated fragment). The checked StageTwoResidual.delta over Gamma2 is structurally maximal: no proper connected ray-injective labelled-diagram extension exists over the SAME ambient Gamma2, even if unbounded fresh star occurrences are allowed.

Status (19 October 2026): the complete SPECIFIC INSTANCE is now Lean verified, not merely a mathematical argument. In StageTwoResidual.lean, canonical_ambient_ray_exhaustive and any_presentation_ambient_ray_exhaustive classify every legal indexed ambient ray, including arbitrary alpha-equivalent raw representatives. arbitrary_presentation_frontier_unmatchable excludes BOTH orientations against both free-ray shapes. arbitrary_presentation_third_residual_position preserves the actual leftover port identities. new_left_extension_edge_uses_residual_port and new_right_extension_edge_uses_residual_port combine the generic free-port necessity with exactly two possible attachment ports. no_new_left_extension_edge and no_new_right_extension_edge contradict the dependency duality witness of every proposed new edge. candidate_embedding_is_iso proves EVERY admissible extension embedding from our selected diagram is an isomorphism. Finally, candidate_rayInjectiveSaturated descends this to the canonical ray-injective source-diagram quotient using sourceExtension_all_presentations. All these theorems passed Lean CI at code commit 141eb497 (workflow run 39160553324). This proves saturation for the repository's explicit ray-injective fragment over the fixed alpha-quotient of Gamma2, allowing arbitrary finite numbers of source-star occurrences. It is NOT yet a proof of saturation under all literal definitions of Eng's thesis.

## Crucial distinction from the thesis

1. The thesis §49.21 prints free rays using degree in the AMBIENT DEPENDENCY graph, rather than using locally unlinked ports of selected diagram occurrences (see thesis-2023-fusion-audit.md). So the source's exact actualisation/multiplicity must not be equated silently with the proved local [+f,a].
2. The literal §49.52 recurrence prints n > 1 after defining only its n=0,1 base cases; it does not define the second iteration. A searchable copy identified as the 2023 thesis already has this condition, so it is not apparently a new 2026 prose-edit error, but the original 2023 page image has not been independently checked here.
3. The discrepancy between §49.27 total colour erasure and §49.50 positive-g exposure remains unresolved; Gamma2 uses the source's REPORTED first-stage result as a conditional premise.
4. We have not exhaustively enumerated all correct saturated diagram classes of Gamma2 or proved their source-defined multiplicities. Even full saturation of the candidate does not by itself settle the published [a]+[a] claim.

## Source-critical free-ray discrepancy now exposed by this concrete example

Under the thesis's **printed** §49.21 expression, the ambient dependency graph determines the degree-zero template-ray positions, whereas the repository's FreePort predicate counts unused ports only on vertices actually present in a selected diagram.

For this Gamma2, its template-ray positions are:

- Template 0: +g(X), connectable to negative g.
- Template 1: -g(+g(Y)), connectable to positive g; and **neutral a**, unmatchable.
- Template 2: -g(Z), connectable to positive g; **+f(Z)**, unmatchable (no current negative f); and **neutral a**, unmatchable.

Thus the dependency-degree-zero positions of the whole **ambient** Gamma2 appear to be exactly: (template 1, a), (template 2, +f), and (template 2, a). But our checked diagram uses only template occurrences 0 and 2; its unused occurrence ports are only the latter two. The *extra* template-1 a is absent from the diagram.

This is a **mathematical comparison conditional on the literal §49.21 formula**, not a final interpretation of Eng's intended actualisation. Under literal global dependency-degree counting, the source's free-ray multiset is not a function of the diagram incidence structure at all, potentially producing a different arity and multiplicity from the occurrence-local result [+f,a]. That question should be resolved from surrounding prose, examples and any alternative formulations, rather than silently equating them.

## Next gate

The concrete source-inspired ray-injective saturation problem is now CLOSED by a checked theorem. Do not spend further work proving the same maximality statement. Instead:

1. Clarify the exact source §49.21 free-ray object, including whether it is intended to be indexed by diagram occurrences and how it handles unused constellation templates.
2. Define and prove the correspondence (or precise noncorrespondence) between that source notion and the existing occurrence-local actualisation.
3. Reconcile §49.52's missing second-iteration case and the §49.27/§49.50 internal-colour discrepancy before an exact Stage-2 hyperexecution calculation.
4. Only then enumerate correct saturated diagram classes and verify the full output multiplicities. The checked saturated [+f,a] candidate alone is not a refutation of the reported [a]+[a].
