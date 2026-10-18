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

Status: the concrete diagram, BOTH matching orientations and independence under bijective alpha-renaming are Lean-verified in StageTwoResidual.lean. The general graph-theoretic incidence_complete_embedding_is_iso theorem and quotient-level rayInjective_sealed_implies_saturated theorem are also Lean-verified in RayInjectiveSaturation.lean. The missing source-specific instantiation is the proof that our particular diagram satisfies RayInjectiveIncidenceSealed, including arbitrary ambient constellation presentations and extension embeddings. The thesis/source adequacy bridge remains missing. Thus the instance saturation corollary is still a mathematical proof, not a single compiled closed theorem.

## Crucial distinction from the thesis

1. The thesis §49.21 prints free rays using degree in the AMBIENT DEPENDENCY graph, rather than using locally unlinked ports of selected diagram occurrences (see thesis-2023-fusion-audit.md). So the source's exact actualisation/multiplicity must not be equated silently with the proved local [+f,a].
2. The literal §49.52 recurrence prints n > 1 after defining only its n=0,1 base cases; it does not define the second iteration. A searchable copy identified as the 2023 thesis already has this condition, so it is not apparently a new 2026 prose-edit error, but the original 2023 page image has not been independently checked here.
3. The discrepancy between §49.27 total colour erasure and §49.50 positive-g exposure remains unresolved; Gamma2 uses the source's REPORTED first-stage result as a conditional premise.
4. We have not exhaustively enumerated all correct saturated diagram classes of Gamma2 or proved their source-defined multiplicities. Even full saturation of the candidate does not by itself settle the published [a]+[a] claim.

## Next gate

Prove RayInjectiveIncidenceSealed for the concrete StageTwoResidual diagram using the alpha-invariant bidirectional vocabulary certificate and preservation of ray-port identity under source-diagram embeddings. Then resolve source-specific free-ray identity (§49.21), followed by recurrence and exhaustive hyperexecution accounting (§§49.52–49.53).
