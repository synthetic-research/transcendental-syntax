# Source-fidelity #30: descent by instance reflection, not raw-star equality

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264 and #258.** `substitutedOccurrence_ray_instance`, removed in #264, is `SourceDualDescent.toSource_subst_fromTerm` (`ScopedReification`) for an occurrence star. `PrincipalOutsideRenaming.lean` and its theorems, removed in #258, are the one-equation case of `ScopedEquation.PrincipalFamilySolution.outside_factor`, `outside_var` and `outside_injective` (`PartialExecutionFragment`).

> **Retired (20 October 2026, #104).** `canonicalTracedRetainedRay_oldTemplate_instance`, named below, no longer exists. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. `PresentedDiagram.InstanceRelabelling` and its conversions, also named below, were retired in #134. See the [ownership blueprint](module-ownership-blueprint.md), §6.

> **Removed (#258).** `PrincipalOutsideRenaming.lean`, ported below, no longer exists. Its `principal_factor`, `principal_var_outside` and `principal_injective_outside` are the one-equation case of `ScopedEquation.PrincipalFamilySolution.outside_factor`, `outside_var` and `outside_injective` in [`PartialExecutionFragment`](../TranscendentalSyntax/PartialExecutionFragment.lean). `untouched_vertex_renamed` also needs that a vertex outside the selected edge's endpoints contributes no variable to its equation (`ScopedTerm.HasVar.of_fromTerm`, same module).

19 October 2026. Primary source: Eng–Seiller 2022, Definitions 2.11 and 2.22–2.25. Separate from the globally deleting update in Eng's thesis §49.33.

## Why PRs #45–#46 were not the endpoint

The strict and template-coherent α-descent theorems in #45–#46 are valid **sufficient** conditions for reusing an occurrence-expanded residual diagram with the original source-template labels. They do not establish that literal source-star equality, nor one common permutation per reused template, is required for a source diagram over `Φ + φ`.

A `DependencyEdge` is established by **existential duality** between *actual source rays*. It does not require the two presentations to carry literally the same fully instantiated term. Reusing a raw-star equality transport was therefore stronger than mathematically necessary.

## New Lean results

`SourceDualDescent.lean` ports issue #30's local scratch argument into the checked library:

- `dual_of_subst`: if `Dual A (subst μ r) (subst ν s)` holds and `r,s` themselves each carry a selected colour, then `Dual A r s` holds. The proof composes the witness with independently even/odd-separated substitutions, handling nested polarity via `opposite_subst`. It proves only this direction.
- `toSource_subst_fromTerm` and `substitutedOccurrence_ray_instance`: a canonical substituted occurrence ray is a substitution instance of the original source-template ray, with a collision-free scoped-to-source variable translation.

`PrincipalOutsideRenaming.lean` ports the second issue #30 scratch proof:

- `principal_var_outside`: every variable not occurring in the selected equation is sent by a mathematical principal unifier to a variable, not an arbitrary term.
- `principal_injective_outside`: this mapping is injective on outside-equation variables, even across distinct diagram occurrences.
- `untouched_vertex_renamed`: these properties apply to every variable of a diagram occurrence outside both selected edge endpoints.

`SourceInstanceDiagramTransport.lean` defines `PresentedDiagram.InstanceRelabelling`: a carrier for *actual indexed rays* at the destination labels, their exact original ray positions, selected-colour evidence, and two endpoint-wise substitutions showing that the old graph-linked rays are instances of the chosen new source rays. Its `toPresentedDiagram` and `toDiagramOver` construct **genuine connected, simple-link source diagrams** using `dual_of_subst`, without assuming equality of stars or source quotients.

`SourceInstancePortBridge.lean` ties this abstract mathematics directly to the canonical residual. The new `paper2022_oldRay_expanded_instance` and `canonicalTracedRetainedRay_oldTemplate_instance` show that each *actual surviving indexed edge endpoint* of #42's canonical occurrence-expanded residual is a source substitution instance of the real old-template ray at the same original edge-side source label and position in literal `Φ+φ`.

## What is NOT established yet

The generic transport theorem is conditional on its **actual destination `IndexedRay`** and position/instance data. The value-instance theorem is not by itself a construction of that entire certificate for all contracted vertices, because:

1. A ray on the newly fused vertex should be taken from the new fused star and retains the selected-edge substitution.
2. A ray on an untouched vertex must be sourced from its preserved old template, not the occurrence-expanded copy. Its value is generally an *unsubstituted* term.
3. The two cases must be assembled at the **correct source label and finite position** in every retained edge, including old loops and parallel edges.
4. Source correctness (`correct2022`) requires a **single common solution of the full new underlying equation family**, not merely that every individual dependency edge is dual.
5. Lemma 2.24 demands a proof of actualised free-ray correspondence, including the particular principal unifier choices and scoped variable transport.
6. Theorem 2.25's stated `|P(δ)|` step count has an independent set-versus-indexed-family multiplicity issue; the 2022 permissive shared-ray fan is not covered by a ray-injective construction.

Consequently this PR neither proves unrestricted source contraction nor disproves the published theorem. It replaces an unjustified equality assumption with a mathematically weaker and source-native **link-level transport principle**, providing precise remaining data for the next construction.

## Immediate next implementation experiment

Construct `Paper2022InstanceRelabelling` for **the exact #42 residual diagram**:

- use the old indexed source ray at `i+1` for every untouched edge end;
- use the indexed fused source ray at `0` for every fused end;
- split by the original endpoint's image under `contractVertex`;
- prove same finite positions as the #42 residual, using its canonical port trace;
- prove selected-colour persistence and per-edge substitution instances;
- obtain real dependency `Dual` links by the generic theorem.

Then prove a *joint* residual equation-family solution and the output/free-port map as separate theorems. Do not mark the full source-fidelity gate done before those results.
