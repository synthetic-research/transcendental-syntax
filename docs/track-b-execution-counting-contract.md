# Track B1.0 — execution-output identity and counting

## October 20 exact qualified source-output contrast — Lean-verified

**New formal result:** the two full, explicitly chosen source-domain
output-fibre carriers disagree in cardinality for the **same** ground
constellation `[a,+c]+[-c]₁+[-c]₂`, although their principal
ground output *value* is identical.

| Chosen source admissibility/saturation policy | Exact qualified, distinct source-diagram classes | Residual ray value |
| --- | ---: | --- |
| 2020-style occurrence ray-injective | **2**: the two distinct one-edge source classes | `a` for both |
| 2022-style source-template ray-link graph simple | **1**: the unique two-edge fan source class | `a` |

**Lean file** [`TrackBTemplateQualifiedFibre.lean`](../TranscendentalSyntax/TrackBTemplateQualifiedFibre.lean), commit [`a2db80fd`](https://github.com/synthetic-research/transcendental-syntax/commit/a2db80fd82a24943e27e72b78cf1b80f957bdfe7), [full GitHub Actions #39437425976](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437425976) **passed**:

1. `fanEveryPrincipalActualisesGroundA` proves **any** principal global unifier of the canonical fan leaves its free neutral ground ray `a` unchanged. `fanEveryPrincipalEveryFreeRayActualisesGroundA` extends this to every actual free-ray lookup witness, using the verified **exactly one** occurrence-free port.
2. `TemplateQualifiedGroundA` defines an **independently specified** candidate source-class-indexed carrier for globally template-simple-saturated, correct2022 diagram classes having a representative with an actual principal whole-equation solution and a free ground-`a` output. The representative/unifier/ray are *existential evidence*, **not** additional output indices.
3. `templateQualifiedGroundA_iff_fan` is an **unbounded iff characterization**: a class satisfies this qualification exactly when it equals the canonical common two-link fan's source class. `TemplateGroundWitness` is nonempty and subsingleton; no exhaustive finite candidate list is supplied.
4. `noInjectiveRayQualifiedToTemplateQualified` proves there is **no injection from the complete two-element ray-injective qualified source-carrier to the complete one-element template-simple qualified source-carrier**. Thus changing the admissibility domain changes source-witness multiplicity even if one keeps the same diagram-class quotient and the same ground output value.

**Published source distinction, verified directly from Eng–Seiller 2022:** [Definition 2.27](https://arxiv.org/pdf/2207.08465) displays `Ex` as a collection of actualisations indexed by correct saturated diagrams using set-comprehension notation, then explicitly motivates indexed normal forms and quantitative multiplicities. [Definition 5.1](https://arxiv.org/pdf/2207.08465) tests `|Ex|=1`. The text does **not** fully formalize equivalence among raw presentations, source-labelled diagram isomorphism classes, histories, and equal-output indices.

**Consequently:** This is a **source-calibrated two-versus-one counting theorem**, **not** an assertion that the published unrestricted 2022 `Ex` has cardinality one or that the 2020 paper's `Ex` has cardinality two. In particular, the published output-occurrence quotient and general principal-output descent through all representatives remain open. The canonical fan's local all-MGU result does not magically establish that general descent. This matches Issue #62's requirement to distinguish the domain from the output index policy.

---

**Status (verified 2026-10-20):** The fixed ground constellation has an exact **two-class** saturated source census in the selected ES2020 ray-injective fragment and an exact **one-class** saturated source census in the separately selected ES2022-style template-simple fragment. `TrackBTemplateExactCensus.lean` proves all template-simple saturated classes are the canonical fan via an explicit labelled graph isomorphism ([Lean CI #39423829614](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39423829614)). This is a candidate-source-domain comparison, **not** an established count for published unrestricted `Ex`. Earlier milestones marked pending below are historical.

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
| ES2020/thesis-inspired `DiagramRayInjective` / `RayInjectiveSaturated` | Disallowed if positive port occupied | **Lean-proved saturation** for both over all α-equivalent source representatives by `candidate_ray_injective_saturated` |

There are **two independent ambiguities** before observable `|Ex|` can be justified: (1) which diagram *admissibility/saturation domain* defines an execution witness; (2) which identity or quotient defines an *output occurrence*. Choosing an indexed family alone cannot repair an under-specified input domain.

### Distinct-template fan (independent second obstruction)

`TrackBTemplateFan.lean` now constructs a three-vertex source diagram whose two links use template-port pairs `(0,1)-(1,0)` and `(0,1)-(2,0)`. These pairs are different, so `fan_template_simple` verifies the literal-style template simple-link predicate. The fan is nevertheless **not ray-injective** (`template_fan_not_ray_injective`) because the one positive *occurrence* port `(vertex 0, position 1)` participates in both links.

The two chosen one-edge diagrams **both embed properly** into this same template-simple fan (`either_candidate_extends_to_template_fan` / `template_fan_not_extension_back`). The fan is correct under the chosen 2022-style equation predicate with an explicit principal **whole-problem** identity solution (`template_fan_correct2022`), and its witness for the neutral free ray actualises to ground `a` (`template_fan_actualises_to_a`). These are checked source-level structural and actualisation facts.

**Not proved:** maximality or uniqueness of that fan among *all* template-simple diagrams, completeness of any source `CSatDiags`, a full output multiset, or quotient-invariance of a newly proposed template-simple saturation domain. In particular, we cannot yet infer either `|Ex|=1` or `|Ex|=2` from these checked facts.

### Ray-injective saturation and genuinely qualified output witnesses

`TrackBRayInjectiveSaturation.lean` proves **both** source-labelled one-edge diagram classes `candidate_ray_injective_saturated` in the restricted 2020/thesis-inspired subtheory. It quantifies over all ray-injective extensions of the quotient diagram class, including arbitrary independently alpha-renamed constellation representatives, rather than using a fixed-raw enumeration.

The proof uses `new_left_edge_forces_free_port` / `new_right_edge_forces_free_port`, then `onlyFree` to force any new incident edge onto the ground neutral `a` position. `unselectable_zero` applies `diagramOver_raw_renaming` and selected-colour invariance; the neutral port cannot participate in any dependency edge. `incidence_complete_embedding_is_iso` then makes every ray-injective extension a labelled isomorphism.

`TrackBGroundObservation.lean` defines the **candidate** source-qualified observation `QualifiedGroundA d`: the source diagram class is ray-injective and relatively saturated, has an existential correct2020 representative, and has an explicit global principal solution plus an occurrence-free ray whose actualisation is the ground neutral `a`. The existential representative avoids an unproved generic descent of principal actualisations through diagram isomorphism.

The Lean theorems `chosen_qualified_ground_a`, `at_least_two_qualified_equal_outputs`, and `qualified_ground_a_not_unique` establish **two distinct source diagram classes satisfying all these properties with equal ground residual**. This is a *lower bound*, refuting exactly-one-witness-class counting on this ground fibre under the named ray-injective carrier. It does **not** establish the total execution cardinality, that no additional classes exist, a full output-multiset pushforward, or the precise witness equivalence intended by the printed source.

### Unbounded graph-shape census (Lean verified)

`TrackBGraphRigidity.lean` proves the graph-theoretic fact: a nonempty connected finite multigraph with at most one incident edge at each vertex has only its chosen edge, and every vertex is one of that edge's endpoints. It does not assume a preselected graph-size bound, and it is independent of stellar semantics.

`TrackBSelectedPort.lean` discharges the **source-specific premise** against *all* source-diagram α-representatives of this ground constellation. Its `selected_ray_position` proves source index `0` has only selectable position `1`, while the two negative source indices have only position `0`. `linked_positions_unique` and `rayInjective_unique_incident` use the source's actual dependency-edge duality judgment and ray-injectivity to prove the graph degree condition. Consequently `nonempty_rayInjective_has_only_one_edge`, `nonempty_rayInjective_edgeCount_one`, and `nonempty_rayInjective_has_only_two_endpoints` show every ray-injective connected diagram **with an edge** has exactly one edge and no additional vertices; `rayInjective_edge_has_distinct_vertices` rules out a one-vertex self-loop in this constellation.

**Verified at commit [`d8dba124`](https://github.com/synthetic-research/transcendental-syntax/commit/d8dba124b700ac40e602b65a6f3b56e5ddcadd76), [Lean CI run 39274173049](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39274173049).**

This eliminates arbitrary large/cyclic/multiedge *ray-injective* source diagrams from the ground test without a finite census supplied by the caller. It does **not** yet decide which source labels can occupy the endpoints of the unique edge, or whether a connected **zero-edge** diagram can be relatively saturated. Hence we still cannot advertise an exact two-class census.

### Ground α-presentation rigidity (Lean verified)

`TrackBGroundSourceNormalization.lean` proves `rename_phi`: independently applying any bijective variable-renaming to each of the three source indices **leaves the entire raw constellation `Φ` unchanged**, including the two distinct negative occurrences. It then derives `raw_eq_phi`: every raw presentation underlying a `DiagramOver (quotientOfRaw Φ) C` is precisely `Φ`. Unlike a general constellation, there is no nontrivial α-representative freedom in this *specific ground fixture*. This result relies on the absence of variables, not on treating source-template permutations as α-renamings.

**Verified by [Lean CI run 39274622857](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39274622857).**

This reduces remaining classification of the one edge's endpoint labels and ray terms to the literal ground star inventory. It does **not** identify the two negative source indices: independent α-renaming cannot permute star occurrence labels, so whether the output counting quotient should identify these two witnesses is still a separate source question.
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

1. **Saturation of the two candidate classes is Lean-proved in the ray-injective fragment.** Next determine whether there are any other qualifying correct saturated source-diagram classes for this finite constellation; prove an exact source-level census if possible. The 2022 simple-link fragments differ; do not transfer saturation silently.
2. Prove the quotient-level actualisation map is well-defined for the specified witness domain, including alternative principal unifiers. Use the existing actualisation-transport results, not a new independent equation calculus.
3. Provide an *independently justified* witness-history-to-source-diagram map and prove at least one non-chord commuting conversion. Reject unjustified root/tree identifications.
4. `QualifiedGroundA` now supplies one explicit candidate witness carrier with a checked non-singleton ground fibre; it is not yet a general output multiset. Prove the corresponding pushforward and intended `⊥₁` and `⊥fin` against actual external contexts, separating full cardinality from this lower bound. The objective-fragment restriction remains; subjective hyperexecution cannot inherit the published confluence result without proof.

## Source references

- Eng–Seiller, [2020](https://arxiv.org/pdf/2007.16077v1), Definitions 25–27.
- Eng–Seiller, [2022](https://arxiv.org/pdf/2207.08465v1), Definitions 2.23, 2.27, 5.1.
- Eng, [thesis v2](https://hal.science/tel-04179276v2/document), §52.3.
- Repository #30 (source-fidelity audit), #12–#13 (history identity and census completeness).

**Evidence standard:** passing Lean compilation certifies the specific declarations, not an adequacy theorem for the printed execution operator. All candidate semantics and source repairs remain explicitly labelled.


## Latest quotient-census evidence

The earlier text above records the historical lower-bound checkpoint. Since then:

- `TrackBEndpointClassification.lean` proves that each ground dependency edge joins source index 0 to source index 1 or 2, in either orientation. [CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39275480912).
- `TrackBZeroEdgeSaturation.lean` proves that all connected zero-edge classes fail relative ray-injective saturation, by proper extension into one of the known one-edge diagrams. [CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39276272123).
- `TrackBExactCensus.lean` gives a source-index- and ray-port-preserving graph isomorphism from each nonempty ray-injective source diagram to one of the two known classes. This covers all graph presentations rather than a size-bounded catalogue. [Checked Lean build and axiom audit](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39277694139).
- `TrackBExactQualifiedFibre.lean` packages those results as an iff for saturated and qualified ground-a classes; its first build revealed an invalid representative-choice API, now replaced with quotient induction. `TrackBFinitePushforward.lean` proposes a bijection from `Bool` to qualified witness classes and a count of two at `a`, zero elsewhere. These last declarations are **not machine-verified until current CI completes**.

The selected ray-injective diagram-class quotient is distinct from source-template port simplicity and from value equality. The source's output occurrence conventions are not fixed by this finite census; in particular, thesis §52.3's double result should not be silently treated as a formal definition of the general schedule or output quotient.


## Source-template permutation: another witness-identity boundary

The ground constellation has three indexed source slots, and slots 1 and 2 hold equal-valued negative stars. The involution `swapNegativeSource` interchanges 1 and 2 while fixing all other indices.

`TrackBTemplateReindexing.lean` tests these propositions: the involution preserves the **entire raw indexed constellation as a function**; its action on source vertex labels and dependency edge labels exchanges the two canonical one-edge diagrams; their negative rays' underlying ground values are identical; nonetheless `chosenDiagram true ≠ chosenDiagram false` in the existing **source-index-preserving** `SourceDiagram` quotient. The new combined regression is awaiting CI. No new quotient is silently introduced.

This produces a sharp policy distinction: counting diagrams modulo graph-vertex/edge reindexing and independent variable α-renaming can preserve two equal-valued outputs, whereas **additionally identifying automorphisms of the indexed constellation** might collapse the two witnesses unless the occurrence indices are retained separately. We have **not** proved an alternative permutation-quotient execution construction or that the published paper permits such reindexing. The thesis's §52.3 double-output example favors retaining repeated source occurrences, but does not by itself formalize a generic output-occurrence quotient.

The source-fidelity audit should therefore explicitly answer:

1. May a diagram isomorphism permute **source-star indices**, or only graph occurrence vertices and edges?
2. If the source constellation is regarded up to index permutation, where are individual interaction witness occurrences retained so the thesis's two equal outputs remain distinct?
3. Is the intended execution count a class of saturated diagrams, an event/history class, or something else? A multiset of residual values alone does not fix its preimage equivalence.

The restriction to the ray-injective domain is independent of this index-permutation choice; the template-simple fan already demonstrates that source-domain selection can change which diagrams are saturated.


## Verified 2026-10-20: the 2022-style fan edge-count gate

The rebased branch preserves the mainline retirement of the occurrence-expanded residual construction (#104). CI initially exposed stale registry/import references; these were removed without changing source semantics. [Rebase check](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39421415002) passed.

`TrackBTemplateSaturationEdgeCount.lean` proves every connected ground diagram with zero or one edge has a proper extension to the checked two-edge fan. Combined with `templateSimple_edgeCount_le_two`, the theorem `ground_templateSimple_saturated_edgeCount_two` establishes **exactly two edges** for any saturated class in our explicitly chosen `TemplateSimpleGroundSaturated` predicate. The fan itself is saturated in that predicate. [Verified Lean run](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39421656034) passed, including the import boundary, strict Lean lint, and axiom audit.

The next gate is an **unbounded source-labelled isomorphism classification of all two-edge template-simple diagrams**, followed by correct output-value/occurrence qualification. Neither this proof nor the earlier ES2020 two-class census determines the published 2022 `Ex` cardinality or its three orthogonality relations. In particular, different admissibility domains and different output-occurrence quotient policies remain separate questions.


## Exact structural source-domain comparison — 2026-10-20

For the fixed indexed ground constellation `Φ=[a,+c]+[-c]_1+[-c]_2`, the Lean theorem `rayInjective_saturated_iff_two_classes` classifies the saturated classes of the ES2020-inspired ray-injective domain as two distinct labelled one-edge diagrams, both with principal free ground output `a`.

For the **different** domain named `TemplateSimpleGroundSaturated`, `ground_templateSimple_saturated_iff_fan` proves that a class is saturated **iff** it equals the canonical two-edge fan class. The source-labelled graph-isomorphism proof uses:

1. `ground_templateSimple_saturated_edgeCount_two` — a saturated diagram has exactly two edges, without a finite graph catalogue.
2. `ground_distinct_edges_distinct_negative_labels` — the edges must connect to different indexed negative source templates.
3. `connected_two_edges_share_endpoint` and `ground_two_edge_positive_coincidence` — connectedness and the different negative labels force a shared positive **occurrence**.
4. `templateFan_embedding_of_ports` and `templateSimple_fan_embedding_is_iso` — a port-preserving graph embedding yields a full labelled undirected diagram isomorphism.

The construction does **not** identify source-template indices 1 and 2, assume ray-injectivity for a template-simple diagram, collapse output witnesses by equal residual value, or quotient execution schedules. The canonical fan has a checked principal solution and a neutral free `a` ray; the exhaustive free-port lemma is tracked in `TrackBTemplateFanFreePort.lean`.

**Boundary:** These are exact carrier-internal structural counts (2 versus 1), not the published `|Ex|` or `⊥fin`/`⊥1`/`⊥R` relations. Equating the chosen class-indexed carrier with the published execution output still requires a source-faithful output-occurrence equivalence and adequacy theorem.

## Exact qualified-fibre and literal free-index gate (20 October 2026)

**Source text:** ES2022 Definition 2.16 defines ray-link graph vertices using source-template ray indices `(δ(x),j)`; Notation 2.18 defines its free rays as *isolated vertices* of that template-indexed graph. Definition 2.27 prints the collection of actualisations of correct saturated diagrams and explicitly motivates the use of indexed families for quantitative repeated outputs. None of these statements uniquely specifies a quotient of derivation histories or input-template automorphisms. See [the primary paper, pp. 13 and 17](https://arxiv.org/pdf/2207.08465).

**New verified Lean witness-carrier result** in `TrackBTemplateQualifiedFibre.lean`: `templateQualifiedGroundA_iff_fan` exactly qualifies all *correct, saturated, principal and ground-a-producing* source diagram classes in the selected 2022-style template-simple fragment. The complete qualified carrier is a singleton. `fanEveryPrincipalEveryFreeRayActualisesGroundA` proves the canonical fan's ground output does not depend on the selected principal solution or free-ray witness. `noInjectiveRayQualifiedToTemplateQualified` formalizes that no injective map carries the complete qualified **two-element** ray-injective 2020-style source carrier into the selected **one-element** template-simple 2022-style source carrier. [Lean CI for this theorem family](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437425976) passed.

**New verified literal-source free-index result** in `TrackBTemplateFreeCorrespondence.lean`: `saturatedGround_vertexLabels_injective` derives injectivity of source labels from an explicit fan isomorphism for every displayed **template-simple** representative of the selected saturated class. `freePort_iff_literalTemplateFree` and `saturatedGround_freeIndex_bijective` then establish a genuine bijection between available occurrence-indexed free-port indices and literal template-indexed isolated ray-graph vertices. This resolves the Notation 2.18 index-carrier discrepancy for **this fixed ground fragment**, not for arbitrary repeated-template diagrams. [Successful push CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437946706), [PR CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437958019), and [post-main merge push CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39438089183).

**Remaining, source-semantic obligations:** prove a quotient-independent source-diagram-to-output-occurrence construction for the selected general calculus; decide whether source-template permutations act on *input equality*, *diagram witness identity*, or only on *presentation*, and prove compatibility of any history quotient with interaction composition. Do not promote this ground 2-versus-1 selected-carrier theorem to equality or inequality for published unrestricted `|Ex_A(Φ)|`, and do not infer any published `⊥_1` orthogonality statement without a correct contextual correspondence theorem.


## B1.0 — Same source domain, two output-index policies (20 October 2026)

**Primary source checked in the typeset 2022 paper:** Definition 2.16 says the **diagram graph** is considered up to renaming its vertices and edges (PDF p. 13); it does **not** explicitly authorize quotienting the *input constellation indices*. Definition 2.27 describes execution using correct saturated diagram actualisations and states that indexed-family constellations enable quantitative counting of repeated equal stars (PDF p. 17). [Eng–Seiller 2022](https://arxiv.org/pdf/2207.08465). These passages support retaining distinct indexed producing witnesses but do not specify a complete history-equivalence or source-index-automorphism quotient.

**New Lean regression:** `TrackBSourceIndexOrbit.lean` compares two identity policies on the **same complete 2020-style ray-injective** ground qualified witness carrier `QualifiedGroundWitness` for `Φ=[a,+c]+[-c]₁+[-c]₂`:

| Index policy | Carrier | Exact-one candidate observation | Finite? | Ground residual |
| --- | --- | --- | --- | --- |
| Preserve source-index-labelled `SourceDiagram` witness occurrences | Bijection `Bool ≃ QualifiedGroundWitness` (two) | **False** | Yes, Bool-surjective | Both `a` |
| Additionally identify the swap of equal-valued source slots 1 and 2 | `SourceIndexOrbit`, the explicit quotient by `SourceIndexOrbitRel` (one) | **True** | Yes, Bool-surjective | Still `a` |

`swapNegativeSource_preserves_phi` and `swapNegativeSource_carries_vertex_labels` give the fixture-level inventory and label correspondence. The new `negativeSourceSwap_inventory_and_canonical_vertex_labels` packages these facts, and `swapQualifiedWitness_canonical` defines the induced flip **on the complete checked ground witness fibre**. `swapQualifiedWitness_no_fixed_point` proves the two original occurrences differ; `sourceIndexOrbit_singleton` proves the extra quotient has one class; `sourceIndexOrbitProjection_not_injective` shows the projection loses original output provenance; `qualified_index_policies_disagree_on_exactly_one` exhibits the change of the exactly-one observation. `both_index_policies_bool_covered` proves that finite-output observation stays true for both carriers. The `qualifiedGroundValue_eq_a` theorem verifies that both original witnesses share the same residual value.

**Contract boundary:** `SourceIndexOrbit` is a **hypothetical extra quotient**, not the printed `Ex` and not a claim that Eng–Seiller identifies source-template occurrences. The action is explicitly constructed on the two canonical ground witnesses, not proved as a functorial arbitrary-source reindexing. The result separates **witness identity** from **diagram admissibility**: unlike our preceding 2-versus-1 source-domain comparison, this experiment holds the admissibility rule fixed.

This fixed-input, fixed-domain counterexample demonstrates that **no representation which keeps only the residual star value or the extra source-index orbit can reconstruct the original two output occurrences by an injective mapping**. It does **not** settle whether a history quotient is compositional, or whether the actual 2022 `Ex` counts either of these carriers. Therefore no published `⊥₁`, `⊥fin`, or `⊥R` theorem follows from these candidate observations.


## The first observer-factorization theorem — 20 October 2026

**Checked Lean result:** `TrackBOrbitObserverDescent.lean` proves a necessary-and-sufficient criterion for a source-grounded predicate on **the complete qualified ground witness carrier** to descend through the hypothetical negative-source-swap orbit quotient:

`factorThroughOrbit_iff_swapInvariant : FactorsThroughSourceIndexOrbit P ↔ SwapInvariant P`.

The descent theorem uses a literal quotient lift with `propext`, and the reverse direction follows from the orbit quotient's equation `[w]=[swap(w)]`. The proof never assumes that published execution adopts this quotient.

**Two fully instantiated observers:**

- `ResidualValueObserver t` asks whether the checked principal ground residual equals a fixed external term `t` (in the fixture's common `Fin 2` scope). `residualValueObserver_factors` proves that **every** such test descends. This is because all qualified witnesses actually produce the same residual `a`, not because their occurrences were already identical.
- `UsesNegativeSourceIndexOne` asks whether the source-vertex label map of the **canonical diagram representative justified by the global exact census** includes the original source-star index 1. `canonicalTrue_uses_negativeSourceOne` and `canonicalFalse_not_uses_negativeSourceOne` inspect concrete certified graph maps. `sourceIndexOne_observer_not_factorable` proves the proposed orbit quotient cannot support the original index-addressed provenance test.

[Lean build / strict lint / source boundary / axiom audit / planted-`sorry` CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39441053373) passed. This is a **source-labelled, finite, indexed observer-factorization theorem** and an explicit loss-of-provenance counterexample under one additional quotient policy.

**Critical limitation:** The index-addressed observer is *not* claimed to be realizable as an allowed ES2022 testing constellation. Such a context realization requires defining source-context embedding, port permissions, disjointness, interaction and the resulting output-carrier transport, then proving the observer can actually be implemented by that context. A provenance distinction is not by itself a refutation of contextual congruence for index-blind or equivariant stellar contexts. In fact, the positive half of the theorem shows exactly why all swap-invariant observers cannot distinguish the two classes after quotienting.

**Next gate:** define the external testing language and whether contexts are allowed to fix a source-star identity. Prove an actual context simulation for the source-index observer if possible, or prove an equivariant congruence theorem for disjoint/index-blind contexts. Until then #58 B1.2 (true observational adequacy) remains OPEN.

## Source-defined one-star contextual extension and equivariance (20 October 2026)

**Verified Lean modules:** `TrackBSourceContextSwap.lean`, `TrackBContextEquivariance.lean`, `TrackBContextActualisation.lean`; [full source CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39444753279) passed on all three root-imported modules.

A source-defined **nondeleting** `Φ + φ` update adds a star at fresh slot 0 and shifts each original star index `i` to `i+1` (`sourceIndicesWithFusedStar`). For the repeated-negative ground input `Φ=[a,+c]+[-c]₁+[-c]₂`, `swapUnderContext` fixes the new context index 0 and exchanges old negative indices 1/2 at their shifted positions. `swapUnderContext_preserves_raw` proves the resulting source inventory is invariant for **every** adjoined raw star, without a no-new-matches assumption.

**Full diagram transport:** `IndexedRay.adjoinContext`, `DependencyEdge.adjoinContext`, `GraphHomomorphism.adjoinContext` and `PresentedDiagram.adjoinContext` construct real connected and simple source diagram presentations in the enlarged inventory. The reindexing machinery then works on **every** connected and occurrence-simple source presentation over that inventory, including presentations that use the new star: `PresentedDiagram.relabelAtPreservedSource` transports its entire dependency graph, `reindexedDiagram_same_incidence` preserves each actual ray-link port, and `reindexContextDiagram_twice_vertex` proves involutivity of every source vertex label.

**Source-calculus observations:** `DiagramOver.relabelAtPreservedSource` carries the alpha-quotiented source presentation. `relabelAtPreservedSource_underlyingEquation` proves every edge-labelled unification equation is identical. `relabelAtPreservedSource_correct2020_iff` and `...correct2022_iff` transport their two **different** correctness definitions. `relabelAtPreservedSource_portAvailable_iff` proves quotient-level availability from the raw lookup invariant, instead of assuming the two to be definitionally identical. A principal whole-diagram solution and any real free-ray witness transport, and `relabelAtPreservedSource_actualiseAt` shows the **selected principal actualisation term remains exactly unchanged**. The context-specialized `context_star_correct2022_equivariant` explicitly requires the diagram's raw representative to equal the displayed context inventory; an arbitrary alpha-equivalent raw representative need not obey the same unrenamed source-index permutation.

**Strict limitation (B1.2 still open):** Nondeleting source *inventory* extension and diagram reindexing are real source constructions, but they do **not** ensure old diagrams remain saturated after adding a context star, nor prove equivariance of the entire set/indexed family of **correct saturated diagrams**. No paper-defined external testing context or full execution output quotient has been specified/identified. Therefore this is a **structural + equation + correctness + per-witness principal actualisation equivariance theorem**, not a proof of published `Ex` contextual congruence, `⊥fin`, `⊥1`, or `⊥R`.

**Next theorem gate:** prove saturation is preserved by the induced bijection of all valid diagrams under this involutive source-index symmetry, including its effect on `SourceExtension` and the exact choice of ray-injective/template-simple admissibility. Then descend a properly source-qualified **entire** principal actualisation family through that action, under explicit context/disjointness hypotheses. The unresolved possibility of an index-addressed test as an *admissible stellar context* must stay distinct from the already-checked provenance observer.

## Structural extension equivariance within the literal context source (20 October 2026)

The additional Lean module `TrackBContextExtensionEquivariance.lean` proves that if an involution `π` preserves the raw source inventories of `δ` and `ε`, then the existence of an *actual injective source-labelled subgraph embedding* is equivalent before and after simultaneous index relabelling:

`diagramEmbedding_iff_under_involution : Nonempty (DiagramEmbedding δ ε) ↔ Nonempty (DiagramEmbedding (relabel δ π) (relabel ε π))`.

The forward construction `DiagramEmbedding.relabelAtPreservedSource` preserves vertex and edge injection functions and each undirected ray-link incidence; the reverse uses `π ∘ π = id` to recover the exact original source-star labels. The theorem is unbounded in vertex/edge counts, includes arbitrary repeated diagram occurrences, and does not require either embedding to be an isomorphism.

`source_context_embedding_equivariant` instantiates this theorem for **any raw star** adjoined at context index 0 in the source-defined nondeleting `Φ+φ` inventory, **provided both diagram representatives have exactly that raw inventory**. [Lean CI #39445240862](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39445240862) passed with strict lint/import/bridge/axiom gates.

**What still needs proof:** the original global `SourceExtension` preorder quantifies over diagrams over a common *alpha-quotiented constellation*, allowing raw presentations that need not be pointwise fixed by the chosen raw-index swap. To transfer *structural saturation* from the representative-level embedding equivalence, first prove a well-defined source-index action through all allowed raw/alpha representatives and compatibility with the explicitly chosen admissibility predicate. Only then can complete correct-saturated execution-output witnesses and their multiplicities be transported. The pointwise `correct2020`/`correct2022` and principal-actualisation equivariance theorems alone do not establish this quotient descent.

**Interpretation:** this is positive structural evidence that purely value-preserving source-index symmetries may be compatible with *index-blind* context construction; it is not a source-defined universal stellar contextual congruence theorem. Conversely, the earlier source-index-labelled provenance observer can still distinguish the presentations. The legal observation language for Eng–Seiller orthogonality remains to be fixed at the source level.

## Full quotient-level source-index action and source-qualified output carrier (2026-10-20)

This checkpoint closes the **previously outstanding alpha-representative / extension quotient transport**, with four root-imported Lean modules:

- `TrackBQuotientSourcePermutation.lean`: for an involution `π` fixing the **alpha-quotient** source `Ψ`, define the reindexed raw representative `Γ^π(i)=Γ(π i)`. The construction reindexes real indexed rays, dependency edges and graph homomorphisms while retaining the finite diagram-graph occurrence indices. `sourceDiagramPermute` descends through **all** alpha-equivalent raw representatives and source-labelled diagram isomorphisms. `sourceDiagramPermute_involutive`, `sourceExtension_permute_iff`, and `structurallySaturated_permute_iff` prove involutivity, global quotient-level embedding equivalence, and preservation of unrestricted structural maximality. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39447369690) passed.
- `TrackBRestrictedSaturationPermutation.lean`: `restrictedSaturation_permute_iff` proves admissibility-relative maximality preservation for **any** source-diagram class predicate invariant under the permutation. `rayInjective_permute_iff` and `rayInjectiveSaturated_permute_iff` establish the **2020-style ray-injective** restricted result for the complete class quotient. `context_rayInjective_saturation_equivariant` specializes it to every added raw star. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39447928601) passed.
- `TrackBTemplateSaturationPermutation.lean`: the source-index involution induces an **injective mapping of template ray ports** `(sourceStarIndex,rayPosition)`, rather than only occurrence ports. `templateSimple_permute_iff`, `templateSimpleSourceClass_permute_iff`, and `templateSimpleRestrictedSaturated_permute_iff` preserve the selected **2022-style literal template-simple** admissibility and saturation domains on the entire class quotient. `context_templateSimple_saturation_equivariant` specializes to all added stars. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39448705877) passed.
- `TrackBQuotientOutputEquivariance.lean`: `permuteRaw_underlyingEquation`, `permuteRaw_correct2020_iff`, `permuteRaw_correct2022_iff`, and `permuteRaw_actualiseAt` preserve every edge unification equation, both source-version relative correctness predicates and every **selected** principal whole-diagram free-ray actualisation when raw representatives themselves are permuted. `HasPrincipalCorrectFreeRepresentative` is an explicitly **candidate** nonclosed 2020 output-producing class predicate. `QualifiedRayInjectiveOutputClass` combines it with ray-injectivity and relative saturation. `qualifiedRayInjectiveOutputPermute_bijective` gives a genuine bijection of the **complete class-indexed qualified candidate carrier**, and `context_qualifiedRayInjectiveOutput_bijective` holds for any adjoined source star, including output-producing diagrams that use that context. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39449691264) passed.

**Precise source claim:** The above are actual Lean theorems about the repository's explicitly declared source-diagram-class identity and two separately chosen admissibility domains. They establish that the additional **source-index automorphism** preserves admissibility, saturation, correctness and principal residual values, and induces a bijection on **qualified source-diagram classes** for the 2020 candidate contract. They do not prove that the source's printed `Ex` counts those classes rather than individual free-ray actualisations, indexed histories, arbitrary principal representatives, or another source-specific output-occurrence family. Under the 2022 definition, correct closed diagrams may contribute differently from 2020, so the 2020 candidate's free-ray requirement must not be imported as a 2022 theorem. The source-index provenance observation already shown not to descend through orbit quotient is also not yet realized as an admissible stellar external testing constellation.

**Next source-adequacy gate:** prove a compositional correspondence between the **entire indexed output occurrence family** specified by published `Ex` and a precisely chosen carrier, distinguishing diagram class identity, free-ray occurrence and histories. Only then test the paper's `⊥fin`, `⊥1`, `⊥R` contextual observations and Theorems 5.20–5.21 under their actual disjointness restrictions. Neither this candidate bijection nor value-level invariance settles those poles.

## Two-level execution-index experiment: output-star classes versus internal free-ray occurrences (2026-10-21)

**Source boundary:** Eng–Seiller 2022 Definitions 2.23 and 2.27 distinguish (a) **actualisation of a correct diagram**, producing a residual *star* indexed by its free rays, and (b) **execution**, collecting actualisations across correct saturated diagrams. Consequently a single diagram can have several free rays without thereby contributing several independent **output stars**; a 2022-correct closed diagram has no free-ray entries, yet still has a valid correctness judgment if its unification problem is solvable. The paper's combined `Ex` output multiplicity convention, treatment of alternative schedules and output α-identity remain separate source-qualification obligations.

**New root-imported Lean module:** `TrackBFreeRayOccurrenceQuotient.lean`, the occurrence-level counterpart of the class-level action in `TrackBQuotientOutputEquivariance.lean`. It constructs:

1. `FreeRayOccurrencePresentation`: a real source diagram representative plus its actual free `RayPort`.
2. `freeRayOccurrenceRel` and `FreeRayOccurrenceClass`: **actual isomorphism quotient** in which a labelled undirected `DiagramOverIso` must also map the distinguished ray port, so neither equal ray terms nor graph schedules are silently identified.
3. `occurrenceDiagramClass`: a well-defined projection to the **containing** `SourceDiagram` class, preserving the distinction of **output-star index** from internal **ray index**.
4. `freeRayOccurrencePermute_involutive`, `freeRayOccurrencePermute_bijective`, and `occurrenceDiagramClass_permute`: source-index automorphism acts on all occurrence classes, across arbitrary alpha-equivalent raw representatives and diagram graph isomorphisms; the action is a bijection and commutes with the output-diagram-class projection.
5. `QualifiedRayOccurrenceCarrier` and `qualifiedRayOccurrencePermute_bijective`: for the **candidate** 2020 ray-injective correct/saturated/principal class-indexed output carrier, every actual free-ray occurrence is transported bijectively and its containing class remains qualified.
6. `occurrence_fibre_nonempty_iff_not_closed`: the indexed free-ray quotient fibre over any source-diagram class is nonempty **iff** the source diagram is not closed; `correct2022_closed_has_empty_ray_fibre` records the 2022 correctness/closedness distinction. This last theorem is conditional on a given closed solvable diagram and does not invent a concrete new closed fixture or assume saturation.

**Interpretation:** We now have an explicit, compositional *two-level candidate index* `output diagram class ← free-ray occurrence class` and a quotient-defined symmetry acting compatibly on both levels. This eliminates the earlier ambiguity between counting residual stars and counting their internal rays **inside our model**, while leaving the published execution operator's ultimate output-star occurrence quotient unproved. The literal 2022 ray graph uses **source-template-indexed** ports; our `FreeRayOccurrenceClass` instead uses **diagram occurrence** ports. The ground fixture's unique qualified template-simple fan has a separate bijection between these notions, but no such identification is claimed for unrestricted repeated-template sources.

**Next source/experimental gate:** use the source's exact `CSatDiags_A(Φ)` and `⇓δ` conventions to decide whether output indices are (diagram isomorphism classes), (diagram classes plus an output-star family witness), or (a justified history quotient). Then verify actualisation of the **whole residual star** under diagram isomorphisms and principal-solution change, not only individual free-ray terms. Finally test quantitatively distinct identical stars under legitimate context/pole operations rather than quotienting by source automorphism automatically.
