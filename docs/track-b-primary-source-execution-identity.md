# Track B1.0 — primary-source audit of execution identity (2020 versus 2022)

**Status:** textual audit plus separately checked Lean ground-counterexamples; this document is not an adequacy proof for unrestricted execution. Related: #30, #62, draft PR #67.

## Precise source anchors

| Source | What is actually stated | Consequence for a formalization |
| --- | --- | --- |
| Eng–Seiller **2020**, [arXiv:2007.16077v1](https://arxiv.org/pdf/2007.16077), Definition **18**, PDF p. 5 (zero-indexed page 4) | A diagram is a finite connected graph with a graph homomorphism **that is ray-injective** at each vertex. | `DiagramRayInjective` is directly grounded in 2020; it is not merely a heuristic restriction invented by this project. |
| Eng–Seiller **2020**, Definition **23**, PDF p. 5 | Saturation is maximality under extension using graph subisomorphisms and the diagram homomorphism. | Relative saturation for the ray-injective source domain matches the broad structure of the published definition, subject to the repository's explicit α- and graph-quotient choices. |
| Eng–Seiller **2020**, Definitions **25, 27**, PDF p. 6 | Correctness requires a nonempty free-ray set and a solvable global unification problem; normalisation is presented by collecting actualisations of correct saturated diagrams. | Do **not** silently transfer 2022's weaker correctness predicate or replace diagram witnesses by output values. |
| Eng–Seiller **2022**, [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465), Definitions **2.3, 2.6** and Notation **2.7**, PDF pp. 9–10 | Stars and constellations are **indexed families**, and membership in an indexed family is explained in terms of the existence of an index with a given value. | Repeated equal values are compatible with the source's basic data model. The printed braces alone are not sufficient to prove extensional-set output identity. |
| Eng–Seiller **2022**, Definition **2.16**, PDF pp. 12–13 | The ray-link graph is simple, with nodes written `(δ(x),j)` (source-template ray index); the *underlying graph* is considered up to renaming its **vertices and edges**. | This is not the same requirement as 2020 ray-injectivity. The printed text licenses graph-vertex/edge reindexing, **not explicitly** source-template-index permutation. |
| Eng–Seiller **2022**, Definitions **2.19, 2.23**, PDF pp. 13, 15 | Saturation uses subgraph extension. Correctness requires a solvable global problem, without the 2020 free-ray condition. | The ambient diagram domain and correctness criterion change between the two papers; an exact count in one theory cannot be transplanted into the other. |
| Eng–Seiller **2022**, Definitions **2.26, 2.27**, PDF p. 17 | Execution is displayed as `{⇓δ | δ ∈ CSatDiags_A(Φ)}`. The following paragraph *explicitly* says that indexed-family constellations allow quantitative counting of identical stars in a normal form. | A natural **source-guided completion** takes correct saturated diagram classes as output-occurrence indices and actualisation as their value map, but the text does not completely define the intended quotient of all diagram/witness presentations. |
| Eng–Seiller **2022**, Definition **5.1**, PDF p. 44 | Orthogonality tests `|Ex_A(Φ₁ ⊎ Φ₂)| < ∞` or `= 1`. | The chosen output-index carrier changes `⊥₁` and potentially `⊥fin`; a support set of distinct star values is inadequate when multiplicity matters. |
| Eng, *An exegesis of transcendental syntax*, thesis §52.3 (see [manuscript](https://hal.science/tel-04179276v2/document) and #30) | The repeated-template example distinguishes two occurrences of an equal result. | Evidence for a multiplicity-preserving output family; not by itself an exhaustive formal definition of the history quotient or 2022 diagram domain. |

## What the current Lean evidence settles

Over the **ground specialization** `[a,+c]+[-c]_1+[-c]_2`:

- The checked `TrackBExactCensus` plus zero-edge obstruction, selected-ray-port and duality lemmas classify *all* connected ray-injective diagrams: saturated classes are exactly the two one-edge witnesses distinguished by source indices 1 and 2. `TrackBExactQualifiedFibre.exact_two_qualified_ground_classes` passed [CI run 39279168770](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39279168770).
- Both one-edge witnesses have an explicit correct2020 representative, principal solution and the same actualised free ground ray `a`; their source-labelled diagram classes are distinct.
- `TrackBTemplateFan` builds a valid **2022-style template-simple** diagram containing both links. Each one-edge witness embeds *properly* in it. The fan is not ray-injective; it does have a global principal solution and a free neutral ray. The wrapper and subsequent template-simple edge-count/saturation lemmas are Lean-verified on the rebased development.
- `TrackBTemplateReindexing` tests the involution swapping the identical *source-template slots*. This permutation preserves the raw constellation, but the established source-labelled diagram quotient does not identify the two witnesses. The source-template permutation regression is included in the CI-verified rebased development.

## Recommended **working** semantics, not a claim of source equivalence

Represent an execution observation as an **indexed family** `(I, value : I → Star)`, where `I` consists of *qualified source diagram classes under a stated diagram domain*. Allow distinct members of `I` to have equal values. Quotient graph-vertex/edge indexing and proved α-renaming, but **do not automatically quotient source-template indices, historical schedules, or equal residual values**.

This is a candidate reconstruction motivated by 2022 Notation 2.7 and the quantitative paragraph after Definition 2.27. It is **not proved equivalent to the general printed `Ex`**.

Specify the diagram domain as a first-class parameter or as separate named theories:

- **2020:** ray-injective, correct with a nonempty free-ray set.
- **2022:** template-simple ray-link graph, correct if the global equation problem is solvable.

Retain both until there is an independently justified comparison theorem. The ray-injective two-class example is therefore **not** a numerical claim about 2022 `Ex`.

## Unresolved research obligations

1. Define an arbitrary-source quotient for the *2022* `TemplateSimpleRayLinks` predicate; prove invariance under diagram isomorphism and α-renaming. Fan maximality and saturation-implies-two-edges are now verified for the selected existential-representative domain, but uniqueness of every two-edge class and exact output census remain to be proved.
2. Prove principal actualisation is invariant (up to the precise output star/scope α-equivalence) under all source diagram isomorphisms and choices of principal solution. The current qualified ground example avoids this general obligation by using existential witnesses.
3. Prove what histories/schedules represent the same *qualified source diagram class*; do not promote chord permutations to a general sequence quotient without a commuting-conversion theorem.
4. Choose the output-index equivalence and test it against the thesis repeated-star example and Definition 5.1 **in genuinely interacting contexts**. The current finite ground fibre separates `⊥₁` counts but is not a full contextual orthogonality adequacy result.

**Primary source references:** [2020 paper](https://arxiv.org/pdf/2007.16077), [2022 paper](https://arxiv.org/pdf/2207.08465). The thesis §52.3 example is cited via the earlier research/audit record where the manuscript was examined; it has not been independently re-extracted in this checkpoint.


## Post-main-rebase theorem checkpoint (2026-10-20)

The focused Lean file [`TrackBTemplateSaturationEdgeCount.lean`](../TranscendentalSyntax/TrackBTemplateSaturationEdgeCount.lean) proves, with no pre-bounded graph catalogue, that every saturated *template-simple* diagram in the selected fixed-ground source class domain has exactly two edges. The common fan is one such saturated diagram. [Successful CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39421656034).

This is a theorem of the explicitly defined **candidate** 2022-style fragment. The original papers do not specify the full output-occurrence quotient or certify that this candidate carrier equals published execution; no claim about `|Ex|` or orthogonality follows solely from the edge count.


## Two independent diagram-domain censuses (2026-10-20)

The exact 2022-style *candidate* template-simple saturated-class theorem is now Lean-verified: `ground_templateSimple_saturated_iff_fan` in `TrackBTemplateExactCensus.lean`, [CI #39423829614](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39423829614). It covers arbitrary connected diagram presentations, independent graph indexings and undirected edge orientations, and proves an actual labelled fan isomorphism. It is not merely a cardinality bound or a finite witness list.

Thus the same ground indexed source has two different *selected* carrier counts: the 2020-style ray-injective fragment counts two one-edge diagram classes; the 2022-style template-simple fragment counts one two-edge fan. This contrast establishes why admissibility and witness identity must both be specified before comparing cardinality-sensitive orthogonality. It does **not** establish the exact semantics of the published `Ex` notation or the intended execution-witness quotient.

## Track B source-index free correspondence and qualified witness comparison (2026-10-20)

**New checked source-literal correspondence.** In the fixed indexed `[a,+c]+[-c]_1+[-c]_2` ground fixture, `TrackBTemplateFreeCorrespondence.lean` explicitly defines the isolated **template-indexed** ray vertices of ES2022 Definition 2.16 / Notation 2.18 and proves a bijection with actual **occurrence-indexed** `FreePort` values for any saturated representative satisfying the selected `TemplateSimpleRayLinks` predicate. The proof derives injectivity of the template projection from the exact labelled fan isomorphism; it does **not** assume all source diagrams have injective source-template vertex labels. [Lean push CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437946706) passed.

**Exact candidate qualification.** `TrackBTemplateQualifiedFibre.lean` verifies that the template-simple ground fragment has one correct saturated class with a principal ground `a` actualisation, and that no injection embeds the complete two-class ray-injective qualified source witness carrier into this singleton. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39437425976) passed.

**Source boundary:** A matched free-index set and correct ground actualisation do not determine whether abstract `Ex` counts classes of diagrams, schedules, input-template automorphism orbits, or some other family. The paper motivates multiplicity but does not settle that output identity policy. In particular this exact **candidate** one-versus-two comparison must not be reported as a proved equality about ES2022 Definition 2.27 or its `⊥_1` observations. The general repeated-template projection remains an explicit open obligation.

## Source-index symmetry is not diagram presentation equivalence (2026-10-20)

Directly checked in the typeset [Eng–Seiller 2022 PDF](https://arxiv.org/pdf/2207.08465), **Definition 2.16 / Notation 2.18 (p. 13)** identifies *diagram graph* renamings and template-indexed ray-graph nodes; **Definition 2.27 (p. 17)** uses correct saturated diagram actualisations and motivates indexed-family output multiplicity. No source-side rule is printed that identifies two input-star occurrences whenever their underlying star values agree. The thesis §52.3 explicitly discusses two equal-valued outputs from distinct production witnesses; its history-quotient convention is still an open audit item.

The Lean module `TrackBSourceIndexOrbit.lean` constructs an additional *hypothetical* quotient of the **same** two-element 2020-style ray-injective qualified source carrier. The negative-slot permutation preserves the source raw inventory and exchanges the two canonical one-edge witnesses' source-vertex labels. The labelled witness identity retains two classes; its extra permutation-orbit quotient has one. The two carriers both have Bool-surjective finite covers, but disagree on the candidate exact-one observation, and both actualise to ground `a`. This is formally distinguished from the earlier **different admissibility domains** (2020 ray-injective vs 2022 template-simple). These theorems are qualified, source-indexed **counterexamples to silently introducing an automorphism quotient**, not a derivation of the author's published `Ex` multiplicity or pole semantics.

**Next obligation:** construct and verify a general source-qualified output-occurrence carrier, including arbitrary repeated-template graphs and contextual transport of whatever history equivalence is selected. A source-index orbit that forgets concrete occurrences cannot be treated as observationally sound without that context-congruence proof.

## Observational descent under source-slot symmetry (20 October 2026)

`TrackBOrbitObserverDescent.lean` establishes the exact abstract condition `FactorsThroughSourceIndexOrbit P ↔ SwapInvariant P` for all Prop-valued observers on the previously **globally classified**, correct, saturated ray-injective ground source-witness carrier. Equal principal ground residual values factor through the additional orbit quotient. A separate test of the actual source-labelled diagram's use of negative source index 1 does not, and no orbit-level function can reproduce it at all witnesses. [Lean CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39441053373) passed.

**Fidelity qualification:** The source-index test reads certified diagram provenance. It has not been encoded as a legal Eng–Seiller external interaction context and therefore does NOT establish failure of any printed contextual or orthogonality theorem. This distinction matters: index-blind contexts may be equivariant even though the orbit loses index-addressed provenance. The printed 2022 definition explicitly renames diagram graph vertices and edges, not input constellation slots. A genuine B1.2 test must specify and prove the permitted external observation context before calling this a contextual counterexample.

## Context extension does not itself establish execution congruence (2026-10-20)

`TrackBSourceContextSwap.lean`, `TrackBContextEquivariance.lean` and `TrackBContextActualisation.lean` are independently checked source-level tests of a **concrete nondeleting star-addition operation** from the ES2022-inspired `Φ+φ` construction. Arbitrary inserted star values are permitted. The negative-source-label swap extends by fixing the new index and swapping the two old equal-valued negative slots at shifted indices.

For every valid connected diagram over that raw context inventory, this operation transports all real source graph homomorphism edges, preserves edge occurrences and occurrence-indexed ray-port incidence, and gives an involution on source vertex labels. The unification equations and both version-relative correctness predicates are preserved, as is principal actualisation at every transported free ray. [Lean proof/CI #39444753279](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39444753279). The quotient-constellation available-port proof explicitly applies `δ.identifies` and raw lookup invariance, so it does not confuse alpha-quotient and raw representatives.

**Unresolved source semantic test:** An arbitrary added star may create new link extensions; hence a previously saturated diagram may no longer be saturated in the larger source. A transported *correct* source diagram is not necessarily an **execution output witness**. We have not proved preservation of maximal source extensions, all correct saturated classes, or their output-occurrence multiplicities, nor classified the legal contexts of ES2022's orthogonality pole. Therefore the earlier index-pinned provenance observer remains a diagram-label test rather than a demonstrated external stellar interaction context. The source-defined `Ex` congruence and contextual `⊥₁` questions remain open.

## Embedding equivalence under a context-fixed source permutation (2026-10-20)

Beyond preserving individual source diagrams and principal actualisations, `TrackBContextExtensionEquivariance.lean` [CI #39445240862](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39445240862) proves `diagramEmbedding_iff_under_involution`: all **actual source-labelled injective diagram embeddings** between a pair of source-preserving raw presentations correspond bijectively in existence after relabelling both by an involution. The fresh-source-star `Φ+φ` variant `source_context_embedding_equivariant` holds for every added star and every pair of displayed diagrams whose raw constellation equals that explicit literal inventory, including diagrams using the newly added star.

This is a genuine source extension relation test, not merely an equality of residual output values. Nevertheless `SourceExtension` at the original quotient level quantifies over arbitrary alpha-equivalent raw presentations and does not yet have a proved well-defined reindexing action; consequently saturated-diagram output multiplicity, published `Ex`, and `⊥₁` contextual congruence remain unproved. No source-index-addressed observer has yet been encoded as a legal stellar testing constellation.

## Source-index automorphism now descends through the complete diagram quotient (2026-10-20)

The former alpha-raw-representative gap is now **Lean-closed**, conditional on the source's selected diagram identity and an involution `π` preserving the alpha-quotiented source inventory. See `TrackBQuotientSourcePermutation.lean`: each raw representative `Γ` is transported to `Γ^π(i)=Γ(π i)`, so no assumption that separately alpha-renamed raw source stars are pointwise equal is needed. The operation descends through `DiagramOverIso` to `SourceDiagram`, is involutive, and preserves and reflects the actual `SourceExtension` relation on **all** quotient classes. [Lean CI #39447369690](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39447369690) passed.

The restriction-relative version is verified for both independently stated source diagram predicates: 2020-style ray-injectivity and 2022-style **literal template-indexed** simple ray links. Both restricted saturation predicates are invariant under source index relabelling on the full alpha-quotient, even under arbitrary one-star nondeleting context insertion. [CI #39447928601](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39447928601) and [CI #39448705877](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39448705877) passed.

`TrackBQuotientOutputEquivariance.lean` additionally transports the complete edge-indexed unification problem, each source-version correctness predicate, principal whole-problem solution, real free-ray witness and its selected principal actualisation term. Its `QualifiedRayInjectiveOutputCarrier` is an **explicit, candidate** 2020-style *source diagram class*-indexed output-producing carrier (requiring ray-injectivity, source-relative saturation, a correct representative, principal solution and free witness). The source-index automorphism induces a bijection on this entire class carrier, including after an arbitrary star context is added: `context_qualifiedRayInjectiveOutput_bijective`. [CI #39449691264](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39449691264) passed.

**Remaining published-semantics boundary:** This source-diagram-class bijection is **not** yet a bijection of the indexed actualisation **occurrences** counted by published Eng–Seiller execution. One correct diagram may have multiple free-ray occurrences; distinct construction histories may represent the same source diagram; the source printout's family/set language does not settle a canonical quotient of histories or freely permit input source-index swaps. The 2022 correct-closed-diagram convention and independent `⊥fin`, `⊥1`, `⊥R` observations are untouched. Keep B1.0 and B1.2 open until output occurrence identity and legal stellar testing contexts are source-qualified.

## Two independent indexing levels in actualisation and execution (2026-10-21)

The original source's [2022 Definition 2.23 and 2.27](https://arxiv.org/pdf/2207.08465) has a mathematically important type distinction: `⇓δ` is one residual **star whose individual rays are indexed by `free(δ)`**; `Ex_A(Φ)` collects these stars over source-qualified correct saturated diagram witnesses. Therefore a "free-ray occurrence index" is **internal to an output star**, and is not automatically a distinct occurrence of that output **star**. This holds whether or not its residual ray value duplicates another ray's value.

`TrackBFreeRayOccurrenceQuotient.lean` now defines the candidate `FreeRayOccurrenceClass` by taking a diagram representative plus a specific free ray port and quotienting only by **true labelled graph isomorphisms transporting that port**; no source index swap, output-value equality, arbitrary historical schedule or free-ray value equivalence is slipped into the quotient. `occurrenceDiagramClass` projects each indexed ray occurrence to its unique containing source-diagram class. The full source-index automorphism acts bijectively on this occurrence quotient, on the previously verified candidate qualified class carrier, and commutes with that diagram projection.

The closedness regression `occurrence_fibre_nonempty_iff_not_closed` proves that a diagram class's ray fibre is inhabited if and only if the diagram is not closed. Together with source `closed_solvable_separates_correctness`, `correct2022_closed_has_empty_ray_fibre` isolates how a correct 2022 closed diagram may still have an **empty internal ray family**. Consequently ray occurrences alone cannot universally index all 2022-correct diagram outputs. This result does not establish saturation of an arbitrary closed diagram, or supply an unverified fixture.

**Remaining exact adequacy questions:** (i) 2022's **source-template-indexed** ray graph versus occurrence-indexed graph for repeated templates (the canonical ground fan already has a separate correspondence theorem, but general sources do not); (ii) equality of complete residual stars under changes of diagram representative and principal solution, since term-wise equality after a chosen permutation is weaker than an equivalence of *whole stars*; (iii) correct saturated diagram-class identity versus historical witness-index identity in the printed `Ex`, including the quantitative same-valued-star motivation. No `⊥_1`, `⊥_{fin}` or external-context congruence conclusion follows without these source contracts.
