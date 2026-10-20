# Track D — Portwise alpha summaries and distinguishing contexts (Issue #64)

> **October 20 integration checkpoint:** Track D is now consolidated on `main` at `f44b6529` (PR #69 branch head initially `9454104b`); both Lean fixtures live in `Calibration/`, and `docs/module-roles.tsv` registers them as source-calibration modules. Earlier verification claims below refer to their original branch commits. The general exhaustion and source-existence non-factorization theorems are Lean-verified on the integrated head, with full CI passed at `141b369b` ([run 39413579089](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39413579089)). The original 73-commit development is retained at `backup/track-d-before-main-rebase-20261020`.


**Research gate:** #58 B1.2/D. **Evidence classification:** candidate interface falsification by source-level equation reasoning, with the accompanying Lean theorem; **not** yet a stellar-execution/orthogonality counterexample.

## October 20 direct literal free-index comparison — source gate narrowed

**Primary-source point:** ES2022 [Definition 2.16](https://arxiv.org/pdf/2207.08465) writes the ray-linking graph on the ray indices `(δ(x),j)` identifying a *source-star template* and ray position; [Notation 2.18](https://arxiv.org/pdf/2207.08465) defines `free(δ)` as isolated vertices of that ray-link graph. This is **not automatically equivalent** to occurrence-indexed `FreePort` (diagram vertex, ray position) when a source template occurs repeatedly. The companion [ES2022 primary-source audit](https://github.com/synthetic-research/transcendental-syntax/blob/main/docs/eng-seiller-2022-primary-source-audit.md) also documents this ambiguity independently, and Track B #62's repeated-template cases remain relevant.

**Direct Lean reconstruction** in `Calibration/ContextualDiagramTest.lean`:

- `LiteralTemplateFreeIndex share ε t` expresses exactly the *template-indexed graph-isolation criterion* over source edge-template endpoint pairs, with ray availability witnessed by some source occurrence. This is an explicit restricted source reconstruction—not a claim to have defined the published output `Ex`.
- `literalTemplateFreeIffOccurrenceFree` proves, for **every** diagram with injective occurrence-to-template ray-port projection, that a template index `t` is literally isolated iff there exists a genuinely unused occurrence ray at `t`. This is a substantive conditional bridge; it is false without the injectivity premise. `saturatedLiteralTemplateFreeIffOccurrenceFree` instantiates it **universally** for the already classified Track D saturated p/q diagrams. [Lean CI #39424143155](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39424143155) passed.
- `saturatedLiteralTemplateFreeIndexUnique` proves that **every** saturated representative has exactly **one literal template-indexed free ray**—not merely one occurrence-free ray. [Lean CI #39424229562](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39424229562) passed.
- `LiteralTemplateOutputClass` is an independently defined *candidate* source-class carrier whose qualification requires a correct globally saturated class, a principal whole-diagram solution and a literal **template-isolated** ray index rather than `FreeRayWitness`. The theorem `literalTemplateOutputIffQualifiedGroundC` constructs actual free occurrence witnesses from this graph-isolated index and proves that the **qualified source diagram classes coincide** with `TemplateQualifiedGroundCClass`. Accordingly `independentLiteralTemplateOutputExactlyOne` and `sharedLiteralTemplateOutputEmpty` yield **one versus zero** source-quotient classes for the two contexts. [Lean CI #39424381906](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39424381906) passed.

**What is now settled for the fixture:** admissible template-simple diagram census, source-global saturation, joint correctness, arbitrary principal solutions, raw alpha/diagram-isomorphism representatives, free-ray occurrence cardinality, **literal 2022 template-free-index cardinality and equivalence to the occurrence-free qualification**, and the common actualised neutral result `c`. All are universal over the chosen fixed contextual source constellation, not a finite list of manually supplied diagrams.

**What remains strictly open:** identifying the indexed family of actualised stars in the published [Definition 2.27](https://arxiv.org/pdf/2207.08465) with a quotient of our source-class-indexed candidate `Ex`; in particular, whether different derivation histories count as different occurrences and how repeated equal-valued output stars are indexed. The 2022 paper uses set-comprehension notation together with commentary favouring indexed families for quantitative counting. The Track B #62 convention cannot be silently chosen here. Thus the exact one/zero **candidate** census must not be advertised as an unqualified theorem about paper-level `⊥₁`, `⊥fin` or `⊥R`.

## October 20 execution-index and principal-output fidelity checkpoint

**The source anchor is precise.** Eng–Seiller 2022 [Definition 2.23](https://arxiv.org/pdf/2207.08465) takes the free-ray inventory of a correct diagram and actualises it under a solution of the *whole* diagram equation problem. [Definition 2.27](https://arxiv.org/pdf/2207.08465) collects these actualisations for all correct saturated diagrams, and explicitly describes indexed-family normal forms as supporting counts of repeated equal stars. [Definition 5.1](https://arxiv.org/pdf/2207.08465) then tests `|Ex|`; it does not separately lay out every quotient on the output-index carrier. The repository already has general conditional transport for source graph isomorphisms and alpha-renaming in [`ActualisationInvariance.lean`](../TranscendentalSyntax/ActualisationInvariance.lean), but a generic quotient by all principal-output choices is not established.

**New theorem chain for the *specific* p/q contextual fixture:**

1. [`everyIndependentPrincipalEveryFreeRayActualisesC`](https://github.com/synthetic-research/transcendental-syntax/commit/83e787b77284b1613f1b36712ec89eb402bdfaec) — [full CI 39421775567](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39421775567): **every** principal solution of the canonical independent diagram, for **every** concrete free-ray witness, actualises to the same exact ground-neutral `c`. The canonical free-port subtype is a singleton; no choice of raw lookup witness generates an extra output index.
2. [`saturatedTemplateSourceVertexLabelsInjective` and `saturatedTemplatePortProjectionInjective`](https://github.com/synthetic-research/transcendental-syntax/commit/d6ed887666a0dfd458668ddec99c105888e08939) — [full CI 39422126336](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39422126336): **every** representative of a template-simple saturated source class in this fixture has injective source-template labels on its graph vertices, and the mapping `(vertex, ray position) → (source-template, ray position)` is injective on all ports. In this saturated fragment, unlike Track B's repeated-template example, the literal template-ray indexing cannot conflate two different occurrences.
3. [`saturatedTemplateEveryFreeRayValueIsC` and `saturatedTemplateEveryPrincipalActualisesC`](https://github.com/synthetic-research/transcendental-syntax/commit/bf828b2f52d787244a92d2ee2d72a8368857002b) — [full CI 39422435705](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39422435705): the *same* ground `c` result holds for **all raw representatives** of every saturated template-simple diagram class, with graph-vertex/edge reindexings, edge orientation and bijective per-template alpha-renamings. The source-level result is independent of *every* principal-substitution choice; no general output-star quotient theorem is assumed.
4. [`saturatedTemplateFreePortIndexUnique`](https://github.com/synthetic-research/transcendental-syntax/commit/8d67a7e4a6e0daa4a61fc2a8a440d66bb1e21e72) — [full CI 39422587397](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39422587397): every such representative has **exactly one free occurrence-port index**, carried bijectively by the source diagram isomorphism to the canonical centre's c port.

**Bundled certificate:** `completeContextualTemplateExecutionCertificate` states all these obligations together with the exact source-quotient class census: independent ambient, one correct saturated class with a one-ray `[c]` principal output in every presentation; shared ambient, no correct saturated class. **Lean-verified** at commit [`4115e00f`](https://github.com/synthetic-research/transcendental-syntax/commit/4115e00f60b4fd87658008eca01d2ae9114ce6ea), with the [full CI 39422901942](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39422901942) successfully completed (build, lint, bridge, source/import and axiom audits, planted-`sorry` self-test).

**Remaining source correspondence, not another finite search:** The proof establishes a full *selected source-calibrated candidate* for 2022 execution on this **fixed** constellation. We still have **not** established a formal equality of that candidate indexed family with the *published* unrestricted `Ex` object, because its output-occurrence quotient is not a formal Lean definition here. A published `⊥₁` assertion would require fixing or proving that index correspondence. Track B #62/#67 is still essential for the unrestricted case where multiple source occurrences/diagrams yield identical values. Also, no claim is made here about `⊥fin` or `⊥R` contextual equivalence.

## October 20 final gate: universal 2022-style template-simple source classification

**Source-checked, no finite candidate enumeration.** For the fixed p/q contextual ambient, the following declarations in [`Calibration/ContextualDiagramTest.lean`](../Calibration/ContextualDiagramTest.lean) are Lean-verified with full build, lint, import boundary and axiom audit:

- [`contextualTemplateSimpleImpliesRayInjective`](https://github.com/synthetic-research/transcendental-syntax/commit/56d7041ad35d4765f68d4a0d7e1a763403748c02), [CI 39419995123](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39419995123): **every** valid connected template-simple diagram of this *specific* constellation is occurrence-wise ray-injective. The proof transports arbitrary dependency links via the canonical source-label / p-or-q port map. `TemplateSimpleRayLinks` forces injection on their two possible unordered template-port pairs; hence no occurrence port can be used twice. This is emphatically **not** a theorem for arbitrary stellar constellations.
- [`canonicalContextualTemplateSimpleSaturated`, `allContextualTemplateSaturatedClassesAreCanonical`, `contextualTemplateSaturatedIffCanonical`](https://github.com/synthetic-research/transcendental-syntax/commit/3318655829c2c0e08b81d2e7f76e4c2046180649), [CI 39420208632](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39420208632): using the **explicit existential representative** predicate `ContextualTemplateSimpleClass`, which demands template-simple incidence of an actual raw representative, every globally saturated source diagram class in the template-simple fragment is **exactly** the canonical fully linked two-edge class. The canonical class itself is globally saturated against all admitted extensions. This is a quotient-level, unbounded theorem.
- [`independentTemplateSimpleHasCorrectSaturatedClass`, `sharedTemplateSimpleHasNoCorrectSaturatedClass`](https://github.com/synthetic-research/transcendental-syntax/commit/3318655829c2c0e08b81d2e7f76e4c2046180649): the template-simple fragment has a correct saturated source class only on the **independent-variable** side.
- [`independentTemplateQualifiedExactlyOne`, `sharedTemplateQualifiedGroundCEmpty`, `templateQualifiedGroundCNotPredictableFromPortwiseShape`](https://github.com/synthetic-research/transcendental-syntax/commit/e6b19648bdca5857423de73c6628f7d4b79a4887), [CI 39420435065](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39420435065): adding an **actual principal whole-diagram solution** and an occurrence-free ray realising ground `c`, the independent constellation has **one** qualified template-simple saturated source class and the shared constellation **zero**. No predicate on the independently normalized ray shapes can predict the qualified class's existence in both contexts.

**The important domain result:** For this fixed test, 2022-inspired template simplicity does **not** admit extra non-ray-injective classes. Thus the previously open *template-simple source saturation and qualified-source census* are now **closed for this particular fragment**. Track B shows the implication fails in other constellations; we have not generalized it.

**What remains:** The imported `SourceStellar` definitions are a source-calibrated reconstruction, not a formal proof of full fidelity to every published 2022 convention. The published `Ex` identity quotient, the role of derivation histories / template-index symmetries, generic principal actualisation descent, and observational equivalence `⊥fin` / `⊥1` / `⊥R` remain separate. In particular, **one selected quotient class with output c** is not automatically a theorem that the published printed `|Ex| = 1`. The next shared B/D gate is to make that identity/actualisation correspondence explicit and test it on Track B's repeated-equal-value fixture.

## Track D ↔ B1.0 — qualified principal-output witness classes (October 20, 2026)

This continuation uses the **same kind of source-diagram-class-indexed carrier** as Track B, without importing its draft code or claiming the published execution operator. Track B [#62](https://github.com/synthetic-research/transcendental-syntax/issues/62), draft [#67](https://github.com/synthetic-research/transcendental-syntax/pull/67), separately proved exactly **two** saturated, correct, principal ground-`a` source classes for `[a,+c]+[-c]+[-c]` under the selected ray-injective quotient (verified [CI 39279168770](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39279168770)). It does *not* settle the 2022 paper's output identity.

Track D now introduces `QualifiedGroundCClass share d` and the subtype `QualifiedGroundCWitness share` in [`Calibration/ContextualDiagramTest.lean`](../Calibration/ContextualDiagramTest.lean). An index is a **ray-injective source diagram quotient class** `d` satisfying all of:

1. restricted source saturation;
2. quotient-level `correct2022`;
3. existence of a representative `δ`, a principal solution of its complete edge equation family and an actual free-ray witness whose fully coloured actualisation equals neutral ground `c`.

The output-substitution and representative witnesses are *existential proofs*, **not separate counted indices**. This is a stated reconstruction choice for comparison, not a source-authorized identification of `Ex`, `⊥fin`, `⊥1` or `⊥R`.

**Lean-verified results** at commit [`6042a88b`](https://github.com/synthetic-research/transcendental-syntax/commit/6042a88b7ca140f059dca2ef2be5d357d10c78b4), passing [full CI 39415481251](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39415481251) (build, lint, import checks, bridge and axiom audit):
- `independentCanonicalQualifiedGroundC`: the unique independent-variable candidate has the full principal output witness `c`;
- `independentQualifiedWitnessSubsingleton` plus the canonical witness: exactly one class;
- `sharedNoQualifiedGroundCWitness`: zero classes for the shared-variable ambient;
- `qualifiedGroundCClassCountContrast`: an exact one-versus-zero distinction, not an enumeration of supplied candidates;
- `qualifiedGroundCObservationCannotFactorThroughPortwiseShape`: no property of the independently standardized per-ray interface can recover **inhabitation** of this qualified class-indexed carrier for both ambients.

The next *source-fidelity* gate is shared with Track B: decide whether and how the published semantics counts quotient diagram classes, source-template permutations and derivation histories. Until then, this qualified one/zero comparison is a **candidate observation theorem**, not an assertion about the paper's cardinality-based orthogonality.

## Output-index identity versus existence — source audit and formal robustness

**Primary-source distinction (checked directly against the papers):**

- [Eng–Seiller 2020, Definitions 18, 23, 25 and 27](https://arxiv.org/pdf/2007.16077) imposes occurrence-wise ray injectivity, global saturation and nonempty free rays for correctness; its normalization also presents a set-style union of actualisations. The qualified Track D source calculus therefore has a direct 2020 restriction precedent, subject to already recorded quotient and free-ray representation choices.
- [Eng–Seiller 2022, Definitions 2.16 and 2.19](https://arxiv.org/pdf/2207.08465) specifies a **simple template-ray linking graph** and saturation, rather than the 2020 occurrence-wise ray-injective restriction. This changes the admissible diagram domain independently of how output witnesses are indexed.
- [Eng–Seiller 2022, Definition 2.27](https://arxiv.org/pdf/2207.08465) writes actualisations of correct saturated diagrams as a set comprehension, then explicitly invokes indexed families to count repeated equal output stars. [Definition 5.1](https://arxiv.org/pdf/2207.08465) tests finite cardinality, exactly one output and the roots observation. The prose supports output multiplicity, but does **not explicitly define** all equivalences between diagrams, histories and outputs.

**Lean-verified source-conditional results** in `Calibration/ContextualDiagramTest.lean` at [`9765b2ce`](https://github.com/synthetic-research/transcendental-syntax/commit/9765b2ce362e23c40de9cb7004512c8baabaeb7a), [passing full CI #39417050263](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39417050263):

1. `collapsedQualifiedIndicesOneVersusZero`: for *any* surjective map from the qualified source-diagram classes to a proposed collapsed output-index family, the independent ambient has exactly one index and the shared ambient has none. Equal-value merging and quotient collapse cannot alter that claim.
2. `refinedQualifiedIndicesNonemptyVersusEmpty`: for *any* family of proposed history indices surjecting onto the qualified source-diagram classes, the independent ambient remains inhabited and the shared ambient remains empty. However, exact-one **need not** survive history splitting.
3. `collapsedIndicesStillNotPortwisePredictable` and `refinedIndicesStillNotPortwisePredictable`: lossiness of the independently standardized per-ray interface persists for the respective source-preserving candidate carriers, as a formal impossibility of factoring *inhabitation* through that interface.

These two maps are **hypotheses specifying admissible changes of witness identity**, not a proof that the published `Ex` fits either pattern. In particular, they cannot hide a **change of the admissible diagram domain** (2020 ray-injective versus 2022 template-simple), an absence of principal outputs or a choice of coloured residual identity. Thus the main remaining issue for Track D is not output multiplicity for this *existence* counterexample. It is proving/refuting that the 2022-calibrated diagram class and actualisation construction admit the same contextual distinction.

**2022 candidate-admissibility result (also Lean-verified):** `canonicalTemplateSimpleRayLinks` proves both displayed two-edge Track D diagrams satisfy `TemplateSimpleRayLinks` on the actual source-indexed presentation. This exactly tests the *template-level simple ray-link graph condition* from 2022 Definition 2.16, in addition to their previously checked 2020 occurrence-wise ray injectivity. [Full CI #39417194575](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39417194575) passed at [`6c8f9f26`](https://github.com/synthetic-research/transcendental-syntax/commit/6c8f9f26d73bdf47baf5b800c68a7d1ae977af60). **A candidate being template-simple is NOT a proof of its global template-simple saturation.**

**Gate resolution:** See the October 20 final-gate section above: the universal template-simple-to-ray-injective implication, global saturation classification and principal-ground-c source witness census are all Lean-verified for the fixed contextual constellation. The remaining gate concerns the relationship between the chosen source-qualified output carrier and *published* execution identity, not a missing source-diagram census.

## Specific falsifiable claim

Let an interface `I` record each source ray shape up to its *own* alpha-renaming, without recording cross-ray variable equality. Is `I` sufficient to predict whether a context's simultaneously selected interaction equations have a joint solution?

**Answer:** No, already in a prefix-coloured, first-order, two-link fragment.

Take a source signature with selected unary colour names `p,q` and distinct neutral nullary constants `a,b,c`. Compare

```
Φ = [ +p(X), +q(X), c ]
Ψ = [ +p(X), +q(Y), c ]
T = [ -p(a) ] + [ -q(b) ],   a ≠ b
```

Every corresponding individual port is alpha-equivalent. In particular, `+q(X)` and `+q(Y)` are alpha-equivalent **separately**, but no *single* variable permutation of the complete star turns `Φ` into `Ψ`: `Φ` identifies the two variables, while `Ψ` does not. The candidate interface forgets this equality constraint.

Choose the connected three-occurrence graph with the central star linked to the two ground test stars by its `p` and `q` rays. Both links are individually of opposite selected colour, and no port is reused. The remaining neutral `c` ray is the single local free ray. The underlying equations are:

| Source | First link | Second link | Joint solution |
|---|---|---|---|
| `Φ` | `p(X)=p(a)` | `q(X)=q(b)` | impossible: `a≠b` |
| `Ψ` | `p(X)=p(a)` | `q(Y)=q(b)` | `X↦a, Y↦b` |

The formal source-equation theorem is in [`ContextualPortSharing.lean`](../Calibration/ContextualPortSharing.lean), using the existing `SourceStellar.Term` and `ScopedEquation.Satisfied`, not the legacy `FiniteModel` unifier.

## Exact theorem scope

The Lean file checks:
1. Equality of the specific stars under a per-port lossy ray normalization (on each ray in this fixture there is at most one variable, hence it agrees with the intended per-ray alpha-pattern).
2. Impossibility of a *single* scoped substitution satisfying both of the shared-variable equations.
3. Existence of one joint substitution in the independent-variable case.

This **refutes a candidate contextual interface for the observation of joint equation satisfiability**. The context is not being *defined from the interface*; it is fixed independently, by two ground opposite rays. The result does not depend on any unproved MGU algorithm or source-grammar reflection hypothesis.

## Source-diagram lift — second formal result

[`ContextualDiagramTest.lean`](../Calibration/ContextualDiagramTest.lean) now constructs **the actual three-occurrence source diagrams**, not merely their equation families. The same Boolean-parametrized ambient signature contains the central star and the two ground test stars; there are exactly two selected edges. The source calculus is unmodified.

The proofs establish:

| Claim | Lean declaration |
|---|---|
| Connected presented diagrams, with genuine dependency duality and simple ray links | `diagram` construction and `graphConnected` / `simple` |
| Every selected ray port is used at most once | `rayInjective` |
| Central neutral `c` is an unused **occurrence-local** port in both diagrams | `freeC`, `hasFreeC` |
| The actual source equation on each selected edge matches the displayed `p`/`q` equation | `sourceEquationP`, `sourceEquationQ` |
| Independent variables permit joint equations | `independentCorrect2022`, `independentCorrect2020` |
| Shared variable makes joint equations inconsistent | `sharedNotCorrect2022`, `sharedNotCorrect2020` |
| One explicit contrast in the same selected calculus | `fixedDiagramCorrectnessSeparation` |

The source qualification matters: each diagram satisfies the literal ES2022 **simple ray-link** condition, plus the separately imposed **ray-injective** restriction of ES2020/thesis, using a nonempty local free-ray condition. The result is **still a fixed-diagram correctness difference**, not a full `Ex(Φ+T)` comparison.

## Principal actualisation and saturated-diagram certification

The subsequent Lean proofs (in the same source-native `ContextualDiagramTest.lean`) establish **more than local correctness**:

| Checked proposition | Lean theorem |
|---|---|
| Exactly one free occurrence port for either diagram, the neutral central `c` | `onlyCFree`, `freePortIffC` |
| A concrete whole-problem **principal** source substitution for the independent case | `principalIndependent`, with arbitrary-competing-solution factorisation |
| Its source-defined principal actualisation on the actual free-ray witness is neutral `c` | `independentPrincipalActualisesC` |
| Any α-renamed raw presentation of the same source constellation retains neutral `c` at source-star 0, position 2 | `anyPresentationC` |
| No new edge may attach at **either endpoint orientation** of any existing diagram vertex, even for unbounded fresh occurrences | `noNewLeft`, `noNewRight` |
| BOTH source diagrams are globally saturated in the **ray-injective** quotient | `contextualDiagramRayInjectiveSaturated false/true` |
| One combined proof of saturation, correctness contrast and principal residual | `saturatedCorrectnessAndResidualCheckpoint` |

The saturation theorem is genuinely over **all finite connected ray-injective source extensions**, not a bounded search over the three displayed occurrences. The proof uses the repository's `sourceExtension_all_presentations`, arbitrary α-renaming transport, `new_left_edge_forces_free_port`/`new_right_edge_forces_free_port`, and `incidence_complete_embedding_is_iso`. The only free port is neutral `c`, which cannot satisfy the selected-colour requirement for `Dual`.

**Important domain restriction.** The existing `PermissiveSaturation.lean` establishes that the occurrence-indexed **permissive** ES2022 simple-link condition admits unbounded port reuse and has no nontrivially saturated edge diagrams. The present theorem does **not** silently repair that semantics. It concerns the explicitly selected ES2020/2026 ray-injective subtheory. The 2022 permissive model, the 2020 restriction, and the published executions must remain distinguished.

## Exhaustion reduction and global dependency-edge constraints

The next Lean checkpoint distinguishes **saturation of a exhibited diagram** from the strictly stronger **classification of all saturated diagram classes**.

- `candidateEmbeddingIsIso`: any `DiagramEmbedding` of the exhibited candidate into an arbitrary ray-injective source diagram over the same α-quotiented ambient is a full diagram isomorphism, explicitly retaining vertex and edge incidence.
- `candidateExtensionIsEqual`: an arbitrary quotient-level ray-injective source extension of the candidate is the **same quotient class**, even under independent raw α-presentations.
- `ExhaustionCoverage`: the remaining independent coverage hypothesis is that **every saturated diagram class admits the candidate as a subdiagram**.
- `uniquenessIffExhaustionCoverage`: *global uniqueness of all saturated classes is equivalent to this coverage hypothesis*. This equivalence is checked, but **coverage itself is not assumed or proved**.

Two new independent negative dependency lemmas constrain that harder coverage proof:

- `centreTemplateRaysNeverDual` rules out *every* dependency edge joining two copies of source template 0, even under arbitrary independent α-renamings.
- `testTemplateRaysNeverDual` rules out *every* dependency edge joining two copies of negative ground templates 1 and 2, likewise independent of raw presentation.

The Lean-checked theorem `everyDependencyEdgeCrossesCentreAndTest` proves that **every actual dependency edge has one endpoint at source label 0 and another at label 1 or 2**, in either orientation and over any raw α-presentation. [Full Lean CI verified this at `2869c70b`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39271494846).

Importantly, bipartiteness alone does not finish global exhaustiveness. The later proof must use occurrence-wise ray injectivity plus degree-one test vertices to classify connected finite graphs: at most one central occurrence per connected component, up to two distinct test occurrences, and uniqueness of the fully linked saturated diagram. Any counterexample to these conditions is a valid Track D research result, not a reason to silently constrain the source further.

### Arbitrary connected diagram constraints — source-native, no size bound

The edge-shape theorem is now combined with source ray-injectivity and an induction on **arbitrary graph walks**, yielding several additional theorems:

| Result | Formal theorem | Verification |
|---|---|---|
| Any negative ground test vertex has **incident degree at most one**, even if source templates recur | `arbitraryTestVertexIncidentEdgeUnique` | [CI `344888e6`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39272136292) |
| With a centre present, **every vertex** is the centre itself or an immediately attached test vertex; no chain of other centres can exist | `arbitraryConnectedDiagramOneHopFromCentre` | [CI `b3a8ca72`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39272410332) |
| **At most one central occurrence** in any connected ray-injective diagram | `arbitraryConnectedDiagramCentreUnique` | [CI `b3a8ca72`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39272410332) |
| Every nonsingleton connected source diagram has a centre | `arbitraryNonSingletonDiagramHasCentre` | [CI `69f1b6dc`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39272608151) |
| All edges touch that unique centre and use only two non-neutral rays, positions 0 or 1 | `arbitraryDiagramEveryEdgeTouchesCentre`, `edgeCentrePortPosition` | [CI `877cbbf6`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39273201902) |
| **At most two edges** in any such arbitrary diagram, from injectivity of the map from edges to the two central ray ports | `arbitraryConnectedDiagramAtMostTwoEdges` | [CI `877cbbf6`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39273201902) |

`arbitraryCentreFreeDiagramIsSingleton` additionally proves that a connected diagram with no centre is necessarily a singleton negative test star, completing the centre/no-centre shape dichotomy. [Full CI passed at `c0efc0d4`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39273472140).

These are **universal theorems** over arbitrary finite connected source diagrams in the selected ray-injective fragment. They make the remaining classification finitistic *as a theorem*, rather than by imposing an experimental search cutoff.

**Subsequent verified progress:** singleton and one-edge completion have since been proved, as detailed below. The remaining submitted-but-unverified step is injectivity of vertex labels for every centre-containing diagram, which would establish the complete candidate as a universal embedding target and close the saturated-class census. Output multiplicity is a separate Track B (#62) question.

## Constructive completion and exact p/q source incidence

Subsequent Lean-checked results now eliminate the **zero-edge** branch of the global census, not only restrict the graph shape:

- `arbitrarySingletonHasNoEdges`: any one-vertex source diagram has no edge; the universal bipartite dependency theorem prohibits self-loop source labels.
- `arbitrarySingletonEmbedding` / `singletonExtendsToCandidate`: **every** single-vertex diagram over any independently α-renamed raw presentation embeds into the complete two-edge source candidate by a genuine labelled `DiagramEmbedding`.
- `arbitrarySingletonNotRayInjectiveSaturated`: reverse embedding would inject three distinct candidate vertices into one, which is impossible. Therefore no singleton is saturated.
- `saturatedDiagramHasCentre` / `saturatedDiagramHasOneOrTwoEdges`: every saturated class has a centre and has **one or two** edges. [All proofs verified together in CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39274729008).
- `everyDependencyEdgeHasMatchingTestPort`: source `Dual` and independent α-renaming force centre ray position 0 to match **only** negative test label 1 (p), and centre position 1 to match **only** negative test label 2 (q), in both edge orientations. [Verified with strict lint](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39275021366).
- `oneEdgeGraphVertexSupport` / `arbitraryOneEdgeSourceLabelsInjective`: every connected one-edge graph has no extra vertices beyond that edge's endpoints, so its source-template labels are injective on graph vertices. [Verified with strict lint](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39275434783).

**The one-edge completion gate is now Lean-checked and CLOSED.** `canonicalLabelVertex` maps vertices to their source labels and `canonicalCentreEdge` maps links to the corresponding centre p/q port. `canonicalRayLink` proves that this mapping preserves **every** source dependency link in either orientation, on arbitrary diagrams and independently α-renamed raw presentations. For a one-edge diagram, `arbitraryOneEdgeSourceLabelsInjective` makes the vertex map injective and the single-edge count makes the edge map injective. Hence `arbitraryOneEdgeEmbedding` provides an actual labelled source extension of every one-edge diagram to the exhibited complete diagram. Reverse embedding is impossible by the edge count, giving `arbitraryOneEdgeNotRayInjectiveSaturated`. Together with singleton elimination and the global two-edge upper bound, `saturatedDiagramHasExactlyTwoEdges` proves **every saturated restricted diagram has exactly two edges**, without imposing an experimental graph-size cutoff. [Source build, strict lint and audit CI passed on `21922434`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39276664200).

**Last structural proof step — submitted for verification:** `testEndpointMatchedEdge`, `noncentralAdjacentEndpointUnique`, and `arbitraryCentreDiagramVertexLabelsInjective` attempt to show that no two vertices of an arbitrary centre-containing ray-injective diagram share a source-template label. The canonical edge map is already verified injective. Then `arbitraryCentreEmbedding` and `arbitraryDiagramExtendsToCandidate` construct a universal labelled embedding; `globalExhaustionCoverage` and `globalSaturatedClassUnique` derive the desired saturation classification. The previous completed CI run [39278323923](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39278323923) caught two reverse-oriented indexed-ray elaboration errors; the newer branch commit explicitly rewrites those cases. **None of these new global declarations is counted as Lean-proved until current-head CI passes.** Track B's witness/output identity is a separate dependency.

## Global exhaustion and source-observation status — final CI pending

The already verified source theorems are stronger than mere saturation of two exhibited witnesses: **every** connected ray-injective diagram has no more than two edges, every singleton source diagram has a proper extension to the candidate, every one-edge connected source diagram also has such an extension, and hence **every saturated class has exactly two edges**, with no arbitrary graph-size cutoff. The remaining precise source-theorem gate is the general vertex-label injectivity and quotient-level exhaustion described immediately above.

The current branch also **proposes** a weaker, explicit contextual observation that does not choose an execution-output counting policy:

`HasCorrectSaturatedSourceDiagram share := ∃ d : RayInjectiveDiagram ..., RayInjectiveSaturated d ∧ d.val.correct2022`.

Under the proposed `globalSaturatedClassUnique`, the independent centre `[+p(X),+q(Y),c]` has a correct saturated class whereas the shared centre `[+p(X),+q(X),c]` has no correct saturated class when both are tested with `[-p(a)] + [-q(b)]`. The matching interface predicate is the **lossy per-ray renaming** `lossyPortwiseShape`: it normalizes the variables of each ray separately, thereby losing cross-port variable sharing. `sourceCentresHaveSameLossyPortwiseShape` and `lossyPortwiseSummaryNotAdequateForSourceObservation` state the equality and distinction in one source-qualified theorem. **These additions await current-head Lean verification**; they are not claimed as completed experimental evidence.

**A general non-factorization formulation (new, pending CI):** `sourceObservationCannotFactorThroughLossyPortwiseShape` states that there is **no predicate** `predict : Star σ 3 → Prop` such that, for both boolean choices of cross-port sharing, `HasCorrectSaturatedSourceDiagram share ↔ predict (lossyPortwiseShape (centre share))`. The proof uses only equality of the lossy shape plus differing source observations, and keeps the fixed ground context explicit. This upgrades the proposed interface counterexample from a pairwise mismatch to a universally quantified impossibility of deciding that restricted observation from the lossy summary alone. The theorem and its upstream global census are **not yet Lean-verified** on the current branch; full CI is required. It is not a claim that all boundary summaries are inadequate or that cross-port sharing is a sufficient complete interface.\n\n**Observation scope:** existence of a correct saturated diagram is *not* the ES2022 execution family `Ex`, the value-support of actualisation, an output-occurrence count, or any of `⊥fin`, `⊥1`, `⊥R`. Even if global class uniqueness and the source observation pass CI, Track B #62 must fix and justify witness-class, actualisation-output and possible history/template-symmetry quotients before translating the result into paper-level orthogonality. The source restriction is explicitly 2020-inspired occurrence-wise ray injectivity; it is *not* ES2022's permissive simple-ray-link superclass.

[PR #69](https://github.com/synthetic-research/transcendental-syntax/pull/69) remains draft, and [Issue #64](https://github.com/synthetic-research/transcendental-syntax/issues/64) / [Issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) remain open until their qualified exit criteria are met.

## Source and noninterference contract

- Eng–Seiller 2022, §§2.2, 2.11, 2.16, 2.21–2.23: raw finite stars, dual rays, diagrams and edge equations.
- Eng–Seiller 2020, Definition 18 and Notation 19: ray-injective occurrence incidence and occurrence-local free rays.
- #58 canonical contract; #30 source-version discrepancies; #17 theorem provenance.
- Source expressions are **objective-prefix**. No nested colours or thesis §49.50 colour-exposure semantics are needed.
- Not modifying SourceStellar core, Track A fusion, Track B output identity or Track C MLL.

## Falsification lesson

The first lower bound on a compositional mathematical interface is **cross-port variable-sharing information**, in addition to individually visible rays. This supports retaining scoped constraints/provenance during interaction; it does not establish an optimal interface, dependent judgments, or the mathematical foundations of Synthetic.
