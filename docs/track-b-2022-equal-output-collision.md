# Track B — equal-valued outputs from distinct 2022 saturated diagrams

**Research checkpoint: 20 October 2026**  
**Status:** Lean-verified source-calibrated counterexample; published `Ex` output-counting interpretation unresolved.  
**Implementation:** [`TrackB2022SilentMultiplicity.lean`](../TranscendentalSyntax/TrackB2022SilentMultiplicity.lean); draft PR #125.

## 1. Published source and precise issue

[Eng–Seiller (2022), Definition 2.16](https://arxiv.org/pdf/2207.08465), PDF p. 13, defines a diagram as a graph homomorphism from a nonempty connected finite multigraph into the dependency graph, subject to a simple **template-ray linking graph**. Definition 2.19 defines saturation through maximality of the structural extension preorder; correctness is **not** a condition on extensions.

[Definitions 2.23, 2.26–2.27](https://arxiv.org/pdf/2207.08465), PDF pp. 15 and 17, distinguish solvable (correct) diagrams, correct saturated diagrams and their actualisations. Definition 2.27 defines relative-colour execution `Ex_A(Φ)` by a set comprehension of actualised correct saturated diagrams. The following paragraph discusses indexed families and counting multiplicity, without a separate formally defined equivalence relation between equal output stars at distinct diagram indices.

[Lemma 3.14](https://arxiv.org/pdf/2207.08465), PDF p. 27, explicitly decomposes execution over disconnected dependency components. Hence distinct, disconnected source components are a legitimate setting for testing output multiplicity; one should not require them to be connected to each other, because it is **each diagram** that is connected.

## 2. Explicit source fixture and what is selected

Reuse the existing *ground* constellation:

```
Φ(0) = [a,+c]
Φ(1) = [-c]
Φ(2) = [-c]
Φ(i) = absent otherwise.
```

Source indices 1 and 2 are different, despite the two stars being term-wise identical. Select the legitimate relative-colour parameter **A=∅**. The negative colour of `-c` is not erased from the raw star or actualisation; it is simply not *selected for interaction*.

The full dependency graph for that selected colour family contains **no edges**, since the source duality requires a selected-colour occurrence. Therefore every *nonempty connected* diagram is a one-vertex graph with no edges.

## 3. Verified Lean theorems

The new file [`TranscendentalSyntax/TrackB2022SilentMultiplicity.lean`](../TranscendentalSyntax/TrackB2022SilentMultiplicity.lean) establishes:

- `silent_anyDiagram_hasNoEdges`: for **all** raw/alpha diagram presentations over the selected source and `A=∅`, the finite graph has zero edges; proof rules out duality by absence of selected-colour occurrences.
- `silent_everySourceClass_structurallySaturated`: **all** source diagram classes in this selected theory satisfy unrestricted `StructurallySaturated`, not merely a finite pair of chosen candidates. For every source extension `d ⊑ e`, target connectedness and zero edges imply one vertex, and a reversed labelled source embedding exists. This is stronger than saturation restricted to the 2022 template-simple subdomain.
- `silentNegative_distinctSourceClasses`: the one-vertex source diagrams at indices 1 and 2 remain **non-isomorphic as source-labelled diagrams**. Equality of raw star values does not erase source catalogue index.
- `silentNegativePrincipal`, `silentNegative_free`, and `silentNegative_actualisesToSameGroundRay`: each diagram admits a principal whole-problem identity substitution, its original negative ray is free, and its actualisation is exactly the same singleton `[-c]`.
- `silent_2022_twoCorrectSaturatedSameOutput`: packages **distinct, correct, structurally saturated** 2022 source diagrams with **equal actualised output**.
- `silentSourceIndex_injective`, `silentOutputValue_not_injective`, and `silentExtensionalValueSupport_iff_singleton`: formal counting-convention separation. The two source-diagram indices are distinguishable; their output-value pushforward is not injective, and their extensional value support is precisely one ray `-c`.

This construction uses source-relative `correct2022`, not 2020 correctness or a ray-injectivity restriction. Its diagram graphs are trivially template-simple and have no edges. **No graph-size bound is assumed in the saturation proof**; maximality is checked against every possible source presentation and extension.

## 4. What the theorem establishes—and does not

The theorem proves that **two distinct output indices can map to one value within an explicitly selected 2022-admissible source domain**. It is therefore false to assume that retaining all correct saturated diagram-class identities and taking an extensional set of actualisation values are the same operation, even in a bona fide relative-colour 2022 setting.

It does **not** prove that published `Ex_A` cardinality equals the number of source-diagram **quotient classes**: that identification itself is still unresolved. Under a *chosen* diagram-class-indexed candidate family the two negative diagrams give two output occurrences; under an extensional-value-set candidate they give one value. The displayed set comprehension in Definition 2.27 and its subsequent indexed-family explanation require an explicit decision or a proof of correspondence. No published `⊥₁`, `⊥fin` or `⊥R` claim follows from this theorem.

The test is **colour-silent**: A=∅ means no link actually fires. It establishes an *identity/counting* discrepancy, not active nondeterministic execution or a connected-source branching phenomenon. In addition, the whole `Φ` includes another source component at index 0; this theorem characterizes the **two negative output witnesses and their support**, not the complete global execution-family cardinality.

## 5. Next stronger tests

The next mathematical gates are:

1. Construct **two disconnected, actively linked** 2022-saturated diagrams with **nonempty** selected colour family and equal actualised neutral outputs; prove all-extension saturation, correctness and source-label distinction.
2. Investigate the paper's **connected dependency source** nondeterminism examples (especially Example 3.10), where multiple structurally saturated correct diagrams are claimed despite the template-ray graph's simple-not-ray-injective wording. Determine whether this reflects additional unstated matching restrictions or a different intended saturation domain.
3. Formalize explicit value-support and source-diagram-indexed candidate execution functors and their quotient maps; do not infer multiplicity from arbitrary sequential contraction histories.
4. Only after source index policy has been fixed, test orthogonality/poles.

## 6. Audit trail

- First complete structural, correctness, output equality theorem: [CI #39442526519](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39442526519) **passed**.
- Complete source-index injectivity, value-pushforward noninjectivity and singleton-support proof: [CI #39442937123](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39442937123) **passed**, including Lean, strict imports, bridge, axiom audit and its planted-`sorry` self-test.
- A separate concurrent PR-triggered CI attempt #39442876389 failed **before installing Lean** due to an external TLS connection error downloading the Lean toolchain, not a proof failure. A later workflow on the identical SHA passed.
