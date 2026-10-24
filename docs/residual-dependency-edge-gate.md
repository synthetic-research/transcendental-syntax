# Residual stellar dependency edges: exact proof gate

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `occurrenceContractedVertex_defined`, named below, no longer exists. It concerned the occurrence-expanded constellation and has no successor; the step's own vertex labels have stars in Φ+φ by `DiagramOver.shiftedContractionVertexLabel_defined` (`ContractionConstellation`).

19 October 2026 · PR #23 · source: Boris Eng, *An exegesis of transcendental syntax*, primary typeset HAL `tel-04179276v2`, particularly §§49.16, 49.27, 49.30–49.38, alongside Eng–Seiller's 2022 Definitions 2.11, 2.16, 2.21–2.25.

**Superseding experiment, 19 October 2026:** [Lean-certified principal duality counterexample](principal-duality-counterexample.md) now answers **NO** to the previously posed implication *in the current mathematical model*. Even a ray-injective, 2020/2022-correct connected diagram and a genuinely principal selected-edge unifier can leave a retained linked pair **nondual in the canonical fused source star**. Additional Lean witnesses `all_link_colours_selected` (thesis §49.10: **every** nested colour selected) and `endpoint_positions_distinct` (thesis §49.16: literal numeric opposite-end inequality) now pass CI; original links are 0–1 and 1–0 rather than 0–0 and 1–1. The more restrictive equivalence to the exact Eng 2026 thesis diagram/calculus remains unproved. See `PrincipalDualityCounterexample.fusedCanonicalResidual_not_dual`.

**This is a source-fidelity and Lean proof ledger.** The connected graph contraction, surviving occurrences, coloured ray inventory and canonical raw fused stars are formal theorems in our model. Their existence does not by itself establish Eng's §49.33 global contraction and §49.37 actualisation theorem.

## Main finding: an old source-template label is not a sufficient post-substitution occurrence label

An original source star can be referenced by multiple diagram vertices. Those vertices are separately scoped in `ScopedTerm σ (Fin vertexCount)`, so one global unifier can assign different substituted terms to the two copies, despite their originally equal raw star template.

Our prior candidate `sourceIndicesWithFusedStar` inserted a substituted fused star at index 0 but left all untouched source-star templates unchanged at shifted positive indices. That policy **preserves the old template inventory**, but it cannot, without further proof, supply the *substituted occurrence-specific source rays* required by a post-contraction dependency map.

`ContractionOccurrenceStars.lean` makes the distinction explicit:
- `occurrenceRawStar` retrieves the actual chosen source raw star for each original diagram vertex, not merely its template index.
- `substitutedOccurrenceRawStar` applies the **same occurrence-scoped θ** to every one of its coloured rays, then collision-free reifies variables as Nat source variables. Separate vertices remain distinct even when they shared an old template.
- `occurrenceExpandedConstellation θ fused` allocates index 0 to the fused source star, indices `v+1` to independently substituted **diagram occurrences**, and indices `vertexCount+1+i` to preserve the old ambient template inventory. This construction works even for a fully supported countable source constellation.
- `occurrenceContractedVertex_defined` proves that each contracted graph vertex has a source-star label with an actual star in that expanded raw constellation.
- `port_lt_occurrenceRawStar`, `portOccurrenceFin`, `expandedPortRay`, and `expandedPortRay_value` prove that every old available source ray port has a concrete position in its own substituted occurrence star, with precisely the expected **coloured substituted and reified term**.

The last ray-value theorem is parameterised by a true original `IndexedRay` witness at the port; it does **not** infer an edge witness by merely matching equal raw-ray terms.

**Qualification:** The expanded candidate constellation is not the same as §49.33's printed global source-template update. It deliberately preserves old ambient templates at disjoint indices; there is no theorem that this leaves source dependency-degree or saturation judgments unchanged.

## A sharp algebraic obstruction: `Dual` is existential, not stable under arbitrary θ

In `DualitySubstitutionCounterexample.lean`, a concrete signature with a signed unary colour and two distinct plain constants gives two original rays with `Dual A r s`, but a subsequent **arbitrary** substitution instantiates their independent variables to different constants. The resulting two rays are provably **not** dual.

Thus `oldDependencyEdge.dual` cannot, as a matter of formal logic, simply be copied into a new `DependencyEdge` for substituted rays. There must be a new proof of `Dual A newLeft newRight` at each surviving edge.

**Historical qualification:** The older `DualitySubstitutionCounterexample` uses arbitrary substitution and does not, alone, address principal fusion. The newer `PrincipalDualityCounterexample` uses a genuinely **principal** selected unifier, a **correct** and ray-injective source diagram, and actual **canonical fused RawStar** rays. It proves *that model's* residual duality implication is false. Whether the source's exact §49 theorem carries a different domain remains open.

## A checked conditional assembly of genuine residual diagrams

`ContractionResidualEdges.lean` defines `ResidualEdgeRealisation` and proves `toHomomorphism`, `endPort_injective`, `toPresentedDiagram`, and `toDiagramOver`. The resulting objects are genuinely typed source graph homomorphisms and connected, simple-ray-link `PresentedDiagram`s over a candidate raw source constellation—**not merely an untyped edge list**.

The realisation's **explicit, not discharged** mathematical hypotheses are:

1. A defined new source-vertex label and **actual indexed new source ray** at each end of every surviving graph edge.
2. A new `Dual A` witness for the **substituted/reindexed** selected ray pair of each surviving edge.
3. Faithful positional reflection: if two *new* ray ports coincide, they must have been the same original diagram-occurrence ray port. Combined with proved old ray-injectivity, this implies new endpoint-injectivity and the simple-link condition.

These are structural and semantic input witnesses, not an unconditional proof of Eng's reduction. A new theorem must construct them from source correctness, an appropriate selected-edge unifier, canonical fused RawStars, occurrence-local substituted stars, and the exact ray-index correspondences.

## Universal graph numbering now checked

`ContractionFinIndexTotal.lean` discharges the formerly external `ContractionFinIndex` certificates for every selected finite graph edge. The proof uses `omitFinPosition` for the residual edge family and either a bijective self-loop vertex map or an explicit non-loop vertex merge. Thus `FiniteMultigraph.contractToFinite` is constructed unconditionally; its connectedness theorem is verified. It does **not** itself produce a homomorphism into the substituted source constellation.

## Remaining tasks ordered by logical dependency

1. **Completed:** `ContractionFinIndexTotal` proves unconditional finite graph numeric reindexing in both loop and non-loop cases, with exact surviving edge identities. Keep this representation theorem separate from source dependency semantics.
2. For each retained edge end, construct a `IndexedRay` over the candidate expanded source constellation, choosing either a canonical fused position or the materialized original occurrence ray. Prove both ends refer to the correct contracted graph vertices.
3. Prove no two such positions collide, including surviving parallel edges that become self-loops, and source-star repeated occurrences.
4. **Counterexample found for current model**: a ray-injective source diagram satisfying both correctness predicates and a principal selected unifier has nondual residual rays. Check the 2026 **primary source's exact** colour grammar, duality, correctness, and contraction semantics for an additional restriction; otherwise the unconditional target must be rejected or narrowed.
5. Only then instantiate the checked conditional assembly as an unconditional fusion theorem in the right domain. Resolve the §49.21 global-degree/free-ray discrepancy and quotient/variable-reindexing semantics before §49.37 and the §49.38 exact-step claim.

**Disposition:** the conditional assembly theorem is mathematically useful for specifying the obligation precisely, but is not evidence of complete proof of the thesis. PR #23 was merged on 19 October 2026 without this proof.
