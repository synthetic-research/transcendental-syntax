# Occurrence-indexed actualisation under source-diagram isomorphism

19 October 2026 — mathematical follow-up to the repeated-occurrence non-descent theorem. Source-inspired Lean construction, not an unannounced emendation of Eng's displayed definitions.

## Source and modelling boundary

Eng–Seiller (2022), *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465), Definition 2.21 renames variables **by diagram vertex**, while Definition 2.23 actualises the free-ray inventory using a solution to the complete diagram unification problem. Its displayed `IdRays(delta)` identifies rays by **source-star template and ray position**, however, so the source does not unambiguously state how to preserve a diagram vertex's identity under repeated template occurrences. The prior [repeated-occurrence audit](repeated-occurrence-free-ray-descent.md) proves a checked non-descent counterexample for the literal template-key projection.

We study the explicitly declared *occurrence-indexed* reconstruction. Its free-ray keys are `(diagram vertex, ray position)`; source-star identity is a separate label. This is a candidate interpretation of the intended semantics, **not** a claim that the authors explicitly wrote that correction.

## 1. Necessary transport data

Let `delta` and `epsilon` be two presentations of one source-diagram class over the same alpha-quotiented constellation. A diagram isomorphism `h : DiagramOverIsomorphism delta epsilon` comprises bijections on graph vertices and edges preserving source-star labels and undirected selected ray incidences. Let `rho : Nat -> VariablePermutation` witness a bijective renaming of the raw source-star representative at each source-star index.

Crucially, local renaming at a **diagram occurrence** is

```
nu(v) = rho(delta.sourceLabel(v)).
```

Two distinct occurrences `u` and `v` of the same source template remain distinct **variable scopes** even though they apply the same local source-star alpha permutation.

The transported term is

```
T(t) = mapScope(h.vertex.forward, renameLocal(nu,t)).
```

The theorem `DiagramOverIsomorphism.scopedFreeRayTerm` checks

```
T(scopedFreeRay_delta(p)) = scopedFreeRay_epsilon(h(p))
```

for witnesses of corresponding occurrence-free ray ports. **Fully coloured ray terms** are used: internal colours are not erased by transport.

## 2. Two distinct transformations of substitution

For an initial source substitution `theta`, the auxiliary `representativeTransportSubst` changes the target input-variable presentation but leaves the names in substituted outputs in the original local convention (while reindexing output vertex scopes). This yields the first checked identity

```
subst(transportSubst(theta), T(t))
  = mapScope(h.vertex.forward, subst(theta,t)).
```

That is valid, but it is **not** full conjugation of the entire scoped variable algebra.

For principality, the appropriate operation is

```
theta^T(w,x) :=
  T(theta(h.vertex.backward(w), nu(h.vertex.backward(w))^{-1}(x))).
```

This changes **both input and output variables**. The Lean theorem `subst_representativeConjugate` proves

```
subst(theta^T, T(t)) = T(subst(theta,t)).
```

The proofs `representativeTransport_leftInverse`, `representativeTransport_rightInverse`, `conjugateSubst_inverse_left`, `conjugateSubst_inverse_right`, and `representativeConjugateSubst_comp` establish that this is a bijection and respects composition of whole mathematical substitutions.

These distinctions are essential. A principal solution is universal among all equation solutions, not a chosen result from an executable solver.

## 3. Complete equation-family correspondence

Existing `DiagramOverIsomorphism.equation_correspondence` proves that each complete underlying source equation is carried to its target equation **or its endpoint reversal**, respecting the graph's edge-index bijection. The extension theorems `solutions_transport_forward` and `solutions_transport_backward` establish an actual bijection of their solution sets, not merely simultaneous solvability.

The generic `PrincipalFamilySolution.transport_of_solution_equiv` transfers the universal factorization property along that proven solution-space bijection.

Consequently the theorem `DiagramOverIsomorphism.principalProblemSolution_transport` constructs a **principal target solution** from any source principal solution, with the exact conjugated substitution above. There is no new assumption that a target MGU just happens to exist.

The final pointwise square, `DiagramOverIsomorphism.principalActualiseAt_transport`, states for corresponding *free occurrence rays*:

```
actualiseAt_epsilon(theta^T, h(p)) = T(actualiseAt_delta(theta,p)).
```

It includes all selected source-star alpha representatives, all vertex/edge enumerations, and reversed undirected edge orientations admitted by `DiagramOverIsomorphism`.

**Lean CI verification:** the full connected proof chain, including `principalActualiseAt_transport`, passed at code commit [`a0f0e7df`](https://github.com/synthetic-research/transcendental-syntax/commit/a0f0e7dff4e3020208e0f2477e116c487732b458), [successful workflow 39163858665](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39163858665). This verifies the conditional and actual-diagram proof obligations above without unproved axioms beyond Lean's logical foundations and the explicitly defined source-inspired axioms/structures.

## 4. What this resolves

This proves the central **mathematical coherence condition** for the candidate occurrence-indexed semantics: the residual family does not change merely because source-star variables, diagram vertex indices, edge indices or undirected edge orientations are chosen differently. Occurrence identity is transported, not collapsed.

The repeated-template counterexample was a failure of the projection `(v,j) -> (delta(v),j)`. It is not a failure of quotienting diagrams by *label-preserving graph isomorphisms*. The two operations are mathematically different:

- a graph isomorphism has an invertible map on occurrences;
- forgetting occurrences has a noninjective fiber, and the previously verified principal actualisation is not constant across that fiber.

## 5. Exact remaining gates

1. **Quotienting residual families:** A full canonical output star requires a justified quotient by consistent residual-variable alpha-equivalence and by free-ray index permutations. The present theorem transports specific principal witnesses exactly. A proof that arbitrary choices of principal solution produce the same output **class** is separate (the existing `actualisations_mutual_instances` establishes mutual substitution-instance relations, which is not yet an equality in an explicitly defined output quotient).
2. **Fusion compatibility:** The repo's `afterEquationFusion_actualisation` checks composition of an edge MGU with the remaining equation principal solution, *on the original diagram*. The graph-contraction construction still needs a general invertible map between surviving old free **occurrence ports** and the fused star's ray positions, along with a commuting scope-renaming diagram. No complete fusion/actualisation equivalence is asserted here.
3. **Original-source adequacy:** The paper's literal set `IdRays(delta)` and the thesis's literal ambient-degree `free(delta)` each have source-level indexing questions. Neither is silently replaced by this proposal.
4. **Hyperexecution:** §49.52's iteration-index gap and §49.27/§49.50 internal-colour discrepancy remain independent. The final `AEx²` multiplicities are not derived here.

A source-faithful engineering proposal must expose these distinctions, rather than claiming a representation theorem that has not been proved.
